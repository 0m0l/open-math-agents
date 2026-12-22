import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1_H3_R1
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.BitIndices
import Mathlib.Tactic

/-! # A finite, exact certificate for the H1 step of the Erdős #128 three-color reduction.
This is a proof of the indicated case, not of the unrestricted sparse-half conjecture.
It uses 412 certified moment inequalities (up to six sampled vertices) and triangular
neighborhood tests under a random global color permutation. The fractional-to-integral
rounding theorem is reused from the merged ancestor reduction. -/

namespace Sparse128Rain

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
  | triple (r : Pattern) (i j k : Nat)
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

end Sparse128Rain

namespace Sparse128Rain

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
    let w : ℚ := -4*(4/25)*u.val*v.val + ((1253/5000)-(4/25))/R*(2*u.val-1-R)*(2*v.val-1-R)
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

def triMark (r : Pattern) : List Nat → Nat
 | [] => r.mask
 | i::is => triMark r is ||| edgeBit r.colors.length i

def tgroup (r : Pattern) (mask : Nat) (ks : List Nat) (z : ℚ) : List Term :=
  colors3.map fun c => atom z (append r [c] (triMark r ks)) mask

def trterms (r : Pattern) (mask i j k : Nat) : List Term :=
  [atom (3/2) r mask] ++ tgroup r mask [i] (-1) ++ tgroup r mask [j] (-1) ++
  tgroup r mask [k] (-1) ++ tgroup r mask [i,j] 1 ++ tgroup r mask [i,k] 1 ++
  tgroup r mask [j,k] 1 ++ tgroup r mask [i,j,k] (-1)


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
    [atom (if upper then 1253/5000 else -(6/25)) r mask] ++ colors3.flatMap fun i =>
      (colors3.filter (· != i)).map fun j =>
        atom (if upper then -(1/9) else 1/9) (append r [i,j] (r.mask ||| edgeBit (t+1) t)) mask
  | .triple r i j k => trterms r (colorMask r.colors) i j k
  | .union2 r i j => uterms r (colorMask r.colors) i j
  | .harmonic r B k T => harmonicTerms r B k T
  | .profile r p T => profileTerms r p T
  | .square r f u => sqTerms r f u

end Sparse128Rain

namespace Sparse128Rain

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

end Sparse128Rain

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

namespace Sparse128Rain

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

end Sparse128Rain

namespace Sparse128Rain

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

end Sparse128Rain

namespace Sparse128Rain

-- Finite lookup hints, verified against each pattern when used; not axioms.
def colorKeys : Nat := 0xa2da22a25a1aa12a0da1da05a159fa9f29ed9da9c49b29d59aa9a59fd9e59f59cd9a29ad9dd9b59c399a99298d97a96495297594a94593a9249128fc8d48cc8ea8c48b893590a9058e288c8808dd85082399d98599596d94294d97d95596392d90290d8da8248408e587088b93d9159238ed8a88c38fb8cb8d381a81280d7fa7e47d27f57ca7c57ba7a479277c75474c76a7447387b578a78576270c70075d6d06a369a68467265c63462c64a62461857c55454c49c3e43d14943b93a156a54453848c38136948034932869566a6656425ec5e063d5b058356250c5004542e92d14482b129055d4d04a34182512303eb1f01b081d8058157ed7c27cd7fd7d57e37ad78278d75a6a46c07656f070b7bd7957a376d72874377b74b75368d66266d63a5845a06455d05eb55a4a44c03ec1b11f14082312505654f050b4382912b04532d02e869d67568364d60862365b62b63356d52854347032934848b36838057b54b5534933a03b849b3d03e33e249a3d555257454a3bd4923a563265462a67c69c67462264c61038548a36d54256c53034d47832b75277474a79c7bc79474276c7307dc7fc7d481481c8097cc7f17c170a7646f878c7b17816c87596a02ed4522d550a5644f82b54402935ea6445d866c6916615a86395802554102334c85594a01f33e81a88d28f48ca91c93c9148c28ec8b095c97c95499499c98994c97194188a8e487890c9319018488d98209bc9dc9b49f49fc9e99ac9d19a1a14a1ca09a24a29a21a01a19a119a49c99a99e19f99f19b19d99c08228dc8389049299098688e18889449699499819999919519799608a08e98c09119399208c88f88d01b53ea1f54a255c4b823540025358263c5986646896695c86415e82954302b34e85615082d34502e06a275c6b87847a97896e87617087c47e97c98018198117d17f97e07207697407917b97a074877875032d46834b52056954036b4883786006496206716996806286586303a34903b05485785503c84983e03e53cd49d3b53a249555554d57337d36a48d34a32c46054551856b63562d6536255f864b67b67369b2e52d24552b229442850d4e05632522343f81f41a93e94b04a15585ed5c064359058163866b66069075574d77374571876b79b7937bb70d6e07636b06a175878b7807b07db7d37fb7cb7c07f081380881b1ad1f23ed2322543f04a54a855b2922b44202d42e14514d850956058558863b5b85e964066366868832a34c45836c3794895105415683a43b14913c93e14995495515705f06216486296316506706786986a56a875b6d87097607837887a87107417687497517707907987b87c37c87e87d07d87f88008108188d58cd8f38c58988eb91b91393b88d8608e38308218d890b90093095b95397b94b94097099398899b8258288db8588898e09039089288908c18e88c98d18f09109189389439489689509589789809909989bb9b39db9ab9a09d09f39e89fb9a39a89c89b09b89d89e09f09f8a13a08a1ba00a10a18a23a20a283dd3c23c53aa39a3953ad38d39d37236235d34232431c33d30c2fb3753553653352fc30b34531b3232da2ca2c52aa28c2842a527426324a22c2241ec1a41911e41791602452142031d41311181c30e80b82dd2bd2cd29d2642732ad28328b23d2042131c40b90e01d311013024d22322b1e31581781eb1901a31a21ea19522a24c21c17d1dc16328a2ac27c2cc2dc2c126c2a12601351cc11b20c2412000eb1c00b03223443143643743593043392f839c3ac3913c43d93c13893a93992f43313083513713613183413200bd1bc0e31fc2392101131d012825c2992702b92d92c92802a928815b1e01702202492281881e81a01a518d1ed1751641db22d21b24b12d11c1cb0ec0b11b820b1f824028d27b2ab26b2582a02cb2c02db0b50e41bb1141291c81fb20823815c1711d81891a11e921822924825b2682982782892a82b82c82d83253133433032f03383633583732f330033031032134035036037039b3903ab3883983a83c33c03d819d18218516a15414516d13d15312210c0fd0dc0ac0990cd0810681250f510b0c50690800db0980ab0aa0d409d1041240f90850c906014c16c14118419918113916915006d0c10780f11211080900d80a80ad0950d307d0610c81030f81230650790c00910a90d00f010012014b14016b1381481681831801980a508a08d07205c04807503805b05a07404008c0a108903007105805d02807302005907008b0880a005501c01b01405101801301005000d009008000
def colorSkeletons : Nat := 0xfffe000000000001634458d116f76800000014c6202c68db6db5eed400000016e8406c685b6d15e64200016e854c62458d596594e64000016e854c62458d596593e64000014c636e840d8d5b2cb3ddb2000000190a42ac645b6915d524000190a54c60858cdb2c94d520000390a54c60858cdb2c93d52000034c6190a4158cd965b3cc98000190a36e808d8c5b2c14cc90000590a36e808d8c5b2c13cc9000056e8190a2558c596513c40e0019750eca87634458d112c40e00190b6e94c688b1d8ec72c4080214c790b6e811b1db63b1c4040416e990b4c650b1dae571c40204390b6e94c688b1d8ec71bb8e0000001b2a86ec445b5115b3180001b2a94c20c588d96494b3080007b2a94c20c588d96493b30800074c21b2a81d88db2db3aaa40001b2a76e40cd88596414aa840009b2a76e40cd88596413aa8400096e41b2a65d885b2d13a232001b752eca43626458d912a232001b2b6e54c2c8b1595c72a2200614c3b2b6e419b1592bb1a2100816e5b2b4c258b15b1d71a202087b2b6e54c2c8b1595c7199c20001b2879042d5845961149982000bb2879042d5845961139982000b9043b2869d845b29139154001b9530c841616858db129154001b299054c0d0b0db637291400634c1b299041ab0db1db191100a3905b294c098b0d92b7191040a7b299054c0d0b0db637188e8001b9730e6216068d8db7288e8001b279036e0d1b05b631288c00856e1b279025ab05b1d1188a00a5903b276e099b0592b1188880a9b279036e0d1b05b6311807e0001b97530ed634458d114806814c621b9730e2c68db6db1805416e841b9530c6c685b6d118043b97530ec8643634458d1108043b287904374ecd584596110804375b8ed308463610d58d35080436e854c63b930458d596590804287b243916f4cd1165963508042856e634db390435658d5908032190a43b752ecac645b69118025b7952f0ca641632858d2108025b2a76e41950ccd88596410802595b70d2ea461620cd8da50802590a54c61b72e858cdb2c908024a7b2416f914cca165b5c508024a590614db36e833658ea908019b5972d0ea8216308d8d2508019b2a94c21970ec588d96490801997b50f2ca281622c58da10801990a36e81b52c8d8c5b2c108018a9b2214d916ec236595a908018a390816fb34c8b165aec50800e1b2a879750ecec445b5111787e0000001d30ed2b445ad11570e80001d30f46210568db24947068000dd30f46210568db24937068000d4621d30e2568d96db369540001d30d68410d685b24146854000fd30d68410d685b24136854000f6841d30c6568596d1361c2001d752870435a8459191261c2001d3168546308ad5b1c7261400c1463d3168421ad58ebb160c00e1685d3146260ad595d7160420edd3168546308ad5b1c715a320001d2ed8a4315645b211458320011d2ed8a4315645b2113583200118a43d2eca56459691352a4001d952a6e415988591b1252a4001d2f8a546110acdae37252200c3461d2f8a422acd95db150a01038a5d2f460a0acd8eb71502410dd2f8a546110acdae3714b18001d972a8c215888d91b724b18001d2d8a368111ac5ae3124a100e5681d2d8a262ac595d1149101058a3d2d680a1ac58eb11481810fd2d8a368111ac5ae311438e0001d9752a875c445911144308146c21d972a82b88daedb14284168e41d952a66b885aed114203d9752a86ec435c445911104203d2ed8a43748715645b2110420375d8872ae4c35911591350420368e546c3d92a45715b25904202edd2438b69471115db23504202e568c347d38a4455d91590418218b043d75286ab845ae9114105d79528a70c415c285912104105d30d684194a70d685b2410410595d6a72904c15a10d91a5041058b0546c1d7288570d96c9041050dd241698b470a15dadc504105058ac147d3688435d92a904089d59726a90e215c08d912504089d30f462196a90568db2490408997d4a92702e15a30591a1040898b0368e1d5268d70596c1040890fd221478b690235db1a904089038ae169d3468c15db6c50400e1d30ed974a872b445ad1113c0e0001d0edaa871d445b1114380e0013d0edaa871d445b1113380e0013aa87d0ece5445951133498001db50a2e81518c58e3123498001d0faa942118a8db1b7234080c7421d0faa823a8d8edb13088127aa9d0f420e0a8d95b71301812dd0faa942118a8db1b712d24001db70a4c61508cd8e3722d24001d0daa764119a85b1b122c040e9641d0daa663a858ed112904129aa7d0d640e1a8595b11282412fd0daa764119a85b1b1125b20001db750a4354645921142520142c61db70a42a8cdb5db12490164e81db50a26a8c5b5d112403db750a42ec8754645921102403d0edaa8774431d445b1110240375da430ae8c75111d92350240364e942c7db0a4551db15902402edd087ab654319155b13502402e964c743d1aa447559259021821ab287d75042ea845b59112111d7b504a32c81542c5922102111d12d6481b4a30d4c5b14102111b5d6a30528c15310d8e2502111ab2942c1d704c550d9549021112dd08165ab430b155ad450211129aac143d164c4355b629020a1d5b702a52e61540cd9225020a1d12f4261b6a5054cdb149020a1b7d4a50326e1533058e21020a1ab2764e1d502cd5059541020a12fd06143ab6503355ae29020a127aae165d142cc155b545020321d12edb74a432a645ad9111e42001db8e84c63488d591c721e42001ceda878431aa45b19121c0210b843ceda86a3a458e9111a0212ba87ced842e2a45959111842131ceda878431aa45b191116d40001db94e8414c685924141640140c63db8e84298d5aebb114901850a3db4e80a98c5aeb111405db94e8410ca74c685924101405cf0da8a794411d285b1210140595da40e90ac74a11d8dc501405850b40c7dae88531db2a9014050dcea7a985411a14db1a5014050b84c741cfa88474db6c9012841a92a7d94e40e9885b5b111211d9b4e4812ca34c4c5914101211cf2d84a3b481152c5b22101211b5d880e52ac34b1158d4501211a92b40c3d8e4c53159629012112dcea385a9411314dae25012112ba8c341cf84c454db549010c1d5b8e08530634c0d59145010c1cf314063b885052d5b229010c1b9d484e127034b5058d41010c1a9278503d4e0d53059621010c131ce6341a9850354dad49010c127a90385cf40d414db625010541cf30db9484129685adb110f680001db96c6214468d924940e40160e85db8c62688d5b5d710d201830a5db6c60a88cdaeb710c09db96c6210ea94468d924900c09cd0fa6a996211d08db12500c0997da20c70ae94231d91a900c09830b60e9dac68d11d96c500c090fcca9a783611a345b1a100c090b82e961cda68c745b6c100b081a72a9d96c20e888db5b710a21d9b6c2612ea5444cd914900a21cd2f82a5b661150cdb22500a21b7d860c32ae5433158e2900a21a72b60e5d8c2cd115954500a212fcca583a76113345ae2100a212ba6e561cd82cc545b54100941d7b8c0633085442d5922900941cd316085b8630d0d5b14500941b9d662c129054350d8d4900941a7298305d6c0d510d96250094131cc8561a7830b545ad410094129a70583cd60d4345b621008681cd30fb966212868dadb7107fe0000001db975634458d11507fe000000000000234408d10f07680015db96c6214468d9249307680014c621db962c68db6db3076800000000c620046889248e06d40017db94e8414c6859241306d40016e841db946c685b6d1306d400000000e8400c6809240e0642175db8e84c63488d591c710642000000e84c62088d091c6d0640000000e84c62088d091c6c0640000000c62e84018d08e38c05b20019db750a43546459211305b200190a43db74ac645b691305b2000000010a42146409210e0524195db70a4c61508cd8e37105240000010a4c60108c88e36d05200000030a4c60108c88e36c0520000002c610a4028c891c8c0498197db50a2e81518c58e31104980000010a2e80118c08e30d04900000050a2e80118c08e30c0490000004e810a20a8c091c0c040e1db9750eca87634458d111040e0000010eca86234408d10d04080000c6210ea8046889248b0408000020c70ae80231891a8b04040000e8410ca60c6809240b0404000040e90ac60a1188dc4b040200010a42ec86146409210b04020000430ae8c6111189234b038e001bd9752a875c44591113038e001b2a87d974ec445b5113038e000000012a861c4409110e03181b5d972a8c215888d91b7103180000012a8c201888891b6d03080000072a8c201888891b6c0308000006c212a8038888e48c02a41b7d952a6e415988591b1102a40000012a6e401988091b0d02840000092a6e401988091b0c0284000008e412a60b8808e40c02321d9b752eca43626458d91102320000012eca42226408d90d02200000c2612ea4044c89148b0220000060c32ae4033108e28b02100000e4812ca20c4c09140b0210000080e52ac20b1108d44b020200012a86ec421c4409110b02020000872ae4c2191109134b01c21b9d752870435a8459191101c20000012870421a8409190d018200000b2870421a8409190c018200000b043286138408e10c01541d7b9530c841616858db11015400000130c840216808db0d01400000c0633084042d09228b0140000062c12904035088d48b0110000104a32c80142c09220b01100000a30528c0131088e24b0104000128a70c401c2809120b01040000a72904c01a10891a4b00e81d5b9730e6216068d8db7100e800000130e620206888db6d00c00000e08530620c0d09144b00c0000084e127020b5008d40b00a0000102a52e60140c89224b00a00000a50326e0133008e20b0088000126a90e201c0889124b00880000a92702e01a30091a0b007e001db97530ed634458d113007e001d30edb9752b445ad113007e0000000130ec234408d10e007e000000000000034400d10a006800000d30e620206888db6c006800000c62130e046889248c0068000000000620006880db69005400000f30c840216808db0c005400000e84130c0c6809240c0054000000000840016800db090042000130ec8642234408d10b00420000ed308462210d08d34b0042000000008642034400d1080042000000008462010d00d3480040000000008462010d00d3470040000000006284002d00da6700320000112eca42226408d90c0032000010a432ec146409210c0032000000000a42026400d909002400012f0ca640232808d20b002400010d2ea460220c88da4b002400000000a640032800d208002400000000a460020c80da48002000000002a460020c80da4700200000000260a4004c80d367001800012d0ea820230888d24b001800010f2ca280222c08da0b001800000000a820030880d248001800000000a280022c00da08001000000004a280022c00da0700100000000480a2014c00d307000e0000130eca86234408d10c000e000012a870ec1c4409110c000e000000000a86034400d109000e0000000000000044001106000800000006a820030880d24700080000000620a8006880db6700080000000000200008801245000400000008a640032800d20700040000000840a6016800db070004000000000040002800120500020000000a8642034400d10700020000000a4286026400d907000200000000004200440011050002000000000000000400010300000000000004200044001104000000000000040200280012040000000000000240004080112400000000000002040008801244000000000000004200210012240000000000000024000500114400000000000000000004000102000000000000000000008001220000000000000000000000000100000000000000000000000000
def colorSwaps : Nat := 0x12491482291288
def shapeTemplates : Nat := 0x3e780060000000edcbaf8e2834000372ea61dbc39014000edcba9876e0e49300032ea1d950f43921b0edcba87654390e594f72ea61d90c8443989200000000000010d80140000000261d841680c0000008765430e5b04c0000261d950c296e4b000098764321025c148000000000000094004000000000543021182c000000010c840648120000000543210092928000000000000022003000000000021006902800000000084000a64900000000000000200080000000000000042090000000000000008004000000000000000000
def directTargets : Nat := 0xf9e7cefe57f23f8ffc77e39f1bf4dfa5fd27e5bf2cf963ca7e51f27f8efc75e33f1978bfc5de2df15f88fc3fe1df0e7563a75d32e9774afa47d1fe8ef473a37c9be4bf24f8b7c59e2c714f8a3c4fe1df0eb867c32e17f0bb85bc2be11f07f83bc1ce0dec6f617b0ad4dea4f525a7bd3d69cf4e3a70d35e9ab4b7a3bd1ce8df457a2ad13e89b447a1fd0ee8733b9900c706373125872c3861bb0c585ec2e616f077839c1be0af055827c13609704781fc0ee072c295f4af25772a31514a845412a014fca7c53d29d14e4a705372935496a4a524a91d48ca3d51e28ed474a3951c28dd46ca35519a8c9462a2f51728b7457a2ad152877439a1c50de86b434a15d0aa84f426a12d09284741fa0ed0728373fb9fccfde7d73ea9f3cf9a7cb3e39efcf767b931b985cc2a613303980cc025f72f997c4bde5d72ea974cba25cf2e6972cb8e5c32e096fcb765b929b949ca4a4f727a93cc9de4e7272938c9c24df26e935c9aa4cf266932c98e4c525f92f49764b925b91dc8e646f22b915489e44d225911c87e43b21c3e117d8bd65e32f115e8ab64011fb0fac7ce3e61cc0e247103851bd0de06ec3721b58da86ce3661b28d906c63621ad8d5c6a634b1a18d0867633719b0ccc66430c14c0a404f427613a09c84dc25b12989484a224f11d88dc46c23311908c445e22e11688ac44622210f887443821b10d084841c20c10588283d41e80f307683b21d60ea87503a41ce0e6072c3321950c9063831818b0c505a82d01660ad05642ac1550aa054829c14c0a584ec18e0bf05d82a414a0a3050827413608a041020410007e03e01ec0d406603281880c206002f01740b805b02d01480a204e026012c094049022810c08404101c80e006a03301900a004a023011008403201800b8054026012008804001c00d004001800a0040018008002000
def canonSelectors : Nat := 0x19bcd6673398cce633197cce633197cc65f2f96cce633197cc65f2f96cc65f2f96cbe5b2d95ca64f2790c9e43218ac9e43218ac862b1583c9e47258dc96371f88c96371f88c7e231382c9e4b238dc963f1b88c963f1b88c7e271182c86371b8bc7e331986c7e331986c761f0f81c9e4b258fc8e371b88c963f1f89c6e231182c86371f8cc6e2f1986c7e331d87c661b0f81c863f1b8cc6e331786c7e3b1987c661f0d81c56231186c461b0d84c4e1f0f85c3e170b80c9e4b258fc963f1f89c8e371b88c6e231182c86371f8cc7e331d87c6e2f1986c661b0f81c863f1b8cc7e3b1987c6e331786c661f0d81c56231186c4e1f0f85c461b0d84c3e170b80c863f1f8ec6e331987c6e331987c5e1b0d81c56231387c461b0f85c461b0f85c36130b80c56271187c461f0d85c461f0d85c36170980c1e0b0581c16070380c16070380c0e03017fffffffffffffffffffffffffffffffffff7afffffffffffffffffffffffffffffffefb79fffffffffffffffffffffffffffffdf7ff79fffffffffffffffffffffffffffbf5f2f978fffffffffffffffffffffffff7dfffffff79ffffffffffffffffffffffefd7cffffef978ffffffffffffffffffffdfbff7cffdf3ff78ffffffffffffffffffbedf2f97bbe5eef777ffffffffffffffff7dffffffffffffffff79fffffffffffffefd7cfffffffffffffef978fffffffffffdfbff7cfffffffffffdf3ff78fffffffffbedf2f97bfffffffffbe5eef777fffffff7efffffff7cfffffff7cfffffff78ffffefb7cffffef97bffffef97bffffef777ffdf7ff7cffdf3ff7bffdf3ff7bffdefff77bd5e6f378bcde2f177bcde2f177bc5deef76badd2e971ba5c6e36bba5c6e36bb8daed764ba5cae76eb9dbae169b9dbae169b85a6d563ba5cee56eb9dc2dd69b9dc2dd69b85aad363b8dbadd6cb85b6db67b85b6db67b7da2d162ba5cee770b95badd69b9dc2e16ab75a6d363b8dbae16db75b2db67b85b6df68b6d9ed162b8dc2dd6db75b6d967b85bedb68b6da2cf62b5da6d367b4d9ecf65b55a2d166b459acd61ba5cee770b9dc2e16ab95badd69b75a6d363b8dbae16db85b6df68b75b2db67b6d9ed162b8dc2dd6db85bedb68b75b6d967b6da2cf62b5da6d367b55a2d166b4d9ecf65b459acd61b8dc2e16fb75b6db68b75b6db68b659ecf62b5da6d568b4d9ed166b4d9ed166b3d96cd61b5daad368b4da2cf66b4da2cf66b3d9acb61b258ec762b1d8ac561b1d8ac561b1586c360afd7abd5baf56eb751af56ebb58aed62b550af576b758aed6ab150add62b153ad55aad4daf576bb5aadd62b150add62b556ac54ead4dadd6ab156ac55aa74da8d42a14da85369b49af56ebb58aed62b550add46b550ad542b34eaed6ab556ae55eaf4fac542ad4dabd3eab4baed6ab957ad55aaf4fac542af4fab536ab4bad566af55abd56a54ca853a9f4ba7d2e9948af576b758aed6ab150aed6ab556ae55eaf4fadd6aa350ad566a14eac55aa14dabd569f4baed72b557ad55ead4fad55eb355abd4aab4cac55ea14fab5569b4ba853e9d4ba7d329748add62b153ad55aad4dac542ad4dabd3eab4bac55aa14dabd569f4ba9d369b49a95329948ad55eaf52acd56ab4cab53eab4caad32a94aab5569f4caad52994aa6d2e9748a652a9547af576bb5aadd62b150aed6ab957ad55aaf4faed72b557ad55ead4fad55eaf52acd56ab4cadd6ab559a8d42a14eac55aaf55a85369f4bac55ead55a853e9b4ba853e9f4ca752e9748add62b556ac54ead4dac542af4fab536ab4bad55eb355abd4aab4cab53eab4caad32a94aac55aaf55a85369f4ba9d36a54ca6d269948ab556ab54a7d32994aa6d2e994aa5d229547add6ab156ac55aa74dad566af55abd56a54cac55ea14fab5569b4bab5569f4caad52994aac55ead55a853e9b4bab556ab54a7d32994aa9d4a9b4ca6d329348a6d32974aa5d2a9147a8d42a14da85369b49a853a9f4ba7d2e9948a853e9d4ba7d329748a6d2e9748a652a9547a853e9f4ca752e9748a6d2e994aa5d229547a6d32974aa5d2a9147a4d229147a451e8f46ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff45fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe8943fffffffffffffe8742fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd13ff43fffffffffffffffffffffffffffffd0fff42fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa0d02813dfffffffffa04fa7f3cfffffffffa04fe7d3cfffffffff9ecf2793bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff44fffffff43fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff43fffffff42ffffffffffffffffffffffffffffffffffffffffe8340ffffe813dffffe813effffe7f3cffffffffffffffffffffffffffffffffffffffffe813fffffe7d3cffffe7b3cffffe793bffffffffffffffffffffd07ff40ffd03ff3dffffffffffffffffffffd03ff3effcffff3cffffffffffffffffffffd03ff3fffcfbff3cffffffffffffffffffffcf7ff3cffcf3ff3b9d4e673369ccda6d319ccde71349c4d26b309cce26f349c4d669309b4d269329acce672f9cce271359bcd269309b4d26b339a4ca672f9b4d669339a4ce652f98cc2612f984be5f2effffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff96cb2592b964ae572affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff94c8e4f2193c864b1f9448a4d2093482491effffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff94c9e472193c96431fffffffffffffffffff9449a452093492411effffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8ec5e2f0f8d44e270c8e4562d0e8cc46250b8e45a2b0e8cc4a230b8dc52290d8c442210affffffffffffffffffffffffffffffffffffffffffffffffffffff94c9e4f2591c86431fffffffffffffffffffffffffffffffffffffffffffffffffffffff9449a4d2491482411effffffffffffffffffffffffffffffffffff8ec5e35138bc3e270c8e45633118b43a250bffffffffffffffffffffffffffffffffffff8e45a33128ac3a230b8dc5231108a436210affffffffffffffffff8ec6a2f138bc4e1f0cffffffffffffffffff8e4662b118b44a1d0bffffffffffffffffff8e4662d128ac461d0bffffffffffffffffff8dc6229108a4421b0a84c160aff82bfdfef98440a08fd823f5fcf88441204fd823f9faf883c0602fb81bf1f8f78441208fe813f5faf883c0606fc80bedf8f783c0e02fc80bf1f6f78340200fa803e9f4f6ffffffffffffffff2dffffffffffffffff2cffffffffffffffff2cffffffffffffffff2bffffffffffffffff2cffffffffffffffff2bffffffffffffffff2bffffffffffffffff2afffffffffffffe5328fffffffffffffe4722fffffffffffffe4f26fffffffffffffe4320fffffffffffffe4f26fffffffffffffe4320fffffffffffffe4b24fffffffffffffe3f1efffffffffffca7ff28fffffffffffc9fff26fffffffffffc8fff22fffffffffffc87ff20fffffffffffc9fff26fffffffffffc97ff24fffffffffffc87ff20fffffffffffc7fff1efffffffff8ec72391bfffffffff8bc562d14fffffffff8bc5a2b14fffffffff87c3a1d0dfffffffff8d4663318fffffffff89c462510fffffffff89c4a2310fffffffff8642e170afffffff29fffffff28fffffff27fffffff26fffffff27fffffff26fffffff25fffffff24fffffff23fffffff22fffffff21fffffff20fffffff21fffffff20fffffff1ffffffff1effffe3b1cffffe391bffffe2f15ffffe2d14ffffe3519ffffe3318ffffe2711ffffe2510ffffe2f16ffffe2b14ffffe1f0effffe1d0dffffe2712ffffe2310ffffe190bffffe170affc77ff1cffc73ff1bffc6bff19ffc67ff18ffc5fff15ffc5bff14ffc4fff11ffc4bff10ffc5fff16ffc57ff14ffc4fff12ffc47ff10ffc3fff0effc3bff0dffc33ff0bffc2fff0a84c2211078441e0f0682c0a090182406070082c1205018240e03007fbf5fafb7f3f1f8fa82c1209038140603007fbf5fcfc7ebedf8fa7fbf9fafc7ebf1f6fa7cbe1f0f77c3ddeef67abd1e8f17a3c5e2ec7a3c9e6ef79bbde0eb7a3cde4ef79bc1deeb78bbddeed783b9dcea7a3cde6f0793bddeeb78bbde0ee77bb5dcea78bc1deee77bb9daea763add6ea75ba9d4e974385cedd73b75c8d670b79c0d970365bed373b81cadb73371c6d56eb65b6d76e361b4d273b81ccdc72b6dc6d56eb65b8d86db5db4d27237dc6da71b69c4d46b34daad26ab49a8d17439dc2dd73b91bad673b95c0db7338db8d570b81bcd97037db2d36eb6db2d76e369b0d273b99c0dc72b8db6d57238dbeda71b89b4d46eb71b2d86db69aed26b355a6d26ab51a4d1683359ac367b2592be66b2996c1663158ebc66b2d94c16631d8abc61b0582bf6130180ba67b3198c26732190bd64b158ec0643118cbb64b1d8ac06431988bb5f2f178ba5eaed76b97439dcee470b75bad673b95cce37036db8d573b99cae370371b6d57238dc6e26fb69b4d470b81c0df6f365b2d36eb6db8da6cb5db0d26eb71b6da6cb61aed26b355aad469b49a4d1683359ec966b0d92be66b2998c565b058ebc67b319cc86630990bd64b1590c463b018cbb66b2d98c7653058abc61b0584c060afd80ba64b1d90c662b0188bb5f2f17abb5e2e976b96833d9ac966b2586be67b3998c86632184bd66b3194c565b1d82bc64b218ac463b1980bb66b3196c76531582bc64b218ec662b1180bb61b0982c060b017eba5f2f578bb5e2ed74b95c2dd6eb45bad168af5bad56cb25b2c966ae5bad96ab25b2cd64ae5a2c964b059ac562ad5bad96cb35aac964ae5a2c966b1592c162ad5a2cd64b1592c560ad57ab95cad572b55aacfffffffffffffffffffffffffffffffffea5fffffffffffffffffffffffffffffffffe8ffffffffffffffffffffffffffffffffffe8ffffffffffffffffffffffffffffffffffe89fffffffffffffffffffffffffffffffffe8ffffffffffffffffffffffffffffffffffe8dfffffffffffffffffffffffffffffffffe8dfffffffffffffffffffffffffffffffffe86fffffffffffffffffffffffffffffffffe8ffffffffffffffffffffffffffffffffffe8dfffffffffffffffffffffffffffffffffe8dfffffffffffffffffffffffffffffffffe86fffffffffffffffffffffffffffffffffe89fffffffffffffffffffffffffffffffffe86fffffffffffffffffffffffffffffffffe86fffffffffffffffffffffffffffffffffe84fffffffffffffffffffffffffffffffffe8fffffffffffffffffffffffd52a2ffffd447cfffffffffffffffffffffffffffffffffe8cffffffffffffffffffffffd4497ffffd2e77fffffffffffffffffffffffffffffffd4c8effffffffffffffffffffffd509fffffd427bfffffffffffffffffffffffffffffffd3c8bffffffffffffffffffffffd3e91ffffd2a74ffffffffffffffffffffffffea6ffffffe8effffffffffffffffffffffd50a1ffffd3e7bffffffffffffffffffffffffe9effffffe8bffffffffffffffffffffffd3e95ffffd2274ffffffffffffffffffffffd549bffffd3688ffffffffffffffffffffffd469affffd3479ffffffffffffffffffffffd4898ffffd3085ffffffffffffffffffffffd0682ffffd0472fffffffffffffffffffffffffffffffffe8ffffffffffffffffffffffffffffffffffe8cfffffffffffaa7fea2fffffffffffa8bfe7cfffffffffffa8bfe97fffffffffffa5ffe77fffffffffffffffffffffffffffffa9bfe8efffffffffffffffffffffffffffffa7bfe8bfffffffffffaa3fe9ffffffffffffa87fe7bfffffffffffa7ffe91fffffffffffa57fe74fffffffffffffffea6fffffffffffffffe8efffffffffffffffe9efffffffffffffffe8bfffffffffffaa3fea1fffffffffffa7ffe7bfffffffffffa7ffe95fffffffffffa47fe74fffffffffffaabfe9bfffffffffffa6ffe88fffffffffffa93fe98fffffffffffa63fe85fffffffffffa8ffe9afffffffffffa6bfe79fffffffffffa0ffe82fffffffffffa0bfe72fffffffffffffffffffffffffffffffffe89ffffffffffffffffffffffd4497ffffd2e77fffffffffffa8bfe97fffffffffffa5ffe7752a3d1e89479f1187747a30f877449dcee6efffffffffffffffffffffffffff5526d3688ffffffffffffffffff5327942954da052c76fffffffff532853c95fffffffff4da59027647a351a86471ed16744722cf674441d8ec6dffffffeaaffffffe9bffffffe9bffffffe88ffffd4c9bffffd3c81ffffd4296ffffd2a76ffa9bfe9bffa87fe96ffa7bfe81ffa57fe7647a391c88469ed167646a2cf676431d0e86d54aa150a35428d4e995429d469951a6532875127d429a4fa0d3a8050a7540944d2012875512853e9a50a813a944fa7506804d25100753e1ecf6793d9e0f4713d9e8f0713c9c4e26bfffffffffffffffffffffffffffffffffe8ffffffffffffffffffffffffffffffffd4c8efffffffffffffffffffffffffffffa9bfe8efffffffffffffffffffffffffff5526d3688fffffffffffffffffffffffffff54a89447cfffffffffffffffffffffffffff5427d427bfffffffffffffffffffffffffff542853e7bfffffffffffffffffffffffffff51a693479fffffffffffffffffffffffffffffffffe8cfffffffffffffffffffffffffffffffd3c8bfffffffffffffffffffffffffffffa7bfe8bfffffffffffffffffffffffffff522613085fffffffffffffffffffffffffff5125d2e77fffffffffffffffffffffffffff4fa452a74fffffffffffffffffffffffffff4fa552274fffffffffffffffffffffffffff41a090472fffffffffffffffffffffffffffffffffe8dffffffffffffffffffffffd509fffffd427bfffffffffffffffffffffffffffffa7bfe8bffffffffffffffffff5327942954da052c76fffffffffffffffffffffffffff5427d427bffffffffffffffffff55291468351a0d4078fffffffffffffffffffffffffff53a753a7affffffffffffffffff4da6134824ca012871ffffffffffffffffffffffffe9effffffe8bffffffffffffffffffffffd4e9dffffd3a7affffffffffffffffffffaaffe9cffa73fe8affffffffffffffffff4f2713a934c1f92073ffffffffffffffffff53279368150a552c76ffffffffffffffffff4da6132804d2092871ffffffffffffffffff4f271307e4ea4d2073ffffffffffffffffff409f9007d401f4fe6ffffffffffffffffffffffffffffffffffe8dfffffffffffffffffffffffffffffffd3c8bfffffffffffaa3fe9ffffffffffffa87fe7bfffffffff532853c95fffffffff4da590276fffffffffffffffffffffffffff542853e7bfffffffffffffffffffffffffff53a753a7afffffffff5528d4883fffffffff51a810678fffffffff4da693082fffffffff4ca510071fffffffffffffffe9efffffffffffffffe8bfffffffffffffd569cfffffffffffffd388afffffffffffa9ffe9dfffffffffffa77fe7afffffffff4f2753893fffffffff4c240fc73fffffffff5326d3c81fffffffff50a592a76fffffffff4f261387efffffffff4ea412673fffffffff4da653080fffffffff4d2510471fffffffff40a00fc7dfffffffff401fcfa6ffffffffffffffffffffffffffffffffffe86ffffffffffffffffffffffd3e91ffffd2a74fffffffffffa7ffe91fffffffffffa57fe7447a351a86471ed16744722cf674441d8ec6dfffffffffffffffffffffffffff51a693479ffffffffffffffffff4da6134824ca012871fffffffff4da693082fffffffff4ca51007144a190c84441e50a7244214f272439d4ea6bffffffea4ffffffe98ffffffe98ffffffe85ffffd3c98ffffd387effffd3a90ffffd2673ffa7bfe98ffa77fe90ffa73fe7effa4ffe734622d1685459e9147345a28f473429cce66c5127d3e8350a693a8050a7534805025128754ba452a824aa09267d4b241287f4a1fd24704ba5522824b251207f4aa4d047d4a248fe703b9d0e8723b1c4e66f3b1cce26f3a9c0e06afffffffffffffffffffffffffffffffffe8fffffffffffffffffffffffffea6ffffffe8efffffffffffffffea6fffffffffffffffe8effffffeaaffffffe9bffffffe9bffffffe88fffffffffffffffffffffffffffffffffe8cffffffffffffffffffffffffe9effffffe8bfffffffffffffffe9efffffffffffffffe8bffffffea4ffffffe98ffffffe98ffffffe85ffffffea9ffffffea2ffffffea2ffffffe7cffffffea8ffffffe9fffffffea1ffffffe7bffffffea8ffffffea1ffffffe9fffffffe7bffffffea3ffffffe9affffffe9affffffe79ffffffea2ffffffe97ffffffe97ffffffe77ffffffe9fffffffe91ffffffe95ffffffe74ffffffe9fffffffe95ffffffe91ffffffe74ffffffe83ffffffe82ffffffe82ffffffe72fffffffffffffffffffffffffffffffffe8dffffffffffffffffffffffd50a1ffffd3e7bfffffffffffffffe9efffffffffffffffe8bffffd4c9bffffd3c81ffffd4296ffffd2a76fffffffffffffffffffffffffffffffd3c8bffffffffffffffffffffffd4e9dffffd3a7afffffffffffffd569cfffffffffffffd388affffd3c98ffffd387effffd3a90ffffd2673ffffffea8ffffffe9fffffffea1ffffffe7bffffd54a3ffffd4883ffffd46a0ffffd0678ffffffea7ffffffe9dffffffe9dffffffe7affffd3699ffffd3080ffffd3494ffffd0471ffffd4ca1ffffd3c95ffffd3696ffffd0276ffffd369affffd3082ffffd3294ffffd0071ffffd3c9dffffd3893ffffd3090ffffcfc73ffffd0280ffffcfc7dffffd007fffffcfa6ffffffffffffffffffffffffffffffffffe8dffffffffffffffffffffffffe9effffffe8bfffffffffffaa3fea1fffffffffffa7ffe7bffa9bfe9bffa87fe96ffa7bfe81ffa57fe76fffffffffffffffffffffffffffffa7bfe8bffffffffffffffffffffaaffe9cffa73fe8afffffffffffa9ffe9dfffffffffffa77fe7affa7bfe98ffa77fe90ffa73fe7effa4ffe73ffffffea8ffffffea1ffffffe9fffffffe7bffffffea7ffffffe9dffffffe9dffffffe7affaabfea3ffa8ffea0ffa93fe83ffa0ffe78ffa6ffe99ffa6bfe94ffa63fe80ffa0bfe71ffa9bfea1ffa6ffe96ffa7bfe95ffa07fe76ffa7bfe9dffa63fe90ffa73fe93ff9fbfe73ffa6ffe9affa67fe94ffa63fe82ffa03fe71ffa07fe80ffa03fe7fff9fbfe7dff9f7fe6ffffffffffffffffffffffffffffffffffe86ffffffffffffffffffffffd3e95ffffd2274fffffffffffa7ffe95fffffffffffa47fe7447a391c88469ed167646a2cf676431d0e86dfffffffffffffffffffffffffff522613085ffffffffffffffffff4f2713a934c1f92073fffffffff4f2753893fffffffff4c240fc734622d1685459e9147345a28f473429cce66cffffffea3ffffffe9affffffe9affffffe79ffffd3699ffffd3080ffffd3494ffffd0471ffa6ffe99ffa6bfe94ffa63fe80ffa0bfe7144a211087431e50a7543214f275421c8e46b5128542a04fa693a944fa75349441a0100754ba552c9448a09207f4aa4d2892411f4fe704ba592a944aa51269248a41047f411fcfa703b9d8ec753a1c4e6703a1cce270391bcde6afffffffffffffffffffffffffffffffffe89ffffffffffffffffffffffd549bffffd3688fffffffffffaabfe9bfffffffffffa6ffe8854aa150a35428d4e995429d469951a653287fffffffffffffffffffffffffff5125d2e77ffffffffffffffffff53279368150a552c76fffffffff5326d3c81fffffffff50a592a765127d3e8350a693a8050a753480502512875ffffffea2ffffffe97ffffffe97ffffffe77ffffd4ca1ffffd3c95ffffd3696ffffd0276ffa9bfea1ffa6ffe96ffa7bfe95ffa07fe765128542a04fa693a944fa75349441a01007552a3d1e7c47a25187747a3112773e1dcee6e47a351c7b46a1916744722d10763d9d0ec6d47a391a7b47221167646a2d0c743d9d8e86d3e1ecf6783d9e4f4713d9e8f2713c1c4e26bfffffffffffffffffffffffffffffffffe86ffffffffffffffffffffffd469affffd3479fffffffffffa93fe98fffffffffffa63fe855127d429a4fa0d3a8050a7540944d2012875fffffffffffffffffffffffffff4fa452a74ffffffffffffffffff4da6132804d2092871fffffffff4f261387efffffffff4ea4126734ba452a824aa09267d4b241287f4a1fd2470ffffffe9fffffffe91ffffffe95ffffffe74ffffd369affffd3082ffffd3294ffffd0071ffa7bfe9dffa63fe90ffa73fe93ff9fbfe734ba552c9448a09207f4aa4d2892411f4fe7047a351c7b46a1916744722d10763d9d0ec6d44a191079432110a72442150e753c9c8ea6b4622d167a45a15147345a290a733d1cce66c3b9d0ec713a1c8e66f3b1ccea70389bce06afffffffffffffffffffffffffffffffffe86ffffffffffffffffffffffd4898ffffd3085fffffffffffa8ffe9afffffffffffa6bfe79512853e9a50a813a944fa7506804d2510075fffffffffffffffffffffffffff4fa552274ffffffffffffffffff4f271307e4ea4d2073fffffffff4da653080fffffffff4d25104714ba5522824b251207f4aa4d047d4a248fe70ffffffe9fffffffe95ffffffe91ffffffe74ffffd3c9dffffd3893ffffd3090ffffcfc73ffa6ffe9affa67fe94ffa63fe82ffa03fe714ba592a944aa51269248a41047f411fcfa7047a391a7b47221167646a2d0c743d9d8e86d4622d167a45a15147345a290a733d1cce66c44a210c794421d0a754321508723c9d4e46b3b9d8e8713b1d4e6703a1cce46f389c0de6afffffffffffffffffffffffffffffffffe84ffffffffffffffffffffffd0682ffffd0472fffffffffffa0ffe82fffffffffffa0bfe723e1ecf6793d9e0f4713d9e8f0713c9c4e26bfffffffffffffffffffffffffff41a090472ffffffffffffffffff409f9007d401f4fe6ffffffffff40a00fc7dfffffffff401fcfa6f3b9d0e8723b1c4e66f3b1cce26f3a9c0e06affffffe83ffffffe82ffffffe82ffffffe72ffffd0280ffffcfc7dffffd007fffffcfa6fffa07fe80ffa03fe7fff9fbfe7dff9f7fe6f3b9d8ec753a1c4e6703a1cce270391bcde6a3e1ecf6783d9e4f4713d9e8f2713c1c4e26b3b9d0ec713a1c8e66f3b1ccea70389bce06a3b9d8e8713b1d4e6703a1cce46f389c0de6a371b4da6b369acd86a369b0d66a359a8d4693419ccc6632998ca6532198ca6532194c86431988c2612f184bc5e2c984be602e180b85d2c184c05f2e180ba5c2c178b85c2d174b65b2b984c0602e97cb85c2c178b85d2d970b45b2b978ba5c2d970b65a2b964b0582b960ae572b7fffffffffffffff29fffffffffffffe55297ffffffffffcabff297ffffffff954a85428fffffff2afffffff297fffe552a7fffe5428ffcabff2a7fca9ff2894ca45228948a2512813c9c4e25938964b23138984d24934924a229389a4c2493494492292c9249239289048221389a4d2513092492292c924a241248e482212c9449241249047221188a4522114884421ffffffffffffffffffffffffffffffffff217fffffffffffffffffffffe41207fffe401ffffffffffffc83ff207ffffffffffc81ff1f8e06e371a8dc6836198dc6c34198d46633197ffffffffffffffffffffffffff90480401fffffffffffffffffff8f8763d1d0f4743c1cfffffffff8f87a3b1d7ffffffff8f4783a1c8c45c2e160c0562d148c05a2b148bc542a147ffffff20fffffff207ffffff207ffffff1fffffe3e1effffe3b1d7fffe3d1e7fffe3a1cffc7dff1effc7bff1e7fc77ff1d7fc75ff1c8c46030178b8562d150b85a2b150b05229140e06e371a0dc6a36198dc6c35198d06633190c45c30158b8582d148c05a2f150ac522a140c4602e158c05e2d150b85a2c148ac54291409c4c26120984825118984a2411890462311084401f0f8783e1e0f074381b0d86436190d060361a0c86032180c05fffffff857ffff0b053fe16ff8502a140a04c241108838220f080342210078341c0d06830160a0482411ff0381c0c07030180a04018080200
end Sparse128Rain

namespace Sparse128Rain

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

end Sparse128Rain

namespace Sparse128Rain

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

end Sparse128Rain

namespace Sparse128Rain.Data
private def colorTable : Array (List (Fin 3)) := #[[],[0],[0,0],[0,0,0],[0,0,0,0],[0,0,0,0,0],[0,0,0,0,1],[0,0,0,1],[0,0,0,1,1],[0,0,0,1,2],[0,0,1],[0,0,1,1],[0,0,1,1,2],[0,0,1,1,2,2],[0,0,1,2],[0,1],[0,1,1],[0,1,1,2,2,2],[0,1,2],[0,1,2,2],[0,2],[1],[1,1],[1,1,2],[1,1,2,2],[1,2],[1,2,2,2],[2],[2,2]]
private def patternTable : Nat := 0xe001ee000ce000ad80c0d8080d8040d8038d8030d8028d8020d8018d8010d8008d8006d8004d8002d000bd0003d0001d0000c8038c8032c8030c8024c8022c8020c801ac8016c8014c8012c800ac000ec000cc0006c0002c0000b8006b000aa8380a8340a8300a8280a8240a8200a8180a8140a8100a8080a8040a8028a8020a8018a8010a8008a8006a8002a0038a0030a002ca0028a0024a0020a001ca0014a000c9801e9800e9800d9800c9800b9800a9800698003980029800198000900069000590004900039000088d70889308000378038780307802c7802878024780207800c7800178000700387003270030700207001e7001c7001870014700127001070000685106815068056603c06038a60388603806031e6031c60318603146031260310603006028e6028c6028a6028860282602806021e6021c60218602166021460212602106020660204602006001e6001c600186001260010600005801e5801c58018580125801058000500065000450000483c04838848380483104830048200481f8481f0481e0481c0481b0481a8481a0481884818048120481104810048000401f8401f0401e0401c0401b0401a8401a040188401804012040110401004000038038380303802038000303c0303803030030200300002800020000180001001410000083c0083800834008300082c0082800824008200081c0081800814008100080c0080800804008020080040800000000
private def probeTypes : Nat := 0x116000b00443f920001000857f42800140104ff8200013c8adf056002b001400295fbcaf06500128027ddf3e001f004e00070013300997d0cbb165f6b200190049bd34c002600100046c0135fa9af18d00068021ddf8eeb07000380210000800817a00803040002002d00553f3a9da54002a001380291ed48ffe477523f891dec8f1e476b23b990004800a1001080279febcfd1e7def3b679fdbcfade754f3f279e6bcf29e000f0026df636001b004c3e961fe30f9987cac3d961d8300018000a8024a0024f6127dc93f649f824ee1200090023df51e000f004640331e498000c004480024010cf48600030020c000600807e203b201d6800000
private def smallQ : Nat := 0x61e55ca89914517cd3181fe5ec0febb604f0c301cda57a1d90bce4425e05f74efe0ee769716bb30725d7b964eb4946756bd6baa8709d3143ce9847973b4dd38ee3b5c74122e32ed56f3d61375ab45baacfcdd0cc16e7824b72da59b4f37cd9924d6c2a4eb608db9a96cc2d30d22698690b47ab09a24084d0e15d685fb6b41a1e99e19bccef71e6769a0b3738299b1dd2cd3cba66939332eee3997771acb261e6476cb32319398eafa2c74d0263a680b1cd3898dc3cac5ccb662c224b15e4298af212c3b4ba60ba6530047757dbc64bcdf1d5d97752ecbba5760f92baecba5d2530ae8a59573cc04b93bfd5c89692e3ccb96efd94b6ba115b56bcada90996d2014b5d3215a9f852d36d4967c904b33739598f292cc485964c0dab1dd7e58c6992c591b96073d4b039e95727c4ab4f2c959653aabd3ce5544c32a96fd5529024a948115452672a273c94feb54a6d60d531006a928ae5488cbca3ddd1519c44a8c02c94465c4a1fc855086b6a7df3093ef9829f69f94fa296a7cb7b53e57fa9dc4c64ead5b273f12939b8129c8e754d956f26c8849362a349b031e4d6fdca6a2a093515029a694e4d053926829c533991a9789c54b8f7d25c7be52dffea96b3fd4b4e0125a70052d1c8a959d154abfdea5596e52aa51494d9014a5066a4b3949235aba9157b647e32723d39f51e7ca48dc2ce46b98d2359965196a628c642145debb22da72916cf2c8952d5440f4f21d4e790db0e28677c642fe7b2129e75088b1c8409f141433b2083bb903979c81702d409fc2a0370d4ffaac47f92693f51889f85d78fbef027ddb123ee3909f53778fa4b5c7cc0b53e47491f229e8f914f27c31c23de2b51ebec64f5b6647ac67e3d44611e9b9a4f4646c7857413c006f1dfc448efd20477d2013be80c9deab44eeadb277289d3b82de9d901a4ec4dda74c3c93a32dd1d0bbc8e853a2730c353954669c98c24e453d472066638efb09c71254e300da7116cd38829d1c37ed8e1066470277e37f65c9bf1d44ddc25a6ecd053738909b869f4dbc91a6d7bbe3681d49b3d7e8d95a3c6ca4fd361bd49afaed8d79b2c6ba1b935747e9ab2fa8d53bea6a6c5e350d071a7c278d3830c69b63534cf1d1a540a4d20f4268e8753433991a0e914cf8ddc67b9f63327649984f74cc254465ef0132d407192aee8c95772635f1d31895d18bf1f8c5f7b262f29a31539d18a9ce4c50c6c62863530bb851840f38c1d77a60e5162fff2f17ff974bfcf8a5f35362f920b17af998bd16ea5e5f9e2f25a4978d868bc218a5e10b22ed3aa975b7a4ba4d6a5d25552e2ee4970fb98b8339c5bc4f52dd46c96e6664b5cf2c5ab7562d565496a1ac8b454dc5a0eee2d07769677b14b218b258d39a2c32b29617a38b09dc45844622c1a3915fd0a4af987a576fb22b9b3c95caf78ae323a5710752b813115c0984ac7132561c152ad902956ace8aa0b3254e8c52a4af11517378a8b06c54399e2a10e714feed8a6fbec535a9d295e4314af214a57102526bc9292f3d1482928a3c212519f8928bdc71456114a2448251132a285ddb1426b04a0d06c501c0627dd1d13dff689e5a044e6a5d27272293924a49c489a4e0b4626e344936edb49b46bc4da35d26cde493625449a6bfc4c853d25ed2512f336496e60c4b512e25936692c83549619ba4a32a22513569287bb893647c49a10124a66e9249b4491d51c48c0fa246006921af4490137447fa6a23c13b11c66548d04ac46097522fd5a91654148ae46c4568e222adbb113bf4889bb52447166221bd510f7758876eea434b3e2152da90a33d482ec7440f19a2078231026fb880a88c3f1ced1f341d0f98f747b57cc3d9d891e7db70f1969478412a3c16dd1d80fe8e981b47383da39bac21cd8668e56378720ad238cac21c5e6a8e28878713b143879451c00648ddc5786ea7b2374f0e1b9d810dc17f86cfd9a366e961afca30d7a0386b7eb23562521a74ed0d3742469887434c4391a58950d2161468b47a3434b11a131e8d044e867745233b82a199cca8cc8fe466237c32b93919413c8c9151464448c32169a18d27e8c4d9246258da311f9a188ace8c29c646047c230056e17e1170beb2845f566a2f6ac517afaf0bd0d345de6042ee2091761b68bad3945d1abc2e744216fcfd0b658345ad7ac2c70651609990b02f04580f722be99215e3fe8aee1a856c98a2b0d7a1577b28aaa55454a64c2a4d3e1525508a80f58532b2229819a148a208a3b25851b5b428954d14397d0a1ad0450baac285bd11424470a11a38503164280d6e1406868a016184f3f3a2737fa13847289bde484dc79226c0c2130c730981f044bf28225de9a12bb27095589849e2e224a9c5124fe309272b4491bf4244f7212179a89085b44840dc2417c611f6e088fa1584761c423887911ac1088d4144469dc423223d11824a88a2c7844110221c07e10d28e88569f44223c4210de6107a3b0833ca4417ed420b39e1052ab08239e44103ec2072ed1036e48819d34409ea42018b910051e88014384003ac1ff1c90fd1cb07dd2543eccfa1f51410f9c8687cbff43e58941f24820f84d087c04283de7b41ee8ae0f50ce87a4a083cef041e5f650f16c507899c83bff3a1dd2620ed4d507605843a2bea1cfcea0e6e5d072671439145a1c72010e2aa5071118838745a1c2ed10e13ea87009f837763a1bb97e0ddcbc86ea274370fea1b82020da02686ccf683609141af83a0d6fb886af2243500241a36ad0d0b0d06816c833d1bc198a4d0cb688864ec4832720219234e0c919b06466683227fc1882dd0c402f061e86830ca841852050c177e860ab8830179a17f63a0be56305e9d042f1d621768050bb01905d73182e4d9a170fa60b712085b77982db89216d0b90b4b1485a08b42c11ac15fd760adf2c8562fa42b11ac1541c90a520905283a429382a14782a0a38dd0517e842885b2143c060a051e84f946427b07c13bd6e09cff304df04426c38c1344f6099f7704c6628262e7a12e3ad09423c849fb0423fc9a11bd6a08d4208455c38229a441142760890e4844700822367c111851086d070432bf42145f410a2610850e884268e4208b1a1024fa08107f04073b81fd4520fd86d07e47903f1e841f6d720fb32207d92503ebf041f5d6c0f951207c5e503dca541e5f240f2b0507916883c8a141dd59c0ecf8207489e839fa781c86ca0e31a60718d283847b81c043c0dffb106eeb903587f81ac3fa0d596606aa6483518881a60c40d28f90681830340c1419a2220cb41906530d031086418503a0c1ee60609428303508173c540b9ae205cbc902da784169b3c0b3eea059f7482cb058164f4c0b249105844082ba6041586e40abacd0559f302ac4041559d20a7a3e05380f02955a814a8c20a4c8e04f3390276958139a4209b63d04d2cf0263698130f1409694a04b4a4824dc04120c2408f4a10477a50238418116b540899b9044b23021b6b410b974083bc20418f302030e40fed4a07f43a03dbf701ebbb40eeecc07750d03b96f01d3c180e6bac072eea038e6f01c73740df70a06e80503551d01a4b980c939406401903187f01777280ba21205c48102e1b08169c240b1bc4058b1502c389015eee80a8ac405455902a08b014c8540a62e2052c8a0295ea814a6d80a45aa051c35028abf0141e5809a7b2049805023eaf011c9a808d384045e8a022f448113b88089b7c043e9e0207b100f51e807a0ea03d02d01e6df00f2894077fa203b77601d72300e7dc806dbf20354e201aa2100d330806955a032ade01921f00c23d806102a02ee5101761880b66f4059c4202ba220153b280a721804efb20273a10139c3009ce1404e44c026cd6012e2e8094ed4049e7c0227b9010dc28082a5403f9ec01f29a00f6530073ff8036d4001982200c13500602b402f7e4017b2900b6ce8051fe4028a840140ea00993c004c948023ca20115b5008ab7003c41401dd6200ed8e00719b0037e1801ae3400d6f2006b5f0035af401a9cc00d44600671c8030e640177ba00b7c6005a1d0020b8800a574003ed2001e99000ca78004c8c0025ce000ba10005d040000440000020000010000008000002000000
private def largeQ : Nat := 0x4506d842a76b423e3ceceb7b669b3cdb331367466aba65fa7cc7c8f9d9de790f2745c321b896dce41c32219c8365310c901d0dc2520397589e39166c0fc6d8823ad8d9971a09182946d4e28e1c4d8c519dcca68a27c0e49135460a8a235186e643cfe86b4872f6fd6d0e558d0921ca3c66c4373912ec86d838adb0adc8e0921569a66dc2924a4848522e4c0d0a25bf4fa13e474d4c27803bb484de052f909a37274212ba9db7c25277e2084943a3b30864a43861056f72ec2090d47e83dfa061507b95f6360d6bba86c18399cb582f7a48af05d1502ca0ae050d2c1475ee7682835235f04aac384a093caf4a4122c8464823b46ac1046f582ee082c1adc4101fd8ec81f80a91903ebbe9ca07a1e36d40be9a830817648f4d02a877d460509ae1d409c2511381357f85f025e863ba04b8c870409599d53812424c750241d3056047b2d08407f98dc180fc8c71b01e343d1a0389575dc05d19b1580addc9230150025fe027588bd404e6e20f807e7ac7900f1e6ba601a931c7402d18bbc80576cf9f009e3ff2a0130b403c016bd6d8801fc7cfb003f6271a
private def denQ : Nat := 0x9502f8ffd2a05f1ff2540be3fc773593ff12a05f1fc3b9ac9ff09502f8fc1dcd64ff05f5e0ffc0ee6b27f02faf07fc0773593f0026259fc004c4b3f00098967c001e847f0004c4b3c000f423f00026259c0007a11f0001869fc0004c4b30000f423c00030d3f0000989640001e847000061a7c0001387f00004c4b00000f423000030d3c00009c3f00001e84400004e1f00000f4200000270f0000061a40000003100000000400000000
private def denIDs : Nat := 0x9e79e79e79a79e69a79e79e69e79e79a69e69a69269e69a79e79e79e79e79e39e49e79e79a49e29e79e69a79a49a59a69a59a57e49259609a29209269258258e39e785e8607dd71b6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6da6da6db69b6db6db6db6da6db6db6db6db6db69b6da6da6db69b69b6db6db6db6db69b6db6db6da6db69a6da6da6db6db69b6db6db6db6da6db6db6db6db6db69a6da6da6da69a69a6db69a6db6db69b69a69a6db69b69a6da6da6da69b69b6db6db6db69b6db6da6da6db6da6db6db6db6db6db6da69b6db6db69b6da6db6da69b6db69a69a6db69a69b6db69b6db69a6db6da6da6da69a6db69a69a69a69a6db69b6da69b69a69b69a69b69a69a69b6da65a65b69969a65a6d969a69969a69a65969a65969b65a69a6196db65a6da69a69969b6db61b6da65a65a6da69a69869969969a69965b6196d965a69a69b6996996996d969a61a65a69b61a61a61861a69861b65a65b65b61a65a61861a65965861a69a6d965865861a6da65a61969a5d965861b6996186596d869b6996d96196585d865869861965965a61b65969965a61965b69865b69a61861b5d96196585d76595d86576565d865965865b65b5d959865b6175d861a5d865765865a6586d76576986596196596596995d96166175d95996576965da59b5976585d65d85d75966586186166196556596d95d66596565d665659a55965655565a6196586175d66145196576165555d56156565536556585d65955945186155d35d65595565d55135d44d55944d85965195d45955565965154d45564d44d84535124926124d559a4d45155114114124934155134d345250f4943995d041149145238e4113d449054e4134552cd3db40c38d4cb2cb49048c28a2ca20b2cb3d02c92ce3071451461440c3084040040
private def rqNum (i : ℕ) : ℤ :=
 let z := if i<935 then packedEntry smallQ i 25 else packedEntry largeQ (i-935) 35
 if z%2=0 then (z/2:ℕ) else -((z/2:ℕ):ℤ)-1
private def rqDen (i : ℕ) := packedEntry denQ (packedEntry denIDs i 6) 34 + 1
private def rqGood (i : ℕ) := decide ((rqNum i).natAbs.Coprime (rqDen i))
private def rqTile (g : ℕ) := (List.range 16).all fun k=>rqGood (16*g+k)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rqTiles (t : Fin 65) : rqTile t=true := by fin_cases t <;> decide +kernel
private theorem rqProof (i : ℕ) (h : i<1028) : (rqNum i).natAbs.Coprime (rqDen i) := by
 have hp := List.all_eq_true.mp (rqTiles ⟨i/16,by omega⟩) (i%16) (List.mem_range.mpr (by omega))
 change rqGood (16*(i/16)+i%16)=true at hp
 have e : 16*(i/16)+i%16=i := by omega
 exact of_decide_eq_true (e ▸ hp)
private def rq (i : ℕ) : ℚ := if h:i<1028 then
 ⟨rqNum i,rqDen i,by simp [rqDen],rqProof i h⟩ else 0
private def rt (i : ℕ) : Pattern :=
 let a:=packedEntry patternTable i 20
 ⟨colorTable[a >>> 15]?.getD [], a%32768⟩
private def pt (i : ℕ) : Probe :=
 let a:=packedEntry probeTypes i 17
 ⟨⟨(a%64)%3,Nat.mod_lt _ (by decide)⟩,(a%64)/3,rq (a >>> 6)⟩
private def fv (q : List Pattern) (v : List Nat) : List (Pattern × ℚ) := List.zipWith (fun p i => (p,rq i)) q v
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
(0,.host (rt 0)),
(0,.host (rt 0)),
(0,.host (rt 0)),
(0,.host (rt 0)),
(0,.host (rt 0)),
(0,.host (rt 0)),
(0,.host (rt 0)),
(0,.host (rt 0)),
(0,.host (rt 0)),
(0,.host (rt 0)),
(0,.host (rt 0)),
(0,.host (rt 0)),
(-2309668318,.addMarg (rt 0)),
(3938336,.profile (rt 0) [pt 4,pt 70,pt 107] (rq 4)),
(-5452386851,.addMarg (rt 1)),
(8260306902,.addMarg (rt 122)),
(-6740140252,.addMarg (rt 121)),
(126733990,.addMarg (rt 19)),
(7752242938,.addMarg (rt 137)),
(9859839221,.addMarg (rt 135)),
(1711090070,.addMarg (rt 133)),
(8979124361,.density (rt 121) true),
(-25790327709,.addMarg (rt 67)),
(9065542949,.addMarg (rt 66)),
(-3141385047,.addMarg (rt 65)),
(42244663,.addMarg (rt 21)),
(37983999950,.density (rt 133) true),
(-10269552324,.addMarg (rt 120)),
(103583775352,.addMarg (rt 119)),
(16908690497,.addMarg (rt 118)),
(1230759873,.addMarg (rt 117)),
(-13684491272,.addMarg (rt 116)),
(137711245844,.addMarg (rt 115)),
(-36571510992,.addMarg (rt 114)),
(2810466861,.addMarg (rt 113)),
(-89132421433,.addMarg (rt 112)),
(2496209097,.addMarg (rt 111)),
(773831604,.addMarg (rt 110)),
(20406596020,.addMarg (rt 73)),
(-10594866376,.addMarg (rt 72)),
(-3285493794,.addMarg (rt 71)),
(-10292669227,.addMarg (rt 70)),
(5886569924,.addMarg (rt 69)),
(23391814,.addMarg (rt 68)),
(6119305072,.harmonic (rt 1) 0 2 (rq 5)),
(111732639891,.harmonic (rt 1) 1 2 (rq 5)),
(29993103201,.addMarg (rt 32)),
(-9045850256,.addMarg (rt 31)),
(2177864111,.addMarg (rt 30)),
(185450223,.addMarg (rt 29)),
(14081554,.addMarg (rt 22)),
(130442658573,.host (rt 107)),
(3697677642,.host (rt 108)),
(53416442316,.host (rt 109)),
(135532212073,.square (rt 179) (fv [(rt 4),(rt 12),(rt 14),(rt 6),(rt 11)] [187,664,871,676,31]) none),
(30761976251,.mass (rt 81) 2 true),
(11691821078,.mass (rt 76) 2 false),
(58944078,.mass (rt 74) 2 true),
(53300514831,.square (rt 182) (fv [(rt 5),(rt 11),(rt 13),(rt 0)] [482,482,373,322]) none),
(3814012076,.square (rt 180) (fv [(rt 0),(rt 5),(rt 7),(rt 4),(rt 6)] [779,543,787,543,439]) none),
(41338462172,.host (rt 131)),
(32677436094,.host (rt 132)),
(9539895909,.square (rt 139) (fv [(rt 167),(rt 168),(rt 170),(rt 171)] [802,790,801,791]) none),
(38445153536,.mass (rt 97) 0 true),
(365989404,.mass (rt 96) 0 false),
(7765257885,.mass (rt 96) 1 true),
(7989673790,.mass (rt 81) 0 false),
(18537740711,.mass (rt 77) 0 true),
(8385610464,.mass (rt 60) 2 true),
(488514392,.mass (rt 33) 2 true),
(133471561347,.square (rt 122) (fv [(rt 155),(rt 154),(rt 149),(rt 191)] [489,288,9,67]) none),
(27539222622,.square (rt 121) (fv [(rt 157),(rt 155),(rt 154),(rt 188)] [38,930,644,209]) none),
(14739869695,.density (rt 119) true),
(44598264106,.density (rt 116) true),
(92191767644,.density (rt 114) true),
(38721597941,.density (rt 113) true),
(87718474408,.density (rt 112) true),
(25901499681,.density (rt 111) true),
(92663606509,.square (rt 143) (fv [(rt 167),(rt 170),(rt 9),(rt 13)] [794,795,798,799]) none),
(283477087498,.square (rt 140) (fv [(rt 167),(rt 173),(rt 17),(rt 9)] [425,831,401,549]) none),
(262953121,.square (rt 139) (fv [(rt 170),(rt 7),(rt 11),(rt 167)] [1,3,1,3]) none),
(1736518356,.square (rt 147) (fv [(rt 167),(rt 173),(rt 13),(rt 15)] [356,893,807,463]) none),
(17001287019,.square (rt 141) (fv [(rt 165),(rt 171),(rt 13),(rt 11)] [295,916,762,484]) none),
(10037582374,.square (rt 138) (fv [(rt 170),(rt 173),(rt 15),(rt 7)] [590,880,879,591]) none),
(18577610617,.square (rt 141) (fv [(rt 165),(rt 171),(rt 5),(rt 170)] [109,473,116,131]) none),
(7133410611,.square (rt 139) (fv [(rt 168),(rt 171),(rt 11),(rt 7)] [817,818,6,7]) none),
(3278160814,.square (rt 145) (fv [(rt 170),(rt 5),(rt 7),(rt 165)] [348,786,348,786]) none),
(40391286520,.square (rt 145) (fv [(rt 170),(rt 5),(rt 11),(rt 7)] [745,931,193,596]) none),
(1786462876,.square (rt 143) (fv [(rt 167),(rt 170),(rt 9),(rt 13)] [58,59,623,624]) none),
(12443011067,.square (rt 144) (fv [(rt 167),(rt 170),(rt 9),(rt 13)] [650,651,656,657]) none),
(144675358824,.square (rt 139) (fv [(rt 168),(rt 174),(rt 17),(rt 13)] [606,874,873,607]) none),
(29276599614,.square (rt 139) (fv [(rt 165),(rt 173),(rt 15),(rt 168)] [214,863,684,155]) none),
(113214298724,.square (rt 141) (fv [(rt 171),(rt 11),(rt 13),(rt 5)] [262,769,927,184]) none),
(15529874892,.square (rt 139) (fv [(rt 165),(rt 174),(rt 17),(rt 5)] [126,886,885,127]) none),
(54122009325,.square (rt 145) (fv [(rt 168),(rt 11),(rt 13),(rt 167)] [665,564,666,565]) none),
(1130138141,.square (rt 140) (fv [(rt 165),(rt 171),(rt 13),(rt 173)] [875,861,479,443]) none),
(20065338847,.square (rt 147) (fv [(rt 170),(rt 5),(rt 13),(rt 7)] [134,302,588,412]) none),
(17732033168,.square (rt 144) (fv [(rt 167),(rt 170),(rt 11),(rt 7)] [190,191,204,203]) none),
(8188339402,.square (rt 139) (fv [(rt 168),(rt 9),(rt 13),(rt 171)] [1,1,3,3]) none),
(10423286893,.square (rt 141) (fv [(rt 171),(rt 11),(rt 13),(rt 165)] [895,313,137,252]) none),
(97844180510,.square (rt 138) (fv [(rt 173),(rt 13),(rt 17),(rt 167),(rt 165)] [113,217,496,19,215]) none),
(200156920454,.square (rt 147) (fv [(rt 173),(rt 5),(rt 13),(rt 15),(rt 7)] [574,317,672,551,21]) none),
(104819106691,.square (rt 141) (fv [(rt 13),(rt 15),(rt 17),(rt 11),(rt 170)] [385,707,601,222,255]) none),
(2212053770,.square (rt 140) (fv [(rt 165),(rt 171),(rt 13),(rt 5),(rt 170)] [171,398,445,630,331]) none),
(7496400458,.square (rt 141) (fv [(rt 171),(rt 9),(rt 17),(rt 173),(rt 5)] [416,857,670,56,270]) none),
(60975623182,.square (rt 145) (fv [(rt 170),(rt 11),(rt 15),(rt 167),(rt 173)] [20,132,894,269,364]) none),
(15730974994,.square (rt 138) (fv [(rt 171),(rt 174),(rt 15),(rt 11),(rt 13)] [619,706,232,273,285]) none),
(10733802692,.square (rt 141) (fv [(rt 173),(rt 9),(rt 17),(rt 167),(rt 165)] [529,362,920,128,196]) none),
(21984405929,.square (rt 141) (fv [(rt 173),(rt 7),(rt 17),(rt 167),(rt 15)] [493,402,99,220,620]) none),
(45415464105,.square (rt 139) (fv [(rt 170),(rt 171),(rt 11),(rt 174),(rt 17)] [274,201,718,773,341]) none),
(85766830012,.square (rt 145) (fv [(rt 167),(rt 170),(rt 5),(rt 173),(rt 15)] [511,746,635,783,761]) none),
(39700068466,.square (rt 147) (fv [(rt 170),(rt 5),(rt 13),(rt 173),(rt 167)] [211,580,248,788,147]) none),
(26039655443,.square (rt 138) (fv [(rt 173),(rt 9),(rt 17),(rt 167),(rt 165)] [759,78,700,701,226]) none),
(12806342598,.square (rt 142) (fv [(rt 167),(rt 171),(rt 13),(rt 7),(rt 5)] [53,287,396,150,605]) none),
(54457905975,.square (rt 147) (fv [(rt 173),(rt 5),(rt 13),(rt 165),(rt 15)] [505,136,645,325,389]) none),
(24987465069,.square (rt 121) (fv [(rt 0),(rt 193),(rt 189),(rt 155)] [447,98,309,776]) none),
(37954463139,.addMarg (rt 106)),
(-24468952823,.addMarg (rt 105)),
(-119350513579,.addMarg (rt 104)),
(-56728944956,.addMarg (rt 103)),
(36055311893,.addMarg (rt 102)),
(-92415940685,.addMarg (rt 101)),
(-6300051194,.addMarg (rt 100)),
(72968334586,.addMarg (rt 99)),
(-18016779861,.addMarg (rt 98)),
(-39030844044,.addMarg (rt 97)),
(1213601465,.addMarg (rt 96)),
(-21036719090,.addMarg (rt 95)),
(-23293893725,.addMarg (rt 94)),
(-31552255399,.addMarg (rt 93)),
(-20263550599,.addMarg (rt 92)),
(72337480110,.addMarg (rt 91)),
(27747589202,.addMarg (rt 90)),
(64775917345,.addMarg (rt 89)),
(13064148314,.addMarg (rt 88)),
(-76881480942,.addMarg (rt 87)),
(-41160306560,.addMarg (rt 86)),
(-78997541912,.addMarg (rt 85)),
(75343101475,.addMarg (rt 84)),
(62133243768,.addMarg (rt 83)),
(38116155846,.addMarg (rt 82)),
(5262275964,.addMarg (rt 81)),
(388272599,.addMarg (rt 80)),
(-17685118411,.addMarg (rt 79)),
(20949441565,.addMarg (rt 78)),
(12226424156,.addMarg (rt 77)),
(-28900384498,.addMarg (rt 76)),
(-5730329794,.addMarg (rt 75)),
(544610155,.addMarg (rt 74)),
(5458835984,.union2 (rt 91) 3 1),
(182356458650,.triple (rt 94) 0 2 4),
(73697344079,.triple (rt 92) 0 2 4),
(24297359701,.triple (rt 90) 0 2 4),
(193406958478,.triple (rt 88) 0 2 4),
(26374084798,.triple (rt 85) 0 2 4),
(185600023502,.triple (rt 84) 1 2 4),
(11381652681,.triple (rt 83) 0 2 4),
(75543684097,.triple (rt 83) 1 2 4),
(47518177727,.triple (rt 81) 0 2 4),
(94292856581,.triple (rt 78) 0 2 4),
(27868879215,.triple (rt 77) 0 2 4),
(14206633932,.square (rt 145) (fv [(rt 0),(rt 7),(rt 11),(rt 170)] [160,856,103,246]) none),
(24710397202,.square (rt 143) (fv [(rt 0),(rt 165),(rt 170),(rt 11)] [681,15,929,144]) none),
(37584230432,.square (rt 141) (fv [(rt 0),(rt 165),(rt 167),(rt 15)] [148,556,887,111]) none),
(43068984811,.square (rt 146) (fv [(rt 0),(rt 5),(rt 7),(rt 170),(rt 165)] [0,742,841,840,741]) none),
(34250148170,.square (rt 146) (fv [(rt 0),(rt 7),(rt 13),(rt 173),(rt 15)] [466,86,850,517,468]) none),
(81412204949,.square (rt 141) (fv [(rt 7),(rt 9),(rt 17),(rt 165),(rt 0)] [597,889,869,219,239]) none),
(40332207810,.square (rt 141) (fv [(rt 167),(rt 170),(rt 171),(rt 17),(rt 0)] [286,740,910,688,173]) none),
(62114428895,.square (rt 147) (fv [(rt 0),(rt 5),(rt 7),(rt 15),(rt 173)] [342,384,827,93,589]) none),
(42339701385,.square (rt 143) (fv [(rt 167),(rt 5),(rt 7),(rt 0),(rt 11)] [146,834,404,60,472]) none),
(27619256261,.square (rt 141) (fv [(rt 0),(rt 165),(rt 167),(rt 17),(rt 9)] [679,774,826,360,455]) none),
(2797942925,.square (rt 147) (fv [(rt 165),(rt 170),(rt 173),(rt 7),(rt 0)] [225,154,901,391,320]) none),
(22905129422,.square (rt 145) (fv [(rt 168),(rt 11),(rt 15),(rt 170),(rt 0)] [752,465,728,714,345]) none),
(6098147015,.square (rt 122) (fv [(rt 154),(rt 152),(rt 188),(rt 198)] [848,427,575,593]) none),
(4526121547,.square (rt 122) (fv [(rt 2),(rt 153),(rt 150),(rt 188)] [655,308,649,167]) none),
(33550021457,.square (rt 66) (fv [(rt 205),(rt 203),(rt 201),(rt 0),(rt 204)] [673,617,855,263,63]) (some (2,0))),
(9752943569,.square (rt 65) (fv [(rt 0),(rt 205),(rt 201),(rt 204),(rt 203)] [415,539,195,310,194]) (some (2,0))),
(1927595738,.mass (rt 34) 1 false),
(5445998473,.square (rt 122) (fv [(rt 2),(rt 158),(rt 127),(rt 124)] [242,242,932,390]) none),
(15148629957,.square (rt 122) (fv [(rt 127),(rt 123),(rt 184),(rt 189)] [903,810,626,717]) none),
(13504550986,.square (rt 121) (fv [(rt 124),(rt 157),(rt 153),(rt 123)] [772,851,28,767]) none),
(33458685109,.square (rt 121) (fv [(rt 124),(rt 157),(rt 153),(rt 127)] [115,223,843,11]) none),
(108941861293,.square (rt 122) (fv [(rt 192),(rt 191),(rt 184),(rt 126),(rt 123)] [912,135,26,507,367]) none),
(169277118286,.density (rt 73) true),
(56079953006,.density (rt 72) true),
(97188989348,.density (rt 71) true),
(60786164842,.density (rt 69) true),
(12556345400,.density (rt 68) true),
(40432868050,.square (rt 197) (fv [(rt 167),(rt 169),(rt 9),(rt 5)] [224,633,168,283]) none),
(31414361317,.square (rt 196) (fv [(rt 173),(rt 5),(rt 7),(rt 172)] [481,151,152,480]) none),
(22628247174,.square (rt 196) (fv [(rt 172),(rt 173),(rt 175),(rt 170),(rt 9)] [677,677,753,199,189]) none),
(332094711699,.square (rt 195) (fv [(rt 173),(rt 12),(rt 16),(rt 167),(rt 7)] [546,585,924,41,440]) none),
(2763930263,.square (rt 195) (fv [(rt 0),(rt 4),(rt 5),(rt 169),(rt 9)] [755,395,872,629,631]) none),
(14751708749,.square (rt 196) (fv [(rt 0),(rt 4),(rt 7),(rt 173),(rt 15)] [732,388,235,240,303]) none),
(58553041995,.square (rt 121) (fv [(rt 192),(rt 187),(rt 184),(rt 151),(rt 125)] [349,179,512,683,51]) none),
(16645258254,.square (rt 121) (fv [(rt 0),(rt 152),(rt 188),(rt 123)] [781,844,844,181]) none),
(444010003,.mass (rt 59) 0 true),
(4627055681,.mass (rt 55) 0 true),
(185313118,.mass (rt 46) 0 true),
(14722108479,.square (rt 142) (fv [(rt 5),(rt 7),(rt 11),(rt 208)] [625,180,350,55]) none),
(13340714797,.square (rt 145) (fv [(rt 208),(rt 5),(rt 7),(rt 209)] [81,576,207,528]) none),
(1509895776,.square (rt 143) (fv [(rt 208),(rt 210),(rt 165),(rt 173)] [632,460,726,297]) none),
(98935218,.square (rt 143) (fv [(rt 208),(rt 210),(rt 165),(rt 209)] [509,488,503,763]) none),
(770110511,.square (rt 147) (fv [(rt 5),(rt 11),(rt 13),(rt 210)] [491,594,928,604]) none),
(3463359662,.square (rt 147) (fv [(rt 208),(rt 210),(rt 173),(rt 170),(rt 165)] [422,289,806,522,612]) none),
(20481263392,.square (rt 140) (fv [(rt 210),(rt 5),(rt 9),(rt 7),(rt 17)] [138,35,698,361,80]) none),
(772556359,.square (rt 140) (fv [(rt 209),(rt 165),(rt 170),(rt 208),(rt 173)] [30,662,535,89,279]) none),
(98048584741,.square (rt 143) (fv [(rt 209),(rt 5),(rt 17),(rt 15),(rt 208)] [159,243,921,475,149]) none),
(9609499874,.addMarg (rt 64)),
(-107943717327,.addMarg (rt 63)),
(-24812382831,.addMarg (rt 62)),
(10569005201,.addMarg (rt 61)),
(-1250505272,.addMarg (rt 60)),
(426735619,.addMarg (rt 59)),
(-20315233393,.addMarg (rt 58)),
(149818629960,.addMarg (rt 57)),
(-161086910148,.addMarg (rt 56)),
(23202346050,.addMarg (rt 55)),
(-6986560991,.addMarg (rt 54)),
(-138327133097,.addMarg (rt 53)),
(43613356863,.addMarg (rt 52)),
(118635215951,.addMarg (rt 51)),
(-7520627124,.addMarg (rt 50)),
(235099341,.addMarg (rt 49)),
(-2996415337,.addMarg (rt 48)),
(711177062,.addMarg (rt 47)),
(460901832,.addMarg (rt 46)),
(79393792277,.triple (rt 54) 0 3 4),
(143216608839,.triple (rt 52) 0 3 4),
(18247001280,.triple (rt 50) 0 3 4),
(35561624267,.triple (rt 48) 0 3 4),
(150710133,.triple (rt 46) 0 3 4),
(10588078283,.square (rt 141) (fv [(rt 0),(rt 165),(rt 167),(rt 208)] [266,75,344,216]) none),
(42884539341,.square (rt 140) (fv [(rt 0),(rt 208),(rt 11),(rt 13)] [249,444,300,699]) none),
(45671492522,.square (rt 146) (fv [(rt 0),(rt 5),(rt 7),(rt 209),(rt 13)] [582,737,419,208,428]) none),
(59616882310,.square (rt 143) (fv [(rt 208),(rt 210),(rt 165),(rt 0),(rt 173)] [319,883,592,90,355]) none),
(60192566697,.harmonic (rt 122) 2 2 (rq 5)),
(9224330178,.square (rt 121) (fv [(rt 200),(rt 157),(rt 151),(rt 213)] [29,34,897,70]) none),
(118903143002,.square (rt 121) (fv [(rt 155),(rt 187),(rt 183),(rt 212)] [562,702,764,358]) none),
(42449396059,.square (rt 140) (fv [(rt 173),(rt 7),(rt 17),(rt 208)] [896,296,583,504]) none),
(4069611351,.square (rt 143) (fv [(rt 167),(rt 11),(rt 13),(rt 209)] [749,722,469,782]) none),
(769038045,.square (rt 143) (fv [(rt 208),(rt 210),(rt 165),(rt 5)] [363,713,291,83]) none),
(9169007131,.square (rt 147) (fv [(rt 209),(rt 167),(rt 5),(rt 210)] [854,76,105,462]) none),
(36455386770,.square (rt 145) (fv [(rt 208),(rt 170),(rt 15),(rt 210)] [405,712,822,298]) none),
(1277484819,.square (rt 139) (fv [(rt 208),(rt 209),(rt 165),(rt 5)] [658,659,91,92]) none),
(3366664098,.square (rt 139) (fv [(rt 208),(rt 170),(rt 7),(rt 209)] [22,866,867,23]) none),
(3081280785,.square (rt 145) (fv [(rt 210),(rt 170),(rt 5),(rt 15)] [571,276,890,716]) none),
(56185998083,.square (rt 141) (fv [(rt 173),(rt 9),(rt 17),(rt 208)] [129,464,315,321]) none),
(990170706,.square (rt 143) (fv [(rt 209),(rt 173),(rt 5),(rt 167)] [417,306,845,61]) none),
(7606832033,.square (rt 140) (fv [(rt 209),(rt 15),(rt 17),(rt 165)] [237,66,451,765]) none),
(46156501561,.square (rt 145) (fv [(rt 209),(rt 210),(rt 167),(rt 7)] [730,808,538,563]) none),
(12447328369,.square (rt 140) (fv [(rt 209),(rt 15),(rt 17),(rt 165)] [660,819,905,461]) none),
(84799335122,.square (rt 139) (fv [(rt 208),(rt 165),(rt 168),(rt 9)] [634,704,516,442]) none),
(127111954566,.square (rt 140) (fv [(rt 210),(rt 5),(rt 9),(rt 167),(rt 165)] [166,36,318,77,690]) none),
(31332887692,.square (rt 141) (fv [(rt 170),(rt 11),(rt 13),(rt 209),(rt 167)] [680,45,18,258,518]) none),
(96604797863,.square (rt 145) (fv [(rt 209),(rt 210),(rt 167),(rt 7),(rt 165)] [777,277,382,39,780]) none),
(97135719677,.square (rt 145) (fv [(rt 5),(rt 7),(rt 13),(rt 210),(rt 165)] [101,736,540,371,328]) none),
(46885217446,.square (rt 140) (fv [(rt 165),(rt 170),(rt 7),(rt 9),(rt 209)] [299,724,265,804,435]) none),
(2082139569,.square (rt 139) (fv [(rt 209),(rt 5),(rt 9),(rt 173),(rt 13)] [534,377,811,119,811]) none),
(34693101351,.square (rt 139) (fv [(rt 209),(rt 173),(rt 15),(rt 208),(rt 17)] [164,498,418,52,520]) none),
(9249746116,.square (rt 147) (fv [(rt 165),(rt 170),(rt 15),(rt 208),(rt 209)] [892,304,793,139,230]) none),
(54378517947,.square (rt 147) (fv [(rt 208),(rt 209),(rt 210),(rt 5),(rt 167)] [46,696,478,387,743]) none),
(314831513,.square (rt 138) (fv [(rt 210),(rt 165),(rt 5),(rt 209),(rt 174)] [815,122,537,125,678]) none),
(4427206521,.square (rt 142) (fv [(rt 167),(rt 171),(rt 5),(rt 7),(rt 208)] [621,581,72,610,301]) none),
(58686075501,.square (rt 147) (fv [(rt 165),(rt 170),(rt 173),(rt 15),(rt 208)] [820,13,459,705,165]) none),
(48852605031,.square (rt 140) (fv [(rt 210),(rt 5),(rt 9),(rt 7),(rt 167)] [17,436,908,158,54]) none),
(157768493775,.square (rt 140) (fv [(rt 208),(rt 15),(rt 17),(rt 209),(rt 165)] [359,715,399,835,691]) none),
(23758857067,.square (rt 140) (fv [(rt 210),(rt 5),(rt 9),(rt 7),(rt 170)] [558,314,913,424,378]) none),
(22767269263,.square (rt 143) (fv [(rt 209),(rt 173),(rt 5),(rt 167),(rt 7)] [449,568,254,343,186]) none),
(103625050796,.square (rt 141) (fv [(rt 173),(rt 9),(rt 17),(rt 171),(rt 208)] [12,628,69,142,234]) none),
(6747465579,.square (rt 143) (fv [(rt 209),(rt 165),(rt 5),(rt 167),(rt 173)] [891,161,400,654,333]) none),
(207937298,.profile (rt 148) [pt 4,pt 9,pt 12,pt 35,pt 53,pt 72,pt 74,pt 79,pt 93,pt 99,pt 107,pt 110,pt 113,pt 117] (rq 975)),
(5008833365,.profile (rt 146) [pt 0,pt 7,pt 12,pt 28,pt 50,pt 53,pt 72,pt 73,pt 83,pt 84,pt 93,pt 102,pt 109,pt 110,pt 115] (rq 977)),
(7246124161,.profile (rt 147) [pt 1,pt 7,pt 15,pt 35,pt 39,pt 62,pt 72,pt 73,pt 83,pt 93,pt 102,pt 109,pt 110,pt 113,pt 116] (rq 993)),
(6764825436,.profile (rt 144) [pt 4,pt 7,pt 14,pt 19,pt 34,pt 39,pt 53,pt 64,pt 71,pt 74,pt 79,pt 88,pt 99,pt 108,pt 112,pt 113] (rq 955)),
(3286784734,.profile (rt 144) [pt 4,pt 9,pt 15,pt 23,pt 35,pt 46,pt 61,pt 64,pt 69,pt 74,pt 79,pt 88,pt 99,pt 107,pt 112,pt 113] (rq 974)),
(576821904,.profile (rt 142) [pt 4,pt 7,pt 15,pt 28,pt 39,pt 58,pt 72,pt 73,pt 83,pt 88,pt 94,pt 101,pt 109,pt 110,pt 113,pt 116] (rq 971)),
(8129384435,.profile (rt 145) [pt 2,pt 7,pt 12,pt 35,pt 50,pt 59,pt 72,pt 73,pt 79,pt 84,pt 93,pt 102,pt 109,pt 110,pt 115,pt 116] (rq 996)),
(15927352422,.profile (rt 142) [pt 0,pt 7,pt 15,pt 28,pt 39,pt 53,pt 72,pt 73,pt 83,pt 90,pt 94,pt 102,pt 109,pt 110,pt 115,pt 116] (rq 947)),
(2507082778,.profile (rt 145) [pt 4,pt 7,pt 12,pt 35,pt 41,pt 57,pt 72,pt 73,pt 83,pt 84,pt 93,pt 100,pt 109,pt 110,pt 115,pt 116] (rq 963)),
(8756883529,.profile (rt 141) [pt 4,pt 7,pt 12,pt 19,pt 35,pt 50,pt 53,pt 64,pt 72,pt 74,pt 79,pt 93,pt 95,pt 99,pt 107,pt 112,pt 113] (rq 987)),
(1189776374,.profile (rt 141) [pt 4,pt 9,pt 15,pt 19,pt 35,pt 50,pt 62,pt 65,pt 69,pt 74,pt 79,pt 88,pt 95,pt 99,pt 107,pt 112,pt 113] (rq 934)),
(6749053956,.profile (rt 141) [pt 4,pt 9,pt 15,pt 19,pt 35,pt 39,pt 62,pt 64,pt 69,pt 74,pt 79,pt 88,pt 94,pt 99,pt 109,pt 112,pt 113] (rq 980)),
(4969709113,.profile (rt 143) [pt 4,pt 9,pt 15,pt 19,pt 35,pt 39,pt 53,pt 64,pt 72,pt 74,pt 79,pt 88,pt 99,pt 107,pt 112,pt 113,pt 116] (rq 962)),
(560362761,.profile (rt 143) [pt 0,pt 7,pt 15,pt 21,pt 35,pt 42,pt 62,pt 66,pt 72,pt 73,pt 83,pt 93,pt 102,pt 109,pt 110,pt 115,pt 116] (rq 991)),
(369352964,.profile (rt 143) [pt 4,pt 7,pt 15,pt 19,pt 35,pt 39,pt 62,pt 64,pt 72,pt 73,pt 80,pt 89,pt 99,pt 109,pt 112,pt 113,pt 116] (rq 982)),
(3025525652,.profile (rt 140) [pt 4,pt 7,pt 15,pt 26,pt 28,pt 39,pt 62,pt 64,pt 72,pt 73,pt 83,pt 88,pt 94,pt 99,pt 109,pt 110,pt 113,pt 116] (rq 989)),
(4047344418,.profile (rt 140) [pt 0,pt 7,pt 15,pt 26,pt 28,pt 39,pt 53,pt 64,pt 72,pt 73,pt 83,pt 88,pt 94,pt 102,pt 109,pt 110,pt 115,pt 116] (rq 990)),
(8892140500,.profile (rt 140) [pt 4,pt 7,pt 15,pt 19,pt 35,pt 39,pt 53,pt 64,pt 72,pt 73,pt 79,pt 88,pt 94,pt 99,pt 109,pt 112,pt 113,pt 116] (rq 943)),
(375294989,.profile (rt 140) [pt 0,pt 7,pt 15,pt 20,pt 28,pt 39,pt 62,pt 64,pt 72,pt 73,pt 83,pt 93,pt 94,pt 102,pt 109,pt 110,pt 115,pt 116] (rq 933)),
(1851338210,.profile (rt 139) [pt 4,pt 9,pt 15,pt 19,pt 35,pt 39,pt 53,pt 64,pt 72,pt 74,pt 81,pt 84,pt 91,pt 94,pt 99,pt 103,pt 109,pt 110,pt 113] (rq 983)),
(484179209,.profile (rt 139) [pt 4,pt 9,pt 15,pt 24,pt 35,pt 47,pt 53,pt 64,pt 72,pt 74,pt 79,pt 84,pt 88,pt 94,pt 99,pt 103,pt 109,pt 110,pt 113] (rq 981)),
(1786518173,.profile (rt 138) [pt 4,pt 7,pt 13,pt 19,pt 30,pt 39,pt 53,pt 64,pt 72,pt 73,pt 83,pt 84,pt 93,pt 94,pt 99,pt 103,pt 109,pt 110,pt 113,pt 116] (rq 960)),
(11440767002,.square (rt 135) (fv [(rt 164),(rt 203),(rt 201),(rt 163)] [862,614,800,213]) (some (1,0))),
(13524354701,.square (rt 136) (fv [(rt 164),(rt 160),(rt 201),(rt 163),(rt 3)] [178,757,210,757,210]) (some (2,0))),
(29868019441,.square (rt 140) (fv [(rt 0),(rt 209),(rt 11),(rt 165),(rt 173)] [584,770,876,747,272]) none),
(7465101506,.square (rt 140) (fv [(rt 0),(rt 208),(rt 11),(rt 167),(rt 15)] [397,561,500,646,530]) none),
(15916995552,.square (rt 145) (fv [(rt 209),(rt 165),(rt 170),(rt 13),(rt 0)] [653,282,437,661,494]) none),
(64229559649,.square (rt 140) (fv [(rt 0),(rt 208),(rt 11),(rt 167),(rt 9)] [789,169,497,244,586]) none),
(79611843217,.square (rt 147) (fv [(rt 0),(rt 209),(rt 7),(rt 170),(rt 173)] [120,858,141,738,750]) none),
(9381826899,.square (rt 138) (fv [(rt 210),(rt 165),(rt 5),(rt 174),(rt 0)] [394,830,531,637,330]) none),
(29181311616,.square (rt 141) (fv [(rt 0),(rt 165),(rt 167),(rt 11),(rt 209)] [751,533,456,312,457]) none),
(20691130924,.square (rt 121) (fv [(rt 198),(rt 152),(rt 211),(rt 183),(rt 154)] [906,454,778,600,608]) none),
(5493668473,.square (rt 135) (fv [(rt 0),(rt 163),(rt 201)] [340,675,519]) (some (2,0))),
(171915349,.square (rt 135) (fv [(rt 0),(rt 160),(rt 202),(rt 164)] [766,907,324,157]) (some (1,0))),
(49198917352,.square (rt 135) (fv [(rt 0),(rt 163),(rt 201),(rt 160)] [329,667,909,332]) (some (2,0))),
(9389409319,.square (rt 133) (fv [(rt 0),(rt 160),(rt 202),(rt 201),(rt 203)] [514,71,602,825,108]) (some (1,0))),
(222019764,.square (rt 136) (fv [(rt 163),(rt 202),(rt 201),(rt 0),(rt 3)] [640,84,50,545,674]) (some (2,0))),
(100604378522,.square (rt 135) (fv [(rt 0),(rt 163),(rt 201),(rt 160),(rt 164)] [739,275,411,446,153]) (some (2,0))),
(20556676206,.square (rt 135) (fv [(rt 164),(rt 203),(rt 201),(rt 163),(rt 0)] [27,327,922,431,121]) (some (2,0))),
(19193583970,.square (rt 135) (fv [(rt 164),(rt 203),(rt 201),(rt 163),(rt 0)] [735,492,926,183,487]) (some (1,0))),
(10674591764,.square (rt 122) (fv [(rt 123),(rt 188),(rt 212),(rt 127)] [525,599,467,264]) none),
(225102248,.square (rt 122) (fv [(rt 123),(rt 152),(rt 212),(rt 150),(rt 191)] [117,686,744,293,261]) none),
(1398802274,.mass (rt 34) 0 true),
(1717613581,.square (rt 19) (fv [(rt 152),(rt 191),(rt 190),(rt 185)] [499,663,133,218]) none),
(42586146446,.square (rt 182) (fv [(rt 208),(rt 210),(rt 13),(rt 6)] [671,238,618,784]) none),
(26391182988,.square (rt 182) (fv [(rt 209),(rt 210),(rt 7),(rt 4)] [768,693,697,57]) none),
(14266435402,.square (rt 179) (fv [(rt 173),(rt 4),(rt 12),(rt 17)] [813,280,636,202]) none),
(24105168562,.square (rt 182) (fv [(rt 170),(rt 173),(rt 7),(rt 167)] [792,177,729,380]) none),
(25906191674,.square (rt 182) (fv [(rt 208),(rt 5),(rt 6),(rt 210)] [570,143,923,694]) none),
(39435384100,.square (rt 182) (fv [(rt 5),(rt 11),(rt 13),(rt 209)] [420,727,758,524]) none),
(96544839976,.square (rt 179) (fv [(rt 5),(rt 6),(rt 9),(rt 7),(rt 209)] [734,573,733,641,16]) none),
(44067686179,.square (rt 178) (fv [(rt 210),(rt 9),(rt 10),(rt 208),(rt 4)] [816,375,917,47,476]) none),
(5515724195,.square (rt 180) (fv [(rt 210),(rt 4),(rt 14),(rt 7),(rt 6)] [868,711,502,392,228]) none),
(22530085236,.square (rt 178) (fv [(rt 209),(rt 210),(rt 6),(rt 5),(rt 4)] [453,898,865,486,278]) none),
(152142186695,.square (rt 179) (fv [(rt 6),(rt 12),(rt 14),(rt 4),(rt 167)] [24,829,458,721,408]) none),
(27023618154,.square (rt 179) (fv [(rt 5),(rt 6),(rt 9),(rt 7),(rt 210)] [430,42,162,627,307]) none),
(80596403343,.square (rt 182) (fv [(rt 209),(rt 11),(rt 13),(rt 6),(rt 210)] [326,553,513,569,123]) none),
(7638186155,.square (rt 180) (fv [(rt 0),(rt 7),(rt 14),(rt 167)] [335,760,510,205]) none),
(578298810,.square (rt 180) (fv [(rt 0),(rt 5),(rt 7),(rt 167)] [812,452,839,433]) none),
(145550102120,.square (rt 181) (fv [(rt 0),(rt 4),(rt 11),(rt 6),(rt 210)] [508,88,557,192,10]) none),
(50567033289,.square (rt 182) (fv [(rt 170),(rt 173),(rt 7),(rt 0),(rt 5)] [748,560,40,616,692]) none),
(28877982498,.square (rt 181) (fv [(rt 0),(rt 4),(rt 11),(rt 170),(rt 15)] [156,595,884,695,450]) none),
(26081871496,.square (rt 19) (fv [(rt 199),(rt 191),(rt 185),(rt 156)] [814,305,526,410]) none),
(110509554411,.harmonic (rt 121) 0 2 (rq 5)),
(12116325041,.square (rt 179) (fv [(rt 209),(rt 170),(rt 173),(rt 167)] [870,365,803,250]) none),
(1321091770,.addMarg (rt 45)),
(-18774890347,.addMarg (rt 44)),
(6307204742,.addMarg (rt 43)),
(2089624341,.addMarg (rt 42)),
(29906045740,.addMarg (rt 41)),
(-575495903,.addMarg (rt 40)),
(-23590981003,.addMarg (rt 39)),
(16420904698,.addMarg (rt 38)),
(-3155146026,.addMarg (rt 37)),
(-110321173,.addMarg (rt 36)),
(-9572618250,.addMarg (rt 35)),
(3435462254,.addMarg (rt 34)),
(250833893,.addMarg (rt 33)),
(898717132,.square (rt 179) (fv [(rt 208),(rt 210),(rt 167),(rt 6)] [383,8,233,172]) none),
(5282578548,.square (rt 178) (fv [(rt 173),(rt 17),(rt 18),(rt 210),(rt 10)] [198,832,0,197,833]) none),
(5991967817,.square (rt 181) (fv [(rt 209),(rt 167),(rt 5),(rt 170),(rt 208)] [448,376,598,245,64]) none),
(11344629532,.square (rt 182) (fv [(rt 173),(rt 5),(rt 13),(rt 208),(rt 167)] [200,490,212,37,406]) none),
(21393180847,.square (rt 182) (fv [(rt 209),(rt 210),(rt 4),(rt 208),(rt 170)] [413,643,578,483,622]) none),
(24725818331,.square (rt 182) (fv [(rt 170),(rt 173),(rt 7),(rt 210),(rt 209)] [370,14,559,353,647]) none),
(26148180004,.square (rt 181) (fv [(rt 208),(rt 170),(rt 11),(rt 15),(rt 173)] [112,421,82,107,709]) none),
(3388878963,.profile (rt 182) [pt 4,pt 6,pt 7,pt 11,pt 15,pt 29,pt 39,pt 56,pt 72,pt 83,pt 88,pt 99,pt 107,pt 112,pt 113,pt 116] (rq 936)),
(5440798078,.profile (rt 181) [pt 4,pt 6,pt 7,pt 11,pt 15,pt 18,pt 28,pt 39,pt 53,pt 72,pt 83,pt 88,pt 99,pt 107,pt 112,pt 113,pt 116] (rq 972)),
(588867233,.profile (rt 180) [pt 3,pt 5,pt 7,pt 10,pt 15,pt 33,pt 36,pt 39,pt 51,pt 62,pt 69,pt 83,pt 88,pt 102,pt 109,pt 111,pt 114,pt 116] (rq 965)),
(2331510410,.profile (rt 180) [pt 4,pt 5,pt 9,pt 10,pt 15,pt 31,pt 36,pt 39,pt 51,pt 62,pt 69,pt 83,pt 88,pt 99,pt 109,pt 110,pt 115,pt 116] (rq 942)),
(346373895,.profile (rt 179) [pt 4,pt 5,pt 9,pt 10,pt 15,pt 26,pt 28,pt 36,pt 49,pt 51,pt 62,pt 67,pt 69,pt 83,pt 88,pt 99,pt 109,pt 110,pt 115,pt 116] (rq 956)),
(259281485,.profile (rt 179) [pt 4,pt 6,pt 9,pt 10,pt 15,pt 26,pt 28,pt 36,pt 39,pt 51,pt 53,pt 64,pt 72,pt 83,pt 88,pt 99,pt 109,pt 110,pt 113,pt 116] (rq 951)),
(3031345076,.profile (rt 179) [pt 4,pt 6,pt 8,pt 11,pt 12,pt 19,pt 35,pt 38,pt 45,pt 52,pt 55,pt 64,pt 72,pt 79,pt 93,pt 99,pt 107,pt 112,pt 113,pt 116] (rq 937)),
(607263239,.profile (rt 178) [pt 4,pt 6,pt 9,pt 10,pt 15,pt 17,pt 22,pt 27,pt 35,pt 37,pt 44,pt 51,pt 53,pt 63,pt 64,pt 68,pt 72,pt 79,pt 88,pt 99,pt 109,pt 110,pt 113,pt 116] (rq 995)),
(56255639420,.square (rt 66) (fv [(rt 162),(rt 203),(rt 202),(rt 160)] [65,87,720,527]) (some (2,0))),
(5513855982,.square (rt 65) (fv [(rt 162),(rt 161),(rt 203),(rt 204)] [725,615,805,73]) (some (2,0))),
(48351877824,.square (rt 65) (fv [(rt 162),(rt 161),(rt 203),(rt 201),(rt 207)] [25,603,354,669,347]) (some (2,0))),
(13859845335,.square (rt 65) (fv [(rt 160),(rt 205),(rt 201),(rt 161),(rt 207)] [821,847,351,114,477]) (some (2,0))),
(4024952096,.square (rt 178) (fv [(rt 208),(rt 173),(rt 16),(rt 0)] [259,859,904,253]) none),
(12507820319,.square (rt 182) (fv [(rt 0),(rt 173),(rt 7),(rt 209)] [379,251,648,719]) none),
(2229689081,.square (rt 181) (fv [(rt 0),(rt 208),(rt 167),(rt 8)] [708,864,864,470]) none),
(6933243306,.square (rt 66) (fv [(rt 0),(rt 160),(rt 204),(rt 203)] [229,882,434,544]) (some (2,0))),
(2252638095,.square (rt 66) (fv [(rt 0),(rt 160),(rt 204),(rt 203),(rt 202)] [268,911,775,652,32]) (some (2,0))),
(7545550817,.square (rt 65) (fv [(rt 161),(rt 160),(rt 207),(rt 205),(rt 0)] [682,638,130,407,381]) (some (2,0))),
(8196001874,.square (rt 66) (fv [(rt 0),(rt 160),(rt 204),(rt 205),(rt 201)] [495,227,393,536,62]) (some (2,0))),
(16073579605,.square (rt 65) (fv [(rt 0),(rt 207),(rt 201),(rt 206),(rt 162)] [523,668,102,294,145]) (some (2,0))),
(40676847409,.density (rt 30) true),
(13952333996,.density (rt 29) true),
(16180143158,.square (rt 0) (fv [(rt 177),(rt 134),(rt 137),(rt 130)] [175,899,900,176]) none),
(2058674941,.square (rt 19) (fv [(rt 124),(rt 152),(rt 188),(rt 0),(rt 128)] [163,206,423,33,124]) none),
(43124840773,.square (rt 19) (fv [(rt 129),(rt 187),(rt 186),(rt 157),(rt 159)] [247,919,346,110,48]) none),
(8998989200,.mass (rt 28) 0 true),
(14554578,.mass (rt 24) 0 true),
(1022781749,.square (rt 122) (fv [(rt 199),(rt 156),(rt 150),(rt 20)] [104,797,914,336]) none),
(77750129423,.square (rt 121) (fv [(rt 158),(rt 189),(rt 183),(rt 176)] [824,849,785,689]) none),
(16610510087,.harmonic (rt 19) 1 2 (rq 5)),
(87975260909,.harmonic (rt 0) 0 4 (rq 5)),
(5875836910,.square (rt 121) (fv [(rt 20),(rt 149),(rt 211),(rt 183)] [366,521,542,185]) none),
(989847955,.square (rt 122) (fv [(rt 2),(rt 150),(rt 192),(rt 176)] [471,915,85,290]) none),
(4918372872,.square (rt 121) (fv [(rt 0),(rt 2),(rt 20),(rt 125)] [188,372,756,174]) none),
(3766726899,.square (rt 121) (fv [(rt 158),(rt 152),(rt 176),(rt 123)] [386,231,501,374]) none),
(-5721239260,.addMarg (rt 28)),
(-7177239443,.addMarg (rt 27)),
(1495148060,.addMarg (rt 26)),
(509172536,.addMarg (rt 25)),
(76371319,.addMarg (rt 24)),
(4751894109,.square (rt 65) (fv [(rt 0),(rt 3),(rt 201),(rt 205),(rt 204)] [710,426,888,754,731]) (some (2,0))),
(4638438148,.square (rt 121) (fv [(rt 20),(rt 123),(rt 176),(rt 125),(rt 192)] [809,429,609,241,685]) none),
(13187184657,.square (rt 196) (fv [(rt 208),(rt 166),(rt 175),(rt 13)] [547,552,881,49]) none),
(2090585503,.square (rt 196) (fv [(rt 208),(rt 167),(rt 169),(rt 9)] [796,414,567,79]) none),
(53561814575,.square (rt 196) (fv [(rt 208),(rt 166),(rt 169),(rt 9),(rt 5)] [267,337,842,566,339]) none),
(2656415424,.profile (rt 197) [pt 4,pt 6,pt 7,pt 12,pt 19,pt 28,pt 39,pt 53,pt 64,pt 72,pt 77,pt 82,pt 85,pt 92,pt 96,pt 99,pt 104,pt 107,pt 112] (rq 999)),
(204510367,.profile (rt 196) [pt 4,pt 5,pt 9,pt 15,pt 26,pt 28,pt 36,pt 40,pt 54,pt 67,pt 69,pt 78,pt 83,pt 87,pt 88,pt 96,pt 99,pt 105,pt 109,pt 110] (rq 939)),
(538957271,.profile (rt 196) [pt 4,pt 5,pt 9,pt 15,pt 26,pt 32,pt 36,pt 43,pt 62,pt 67,pt 69,pt 76,pt 83,pt 87,pt 88,pt 96,pt 99,pt 106,pt 109,pt 110] (rq 964)),
(3544204926,.profile (rt 195) [pt 4,pt 5,pt 9,pt 12,pt 16,pt 26,pt 28,pt 36,pt 50,pt 53,pt 63,pt 67,pt 69,pt 78,pt 79,pt 87,pt 88,pt 98,pt 99,pt 104,pt 109,pt 110] (rq 988)),
(325127389,.profile (rt 195) [pt 4,pt 5,pt 9,pt 15,pt 16,pt 26,pt 35,pt 36,pt 50,pt 53,pt 63,pt 67,pt 69,pt 78,pt 79,pt 86,pt 88,pt 97,pt 99,pt 104,pt 109,pt 110] (rq 935)),
(585527348,.profile (rt 194) [pt 4,pt 5,pt 9,pt 10,pt 15,pt 16,pt 25,pt 27,pt 35,pt 36,pt 48,pt 51,pt 60,pt 63,pt 64,pt 68,pt 72,pt 75,pt 79,pt 85,pt 88,pt 96,pt 99,pt 104,pt 109,pt 110] (rq 994)),
(7371860281,.square (rt 195) (fv [(rt 0),(rt 208),(rt 5),(rt 9),(rt 175)] [334,925,43,96,140]) none),
(4102349853,.square (rt 195) (fv [(rt 0),(rt 4),(rt 5),(rt 166),(rt 208)] [550,97,828,95,100]) none),
(1744611873,.square (rt 194) (fv [(rt 0),(rt 208),(rt 175),(rt 18),(rt 17)] [256,877,271,170,182]) none),
(4559954894,.square (rt 121) (fv [(rt 158),(rt 124),(rt 176),(rt 125),(rt 193)] [853,548,438,118,338]) none),
(8633242601,.square (rt 122) (fv [(rt 155),(rt 149),(rt 183),(rt 127),(rt 20)] [846,284,837,836,236]) none),
(40761406191,.square (rt 122) (fv [(rt 155),(rt 149),(rt 183),(rt 176),(rt 124)] [723,541,838,106,292]) none),
(10725633869,.square (rt 122) (fv [(rt 0),(rt 124),(rt 188),(rt 152),(rt 176)] [823,878,515,74,94]) none),
(22823768310,.square (rt 122) (fv [(rt 0),(rt 124),(rt 152),(rt 212),(rt 20)] [771,485,311,352,68]) none),
(11942611271,.square (rt 121) (fv [(rt 200),(rt 20),(rt 151),(rt 125),(rt 189)] [221,409,918,441,316]) none),
(36783971829,.square (rt 65) (fv [(rt 3),(rt 207),(rt 204),(rt 162)] [577,369,860,572]) (some (2,0))),
(22975866664,.square (rt 66) (fv [(rt 3),(rt 205),(rt 204),(rt 162)] [613,852,902,555]) (some (2,0))),
(44090041313,.square (rt 66) (fv [(rt 3),(rt 205),(rt 204),(rt 161),(rt 162)] [257,587,506,368,357]) (some (2,0))),
(13193115046,.square (rt 66) (fv [(rt 3),(rt 205),(rt 204),(rt 162),(rt 201)] [554,703,403,611,260]) (some (2,0))),
(7133137531,.square (rt 65) (fv [(rt 3),(rt 206),(rt 204),(rt 160),(rt 161)] [532,44,281,687,474]) (some (2,0))),
(3475735602,.square (rt 65) (fv [(rt 0),(rt 3),(rt 207),(rt 162),(rt 161)] [639,432,642,323,579]) (some (2,0))),
(7277289,.mass (rt 23) 0 true),
(7277289,.addMarg (rt 23))
]
end Sparse128Rain.Data

namespace Sparse128Rain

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

end Sparse128Rain

namespace Sparse128Rain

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

end Sparse128Rain

namespace Sparse128Rain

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

end Sparse128Rain

namespace Sparse128Rain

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

end Sparse128Rain

namespace Sparse128Rain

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

end Sparse128Rain

namespace Sparse128Rain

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

end Sparse128Rain

namespace Sparse128Rain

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

end Sparse128Rain

namespace Sparse128Rain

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

end Sparse128Rain

namespace Sparse128Rain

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
end Sparse128Rain

namespace Sparse128Rain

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

end Sparse128Rain

namespace Sparse128Rain

def descendingBits (b : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => if b.testBit n then n :: descendingBits b n else descendingBits b n
inductive Wire where
  | compact (c : List (Fin 3)) (g b : ℕ)
  | spill (s : State)
  deriving DecidableEq, BEq, Repr, Inhabited

end Sparse128Rain

namespace Sparse128Rain
def tableOfGeo : Nat := 0x40414142434342444345464648404a484c494547464b494c484a404d4e4e509e5250545155a357a54041594240555c565d45de58dd4d4d4f4e53515450529e5b565c584ddc5ddb455557a359da42a5414063646466a268666a676b9d6d9b6f7071726f6b756c7677d96ed8637a8f7c8d7e7f80817e888485864086878488898a848c7e8d868f407a917b9293d77dd6969798d59a6f9bd49d9e83d3a0d2a2a3a4a54063656469676a6668a2746c756e63d176d0776b6d9d71cf729b706f907b917d96ce92cd9383a0cca440a5cba3a297ca98c99e9d9a9b6f7a7c8f80c8818d7f7e89c78ac6408f8c8d7e8885848788848686404086868483858487887e7d7f7b7a7c81807a7e8c8d8a89c58fc4406f6e706c6b6d72716b6766686463646a6667777666756b6c646e636f9a9b9897c39dc29e9392c1917a7bc07d96a2bfa3be83a0a5a4634058415655574259555150524e4d4e545051455d505c55564e584d49484a4645464c4849434243414041444243494b4c4745464a48404d5848565b5c465d455153544f4d4e52509e4359425755a341a54040a4a5a083bda3bca2967dbb7b9091ba92939eb99db897989b9a4d636eb76c7475b6767767696a6563646866a2b571726d6b9d709b6f40b48fb3898a8d8c45b280817c7a8f7f8d7e888742858884418640404186428887848583458d8c8f40b18ab0897e7f7d81af807b7c7a4d9b9a9d9eae98ad97a2a3aca563a4aba08393aa92a9967d917b7a6f706e72a8716c6d6b77a776a6636e756c6b6768666a676664646363a5a4a3a2a1a09f839e9d9c9b4d9a99989796957d9493927b9190408f8e8d458c8b8a898842874140868584838281807f7e7d7c7b7a63796e7877766c7574737271706f6e6d6c6b676a6968676665646340415842625956575545615d604d585c56555152505451504e4e4d4d5f585e455d565c5b5a42594140585756555154535251504f4e4d494a484c4948464645494c4b4a49484746454343424443424141401314141516161517161819191b13141b1518181a191d18151b141320212123243a233b20292a382c132c392a13293d3f3c24373e361320222126203b233a242f3f3d3e13353c332429382a392e2a2c2c13132c2c2a292b2a2d1324232521202127232024323730293f363e20131b1c1918191e1b181615161413141715161f1d151a1819141b13133435312f3d333c1828263b2220213a23242e391538292a142c1313142c15132d2a2b2918373236203430312924252327282321212020353433183231302f2e152d14132c2b2a29282726252423222120131c1b1e1f1b1919181f1e1d1c131b1a191816161517161514141307080809070a090b070c120d1107110f12070c0e12100712111107070f110d0c0d120f0c0a090a0807080b09070710090e0c1208110707080f090c0f0d0d0c0c091008070f0e0d0c0a0a090b0a0908080701020203010103060101030302010202030101050304010302020100000000000000000000000000
def compactMaps : Nat := 0xedbca9786453201edbca9786453201edacb9687354102edbac9768435021ecbda8796251403ebdca7986420531ecadb8697152304ebdac7968402351ebadc7698042315ebadc7698042315debca9453786201debca9453786201deacb9354687102debac9435768021cebda8251796403dbeca4953720861ceadb8152697304dbeac4935702681becda7240896513dbcea4593270816aecdb6130897524dbcae4539207186beadc7042698315dbaec4395072618aebdc6031798425dbace4359027168dcbea5493281706bedca7420986531dcaeb5394182607bedac7402968351dbaec4395072618beadc7042698315cdbea5281493706bdeca4720953861cdaeb5182394607bdeac4702935681bdcea4270593816bdcea4270593816adceb3160594827bdcae4207539186bdaec4072395618bdaec4072395618adbec3061495728bdace4027359168cbaed2185074639baedc0742631985bcaed2074185639badec0472361958acbed1063285749badce04273165989e786d453bca201d9453ebca7862019e687d354acb102d9435ebac7680218e796c251bda403d4953beca7208618e697c152adb304d4935beac7026817e896b240cda513d4593bcea2708166e897a130cdb524d4539bcae2071867e698b042adc315d4395baec0726186e798a031bdc425d4359bace0271685d493c281bea7064d953b720eca8615d394c182aeb6074d935b702eac6814d593b270cea8164d593b270cea8163d594a160ceb8274d539b207cae1864d395b072aec6184d395b072aec6183d495a061bec7284d359b027ace1682c581b470dea93645d932b70c81ea61c582a360deb94745d392b07c18ae60b472a361dec958453d920b71c8a6e2c185b074aed63943d950b72a61ec81c285a063bed74943d590b27a16ce80b274a163ced859435d902b71a6c8e987e654d32c1b0ab7420edca986531986e753d41c2a0bb7402edac968351976e843d50b2a1cb7042eadc698315897e652c14d3b0ab4720deca953861896e751c23d4a0bb4702deac935681798e642b05d3c1ab4270dcea593816698e731a05d4c2bb4207dcae539186796e840b23d5a1cb4072daec395618697e830a14d5b2cb4027dace359168876e921c50b4a3db0742aedc631985786e920b41c5a3db0472adec361958687e910a32c5b4db0427adce316598eadcb6987310542ecbad8769215043e6987adcb310542e8769cbad215043ebdca7986420531ecbda8796251403dceba5943821760cedba8521976430594d382c17e6b0a4b720d953eca861e7986bdca420531e8796cbda251403593d481c26e7a0b4b702d935eac681ecdba8976521430ecdba8976521430dbeca4953720861cebda8251796403495d372b08e6c1a4b270d593cea816daecb3954610872cebad8215769043d3954aecb6108728e769c215bad043395d461a08e7c2b4b207d539cae186d4953beca7208618e796c251bda40395d438e76c21ba08c521e976dba430e8976cdba521430e8976cdba521430493d570b26e8a1c4b072d395aec618394d560a17e8b2c4b027d359ace168d5943ceba8217608e976c521dba43094d537e86b20ca18c251e796bda40393d546e87a10cb28c215e769bad0439d543e876cba2109d543e876cba210cbeda2851740963cbeda2851740963285c174b09e6d3a42b705d93c81ea6caedb1852630974cbead2815704693c1852aedb63097487e692c15b04ad3185c263a09e7d4b42b075d39c18ae6c2851beda74096387e962c51b40da385c219e76d43ba085c219e76d43ba0baedc0742631985cbaed2185074639b0742aedc631985876e921c50b4a3daedcb6310987542dcbae5439218076a0631bedc7429858769e215c04b3adbedca7420986531dcbea549328170698e765d43c21ba0c8521edba976430074b263a19e8d5c420b753d91c8a6eb2740ceda851963879e625c14b0d3a74b209e86d53ca1852c197e64d3b0aa1630cedb8529748796e251c40b3dacedba8521976430dceba594382176097e864d53b20ca1c8251ebda79640363a109e87d54cb28521c976e43d0ba96e873d54a10cb2c8215ebad7690439e876d543cba210d9543ecba876210281c570b46e9a3d40b723d95a61ec8182c560a37e9b4d40b273d59a16ce8c5821deba94376089e765c21d43ba082c517e96b40da382c517e96b40da381c526e97a30db482c157e69b04ad38c521e976dba43095d438e76c21ba0072b461a38e9c5d402b735d91a6c8eb4720deca953861897e652c14d3b0a72b408e96c51da3825c179e64b0d3aa3610decb9548728976e521c43d0badecba9543876210decba954387621087e962c51b40da3c2851beda74096361a308e97c52db48251c796e40b3da86e971c52a30db4c2815bead7046938e976c521dba430d5943ceba82176070b426e98a31dc5821c576e90b4a3d7b420e986dca531954d387e62c1b0a60a317e98b42dc58215c769e04b3ad76e980b42a31dc5c2185baed0746397e986b420dca531d5493cbea2817066a310e987dcb5429543d876e21c0ba6e987a310dcb542d5439cbae218076e9876dcba543210e9876dcba543210543d921c80b7a6e0b742a631edc985453d920b71c8a6e0b472a361dec958354d910a62c8b7e0b427a316dce598251c840b73d9a6e04b723a61d95ec8152c830a64d9b7e04b273a16d59ce852c814d93b70ea628c517b40e96da351c823d94a60eb728c157b04e69ad35c821d943eba76059d438c21e76ba0042b731a65d9c8e042b731a65d9c8e42b705d93c81ea6285c174b09e6d3a54d932c81b70ea62c851b740eda96331a605d94c82eb72851c740b96e3da53d941c82a60eb72c815b704ead6935d943c821eba7605d943c821eba76040b723d95a61ec8281c570b46e9a3d4b720d953eca861594d382c17e6b0a30a614d95b72ec82815c704b69e3ad43d950b72a61ec82c185b074aed6394d953b720eca8615d493c281bea7063a610d954ecb8725943d821c76e0ba3d954a610ecb8725d439c218bae076d9543ecba8762109e876d543cba21020b741c85a63ed9218c507b46a3e9d2b740c851eda963549d328c17b0e6a10a632c85b74ed92185c074b63a9ed21c850b74a63ed921c850b74a63ed92c851b740eda96354d932c81b70ea61a630c852edb9745493d281c70b6ea1c852a630edb97454d392c18b07ae6c8521edba97643098e765d43c21ba00a631b742edc9855439d218c07b6ae0b742a631edc985543d921c80b7a6eb7420edca986531987e654d32c1b0aa6310edcb9875429876e543d21c0baedcba9876543210edcba9876543210000009453786201000009453786201000009354687102000009435768021000008251796403000004953720861000008152697304000004935702681000007240896513000004593270816000006130897524000004539207186000007042698315000004395072618000006031798425000004359027168000009786453201000009786453201000009687354102000009768435021000008796251403000007986420531000005493281706000007420986531000008697152304000007968402351000005281493706000004720953861000005394182607000007402968351000005182394607000004702935681000005821943760000005821943760000007698042315000007698042315000004270593816000004270593816000006987310542000008769215043000003160594827000004207539186000007986420531000008796251403000005943821760000008521976430000004395072618000007042698315000004072395618000004072395618000004720953861000005281493706000003061495728000004027359168000008976521430000008976521430000004953720861000008251796403000003610954872000005218439076000003954610872000008215769043000009543876210000009543876210000002185074639000000742631985000002074185639000000472361958000002740851963000002581470936000001063285749000000427316598000002851740963000002851740963000001630852974000002518407396000001852630974000002815704693000008521976430000005943821760000000631742985000002158047369000000742631985000002185074639000007420986531000005493281706000006310987542000005439218076000009876543210000009876543210000000000453201000000000453201000000000354102000000000435021000000000240513000000000240513000000000251403000000000420531000000000130524000000000204153000000000152304000000000402351000000000521430000000000521430000000000031425000000000024135000000000042315000000000042315000000000420531000000000251403000000000310542000000000215043000000000543210000000000543210000000000000120000000000000120000000000000021000000000000102000000000000012000000000000012000000000000201000000000000201000000000000102000000000000021000000000000210000000000000210000000000000000000000000000000
def usedWord : Nat := 0xd82482090490482002086c124125824824300904a60120904024120800825b0490412092090400400d82482090490486012094c024120804824100104a6002000400402080080130010002002010400402980482010090402002096c924124924824120904b6492092492412080482530090402012090400412d92482492490482012092492413fff
end Sparse128Rain

namespace Sparse128Rain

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

end Sparse128Rain

namespace Sparse128Rain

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
end Sparse128Rain

namespace Sparse128Rain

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

end Sparse128Rain

namespace Sparse128Rain
/-- Expected signed row totals for 12 blocks of 34 rows, split by colour multiplicities. Each word stores its integer width, occupancy pattern over the shape's canonical coordinates, and signed coefficient digits. All totals are verified from the original rows. -/
def blockCodesBase : Nat := 0x7748b654ce3d248c8112b31607d7f06e692a924004566d1a3d9e52c2339e41d7a5ce112d78d90f5ad33174588e65d15efa2e01b06e8902206520ecaa015f190375e4392d7076048c0baea845a94f7f3b2060616a22e08272c094c08272c094adf7cc517c49f1cb26b0d6c60394af3767cba0df88ff92249b8451415d31accfbc980d619999402824cccbbc493329063c5c33775210340eaa8650340eaa864c309fef3d54a77650f1e80bfcfabab8ee5d0574147130055cb3b8db7c051d6bc4c22060918598e32fa8ac6403c5bba8d4067ce06b941b06e89023bee632aa5333f5fcb71c1cd3dedff79a1f795b901164ab4a839733979c046909f9d10151d8d6f816d97756403cc20103c80789a8eba09e3619aa401a763c50bbffad89e4868b70d781b992fa870965abacfc427f84de55746ef57c25b2a2bda84184053fee1f3a02442af922c300c2d98d47aa32c31a71bc7b4108900aa2e16ff801a876a0901934f0d1a0022922751b2160a71ce935564f54ab3950865b4421340ae84dca6b0e751dc6b56145927864a3e0f84740f3a647df8feae3aad20ed65e4ac4e906f03721325ab9f792501c1a4f720018c7a8f20010530ce2ce06c1ba240b00ca41d952c0cac25eaea6bf5968f77217e5e198999563aaf7ac16d3ef07707fe9cde164340b80082d84207c7402c10853590b004139604a8020b61ca21015750272080dd9c2eb1e03926ae5d93022bc318c9551e41f9700ec2d9a6160d83744811019483b2a80086601854c6e9f7cd4b202180120ae2f4c85ebaf9f4f263250004721e933604139604a60209cb02528029bbbe4a8662e62d6ac81546ccea01abe7bc2328118e329e20122157c91cbe51476c0f0ac1da5d7b9ff4ebea97002ed086fae0910abe48b3033a4061312d5cfbc924040ea5d11a1f0669bb1400fee3473980ecdd36808660956dc820e88774d3800fee34739811d84a925ce999b29d9015100919d8029e007828001ceae84902498adbe9e4b573ef249053a6e8196019f381ae501b06e8902256f9b6a0e32702cb26fe12fc766284c03fb8d1ce82a7f18207819dcf29a1390fc4955aa104b60d87d0077daa42910a5c425ca1026b351aa0c152c40bf98061384fcdc08f8b57a0905133bce0d4019f2a7d5dffea11ebddfe6f9fffd9fffd377c8ffe7f0800539e969d82506d35c58d6682dc689fc92bb60f9e0a0ddeaf84b640a931657700910abe48b1b4d71635e018f27c865c1b4224772986cba0c2830b42333f60076b5aa564268e2f53be8b78052017f5bc02900c00556a4e0c8000994370c630ab1484700a81e9e5cc0089798b100140514cb48c2ca845d535bc02900bfbb3b9349f506adbf64ca6839cf6a9d237760264a68387f6348f010680ec3f80e1fd8d23b3a207a1e0314a586c3cd547efffc8f9608800530c9596bbb4ed2b2fd26f7b7f62f190bd0ab4b40af5715c2fd3c203ed8566b7ac87a767b0e0b75b005114b9b080453c7c3f0130a21517fc1024e484fc2100a1ee3c0aebe67c701bb44972cc250e8663f3ff94557d8906d6024261586600ea1e717d058487a4eb63066a440bec02a8030cae0a611d909c03328c7ec98199463f64c09cac2a7e611a3a7025b12f208140a0166c417040251a07868e0154018658fbff14d56274fd0594cb1aa9b6b683466be3e39c20b8e9a4be6fcf574045f11667b00716633af00af2569e3b0470dd143614ce07471300c44532aeea7b282578506cc80eb6a07e60369afce205bcd6e50beb78b650aae2962233941546bb5a89397fd5f00101fd2366321d4ea8d018407f48d993fedff6014edd741164ce808710e0f61a3bfa8459cf7987c95ff06e39083b70834ae1f9fe4c4515ee3e9b6415dd765337e9e97a4c70031572ebd99a124a9a97400c31bc64c825bef6968030c6f19332461b99d640c31bc64d0186378c99ff53c92a6a5d124a9a973d24a9a97478e49248d56ea6b50492bab3e4e4b8e6cb163fd2fb571a5d0603b6addef205b0aad4dfe5ae803103fa357f86df5144beb742f63e839b6a1b512fadd0bdb85772579d03efe6dbcf713b4b698245829e459cf8e2aab5ed4c963e863ef829fef3d34f5829e459cf933cb6b3c70fe939011980df46d12230685509d2984b8e3ca46c6ce897bd18320788a4fb0620352962002d8556a6ffffffa648f174210102387b224cf07e6d2382e024c3001c7d5368fdb861a82e028599a2e0f0374b01d4e0bb1dbdd8c2187a28b58307c3e48b76c57efd6848bb8a2d61124bfdc85a91b33ddab12478ba106ac30ee598cb806c0ba3825ca63b1f4d27aecc600811c3d90c571b55fbbccf07e6d248c52bdaf8105c04985fcae803103f81447d5a07347c642dce1119fa6ce0a82e79c7800b6155a9bffffffff3da82495d532e949448665d292890b21f0db830465d292890bcba525121832e9494485cba5251218cba5251217cba5251217cba525121821f0db830332e949448532e9494486198d094ebc994e37d867994e37d86819bdd2a7ae994e37d868994e37d86766f74a9eb7337ba54f5c1389da0b9721721785f007b444de41005b0aad4dffffffe8bb9822348467c473c50467c473c4e22977f9096009d84347c8248f17421021f0db8302159a8ec71b4250dcb5b0201a8525f9c806a13f10a82e024c2ff41701261804170126180105c04985fe417012617f14b9c472ec2300faa4e0d05c04986001027e18aa9001409327183cc462cd3c0c1aa5c59800b4ac9dc3043da5ff4783c0358402021ed2ffa400150f3a3e8043da5ff47821ed2ffa4010f697fd2000a879d1f4087b4bfe8f843da5ff4801e84d727e81807d07a1f00e0ca543001a162845dc04ec21a3e80923c5d0830276102b180491e2e841c04b94c763e08c564e62c050a672106085032e1b6c3efe6dbcf808533999ab10a065c36d8e849359b203efe6dbcf61d09260c881f7f36de7b8a28bf2bc003efe6dbcf81f7f36de7b1f7f36de7b8fbf9b6f3e03efe6dbcf81f7f36de7b0929df366b8ec1d4ed9d071555af6a60ff71831b80130fd5a4582d25fdea401f02489c0e07c0927a7106858a11778342c508bc0342c508bc00d0b1422ef0342c508bb80d30934ec00bb0ac16460834fc4644001a63077a8220d7f115c50248125a00fd17b75ef07e8bd67898491e2e841c491e2e84200923c5d0830a049024b407e8bdbaf7c248f17421007e8bd678912478ba1078923c5d0840491e2e8420248f17420f12478ba1080491e2e841c248f17420e09d0f9d6d80ddd1246c382e01b02e901bba248d861700d8174801b6e32184802819830ac03832950be013b0868f901c194a85f813b08158bc04ec20562e027610d1f300d7b91a660097298ec80097298ec8001112007ea0190f7286403f24d48fdc2801b3eee00a006d4f2608c564e62c0462b27315c462b27315e118ac9cc580462b2731600b18c9642c088cfd367006a324d65700889003f4fc5fffffffdb202ffffffffffffffff800e7fff4da29dc3aef63562863e4a205ef24f4b5536f06b4d5934fa484d2de913965f617d319609d481f465d6cfdfd2056eeedb1738cf5ec2178ae680406d8205bf052c12b5630be036791c911367040395578501c41e1aa1081c9c839951195c1bb4736d8830e503477fee9ffdeafa6b453b875b715daad520c1ca80a1f2d14ee1d71aa891afbf4e05c325b041e1aa1073072a0287e52d64a124372e043e9c41e1aa1086442f25c0c28645884c2d14ee1d70c5a4fe31720f0d50841c576ab548715daad51cc1ca80a1f3072a0288041e1aa107244b3fd1e05cb5005d7035a6ac9a2fdff1ef4d52d90b9824a09f57c6a82eb0f463eca22d9a4c0160e584deed79e496d7fd6bbc41ab84a25a4673fc9234e1b7ec303c60716c0e1981c5b038752915efcfb4b8de9cd83c9371fc4160d83bc0e0f7e83ded76a5f5d35a29dc3ae3072a02880b453b875b168a770eb8b453b875b168a770eb884d2de9139410c71571469d5f33351a757cccd469d5f333b28c981dd0c1ca80a1f2d14ee1d6cb453b875c10786a841c46320bafb5a29dc3ae053a8d3dc05a29dc3adc0d76c82c31c9c83994c83c3542102d14ee1d70b453b875b2d14ee1d6cb453b875c10786a842041e1aa107024e9a67c04f6c754eb118c82ebf026467045805ac4c72d016b131cb414ea34f6fc2f80d9e470882846e100d76c82c41c9c839950e4e41cca71c9c839950d5c2512d2b6dc33f08d2fec2d68062858268b92fec2d680a624e794dcb453b875c0c2419152ca30272ba01c9c83994c06b4d59344bfb0b59ff8fc4883804bfb0b59fde43fe5ddb4bfb0b59fe98939e5382d14ee1d6c115145bbb1848322a5c72720e654035a6ac99c5a29dc3ae2d14ee1d6c5a29dc3ae10786a842041e1aa10701ad3564d02d27ab3b432562af08c6f09554bc1bc25552f06f09554bc3cb32a5b2c41e1aa1080d1dffba7c68effdd400d1dffba7f62fd437e0ed0017b6abbebffc0073c00063f5e9a618c09480c37e30c2773ffe5aa4e899273405f8134585bbdfa784082c0ec09ff381819fa618c0947fc2b1b2e70770810581d80681cd69be04ccae1a37e21020b03afe84082c0ebf681cd69bdfa618c0948001976f8ea90158d97383c1b51f4f862214f86f44fccd20f3a06817f647efb7fdeafa9bbded6f47f1beb5572dfd3714e8404c163b3f6791c4c318129002b7c26628ec774caf9978056365ce0ec84082c0ec0b2ffe1cbdff03d63215403ca0b039511af9458cec0c9d481adefcbbded6f4808502847b54d21875108100ac6cb9c1dc6fad55cb7f1beb5572e013714e8404c4dc53a1012c2dd1cf2dcf163b3f67920158d97383b0a2c9f6e3f010bc35c943009a2c2ddeffdfffef5530c604a402618c0947f930c604a3fcc31812900130c604a3f9b51f4f86236a3e9f0c3a618c0947fb6a3e9f0c41ab7c8ca832aa8c5f8e787ab688043648595d44c31812900681cd69bdf930c604a4002618c0947f84c31812900d039ad37bf89863025200aa20eca340098630252004c318128ff84c31812900420416076021020b03afe84082c0ec010810581d7e2618c094801c92906f5fe4c3181290002b1b2e7076b44e57c4e0130c604a3ff1c6b2e60bfa618c094800681cd69be0130c604a3fe4c318128ff930c604a4004c31812900130c604a3fe05c45dc026056365ce0f0724a41bd80471acb982fe2618c09480098630251fed039ad37c0098630251fe4c318128ff930c604a400d039ad37c0130c604a3fe4c318128ffa1020b03afe4c318129000af74795298211652b88782b1b2e70761beb5572df930c604a3fe681cd69be021020b03b0084082c0ebf9a0735a6f7e4c3181290006fad55cb801b51f4f8620da8fa7c30e1b51f4f8620e494837b00be7bc2e67f9c92906f600392520dec0130c604a4004c318128ff930c604a3fe2618c094800422ca57110164f871c6981711770098009a2c2ddea618c0947ff30c604a400130c604a3fe4c318128ff930c604a3fe4c318129002618c09480098630251ff930c604a4002618c0947f930c604a3fe4c31812900130c604a3fe2618c094800f1a11ec3a6422ca5711001711770096211652b888084594ae21e0134585bbe17cf785cd00724a41bd7f84c3181290098630251ff930c604a4002618c09480098630252004c31812900130c604a3fe2618c09480098630251fe2bdd1e54a60af74795296211652b887884594ae220009a2c2dde82b1b2e7076158d97383c056365ce0ee0ac6cb9c1e02fec8fdf6e17f647efb802fec8fdf6ffff0a1ffffffb8fd155dfeffdfa7fff683dc2f553f649bb7317242482a428d42777836a2b9203c96beb37e0e33ef43fbd719fec07f403b6e002f62b637be4628c1cae39654f49d2db9974c32e20008c28459a84a454538dd6e28adf8f1144e64863f962881a48267e4e82e103d0b7fef53937275ad02617692600d1d840f263f3f649bb73db6b392f21ddc75a9bc14a1091def99b992a4ea1b374ff80f572f9d002c19b52fcb3781b307275ad02597325e409cb1e75a3685da4980342ed24c019bb081e4c7dd840f26407771d6a704961999b786d4572403b9ff78e4b7e10c5d664df53bf02f01eb00f80bb639ca1f14ff4fc2a88547ce8cd40e12c80176c7393e84b21277e9fb5bd64b1b57b7dcb414f6ba4ed996b22d4001d53de74b4bee02e2327200bddc6bd24af9235e9257cafdcbeb259fb24ddb9288c192f138e67098ad3f649bb7402193b40773824aa2a15f59bf0733df12d447443040a340178f31ea510c1028d28860814660a414e87776ed8875238e67098aceee3ad4e013b88d6eb0520a743c2d7a3c8ac1dbb621d46a23064bc371cce13161547784d00eee3ad4de3c2260b1073824aa2a0000c61121ce092a8a6e5afe55eb72d7f2af6239ef84bac01031278eefcd405b4a21820519bb5a52369c03bc2cf2e000457caba2182051a50948a8a7284a454536c7f2c510363f96288200a8ec38080b385cd56030a920442895236bd80c2a481113e4ba57005118325e1014adb5c794a20a9ebcaa3bc26800da8ae47f206fa668c91faffce100a1147c864f1423dbc028451f21a749f035fca23064bc4e3b1d37ec71d8e9bf5b8ec74dfadc763a6fd8911197e7c1df9db59d9547784cfc1b515c9003e3b9bf182028df76b808588bf01cb5fcabd6e5afe55ec72d7f2af6396bf957ad1cf7c25d68e7be12ec1054732a7a692d784a0f1144e6460118508b33c45139919e2289cc90b840f42e05c207a16ffc1f40ffc3da204eda8cfafffca1cfcc0187d325dd0c584f109ad7e1622c7cc829266f5e271015230f9000126c3e393f96279455a2728a98d5017b4fd0be0e100e4f4701278339af735ddadceae57da02f7d9a30128b873ef339bf90fa1c780bb70655f492a564b94a1065c77a4e8cb10fd41944f56d3482c021247d69803209c3f99039176d51809f634a7efa07b4b3b1d20608900a2f8016c2ab533fffdfa7cf2e71b000e9de78d2c007af7bd6835bd2cbe59478e6fa6d603f1012d674b85510cba6f1ffa9b81c0d8c10a17d8893d5e7030fc9704af4600b8946b9c057241284d9f1a281345c00397641c0bc5e4f8e8114ba5e199ec4476fd58f849839b007c06346543f006d0bd25e38c50ee8839c0d712b91a00c1120145f002d8556a6773fef5fa7c9d244e508c0e545d721aea71165401fd85516a3b960c74d7e8cbef5445885bf8d277f90bab30d822054f1b090cbcc724836231d4ed98f411a259d0c623140aae734785fa4806c6a975633646193c05f9d86f7ebed41805e3cd6f108faf92b2102255c8fe0a8178f35bc3c06483f7daa00d57ecd6efffffb29d7463feb1720061746fc06dc6ed0fa8a345d807e09829493db5b32d24893013314aad6bc89888e6ff20f0c396b9308a485a31e046acd52da4113a5fb1f84ab90cdd1860e9f3744781e79738d807f48e98b9670758f5d22427bc005300eeb54b0c5c68a856a1d27abef622e515daa633b92f028f90f3c1c6a4ae51639fb4d3627b01f4abc2b04b2e47cc304b333f5ffe4811b32bef066cc7c6daaa6f780c5a01b3d162c98eb45670d3c0dede796fb004248fad2c081b54b2ed3719944ec4d2dd82e7a1a353b023dc99e7476baee7dae1d99ee068b2b1b960357cb7949c078b16d54803d3aa2d4c1c74d7b866062c2fe2dfd50a2843c7c3922db762716bf1b06520776b035c4cdba97fabd10d3535379749dc0ff42f126c1f62760c15899013044c615ded340f60aa2e19c789a8bd9023e836a678974d3907e048c01fa228a023113ad5c78a2ac18880bf830f0f32229c10e2700188af0eb41ce036697e2e15206df116493317af163cf619ed90e688d4d167640b7563c3e7b9175f2856e817fdec166559d9d84588439753081af0f272068ca6554d4249ad06e02017526b9e26c983b2f411bb4359905c046eeb25d0117b378d740fff59608f90ee921161cd1f15c6ce08371c5be1a7ea80df233a20aa77ce40a9a0bf234aa1c9056fcf1fa7229aa61cfbd57b650b85ac502e61b7b369f403ee708ee461cb51a0d0a05ccea39c4a3e6ac52de808ad86c0d88007b8a62be6f7e32371771f7145c006a0e35ba69b565276a63c504f30a2b0bc5e753e343958c531a0100aeab509d6f12daa738df09b49a5f20f948a50b1308d2f8e3e13efa1af004ba27284633a6df9abe984f8637f7d114f274c4cc89e85121bd06a5f9aae40ec81cb40cc04248fad2e010923eb4b1ad0205d32008491f5a6001aacb64144747af1ec300a3748e55fffff47ff7ff9fa7ffeeffffffffe7ffbec3ed94caa46b324130d95598494edf3c39f06da71a712250d0e74460612f68a86ec3e68dd9bc1569d399d152106a5571cca773f761878d76414700e58555bf6035cb6b9730056fcad916b0cfa2e95f3831c56a8203558ed354e05425ee2c8ce5ec824cf5f42431bba13fef297ea15d680f885e1964fc3bcb0eeba962383ad0ef3c8a18cccade91e6a31536034b707fea04392df6b5fb8c5405cce1d812f066b2b72564fdaf8c0f87eb7f141c44e01a374234da6395b46e3cee4ea157fc5bff944fbba59f781ae7ab91d21f9440e5ed8dbbbcd691c20bed3c4180986caacc24a1a1ce8901e30c403f6459ceb3126e3bad52c3170c9cc16a710f86482ea504fbba59f760457ae656e7dffffffffd9af4114d3b4acbf3f4eff9e9e2cf1f83779a8766db0a9f01fd4b3b07f9f6d27a3070230758ba3ff10f27f63130c333939c7c25b05eeaa006af12d739427047aec8cc2de652607700b8cde29406259d3b3fd18fa82d09080190378e43fff5525164e08d807d3beb62d577931ea50bebbc653eb19f5e614a600a82ea8c7011c5ad15690a88a5e46812052d4657c507de4c0bc5b425bb0f1f378298ae389673826dfb187cce1d174e165d85b187f0e600c47c873ef92b727c38980a25bbba659abfbd23aa60e746d439403b9b0254867f758dc01408beeafad5e00aad2f1a0928c1afb9f22927a9ecb4006e0f292aa8202fc2ac614e0b0aef361b8ec58818c0b70a1fdc69ba6dfa3e00f3bd0645022cf6f870fa012cb4d01a8042bc52fd9886b60c9bb02e92d88beb9056a982745ff7fffb4ab6962cf571c57ad66662a048165148a84120656c13e9850271ca3d69867289669b13b563a030491a8e45c7851c2a804d6a3776fe79faaae70436861fcd12228dbacd1d1035e98ffdb835510740104dd30b7d1e17a2972f681a209375bf0c939e8b167fd536b1d4210e702488e5cb982ab13e0683d365020f48c094e0e5911f3c76b8362da6001451c08a73c18bf3095b9b755f2c81e6eabe5903bae9cb4f00f5d3969e02345bc40f3e68b7881e7ad86004fbaaf9640f3755f2c81dd74e5a7807ae9cb4f011a2de2079f345bc40f3d0d8c0027e7d583b64d0ab1b73dee4cb2f4916c58864c177235aa188fd1379f089310eaec1401a35681694690e7d583b64be20011b5e70ab1b73df0b56a7caff04cb2f4916a6eabe5903c9e3d934486b33d4735f6d74e5a780729bc3bb3f8b33d4735f868b7881e7cb56a7cafe6e7d583b64d0ab1b73dee4cb2f4916ce7d583b64b405bcfcdbf405bcfcdc1379f089311379f08930f0ab1b73df04cb2f4916a6eabe5903c6eabe5903a1f0a847606d74e5a7808b843d601feb33d4735f6b33d4735f868b7881e7c68b7881e7a191b00000124449dc600250119c40dd460000051405bcfcdb7405bcfcdbf405bcfcdc1379f089311efe2de9521379f08930eb33d4735eeb843d602016b811d37f6b33d4735f858864c177235aa188fd1379f0893102f91adb44b986e6e8d16b33d4735f84cb2f4916c4cb2f4916a08de151fa400000028a601d8585fe8f7600c6142f587b3fe9d134c2dbe9d134c2dc1d80a21325c88c8447db6368bdd36e8cdca83986376d1111d6a1239c219b7d5a1d07ba4d1d9d6866df568731cc31bb689001e370029b6dda46cc2db7691b2fa2498ed4640393c826f3089263b519089263b518f9124c76a321576b0e9b1eabb5874d900b117ced2216dbb48d97cb6dda46cc0abb5874d9055dac3a6c79622f9da43c588be7691004229928f00b6dda46cc0e4f209bcbc588be7691008453251df0067fce043ffffff4da7d41118153194fb8670efefaa21021d0c641f3c3bfbea88432b92962ede4365283ab0cae4a58bb7c365283ab021b2941d580855ff6be0f003c64493790d94a0eac042affb5f0654bab4677fba15c820283afdb984e7c9f9042fc0eebf6e6139f31e11df3782dbaf6f2dc02eb7319ebe21b98734c020783460cf8396877ca00019ff3810fffffffd308953a271c4df8fd863026fc7ec317c66f83497e802c201644c02c201644bf058402c8980140853d2ef058402c89802810a7a5e007c4165907c16dbb48d9722498ed464089263b518f0cde7d714bc89263b518f22498ed4640cde7d714c019bcfae297c2260cde1970b6dda46cc066f3eb8a5f113066f0cc005c28ca9ff1bd8fbc4a1d4e2bcd3798538af34de5c6f63ef12880dc7523e25c371d48f8981b8ea47c4c06e3a91f12f0dc7523e25c371d48f8980dc7523e2606135a7ede71b8ea47c4bcc26b4fdbd00dc7523e2606135a7ede70e11a9867c0708d4c33df0e11a9867c03846a619ef1c23530cf803846a619ef1c23530cf7c708d4c33e0119d3b4fa404674ed3e8f1c23530cf80708d4c33df119d3b4fa3c4674ed3e900e11a9867c04674ed3e8f038b91c92803846a619ef119d3b4fa400e2e47249f0b4fa8222fd0f77c3348043ddf0cd1fc87bbe19a3f43ddf0cd1fd0f77c3348087bbe19a4010f77c3347f21eef8668fc5a7d41118043ddf0cd1fd0f77c334800b4fa8222fc16dbb48d9716dbb48d9802db7691b2f0b6dda46cbc2db7691b2f16dbb48d98016dbb48d970b6dda46cc05b6ed2365f0b6dda46cc005c28ca9ff16dbb48d97c5b6ed2366016dbb48d9805b6ed2365f05c28caa0000b851953ff02e14654ffc2db7691b3016dbb48d97c2db7691b3002e14654ffc170a32a8000170a32a7fc2d3ea088c0169f50445fc2d3ea088c02d3ea088bfcb4fa822300169f50446005a7d4111802d3ea088c00b4fa8222ff2d3ea088bfc5a7d4111802d3ea088bfc5a7d411180169f50446005a7d41117f2d3ea088bfcb4fa8223000b4fa8223005a7d41117f169f5044600b4fa8223002d3ea088bfc5a7d41117f0b4fa82230005c28caa0008a3d2feffc228f4bfc0002794974bc0228f4bfc0008a3d2feffc2794974bbf04f292e97800282a5a7e002e14654ffc13ca4ba5e0014152d3efc019ff3810ffffffffffffffff00000ffffffffffffffffffea8a8c78be440ef7055052e11007ab872fdb58307282d464b587d8ced236317a497e1f408a8ca3b163f08fd915c7d8cf281c77d8cf281c808a8ca3b1545464c67d87d8ce7c50022a3237b7f11518f17c7a8d3f24dd02db7691b2f708d4c33e03846a619ef3846a619ef7ffd51142745464709742922f3fc7c397ed56320454641ab0f08a8c78be43846a619f03846a619ef0b6dda46cc0435dd3d4f03234d518b1c5c8e493f312f82879f0e2e47249f0717239250071723924f0e2e4724a033bc4e17842e3c19bfd705cc7869c00b851953ff02dc4f18e965fe0f351f3846a619f00e2e4724a0170a32a800071723924f0b05dd6688019ff3811000cff9c0870762802b0f019ff381100067fce043ffffae0ff9fffc6ff474049d6c269105c4c73215c0dd844764115775fb5b2c204df51674049d6c283f50ad354d85e169ebabf8c1aebff006ae06ec223c0e8093ad84f0c1d8adcfb8e8093ad850831cbea0c20315d7fdd560c575ff7558e8093ad84e74049d6c2811966bab5a60c575ff7567efffd570ed28d07f70ed28d08037b0b7415629f600babae70ed28d0806c49f9e70380c5dd26e9c128cbba5ee0317749ba8018bba4dd391444adb6bcb02ee08280a2f80f6aa011dece5323c685085c9c0e8093ad84f06f2bbc0d710a9c763b41d01275b09d6d5775f5f021538ec7676febffa9a760c1cae053b060e56c2a62eea0d61fea652cb4058318bc5d824e453041c009a8738e8093914c10824d6bfeba446d8a291fbd100f1532c073388257d06330caadbc0f9682b085e09512435ee298b02808814c58140440f9682b085ccfca1a8540298b028087058318bc5e004812ae06c13cbcd813e323826ef141e31b6636199c6e0e25d02a72b7ab9e519cc89c9304f2f3605011edb876fcc7c6112fcf047b6e1dbf304c32c2ebe11edb876fd01843c7a6060e1881ce5800fb4efda99ec61baa0c0f630dd505e47b6e1dbf300fb4efda9859a96510ac648975fc00982cd1c9b7387694684015e3717ef9004f5fdca6e49ad7fd74808fc5e31d00b74c7875cc4e7f51f2705512c716ab24d6bfeba3b7421fe1761ba10ff0bae49ad7fd748152b8eca6f87d5989099c935affae904ba4a091eb61929f43541de0277d2edd01275b0a074049d6c274ef4bd0a29807dc82ea8c03ee4175462dd31e1d743a024eb613a7f826b3be057b7fac59e0b063178bc0dcf0dfc820c6a9fba9ec796160c66e6e5b2f4db31e5858319c4233c91f9608f6dc3b7e647b6e1dbf31e5858319c2119e48fcac8f6dc3b7e86599b3bb4f3c148842be14c295bc490a614ade2481de2d1df5b713c0d548591edb876fd24068b8c63120345c63173876946840216f0c4483e2daf0a9276095cd719db04ae6b8ced91edb876fd2408ed4cb6014cf08418f0a678420c799e4146da90a22771eba047b6e1dbf342de1889078533c210640062ee9374e74049d6c28387694683f9019c88113c54ae3b29be0317749ba717b2d97595a796eec041e1233f5347074049d6c28387694683fa11e1e80760aa258e2d5646960b3ba024d6bfeba39de394bd210589c7c9f064828a00957152b8eca7009cfea3e4dd40a5b777565512c716ac24145004ac0af6ff58b410727f050de2bdbfd62d021538ec7680af6ff58b40e07abbcd9e16cb202c000b6590160005b2c80b0002d964057fedfbffddffdf7ffdffffdffefffffefffffefbb5333de5f3ef04d093f60493007b69cc06d344104f9fa887d78e0bf94820d290c827a5ab9a292f9499adee88848734bda519ff83d1b3653b6213656e57a34df06fcfb0bfa6e7cc61e7728d03d75407f7e81e384d83f846670f36fc291df48e81a8906dc0842baa03fbf42baa03fbf3af961d621429ec62d77bc0fa9c60b93473cd71e7a2b87e88d78bf94820d29d0ec3fe4034acf435b0cbcb3a425a0bb284b9d3cb5e8dfa8028b3ac14dd9d01275b09b68575ed2a4fa9b11ef9a73e4c0d304e011db571a6c2d1a8420ded30dce98ded30dcea1c0a86cc32cd4280006010113eab5fb8c4eac03d90113eab5fafd477af25492d69dee3999fb596be3f72e8ca51a3db2f8e5232ef260c7233ec6e39b20ded30dce995edfeb16782a21ba6d987e652f48e02a21ba6d98544374db382a21ba6da3fff7f9fdfffffffea2ae5f34c74b1269c5e182158db07109ba8510dacfb80fcfb6514a0520ab97cd31f58ec75134138cbe100704f8583b6d0163b3cb0359f701f9d4c29265534850ccc230532cd0c100ada83b95c03a74d0a00ab97cd31c426ea144404f8583b6c03a74d09ffffffa69a8b370204d459b80fe4d459b81006fa543b57c28c1eade01be950ed5e80d517cfc236c09da37a4813afa7f519a600220112fd41a3c225fa83478df4a876b002f115bef629f8968d5cee7c641cc013e160edb0d33e4328867ad63e60c23af3320786f21281c802f115bef8040e84f8ec01d3a684fbfffffd3cd459b80f935166e040225fa834819c7be275e225fa83481060512148225fa834810605121462ae5f34c8359f701f9eab97cd3200daa929218ab97cd320202c76795ea3feded918daa9292180bc456fbe0ab97cd31e36aa4a48602f115bef64d459b80f935166e0402ae5f34c802f115bef62ae5f34c782f115bef84d459b81026a2cdc07e4d459b810135166e03e4d459b810135166e0404d459b80f8ab97cd31e55cbe69900ab97cd31e0bc456fbe05e22b7dee0bc456fbe0ab97cd3202ae5f34c78daa92921636aa4a48602f115bef80bc456fbd935166e03e9a8b37020135166e0404d459b81026a2cdc07f35166e03fa6a2cdc0804d459b810135166e0404d459b80f935166e04135166e03fa6a2cdc0809a8b3702026a2cdc08135166e03f935166e040782b8ecd7bc15c766c0782b8ecd782f115bef8c5712a4e8315c4a939ec5712a4e7b15c4a93a0234d04f3982f115bef80bc456fbe135166e03e9a8b37020135166e03e0bc456fbe02f115bef6225fa8347a4813afa806fa543b5799c7be276101aa2f9f78897ea0d1e418144851ad1925079f4eefcb20824813afa806fa543b57b4120922d08ec6e00618897ea0d1e6fa543b5810605121488ec6e00618897ea0d206fa543b5790605121468ec6e006202f115bef6469a09e7411a68279ce081d09f1d8eb56cbad63ad5b2eb60906dd346013e160edb80e9d342800bc456fbe0207427c7603a74d09fb7efff301e0e1e007ff83fdbfffffbfffef3ffd355cbe698e55cbe698eab97cd32055cbe6991572f9a640ab97cd31eab97cd320ab97cd31f572f9a63eab97cd31eab97cd3210163b3cb055cbe698eab97cd31eab97cd32055cbe698e55cbe699055cbe698e2f115bef62f115bef826ba8aa968d3413ce62f115bef826ba8aa962f115bef884dd428885e22b7dee84dd428882f115bef62f115bef82f115bef603a74d0a00af5e71de03a74d0a0074e9a14003a74d09e45f492127d83ff2fa4ef3c0f6552b0b133ee2cdb42e304917c718d168aa46bc64ef3c0f6588b04d71688cd4b756671af961886566da171841de781ecae34258c7eb1de781ecb10ff3beb02058e061b741638186dd1de781ecacef3c0f65823758808241638186defdfffa6ce747645f673a3b2301f3bf5b1f4b08cf4594cce7476460a85b0e116c56d66e9344120d2ee7056d66e93315b59ba4d0ac83dc46f7930feed6042b8331e821bb3c36dc637fcc3e01de781ecacb37cf560f0965badae0779e07b2b30b2f7a2702596eb6b76febffa6c6fa997f031bea65fbc734929bd31cd24a6f5031dd368b30c774da2d0779e07b2c779e07b2bcef3c0f6583352dd59a166da171841de781ecadf0445880b156b5b6cf055ad6db3c1de781ecaccd4b75668156b5b6cecc6fa997f031bea65fbc5b2b4c88c339d1d917e08b83982431bea65fbd956f0fc4f31bea65fc0ce747645f2725cfeeb0ce747645f0c774da2d0ce7476460071caeca7c3a63b369315b59ba4d141bda0034506f6800ccce747645f15b59ba4d00ec39bacb0c2d0d6af1254ae4d93339d1d9180de6112d240c774da2cc779e07b2c0cef34ed3055ad6db3b15b59ba4d0ac83dc46f1de781ecad66da1718459b685c60c779e07b2c1de781ecac779e07b2c2ad6b6d9dd78a650ce03352dd599cef3c0f6581de781ecac65d1cdfcf0cef34ed2c33bcd3b4b156b5b6cf0779e07b2b2663a86c7021f099fef339d1d9180ce747645f339d1d917d9ce8ec8bf339d1d918339d1d9180339d1d917cce747645f339d1d91819ce8ec8bf339d1d9180ce747645f339d1d9180ce7476460339d1d91826b5d62d1f339d1d91821486f43ec8521bd0facce74764603c1944113dbdb085ab715b59ba4cc56d66e933339d1d918202baba890087c267fbc21f099fef1de781ecb1254ae4d94339d1d917cf0651044f087c267fc056d66e9341de781ecb0ce747645f5f0854db1c56d66e93408c666b7a0779e07b2b7cefd6c7d0779e07b2c339d1d917c896a416882b20f711bcce74764601de781ecac3293d2d540cef34ed2c55ad6db3b15b59ba4ccab5adb6772b20f711c055ad6db3c087c267fc065d1cdfcf087c267fc04b2dd6d70087c267fc09da85086f0a4f4f3600293d3cd800a4f4f3600293d3cd7f6d5ffe6ffefbffef7ffe7ff7bffff7bffef7dda6e6a6672541bc71cc74d51820ff7c1cd24a6f4d5a03a48d40ef3c0f654af182d969478d282cf55a03a48d4724805ea9c378e398ea9245e3274d5e305b2d3578c16cb52c0b5944ff757398b800eae731700757398b800eae7316ff3ab9cc5c00eae7317003ab9cc5bfceae7317003ab9cc5bfd2b0b133ee3bcf03d95c779e07b2b0ef3c0f654779e07b2c2cdb42e3052b0b133ee0ef3c0f654b36d0b8c21de781ecac3bcf03d953d363faf8930a8029772e9126d2b152989c96726150052f021f099fef087c267fc05dbf9dd85375bf56bf021f099fef2663a86c6c21f099fef1fec0df5d8dd6fd5afb176fe7761865d1cdfcf10f84cff805dbf9dd861974737f4021f099fef087c267fbc01d328b64015e5e88ac01d328b6400e9945b2001d328b637ffeff3fbfffffffd34a5a0ecddc94b41d9bb7180789c7f4410eccf42084a5a0ecddaaa7835edab0d257d9efa03d2816483973c24a054acfa53d549a1c6f833107808cff2d2284a5a0ecddc300f138fe7068b046ec26ef5794d6db041640adb6082c7f635bf95ea3635bf95ea4c6b7f2bd481901ea90c70c80f548631a4afb3df32815013384300f138fe715e301d4df726f10015f5bd51739a81a4afb3df415e301d4df6d4beb28bfd9ee9480a43b7a8e783a13c38181ae94fbe05d0bbef3a1211650e5723d0bbef3a11a2ca1cae481ae94fbe0611650e57238bfd9ee94829b39acabf9db5fbe1780774a54f47937244389006a27b70cf8eca4b0cb99350de708c0eca4b0cb9ab6d820b1fb5b139b4081ae94fbe0604df8db78a0ac292e6539084324d1a258a7cdc559ae94fbe0650bbef3a11d0bbef3a121ae94fbe05a52d0766ee252d0766ed843f90b82a15a49f0f4d91650e5724252d0766edb2528505e80d257d9ef99f6fe321d79f6fe321d81f6fe321d81f6fe321d85e4fa965879f6fe321d82b6d820b20376b20f4679f6fe321d79f6fe321d78bfd9ee9485e4fa965881f6fe321d7c656d1c9259ae94fbe0609844166e271c453d4461ae94fbe05930882cdc389844166e22b6d820b1f86407aa431a52d0766edab6d820b20276a45066a1084324d1a0e8348611204033d04b63bf1b45839b06c89054fa1e940a43e06407aa431980789c7f386407aa432180789c7f40d257d9ef99a4afb3df40d257d9efa08bd8435e59a4afb3df384558accd20233fcb48a0d257d9efa0af180ea6fa28da647487d7407ef503d43fed583ee74a3eb94774486f9505ab0fd62424c53e962076e2fbdd59819e084b326f64000601dd121be59ae94fbe05b5d29f7c0c4296605478521dbd473ca43b7a8e86606608574d74a7df02e60678212cdae94fbe0635d29f7c0b6ba53ef816d74a7df0326f640005fcdec8000c098468ece9dcc661d9eb49bd900018252d0766ed0e84f0e0602f1829764c5e3052eca130882cdc44c220b370ee0d628d2c96a9bf05dbc05c00d97c2611059b86692becf7d0d257d9ef98233fcb48a08cff2d22608cff2d229fbbbbc30f2c6bc9a4f0aa5506579f4a636856eb1b8a5a36c2affd09cd33e347b383d9e529ebf7af23d0671b23686a3c6a2a054611678d91cfcc599f678d8bb75c84aede1bb7c1e362edd71c7059f914e616a77c132c007014774402ab3a3f0081ad9289a5e039fd43fb6fdfff29b9ea948e5466a27cc86cd0b4ea2c99fb340052b830caaf7e6ebf311d526998051d6c2f8f732a16a597ac51d6c2f8f80141e7355102988c5584727fe85ddc109f092b3ad3086bb2fd7bc7af48649b71e362edd7205b0d2db89c09713869edc07ed3daad4018b3af370dbfaffcabf8d0821000c35ccc0700ced0df60701dc5800da07d50f90e935b8f1a1e470f050d7077b156c09d96fc6fbcd126331e362edd720a10f33b5d41574779f97c022bb9eee800f7694d6fc026e3ac28400fe3420840c3ad66bf830104fef397cc1ce5415bb01fc684107ccaaf7e6ec0009b8eb0a0ccaaf7e6ec014972a4368c4f4cfb614400f09e7a5bcd0ca64cef735e72319320c85c0d6fac1475b0be3dc3237af11cc01371d61420d79c8c64c832abdf9bafc0ee2c006cf1e362edd71c32cb0186f720724da9d80f563ad03531bef34498d003dda535c001fc464b68076177bada01e362edd71c2b365d59040a0d9e1002c026e3ac283264ed11408c78d8bb75c806650311a8c32cb0186f80115dcf773c0f80f47b24026fdc2fcdc0309472d2c3274237901cc9bff519dc326ffd46770bdbc09f98432abdf9bafd8c7dd2847b32abdf9bb0003f8d0820f01807d640b0be6d77280036ce845924cc9bff519db2db7620955cd7a2f2e3fc307395056f003f8d08210491aed27abe110f3d986832abdf9bafc11bd0c7c9013ab43634fc51d6c2f8f82aef3306e20caaf7e6ebf0fe55181cdc2306dcf768039fa0084e0062b0da37700eb48e37dc653ce449c31b9603d3b7ccdbcf19edc4b49e922240025370ff14138bf181f1c30e497e1541eb67f13911a24c0ad3871e362edd71ccaaf7e6ec00f9b9aecb0c07716003681a6000e2b5c78d8bb75c81253d342fbc32cb0186f8017060eefb005afc5699301d691c6fc01d3c1910a70d2b5b8ea4024cfcfe0f708c9b3d7abc0d5e7ab71014eb065d1c02882e6580701004c77b6c0793b6d04f00e4a13c5d1347ff23ae3efec3fffb3ff1ffffc9ffffd1f7cabdd2bce96b00b56e37ed00b7acd89800b32f974478210e9d2f3d92ec9b0e3f3afced140057592af8705db413b7727e976068010f0603906c1ec4bfe87c57edd30876baaf6ea7f260294180043c180e4001665f2e87f74eb54fef6e3cd0c70876baaf6ea70a9beaaec0021e0c071f705adcce2778d8bb75c8fab43fc7777d72f6f67081a9d62c4840d4eb162481a9d62c4780c6dbc9c67bd908cd5f005997cba288834df85b7ba75aa7f805a10293aa02dfba94dc087ddea79f25c546754f02be697de82306dcf768231fd365fc47d994f50724a0cb207802f922e80402133564e748c7054f5b44a5b8a2e8015f34bef34ce851fbd0460db9eecf0580816b6704266ac9d0009f5a91e1013eb523c4015f02582700bfa7c6467ffeff3fbff5ffe7944a090302346453c86e73a1096913a58c70df35d13e41de71711fc67442d6f78117b62097c5b8499421091f280a2c998ea63777bfc09b799a187c11fba7963e1dfeabec3404fa7c932f235c6d8517f41e7158d123017fff4e81006b57775b2075df75a41815a1469ac8025ef8d33c0012b046de4fffffeae1cfbd58bf31be1505e5407f9d0069800cb45cf76e002945f480200e83b8cf4f26b470f74bca7c017c260c12540dc7f9343c0f11d8fe07fd7f69e06ec69f551ec35443085f783ba5b39aa001f70804a28c5821fa97219778dabf868049bacae5a0648fffb10a0cb45cf76dc02945f4801f63fff18ae4190ed28fbc48c185b4825d81a3edea3e6263b8b1472a455ae0902af596acb2b8289c607d3e190d97025b424c0b95892773b604ba6b3941e223071972710a8b1b46810829be11d259e0f4933e5b0de070005afca8311a1c14ae48840755f6adda89b35976c1b1649b9a063826ec1af6901e697b01d60fff63e09800958236f23ffffff4d8cb45ca5aa3bdd6bf696c216ca9629044676a88400e6735dc2be453c944c7201a830858f7892b0eaaeef852d61567c82c46cdf61001b37c7ca78a13dd1ef4d64d14ac693361e5ebd113fcc4c82c0bba9aff038a7e41f9a51ccda8091cab341cc2c3a3fe73d999650bf85e06ef2bcb5b60a0b19fb6e08ebd0b60fb3b6e2fbff0bafaabdb53f00eda1d3724076b94d84d4363aeafc71d1b28dfe4d5fea61f242d22840f2574f857d284aeee314a3aed2c381f7cb11e9fc4f7bac3ee40778884c7840e34baa290414d3b32e564b3f29f01710414bb8379380ac3c181e01add74aa72033e6386cf3c5dd3f7d68b18c81f4dd2869ea65ca0dc12f5c5d546154530559681434a5d570821b8b8d48dc02fb9eaef00a35f6f4d4742fe9b57c40146241208f01a640c78eb822503c459c0ecd85182ae1f06b4909785380d4eca71a06a8489e126b982895a257209f2c2c06cf6ff632f8bac26de1a40afafc0d65605be8d941c529591c26d81e735650ad113c956a29de019ea6240b029e64180ce009d2cae3870553c41d05a05c8efa73c80ea4dda095802850e73f00f26982c0001f8fb791f7c39ca49ca5d8605946206c03753e70e06594d242140c46a214eaa02af995d6ae602b3af51f06045c25a6f280b2e68854486b92eee5c70d1e4e7eb781f8fb791f8037c147baca0b5a49f3efb08fa83687e09c2a47eadb4644b05ee1995da80e004414a3aed2c360cc29d0c53c4f37219cfe0739667f2df27fd5e04858345bc1512dc1b8e3c283c03b711a4ea3051b1037f260f9d7f13c6020d242c47a82cb4cb7c5802cb9a215145415d936e583e96db972c86f75ba67bf2712532f36e10af317eb5c2c2a226d3481167abb0e013114bcda4800d2e00117038c8c151aa04ce7bd1b72031f0cd9c86888b2677d9132924df0eb896fd8750cc065406feb5e11be67d2a00233fe349778404456e17a14269b949ca09c4038eebc526622cb8610868d454553e3ce697bdc21d908319dc1195d0e545800838359a3081604d413003ac4e89d1c07ffb1f04c0012b046de4ffdffeffffffffcffffeffdffffbdfffbd47ffeb904a7665f682539c4717fcd9fa6100ec16702600530119abf68166c4e4d5580652af31ef1d48b6c7e9805c02b5540a7d6027e83ccefd1143b3fcdd9baf56780232a0d51450861292c1807f3d708e6f1efae981beafcc2b8e1ca7d41aaaf06f2fa081e0eca029939d3852abc34eb868b8e6282073cd33cebd090179632a1a192d7c35228cf6676004703cbb80350e1b6b5b8b84b9ebad015e6b8eeb7c2f19aa0a6bc361616c905906310105a529f58e2e19811a3cb8f80c9101ffceea03b60f3c6f80f8a3f88a629fa0a84d049437c6c4e658f27a075460347f408e1562105fdc00b0165ac692fa0279bed84380f2400cabe0229d631a8b86fe78691c2809fa0f33c0091947107443d4992d223c1d765351e6032fc28e3b4080edb3f1d616d17f4ade80f68a647b90375779722f036feccbf9802e8a1e68e1dffffefffff7ff1e570406b9520b0facd4f72b14e131837e6d7d4111f9d90e99997d5620f309a39eaa3e80018b83bed4910b600acab387120de91baa6c8a3d2398dae148723e8a8807021a9357fffaa6918d841dac0259474863c3ee2be1d80c0186ee0401c345e85cbea5a9be3c82301d4352bce92c09f4c7dae2a5c23e226d4659a55001ec006d8019928c0b3e62099f00274bc1de303ef29c3b6300186ee04023cffe592b562d27079b3c20fb397d00fe0ba8e126b958e2ce001c13eb4a912f824886bebec2606f6484f7af5cc4360d5eff39bf611403f610602ea8112ebe01d8abc05b4e062bcd466668c5852538a60d4472aaa3002e0a806386020fc54d3304a3c4f886c62da1ce478108f17f2b24c036fbbdc551e3747bad016001c5218e758183d96c2bde0d8b02a15781225004d1e0020fc54d32e00f359808b01dec3f45f2028813d1319e0e03a073787fffffffcb348ffe6b6d72f9689d759ec655ab731391db084e1c96c2333e7d45cbe6dc860c1f110e5d0c805db128a7f900188ece1ed1f10065e48594dc4675c7259305fb583703dfd36397f17e89d2c82f0240bbf067e00188ece1eefff65f6bee71d055ce19cc39c0af6ed0538f4d256065621495819587f36d1cbd1680fbfecf1562366d53d93a002d0ec3b84e949ca9be6a59528dd0f44bc1e8368e5e8b3c6d1cbd1680fbfecf155c07718013c1c62969de368e5e8b4168e4cffbb985eae355c0438aa9d0e0871553a19b9cf945aa51a9d664ab1f7fd9e2ace528fd428a8c4e91431ebd158ba9bd389b2d2c8ae78ad1df06d1cbd167b267152db7395fc03874b47267fde0c2f571aad8abb16928c0438aa9d100871553a1410e2aa74333dfbfe60c27a63a9b868f923c1fec677f995720cd76be1120438aa9d0a80328a611cb7a4dee8c0abb16928b3252f0ead62aec5a4a30c94bc3ab60abb16928b0438aa9d0c0871553a15920423bf01b0800c08003e41c28000308001009ed1c99ff7795dc880b5e0e314b4f055d8b49460c39854a882aec5a4a2c00390c00000000004d4756374390654ffeb96e1272f8b57d275d9e472e9d029967560fa054aa51d58dd0e81953ffae651d889f1549f0f64706566089105b503acec92b23f7e41018a1dbd724ac8fdf8e4062876f613050c0013eb66eb61c74799f2412fc40afab0b40906170f42e23ccf920972d5ca72078120c2e1e85c1ed2d5678000ed7c530008f33e482623ccf92097dad9bad87202d5ca720786b66eb61c86b66eb61c7cd6cdd6c391102beac2cf8815f561680906170f4311e67c904be8f33e482608815f56168440afab0b3d20c2e1e85e4830b87a1803da5aacf008f33e48260b5729c81de4830b87a1807b4b559df803b5f14bfffffffffd3ad9bad871c528d4559af18ee1f787f6c9fcad13c1a55ec793224a7952467e2e53edb930580c55c60c2d28ee2803e04ccff71b07f1d0d9a6f15aaee14ec062a78a62fd5cec18521e5dedeb944f1a40cd18181b993f3c482d7e90569708bdf53eb973bffb232339ca0dbfac7cae30a4db50071da9360708a231ace01ca0dbfac7d694771402118ee1f787f5129a041100d20668c0beaf149f82c1253ca9233fb4a3b8a00f94a351566c231dc3ef1006e64fcf11f2b8c2936d39729f6dc98204ccff71b07b7e5cb430995a58bb27862a78a62fcd20668c0c1578a4fc15f6957b1e4c7c94f2a48d0169477140215cec18521f6e64fcf1205afd20ad2e15c6149b6a1253ca923402e53edb92fd80c55c60be04ccff71ae6e64fcf1208bdf53eb9781c76a4d81c2e67ebb78002d18c1b974e0a752df815aaee14ebc3153c5318034819a302f3941b7f590062a78a6302b9d830a4406e64fcf11f5dedeb94505afd20ad2dcae30a4db4e34819a302f37327e788fdafd20ad2de2f7d4fae60effec8c8d0038ed49b040f82366a6c051644ec1f05b0787a2e705d9bcb3df8ad5770a75c3153c53180ae760c291034abd8f2640d20668c0bcdcc9f9e23f253ca9233f1729f6dc980a51a8ab3607c11b353601733f5dbbf3dbf2e5a180dbb154815d040328fb103153c5317f573b061487b4abd8f263c6903346061253ca9234014a351566b862a78a62feb9d830a43e6e64fcf1202ef6f5ca279a40cd18181b993f3c481253ca923402e53edb92fdafd20ad2e117bea7d72eb018ab8c175d0d467e878b99faede00f6fcb9685e28b22760f70168c60dcb965d46f4f61040328fb0e18a9e298c034abd8f2640c54f14c602b9d830a440ae760c29105dedeb94501a40cd1817e4a7952467edcc9f9e23f1729f6dc985afd20ad2dd603157183034819a302f37327e788fdafd20ad2de2f7d4fae6077ff6464685d0d467e8805ccfd76efca2c89d83e002d18c1b982d83c3d173873df7305fc56abb853b018a9e298bf573b061487977b7ae513c69033460606e64fcf120b5fa415a5c22f7d4fae5ceffec8c8ce3e08d9a9af145913b07b96c1e1e8ba00b21d3e3ffffffffffffffffffffffffffffffffffffffffd31fd1683d1814c7152de9a131dad79d85b394102a1a22b01a443806c533d03582c85230058b672820543a05bd640e415e6ba8ef8b9b9f89fd7f891b6956a1ba9fe49ba91eed438c528806da2149a8974ae3a6fb7bb50e314a20e81d98ac1208239e33460b6ff0adcf5b8383ac7a50f50cc2b7b8523420cebce3e0db7dac188a94cad080090a8ed90e0cbb1bc6aae72f5fde8942af7708737e3a61ef9a1195f84ba9eeee693679cbc06da2149a8657e12ea7bbb93161944b046722bd4b780737852e4036d10a4d43843316e35783f0cef7fc00c37aa92fee9755a080503669b579fae425135679c019e384c4f6190176f816148b12dfdff09ef5465781965af599de6596bd667790b139809a6e124f665e45eefb73383e9a99e6682c2631cdf21ce523c27cabc0471325aa60cc51be712010b8d5ce6ce1cb768441588943c7be264b7cab3e7201b6b1d7d76335d80855384f540e3b2800ed7c52ffbffffffffffffffffab3a76288c444df2e0bb08d66b940772bf846ad981137cb82ec2f223dc0272bf846ad980f6902266700ad96db06ff80000144233918c8084672318f92015cb7a805d1e1521e3f87f50d4cb5399810592015cb7a813e9188f78056cb6d8308ab3acbedb4ccf1fc50032644d2ee2cf09be3bd1bb3e32398fc3532e63005dca20565a9ccc083030d274f7611567597dc16784df1de18693a7bac1fd13d9992018d4980e0346ca8ace32ca9ae93c8467231903799143360904bf12cfe068d95159c0d1b2a2b42412fc4b40545a95d4560d1b2a2b3cf8f04baa22617f42eef383751c17089be5c1761137cb82eb9137cb82ec0346ca8ad096d986429c96d98642a25b66190a84b6cc3214f2097e259fddb9a8ee181f28cc7b083e5198f60e640eeb59606288a0e038f94663d8418a228381052a7e8935dba7dfd8edc4e9f87bc029ab71fd2e904bf12d02412fc4b3fa412fc4b404825f8967f2097e25a012097e259f81a36545670346ca8ad0640eeb5960c81dd6b2b97605590ef2ec0ab21e032ca9ae93ce0dd4705c121f5d927f056cb6d8301fd13b3d18fe89d9e8b93e2c4baa00fe89d9e8c4f8b1546f85f73af5ac8fe89d9e8b07f44e38280fe89eccc41fd13d999108ce4631f634d5a52c04233918c7c84672318f908ce4631f2119c8c64018693a7bb092775ee61861a4e9eec0c349d3dd818693a7bb030d274f759137cb82ec44df2e0bae44df2e0bb1137cb82eba26f9705d8226f9705d889be5c1761137cb82eba26f9705d7226f9705d844df2e0bb089be5c1758cb2a6ba4f19654d74a0056cb6d83089be5c1759137cb82ec19654d74a032ca9ae93c15b2db60b815b2db60c6ffffefbfffffff0ffffff67e10e37ef3ff8002784672318f908ce4632040a06f23064233918c8088c90b6fd908ce46320634d5a52c10e257f305f297b2ce9a21c4afe60b62d2b1ff00446485b7f33ce2e0baba412fc4b3f65f8f6d1f1505910bcdc84672318fb49fe0ae5f44df2e0bb089be5c175c88c90b6fdb2fc7b68f84825f896804559d65f712097e25a011567597dc22aceb2fb68ab3acbedc95e4359b1a412fc4b4022aceb2fb8904bf12d00b539981058698581b6307b47b51a032ca9ae940bb02ac8780f690226680c349d3dd803e1d9139d516a57516061a4e9eec0c349d3dd878247148aefc32713b782b65b6c180d30b036c832ca9ae93c2b65b6c1792097e25a002b65b6c18fbffff7d8dbfe3f2a793b625c06c62796e804861d236fef5ce46e78e188313cb740244136cf54a39c8dcf1c3104430f3cc7e0089126f50ff8000014c354eb21d810d53ac875e2827bce439121ca4173c87cd085239b97c34d90a6e24d493828313c4c78b8700089126f5017940b60e1f35ebcaec480d7da130d7e4876fbe8e5b5e6e75a2fe2859a8c0278deff6c5548592e1cbc7a05764c66a885e502d8388121dbefa39615d9319aa18d527d7633c21c5fab6250974ce53b3e0ffa18147f9e1e9eda678409771660d93bf75a2a4886e0e08e218974ce53b3e25d3394ed0124a5835bd0475796f7bb95c614eef9e76892908540bfb920f5fe21065507a0199891e1fa8a05366290d9578a8e8eac235e8ab39a1ccb8f937e633de2e97d91ccb8f937e867bc5d312f9baebf719de58e1cc2bd610d96c5e90637f3d05d781b1b8a9e7d85694f8df5386fe7a0b7f25694f8df540e72a65010639c7995e529309ea27678133086b05f86561c359204c095282d7930254a0b60195870d6478f6ddfee2b07b6eff71578f6ddfee2b0317e655d1998bf32ae8d0317e655d198974ce53b3e25d3394ed0182bfddb6c860aff76db18eb72f87b863adcbe1ee203fe86051fe21065507a0048798746fe011224dea00df8c28113cdf8c28113ba2ede64299837e30a044f22ede642c9453d48f06169bf185022761bf18501c806fc6140a1a1bf18502870b1c4a39b1685537ab4520b1c4a39b162c7128e6c58b1c4a39b162c7128e6c605b8f08ec462255a3595a02dc784791e15d9319aa2089568d5f7016e3c23b1185b8f08ec460b71e11e481062e533f9615d9319aa205764c66a880b71e11cc982dc784732815d9319aa205764c66a860d2c7a828906963d414460d2c7a828902103048d760840c1235e0276544805005df19862182103048d780840c1235d84eca89009e09d951201402ef8cc311005df1986218276544834c09d95120d28286bfa39760a1afe8e5e0022449bd4009d95120d28276544834c0a1afe8e5e0286bfa3976011224de9f8022449bd40dffffdfffffffffffffffecfdfff6ffffff0005549e2614300513231c54099b659cf28050be464f7b379e5f086017304a20a02a197529007e0637e62b93db3abd34096aaac73361abad7c17f635c11e87fc4866af923cae7d2f5bde5c90611aaf7c920d79bf8285f2327c0604bb6235e70f9e869700d0c4f7cbb863d643c440f9241af38089ef795a805e502d838815cfa5eb7c17940b60e20bca05b070fbca05b070f8cac386b23d95870d6480573e97adf05e502d838815cfa5eb7c0eb7339fcce177c661888065a00d5701063dbee2b0286bfa397843089a91340b2d236cfe0aec98cd510731262ce8882f0fae33415d9319aa20aec98cd510177c661886177c66188805df198621b4359608f2eadcf1a8c66022449bd400bbe330c43850d7f472ec089126f4fe44f7bcad400089126f503effffdfe37ffffcaa728fd58bc248c270518381122bd328fd58bc571bfc90da80d3930f0381122bcb28fd58bbb28fd58bc248c27052248c270518381122bce51fab178328fd58bbfba82395fa48c270522f0f5d8890381122bc8381122bcb28fd58bbd71bfc90e280d3930e8381122bd3f837ffe925ebe028d0328fd58bb9699a67b80e0c7cead7948e944c2807e220d439bf62f103e09ada9a72008d11cc684c996036107679ac41831c4f5cb01b4072faee5be7fad7b8d59b178403744d12fc01762a9ff0328fd58bc1024e104961886e50a100e0448af21b541393d1947eac5de8cf66f79c2f0ee9ea161b541393d196b10fc0a651fab1780ca3f562f027d6c46239bf62f10405405da03853e28d30be62eb63e5d862f2fec090c561a0a4148e944c287ce805e823084c35c6625808be4a148e944c266fd8bc40f8526cd681894995e15d84b95679b6dfb17882006b79f578026c06e36b9bf62f10403991f9e361024e1049861d47391b94e6e1236a1d9e6b1059b4072faee17c85ad098ca3f562ee349be6203b736a20b30cbc0b718c12cd64a63e409384126140b90270612cfaccd7863804349a1505d2de38380eba1a81d8a02ad782210bf3d00381122bd00e2ee30cc10245071901e90297c46fd8bc41037ec5e207e1b541393c892309c14826c06e36c092309c148038bb8c32970a2cc3106fd8bc40f86d504e4f2173bc1f7e9bf62f103e6fd8bc40f8446744500493efeab01bf62f103e0ab91129853e28d30c0062c451ab9bf62f1040248c2705209462ff7741c075d0d412d3254ef618f1d4a8796b493ce862b8e4b5cb9bf62f103e6fd8bc41015445061766fd8bc4101bf62f10405ebeeb2d006b1deaec60ab9112979bf62f10406fd8bc40f82bb62fe4e248c270519355d411b615a69d22b9bf62f103e13076652a810fc08f2840938412581260b813e86609a96e0140c768dc07022457a1bf62f10406fd8bc40f9bf62f103e328fd58bc09b01b8db013076652b0380eba1a61d8a02ad80301507ec3fefebffbff77fbffbd7f9afd9ffff7ffdff7af4dbf62f1040523a5130a07679ac4186fd8bc40f948e944c29a1c485f399bf62f1040129b31fdb92960c171825808be4a148e944c26082c48bd59bf62f10400ab91129802ae444a5e651fab1778509a2aea8bf3c1d1c5856f128f081ac77abb1901201a7f01d9e6b106148e944c2882be1627d9024e104981466bad0a2dc05ec3681ade7d5df9fff8a1d60409384125978761aff65be7fad7bc1043bf2b825808be498ddc603b0037703c357826b6a69c8306e17ddd892309c146a48a4f7aa30cf4c75d68d4f9b421876280ab607ba7896d6092309c146421629b2a076280ab5e2dfd8e5f6bf7fef5a6f2cc30a58879661852c48c9771c33d94cf9e2e51006b4263ed0035a131f673cb30c2961bcb30c29620f2cc30a5864fe46599dc4fe46599db80d684c7d9cf2cc30a58879661852c364a53ef64fc64bb8e19f0b3e53df028533e78b94301ad098fb380d684c7d9c06b4263ed1e60fff9a9f2cc30a58826959479a3df6107e14f61192ee3867b389504f6e86370db14389c9a5651e6900e71bb7a8786e575c7ae513fc478001fc51916f29900f2cc30a58793a19734fb8b619247c25c14c0d95c73c23a6a1551731a45051830a1584b1fb2023a9763a5f856988bd8ab1e598614b10789e585cc6c7cddb515e60035a131f670f2cc30a58897bf9e6774d6c3248f84c079661852c3041e073279844ef1a8e54e1d1e06763c40d1135bdb806f0b4a56569ffbaccc67c1bc2d295961b8f7aeba340de1694acaf192ee3867bc9d0f8e8d2391fe309c54c134aca3cd209ffbaccc67c89de351caa4f5829866d43f85b99c4de81a226b7b6c0b4ab5cbb006f0b4a5657207de45df7e9e6c2ce06dcfe16e6713786f0b4a565807744e6ef5edb1f3909d001bc2d295958bc9c367b0028c8b794c80302e4131e0cca2667ace80a9d70491ef2d86491f098cc369c2be3d5bba2c2e66079661852c3661b4e15f1eb619247c26010781cc9e587647187acf1e598614b0e464bb8e19f15bba2c2e66020f03993cb1e598614b0e40fbc8bbefc2cf94f7c0a0a67cf172870f2cc30a58633ffa90adc02ea6590bbd8035a131f680f2cc30a588712a09edd0cf2cc30a58794b420f6480296841ec90079661852c40a5a107b23f879661852c409fc8cb33b832529f7b27c10781cc9e59a3b7ee237752d083d9201986d3857c80a5a107b240712a09edd0f1a3b7ee23785b0c923e1305875debef81a3b7ee237709fc8cb33b879661852c3da3b7ee2377a96841ec8ff68edfb88de027f232ccee055bca218640efad30cd931f6bb53954655bca218640190995ef0185d4cb2177b2a75c1247c001ad098fb3c10781cc9e60d1dbf711bc661b4e15f1e26959479a3d777cfec3fb85875debef7475de806426161d77afbde6a492f69843476fdc46f03476fdc46eea5a107b240055bca218638f2cc30a5883476fdc46f0161d77afbe12798992a1f8533e78b9441f6bb5395482ade510c31c4bae68ba2b801b7d3808f0c14d8a6dc601ad098fb403cb30c29619c4a827b74413f9196677052d083d91fca5a107b23f89fc8cb33b7296841ec90000d684c7d9c035a131f6780a0e395e38ffffffffffffffffffffdfb7fffffffffffefdabe25413dba1c3cb30c29621352497b4c1ca5a107b240108e9a85545c161d77afbdc161d77afbe1615f87143e0f2cc30a587ddac59f6702068edfb88ddcbbbe7f61fe11f072005040e7f96ec179c161d77afbdef9ccbf6c06114345e20f5d615f87143dc5875debef7d824fc0a80a1352497b4c1d4b420f647fd14345e20f602c3aef5f7c0161d77afbdc161d77afbdc2c3aef5f7c020f03993cbc6348a0a30602c3aef5f7bc6348a0a30606348a0a305cb619247c2611f07200503c52d083d9200161d77afbe013f9196676c55bca21863c1bf5b42e460ce5afa752ace988eead7402d02af5578c11d4bb1d2fc013f14af8fc02245e4946c3e0faa7cac027f232ccedc16e537a5bb015a622f62acf20470af8ad1f0720050407daed4e551c11d4bb1d3003d9855c3190021afe6fd802931477c7e02b4c45ec55c13f9196677013f9196676c01ad098fb3c01ad098fb41fffffffeeffffbfb59523d285ca1763412fd7035a9fa7c2a91e942e520d5731db595b5f15bf6035a9fa7c4a91e942e4d523d285ca1763412fd82ec6825fae06b53f4f8aa47a50b942a47a50b93b21c4ed6865d8d04bf6092da8da1901ad4fd3e2035a9fa7c4a91e942e4e0d5731db615b5f15bf5035a9fa7c2fe0dfffa7fdadde457869b31c9cf1976ed58cec056ceb8c1358fdadde45785dbb5633af8846e63bc2e4d5c86d35802fdf19a506195c8a088f85a3265179c2a47a50b93a4feb06a2182a47a50b938fdadde45767ed6ef22bb8548f4a17288a888fbaa802ec6825fae137682b1e78a91e942e503f6b77915d84a7f6b1fdc00d6a7e9f10d8fdadd356489783ade59cb7ca2e5e84b1d18294982fdf19a506575b0463e22200becfd0e3c9fbd44a424feb06a218489783ade58d8fdadd3583838b44d8e23669bf62de43a42f14238011897455860d309854027fca204720a91e942e4f824b03072208aceb58bfd9fb5bbc8af00bf7c6694212d8cf7ea80211b98ef0b9afca2d1c0077a42bdeeb92d8cf7ea7e6c7ed6e9ac135721b4d5e0daae970a412d8cf7ea7e33fffccac807ca08d275069f9426e4810c30f429de14df497204a2b3ad62ff9159d6b17fbb28e8b475702a47a50b939d6ab8c18ce4b633dfaa00548f4a17269db31967ba2fa223215be3f6b77915e0548f4a172812e463dbbb82ec6825fb010606c1de904dda0ac79e097231edde0357bc1af36059a0e51d20035a9fa7c24b633dfaa012d8cf7ea7e2a47a50b9425b19efd4fe96c67bf5400cdcec4a06e6c7ed6e9ab8a91e942e504b633dfaa0055a7e15c7e09b857bf3402ec6825fb04b633dfa9f92d8cf7ea804b633dfaa01d6ab8c18ce4b633dfaa0024b03072202a47a50b938a91e942e4e2a47a50b9412d8cf7ea7ec10e2100d4388a6e7bf7eb7e214e44c02ec6825fb03fb19d62b42d57201a39e7f633ac568055a7e15c7e035a9fa7c4112e63379660a0450c409aafa939ec28abea4e7b0992d8cf7ea80b7e214e44b8a91e942e4e211b98ef0c1791e8759702a47a50b9412d8cf7ea804b633dfa9f87a5811ce9e1523d285c992d8cf7ea8033fffccac78fec6758ace03161693fe9cdadd1709869f9426e47842e6404e464ebddda264019c2d8ef0c01ad4fd3e19821c4201a6f74d8c75aa0846e63bc2e5e47a1d65b9821c4201a646e460a68400c585a4ffc097231eddd8357bc1af3804c36667e0ffffffffffffffffff7fbfffff6efffbdfffebd5423731de184b633dfa9ff114dcf7f012d8cf7ea7e846e63bc302a47a50b9425b19efd4fdb1fb5ba6af1b34dfb170d8fdadd357a5b19efd50363f6b74d5f6fc429c89796c67bf5403373b1281c176ed58cebe125818390f211b98ef0c0bf7c66941c24b030721e2fdf19a508092c0c1c88108dcc77862200becfd0ebb76ac6760092c0c1c88108dcc7785d08dcc77860fdadde4578d3663939e39523d285ca1523d285c9e548f4a17281e960473a81d82374d241df49f54cf04f8421205f64ee1977801e960473a7c7a5811cea09515f2a63b092c0c1c880d3a90a6f40b334e61bdefdadde45781f6e491b29a56b792bf9e4ed26f5cc0a91e942e4f208f4d4c600f4b0239d3d58f267ac269fbdc3a7332bf4f4df761ca9f2a5a202ec6825fb02ec6825faf19109103ba06af7835e6dfffbfcbefffffffb537f40664410ff80442d6095421bc9270852548ec107fc02216b0638167db6e10a4a91d82009601254507fc02216adbf20774f691f704cb30b18e059f6dbc7dc132cc2fbe20ffaa285fd01991037c61c1d24c31c0b3edb7c2149523b029fb02a9c5c3fe0110b57b1c0b3edb7d2a8437925031edfb58860852548ec0804b0092a283fe0110b5631c0b3edb80852548ec0804b0092a27fdfffff537f406644104eea89e5874b9eb1634f0837170611b0872c7d5bdc0b544b379707853c6d180166d156f082baea8dda30cb9f39bddb089d5521638c17b49f354712c6ef0d2c9280c893780ed0e9c11709280c89378186acc1893c24d69195530ed0e9c11700f78a6d2f717f40664410837170611b080753fc1e8012c024a8a2fe80cc88216e5ad69893539ab384ba071a0c4f90f034bd882391bf20774f6712cd1710bbe1d157a0f200f813e8e8310e8abd078f14a82de2080e6f2d83c8c0d22f174efd0b7f4ac933111f1ec494c92ea1734144507005edcc348bc5d3c057d4176f99012c0a67cc80f0a78da300aebaa3768b656dce98dc0b44be7ea6f04c1798b51d6a64489da72d12f9fa9bc03b62da2980da9cf3f580b9ce8e55d03c9438891ece73cf745380cc67f68c403b43a7045c071496579ac201d4ff07944903aaa89ce346694a4c0872c7d5bdc5fd019910364f708e4890f42bf8f5c7186acc1894017a25034430e839b0fc7c837170611c3c9438891ec819b38e7fc2215fe5c3108857f970c3039329221b82149523b0304742ada02c0f78a6d2f8012c024a8a0012c024a8903c29e368c003b62da29830d5983127c4eea89e58804b0299f31ce346694a4c0d22f174f0052a0b7881f043963eadec43915f55c30a0f7035c50365d1df4b304742ada03052a0b7882041bb27dca3d033671cff8177d40afedc52a0b788201d1af5b7c5c10e58fab7c04b0299f31ce521801b981ca4300372c35720238232d12f9fa9c1d5974b6ec710e58fab7bc746bd6df18192da8a82acabf95040dc1345149b1a07903618de804c1798b520248c728ca80c307e437ec1eaa5df37f03de29b4bdcb270d1192338d19a529300f0a78da3039486006e6164e1a232470872c7d5bdc591359083c3d0afe3d71c83764fb9483d0afe3d72021cb1f56f71da1d3822e04d14526c672066ce39fecf250e2247c05e8940d110f90da2ad43004b0092a244742ada02f0ed0e9c116c403a9fe0f40b88c1319e005dc0b74b20096012544c50c5a0b6d42c9c344648c61ab30625008e855b405c819b38e7fc2066ce39fec2972fb9c4f1345149b1a0012c024a8a04742ada0300f78a6d2f700e101b7e77fffffffffffffffffffffffffffffffffffffeabfe0110b572862d05b69ce16b5279007ceb0f48c9ca18b416da85cfb06c31dce16b5279001ff00885abd82f693e6a8792871123deb7029de7c82862d05b69d64e1a232481f027d1d05d25019126ef33aaaaff0e2464cf4ab489555db615dd82f693e6a71b3fdee67a083764fb94840cd9c73fdc746bd6df17855dd71e8801e14f1b45f0c35660c49c21cb1f56f724a03224de336c2bffe775cfb06c31e173ec1b0c780872c7d5be0348bc5d3bf03c29e368bcd260d99ed050c5a0b6d3c70b5a93c8024a03224ddc21cb1f56f804742ada02c4742ada03002ffc1a6f4c166d156f0839cf3dd14e0abf95040db2d4c8913b4c3319fda3102afe54103710641e40e5301271a81becbdc9fba8e803de29b4bdc0897d75a1319df354ba20bdc9fba8e70dd20e6c50c374839b1440852548ec10424bb4c39713db15c05f00d20a23de304742ada02c23a156d01804742ada02c02580495140096012544fffffffffffffffff5574779db5506209736168f37e8acc18c9a5d00301c53d6dd6b1c40ae8ef3b6ad74779db59c7ad3192e0c412e6c00301c53dad1e6fd15d831934ba106209735c06038a7ad68f37e8b0c18c9a5cc0301c53dab81fdce496bd48655914c90d5e1849bf157bbccd98afecd08e6d5ddb7566072f908677dfdfd5ca40dc8ea9a5833c71a14e8855a2981caaef6d04bf2a717844b56e5b8a777ceaafcd029688949a069734010f0852a1da0544cbe937b6377fd8553029061a590075c5a2c9523f0f0ed841a6ea85cfc006038a7b16eb58e204035e5d861e39373977307f70b3ec90383e5a56c62ce3a5f7e62b2bf2fbc7f08e2baa16feb8da73530af401d6368942ce7d960e31c7014c10579ec3d13e6d68e1cdb0bc0dd75c76c0738ba3bcedac5d71db01d06e136514003ccf7de51883104b9b010620973603709b28a0020c412e6c3061b7dacf81ff7bc7581470d5f0d22a0e080385ea466444b1b84d944fe2c8b49bd5c60ef11dea0418825cd7168f37e8b03709b289fc53b3721700553454b5b1082d315c60bb890fe201b433ce7b8cbd87d2c80be85896d617d0b5b4b51513ae40fa9c0124b400ba3bcedaa1c7ad3192c769d2295b830632697331da716ab082fde44d4c7f70bcfa995e243eabf1fdc2cfb22c59c74bf003f84715d499e13cc8bb6400e148e8a615e803b02e7dc128603e7efb1433dc7efb0c00d7c7a4d81960e31c6f914c4ad1fb0d0737daa82a707928b06245f3b2605803a775f3d13e6d69001abf2147c359dc209580180e29ec7050ff00d6e88f8eef33284b186403a23e3bbcb6a0f5c7f2e227f56d7fc315b33c121b84d944ff0be4f78760106209735c5a3cdfa2c0dc26ca27f14ecdc85c00aa68a96b4841698ae38418825cd70bb890fe206a0f5c7f324f3dbb29bb507ae3f980a766e42e02d1e6fd15c6e13651400a766e42df0553454b5c2105a62b90177121fc3ffffffbfffc3e5277fd676dfffffff7d7de3fb93d7890fab0066018eeb0039e1fcfff2bc487d57e795470416c81d09606c0383e5a56c654f181c96c8604277ee5ae58bf9406e30438cc2ae8a252e0418f45c22c1af8f49b01312011f6318c1a50200c59c74bf000b29af84b9330da6290538024967e4cc3698a3c480d9f6cf968f37e8b095c956f956f2a8e082e0cae206d5a0c1b69eaa032b881b566233fd757fc1682165ad8dc26ca27f315bcf3b08087abed34c21473970585c52288f8039c64dd861193c367d06d89f988791eb220fac555117595e1a0e6fb550193272c2980830aaf0b03a7f090207d3af279904d4f522d422a8018e7f0e2e16db28029d4db90c1831934b9860c64d2e805dc487f0efffdfe5f7fe3fecd27bcd29082948cce6dd32013fb22ca77179a5210532f34a420a5c8cce6dd3211b3bd8c3e4699ad25e5784fec8b29e179a521052ed335a4bcb013fb22ca778bcd29082988cce6dd31e13fb22ca780e6cb5394de6948414a2f34a420a602f34a420a5818021157bb0bcd29082960c0108abde0019bb7ff39113dc6585f30cb9176fe7646cef630f905e0188f9e31d80e69467c23677b187c66a6a50ed29c4736b5786201193315ad80bcd2908296239b5abc31014caa15949803376ffe7117245adc73e44f719617d001d7dccf7c018021157bb23677b187c61199cdba640466736e98f81e70f154a000ebee67bde5e6948414c02e652591d39ccff3c699416ae63a894e2f34a420a5c2f34a420a60a331820d371199cdba6402e48b5b8e7c03376ffe72018021157bb03ce1e2a9402f34a420a5e8ba9a9bba828622134d33227b8cb0be6cfd13a8c34c881655f37e2205957cdf800ebee67be000ebee67be0448f5a1a140cbd6317ebf0976bdb4c5606008455ef058e1b1d2d7af34a420a5f0bcd290829845e307c93b02f34a420a58300422af772e48b5b8e8052683f956e0466736e98f88cce6dd31f0900c680e6820d24664b3c64d8283e3001e70f1549f27ec2a00f4446cef630f905e6948414c044c839cbeb2e48b5b8e7e0c0108abddc5c916b71cf803376ffe720900c680e660f3878aa50044f719617c85e6948414b05cca4b23a82e48b5b8e80019bb7ff38818021157bc03ce1e2a93e1ffffff02b81001d3459fffe931e7d31468d8e577245adc73f2f34a420a5cbcd29082982d5cc75129c5e6948414b2e48b5b8e7e94e0f9c914bafab3b31bcb922d6e3a08bc60f9275cbcd29082975c916b71d0227b8cb0be85c916b71d017245adc740310c80f021cbcd29082982f34a420a617245adc73f01d7dccf7c17245adc74000ebee67bdcb5731d44a85c916b71cfcb922d6e39f28483162f90300422af780c0108abde17245adc73f239b5abc30c300422af770c0108abde0300422af780464cc56b607bba1055a40c0108abddcb922d6e3a0019bb7ff390232662b5af06008455eec066edffce3777edf0d32f1fe64957adf2958b54b4f83c78bd4ba5daabc8dcc95430ca1bbfde36611e86bb63870d14fa12124260c9f6f3dfe0000029ce1ec3fbdb016b6af44503d2d683dd72e4722df7e026a4eba8ac138d9aec450f010a6e05823f05c17f4005adabd11323f05c17f3c0789a3209000676d9f85ccf81b94f4f7e3781726a0867a16e2834cbaeebbd10fb6bfe827f10d547d566c5b5e5a60c70e84307406d117e30e7cd5c275f028898c5d5a40832dfb2807f1028cf7a13c33edaffa0a01560d8931f4076d0157cbca7a96e806f0b14a5de6fcfb6bfe827f3edaffa0a00fb6bfe827f0fffed0337c5533c1cbf31be51480b6002ca9c41ff0b14a5de6fcfb6bfe827f0b14a5de700fb6bfe8280058c88f705c11731cfd88012fc1b7a407ae89b0b619a1ad24cb89eb7ca562d78250a317785709d7c0a2225a7c1e3c605c2d882d6b4a471832c505b5e5a60c71c641f8f37c0d78955d53035e2557553ffffc3c07c00cfc00f3bb10004308000084000abedaffa09fcf5be52b16b3d6f94ac5acfd09b5009788caa51fb00f5be52b16c8a2a83682c0f5be52b16c49efa57f0fcfb6bfe827f8a1bfb82510f7c45b761488bf1873e70fb6bfe827f3d6f94ac5ad27be95fc3f1c641f8f37c604f368087333bb62769c569f5382382309f0ace5f1ee26b98cb2697fe14290bbad90e15049efa57f100c82fd1bf1815a7d4e08dcd9b008be170f452055a456691bb647d6b32130a266f1b525a456691bb7ec2d1c3ceaea3da4d654a266f1b529fc00000514638262d9f1d033c67f1091f5acc84c1a456691bb851c02502bb001195850514638262da0c01f4f7ec0c740cf19fc42d109e595505e1e42ee17348acd2377141d414b920247d6b3212c91f5acc84b348acd237716420e15627247d6b3213069159a46ed8618d6aedf0dd228be6b1100d61f163cd22b348ddc348acd2376d4638262da0619b6b7ccbc740cf19fc308933327420403587c58f203deeecd2069159a46ed518e098b680403587c5901d033c67f0c91f5acc84b1a456691bb451c02502bb24a0963c1d028e012815e1053b80578041088a01cb518e098b6814638262d9f1d033c67f0c1de8bb2887247d6b32130403587c58f203deeecd2040c233edb71a456691bb60d6c0362a669159a46edcd22b348ddb69159a46edd3b40ced4ca9da0676a650d22b348ddb1a456691bb469159a46ee348acd2376c69159a46ee348acd2376cd22b348ddc100d61f1641a456691bb8348acd2376cd22b348ddb302825d42bc403587c590100d61f1640d22b348ddb348acd23770403587c590100d61f163c69159a46ed100d61f164000465614141a456691bb8403587c58f0011958504c37fffbd4fcc1afc24abbffc037bec000ad4000aa8c704c5b4069159a46ee1a456691bb669159a46ee0bc3c85dc314638262d9f8e819e33f88a31c1316d028c704c5b3e69159a46ed8bc3c85dc2ea31c1316d028c704c5b3e69159a46eda8c704c5b414638262d9fa8c704c5b3f4638262da028c704c5b40a31c1316cfa24c178a6d6a94b220c7e28c704c5b4089305e29b620c053cd01e1fd46dceb38806b0f8b2042cbc76e7820c053cd01e201ac3e2c80806b0f8b20a31c1316cf8806b0f8b20a31c1316d000119585050403587c58f8011958504e0adfa55d25efebd02acf4b3ecaac503ded0540054fe92f5f9ac0908b3c4d6048459ddbee9a847bedf74d423e00aa47125d84d6048459dc67a59f6559e1232587ac140f7b414fb879e88e27c0a9fd25ec00ff8f91c507006ffc14da54fc32490e87cc8173d903886ce5d74dbdd8a932041abb867d2c850310a57f867a59f65572afa36f5780690fc2597624ff740045b8f852d3db4834fb44f3e90eb3982abf8853ed8b423eb970662dc971464aec2df01d3a8e167b080d728b1e594c06c526580e9d470b3d6000c557e1cd38aa28b08e2d2a7e192470de331ff09219f5bd57730d58fa5784c2d8f9f0c6732d2a7e1924633d2cfb2ac148e3c56d2090a06214aff09c730cac80d6cb969cd6094e6a3f3361033e2aed9d1b537e34cd819e967d955c81c43672ec0b2271c66130cf4b3ecab03895fba483d3d9255cc580bc8b723adf2140c42960057989054cec25f2093f6610a06214b00140f7b414fe3cabce55250858612c8e78c1f5afffff0503ded054033256097afcd21f84b2eb91698fed3de0e8108da3a2e255604d3687c2969eda38740846d1d234fb44f3e8e16f4d89e3c19c6ee1ef07833d2cfb2ac6766600c75028c95d85bdc3a751c2cf580a9fd25ec02035ca2c7985301b14995c352532fd96136e02003cb31c4f50d9303e3e0ba2a0c9b701001e643ce421bc974a5987fc9f0553a19fd6306fba6a11ef8df74d423e048560e6c0b0bff07f6302cf5c687fe6bb4a4f404a4400c3bbe4ee626e4b1be90c73a50499b418d505acd0b61843c1c08016e09eca13d0f072c3925dc0cb92541834f9d00a53683eccdc582c37d971594c1ae319ba8c716eabbb427e48f9f3a8ee022397d3feb8281ef6829f0c464a8e4fe1548e24bafd215839b02b80ea69e5f676bbfd6577b076d2b2714d007b57c4c0c1f5d496976f02988fb0db8175959e40fdb4c3a4383f8bacacf20800b7a6c4f1e03621e683c60934104839f87d8bd6335f35c633751902dd5776850091f3e751db8281ef6829f35c723331b0054fe92f6003bb8fc97ffb7efff77ff7ffff77dff3f9bf7fffb7fdff80015cab68a7a45d4cfbfde49248de9a5f8a30bacacf207e188a2d1bddcb482df9b799f5cd47d1f032d18853e80b691ec1584c0e8ad981a785d65679040a8853775c000ebeae841ec266990437e05d656790401c555e6ec6e1ca09a012a05d6567904016b4475422b02ec7564dfe2b7fc10a23040ca6ed79a175959e40ff175959e40fe175959e41008ea2d6e16b8cf4b3ecab0bcd1f07e580b0b6742459d8a4202c26b9baaff42a63629080b09b0567504569ccacea08ad3a159d4115a742b3a822b4e656002410c9c2ec83e11d78fb8e583d041f2ad02f92e140f7b414fc5b574da1bd94166f2c79836aad190586c8d6c159e005b574da1bd8b755dda13f119883213be6d55a320b107f005770c1a255a5685fb16d5d3686f82dd577685008cc41909e000a9fd25ec012ec7d6d13effffffff6dfffbf02b968bd2fca6954eb06f102de9249284b45e97e54968bd2fca6954eb06f0d2a9d60de205bd24924f968bd2fca72d17a5f9512a9d60de22553ac1bc316f492494016f492493dc01bfe04fc44b6901307112da404b8fe8032eb2e15dce38511a845b470f38232663e36f92e67860fbe232663e3700a7319dd5908acc4b666b8192c4335c623d60092942a522f23818047a14d49618d4a2090be0368ac87db826a54651384677dca42190b94d065e009a951944d89733c307de96dfcb02441c44b69012e31feef7f2c1c59b4917a08a59d43f74389e6b218cebc58c3be9f9c44b690130a116d1c3cd88c998f8dbf3882bebfbe08c998f8dc012a9d60de226f1bba882688cf5f9bbc24846f8a046cd0d1ce942204ec45c5064b99e183f031712a39896afb9bf68ac14dc5aa7f56660b97fce83c58e3cca7142819b8d378918720cbe0232663e36f81488137f36022d483853826a546513633a40a9371873a2eb8be829cc677563a31cd2d71e8a91ec08b37919df72908801a6fff60d8192c4335c804a410d76388f58024a4e66bb34ac0c10b94d065de0029fc02cd800a7f00b380368ac87db80da2b21f7009a951944d826a5465138976becfbefa5dafb3efc04b45e97e53a5dafb3efc0976becfbef8038067fd1e976becfbf012d17a5f94e12a9d60de184aa7583788325a7a71da07973035b96a16ac9c969b62cbe6b328a16ac9c96982b7bdb33084b45e97e541f865b3a3982d05b3f9c3a85ab2725a80c750629d22999d2939a69c72c0ec6a14132f5bb3938d6b6c55983baf3b2386013b644f88004ed913e2033a40a9372083e8d2163e12a9d60de1873a2eb8be61ce8bae2fa0c969e9c766bfc78aa050235b440b9d6881849b65f8b416cfe71009fedccd7a031d418a746b55e2ff8e41692e68f11eab69a696e3a85ab2725a80db06a795a004ed913e1e04f808dcff813e0237400013b644f88004ed913e1e33a40a93718ce902a4dc81ce8bae2fa073a2eb8be6dfbffddffdffffdfffe0ff6fffffeffffbc00055957d9446c61e5cc0d6e6480c94ea18e88663c3dfc1d2cc215d061907fa5ecf827c046e800b188d562b00a2a640afef8099afdd161e5bd5a4e06280eb5f1618c8f3912b987e58945d07827fb7335e82a13175eec09ce3bd76500e3461d22606360b143fe0a4ccf55161957d9446c636f6d0886206873a19b0013fdb99af3827fb7335e809f011b9ff827c046e8008c6dc6e0c42faaed8011e09f011ba00013e023740009f011b9ff97d576c008eebf19c42cc1193782854e04f808dcff813e023740064d14c87d419345321f4e6c4180bb6c2a78f23667e3268a643ea004ed913e20172b9650aa0e76369de067daff279c6004ed913e2045127c51cb85cae5942a639d8da77821fbad5b253645127c51cc004ed913e20013b644f878b95cb28550172b9650a9bfffffffdf7fffd80aa7d76108325f065079df327522f7b019d4834e0935f627a85a6bec4f50c1471f633549afb13d43135f627a85a8e3ec66a728e3ec66a80e8792efb867520d3819471f633540e8792efb60087d628e439fbd504fde188c625819d4834e0819d4834e077c1941e77e16582bb1de4a01324df033a9069c0e0f0f69189e0f0f6918a0327522f7b02f75bf99dce5247de13a16582bb1e01a918592e73540ac486e19d4834e06b239ba49b80f0f6918a00087d628e60087d628e833a9069c0e67520d382033a9069c0ebe0ca0f3be0876787de867520d3820115e0ad02067520d381e19d4834e060876787de642b86fb4ae115e0ad01e42b86fb4b019d4834e0864ea45ef603f9bd6b620115e0ad02033a9069c0e16582bb1e033a9069c0e958fd91e1e115e0ad01e37d53036c042b86fb4b016582bb1de33a9069c100f0f6918a055f402680037d53036be0f0f69189e0f0f69189e22e579eeea16582bb1e019d4834e06224c3dbc2a16582bb1de19d4834e0810d17230980f0f6918a0f4e2719580068390f3b80f0f69189e0087d628e880ae674dd059225b045e0087d628e62a01870c24c44a9ce3feeda15de0b816582bb1de9f89d45738783efe33ee0bf2d01a0e224afbcbf00f0f6918a01e1ed2313e0f0f6918a0512a5c4ccf090db3bb88abe804cffe16582bb1e0224afbcbee224afbcbf0340273c2f07f37ad6c3e224afbcbf01ce9ef5ab06ca59b40bece33009bf016582bb1de224afbcbee46e772e4be46e4994f5e1e1ed2313e1e1ed231400dffbcc6d00dffbcc6ce2794375e7455f40267fe340273c2eeabe804d00016582bb1de164fdb6816224afbcbf0224afbcbee46e4994f5e252d4fba6855f40267fe068390f3b846e4994f6013c60624b80f0f6918a00dffbcc6ce010fac51cffeffe5ff7ff7f75df5ddfeefdffb6df57ea000519d4834e082afa013400252d4fba667b2152226855f40267fe3f9bd6b6202f75bf99a019d4834e0855f40267fe340273c2f0958fd91e1e2afa01340016b198d8be27b6368200783efe33f067520d381eabe804cffe55f402680055f4026800224afbcbf00ed524088655f40268004a01324dee55f40267fe33a9069c10252d4fba6855f40267ff0809f7cfae16582bb1e1306b9c6c2616582bb1e04a01324dee19d4834e0827214d98aef4e271958080ae674dd00f0f69189e0f0f6918a01bea981b6046e4994f5e2afa01340028e3ec66a80f0f69189e1a918592e6b239ba49b80f0f6918a00087d628e610d17230980f0f6918a0068390f3b80f0f69189e59225b045e010fac51d00087d628e7ffffff7fcbffbbd0288ab9014ea83ffad5674602eca27f5003b040db170056519ec9c0fff88a9ae46a9dc337db0a8a680bb46a9dc337dc49ae26c2471aa770cdf769feca4d3d1ba14e88db049ae26c246043d4956c62354ee19bf0935c4d848c087a92ad8bdcfdea029b86e0cdcb0bc91dd674a0e64873f3b00681a6e1361b09c3b4b09261286adae21b1ef4de204001d6fab8545ee4fb5e03a3c7aba8603f99de8d7802f9890842ee00a7b4780e29c298e3e34e8e4dc499a6abc4aa16563bba90b3997713be2200c2e6d865085d7cdc3ffe0222f47d3c0087a92ad8a6229123c262cf8bd17fc641f5c783f80039cf7de46e5bec20b1083751844bb741f7c088b20b40969dcce3a2ad6f6718e8ae984670660fcdf2a40449cb2ece84299d857d783e26788d5601f5628b1601fe9a36f37149434ca04007c0f7530800ab1578860af8aed6e8800a9774231af961e8e53e0146c6928f8835db6e8b8002c98d14581b28e94768007cde70ec158eeea42ce0e88641a29802f98908448ee2c4f44388aaa9ef18c5f1de2c0338e29c298e4034e8e4dc4a0cc597a65e64700496e23158eeea42d032c5f05f0d8393448c6d006b3de789a022b19e49aea0a0f1fa275072fa4bfc70bc959fd4a2149daa686f13d6101e98a20fbf3eb8108123affe821be0d9a13e2506165ebe0849ecd67500ebc29a941849ae26c2474141e3f44df1df56416c885b16fd5bfa149daa6870ce3dc3b5d8333dbf48d1ebc1a795a326478510934e883efcfadf8916f2988c0d276261f0a0051b1a4a3e3b1b3ddc9fa1be0d9a140215e78aeb7854f10a4b0e54baf064398849ecd67501ab9838cd8010f5255b16a0a0f1fa27216c5bf56febc1a795a31a16c5bf57008617ea278a0916f2988be47458d4d878051b1a4a40123ef0df4c1166131a3020f1f87cf6c003f11233a233933d0a66059f0e8d847ffffbdfffff7d49db759ffefdff76df556800055591a34d1365b168a1997c4aed0e5da07931a0dbde08be70d37d05454b129380bd96f20bbe459367bc10661b2cdb49e0146c6928f82192a8de7e527e95b4da09653900130629fccbd900051b1a4a3ea95477caf58560c89762085b16fd5c011c2c341ac00146c692900fa998b3c3e401b9c19f2031ff3be788027c84aa9d921ffde9f6e0c7fcef9e18f63cac37f654ffc6a1bd83575938c9854ffc6a1be01ba476e63825137f5fe985bb3cd5fe8123ef0df4b800b26345160fce0c3f34093a676849e02dca082a8059f0e8d8480fce0c3f33848fbc37d3012aaacc1dc023869b4d7e167c3a3611bbfe7f97dbf8deb00ab428ec6147286622c6341c67008f067680185ff7be201c4b60d1e210d178b3d6c15550498c0802cef262c000190a2b4300a1571e79e8636c36f15495d1ff4e6702eed33fa2c6776c745cdf2645cc2db4898bee6847f88e06aa65218744427ac89c0f84a759b28f3da976cd55e3dad709c50e4baea76146c144584600cdb96fe8a401dd702b2d60032b3e137c25e81e7cba04de92e27060475c63f10a01c57b9370000a44380247fffffffae4fa4dab9a986f664a42c37c016bd838140cd2ffae9f879349624bbc40ed3d2caa9d896ba35933743e16a718463f9e2ca71e9aa84f8a43cc3af849d47c952838a0c1d8610a18a570b9600922d50cc80248b5433401aa193d910b6e110ab4652a2827566015db4de6a6067f25d5cfffffda554b3f2c4f400016004bfbc1d37a7baa5d107396bb8594a1fdd361743c9f433554717be87fcc231ad1d7be6ce30c9aa012f31f7dca3ea4805dfa17c4c80e0aaa18983008e87759450d0d480f332050c18461b1065f2a0736d0857e35cf54013ca93498b04482dd3147002a0107470058e463dd9e026b2cae6b2009710a458b00167522a481fd0b95166c4a2b7c36c892a3910869180db6fa4d77333c819b87be2ac4e1afb055ff1c1f0c430166eefd3db0659543cb122b42038bcd051ac93833ed2be3b8d11c4379d22fb35c2273e2233273703e40d0470b5baa80bc609b992aceb03f0f7fea6df193cefd9be846f0cf9166514c081dfad42837f285a080818d504d872a1ddf7e5f821b6647e9dc13c166cf3c71b65160912828386125d9406b26aae2f334aa8436947007634fc894003097bda3002fdd9c657a142990ca50703bb89d2f530023b7a15b313ed1f319d602d519d855007602abb87e02adca3250d007dd62aeae195ca12304f000597400480596e2e5a2a007b9a325540304fc17599012c675033d01d02fbee6704064adcfb001325a717a7002cea4548f005094d5b840274aed1ed103f8766f4c70046b65c2170029218963012dcb6d59551b87122e5a81ed977808f736098e4013241f17b7ae4c281ca16667778d78a4af7f275a167ff8c00b7b513dd233d69aa2fd778ed13246d0518a54584dd0a4c834ac0a1c334e9f6f91fba39d33e81952c1e738453bb4d98cef2f7366a77ed53e551ea50c0256465670700a7578c97c0b8ec634a700bb557c31c40044a495a0e3b6cc0703eb25205b3854c3d08ac1d9d4162263d54a3095f5a12ae70634ce3ae8c03d5ee17db84e83a075aee80640f398772e512355fb2046a5bae45f0c84887ec5c0226f7ceea11eaf26147e80bf0530214f25f2515a0420a6acd8b59023d394fef930cafe2d4877003c192307128c9151ce9c27dd1a0fe1b09c66f9e9d70cf9abe612f02b45460d2b089a89e67ee05f6026c511034efade866082a0cd8f000732166f1e7003e3b2869c3bd6d91817b2bd354af0fc0cb172c40ec02ef4ac5a7f00397d76a50016accd53470723e7e157d00b696b294b073eb1f0e4808d06507659095481b07ca032dc4f61270377757e94000167522a480996c47e2640230549420f001e877d9b00044ae02740ffffffffffffffffffffffffffffffffffff7fecf29a23cacf82826e78b330ffcdf716b019f6ffeafc4a19a6308310347c592f0c0eb26d3fc2f5252de9013e46335a53741002184a01d2d8670ec369a82bb041b411d4034007b208a18ac46c1a2bdf73112880f8a32646b79d032ca330c485045d78c79cc5114fac94a0749a767fab6a5a79c6d1c7f07d951840c884113f102e98373427189fc38fc70c67b7da06f9824e6970dd9de32343e845f15e30ef1c01bfa62747bf586d789d39858120d83477779665c38612b5fd313621b7bbdca3d8042c5f01f0e77eed0742a93b1db9d130c9ecd0c32df48df835b3e39e3f0d6cf8e78fb36bca8af61c3d44f4673f06a61eb03b02b8e41e7a3292a7478fe00138be4a2839862e28fac609416ac880d37a93e5706bd9f7ad773671f17c4c00b3362fd6f136ea0c024c34a8b394b00063ca9745c00956e662c7fffffffbffefff315550ece2172a876710b633f5664d819fab326bb902581bfedff5bc18aa92cd47d0245c3e5bba0d831cc61e800adabfd1d4005bb2e1b2710b17e498d47363ab41c6f780b915a26c01e4b28e28e8a7810cac649497d47c247166e687650d12e15b7c5ce0045c431fdb1c38459741d0ce5069cb64015c3edf14f004778d94a3fffff65bc68348d056932f0d7598000f91c00b78d06919e2d359a61103d10ed198043d8690bd1c36021ae19e0d007213683283fb5480250720e4cfc1a00e426d0941c83933f66e6e9322fd87a957de80cdcdd2646066e6e9322ffbba2c0c530bf02fa3ec210441e049dfeb861d2709034b387617576189480550cb182a6842857e618a5d31ccc1d4e208795fd1063def6440242d215aec1479dfe61c13904b19e87923bf6fda04096123384e25eb50a4157eea0f950ae30a6937bf5140af63096a3530696a9cd19bfb68902727dd364a93b21a9e1f3372263cdf081440c22d6deac354403beb91b2ff1d6060efce0c82cfda3c08f9df89072ce15dad2823e77e241f11f3bf120f23e77e241f49a4ab8fbf35db3d363011952e8e9208f9df89081aed9e9b1708f9df8908337fffa8b562c06a519c97d2fb75cbf041b9d9d694244b3bb502300d3d01b9e087f0d9ec126ecc0f9d8d2619e3c5c681942b4e02980e18e06842289376673e078e94ca6845b8f3e30acb05f5e159e208470cb6960a08999581f90efc28133ad61f23ccbd32840dd718d88bdb0fdb3015d26953322ac815230e563299862e10e01d6c13829125990aeaf8de8362add68c8983778a02638c451b3c13b36f81d61d0b41aff8582f242c7e771e249fe6435d8673f7110cc494998fe44818b785c9b47cfeed0181673c5f1f75185cfc5aa5445293ed2f7a07a1ffab6dd67450037fd7e6103b5ca348c4baeb7e6aa7886871a1c36dee909a9a57a4bcb8d672551bc4dd8f0d6a7a2aed763ea356bd9bf3da14e041488a27162e3fcb0aaed30cf64b9a41811d192a5c6c4ae9823ee264582a1b473041c83be9b1991a69a91f427eb68390ee409ada1b340fdf2e01c71ce2e89c73e05e837fb42ee636cf2ab7f10b4b760ce4b2cd3f8a1570ce64df23bc7d039b6f4c91e38467d2e04a3166e39d0686f13c73ebfb5fa4cf08388cf254b984055fac7fb32a21af056e0f6d6387a200e856a7afc8b08ce4febf1f49057f7c00073b6d93303992840b7c2774134ddfd2587ddf8a8062320a907a813944db86f1eb57bf668a32340d2ac605ef68085dbd5f89eeccb98545fcf65846746337041ab12f33a5e7810a3a5182fafbdf21f9e82229c6736e6246600a7e9993a2dda9bb8ad39199c4e1c64d2ea3e850da3966df96d828da6aaa5f5e9696d047e0ffa845263c4db6bd0964d265835232f4fe4e59365a7dbf937ea6004a53dc1c449f408f38148f2d5e2638e29fd8f107eda54464c5e30cb9e6aa12bcd9a9df14959ed229f06e78f55469c03c01fee3a2eb048ed027055418e65d241105846ce0f452e0710601c8f5621e01bb835f0c167692150c2b100926a6e2584bac41b6285aafea79540437276ffbac6b6818a9a5839f2db1c7853840ae9baa5f08183a2b0d35ed09ab20aeb01059602cc03bc052e616f5f6a6b83a2669f866a300eb2909f0cff6ddce264855264d58000e76db266168877ecfe228816a728360cdb9701bc42bc5e8ade89d1068380b2213742342e208fc74970e09aa69056558321bf842900c547eb7772097dcb4ace813dc059687802cc18e5d8ffffffffffffffffffffffffffffffffffffffeba9341f6160d6be0339510d2c45f3def69c162af25509c0d9a2840ce7d283df0306da856636d026a58a116e1b58e57d3e855f67373fc49a175df5862c2167c59e211a74e55b2dec20e73d5ddbcec67eb0f770564a386b4fd00cd00d265cef8cef3c6307f30d4715e18e20bfd234d2dcf28f84ac3d00d5e10213c01911f2902a0032c976c4c0eb339ccc0c693fbfcdc6fff378bafc4122e494500f149f0f5a44825ff129550893659ff5d00eb5fa71d845fcccf934bc20d162db5bc91c412b96844f6ac8cd7f004c2aed621c8e1b390a664bfa08ecfe182adc9ef97e01579b0ce78c0f796111510aaae21625cc247884405b0414a4825900b1fc472049054c677cc1cc92e479030513f677bb842c667f98982100a6563d2bfc26e485ac280566dad1d4682df97aa57f023213271b80b454d8c40a070c4813bb4c99c3a98368c58d98f2f0ac26a72bf592c67cfc670aa0070bb5600ec048603effbc142baf5957c0f3c0a1f45005ab860266c0090bd61913ffffffffffffffffd90c95968bb8676ce151c543efcd67e14486ec35801fd4b3af8fa28ed6dd3592ae17fbbecb717606d9353c0274748b717606d90adb0ebf5eeba6613519d06d05d13cc00e35d971614647596006d1240508caa79fd7d600e0435268bfff46b868a2b8860fc0bb81f01ffaba02fc30fad0a6d7482d40507d4016ecb86c5007f12ea39000f14856fbc3fb92f509f04633e1ddbc0420a5d5a09c207db48918e4b7e21070345959ae10c33b670a8e351b0876dfc15c3edf160011de3652f3f7ffd5a046bb0cbe4dbf65fb4d7aeca10343f810fa9c948c81cb0eab8513063f1c2f03ccbee92fad228d853249a280c05ce51e6c11403f6106a3f420a11a1611c4b11087c04375fe5e24aaad328403801f479d3bb0037640c01f20fc211f16fa03c8791e14015f822b35609441f8e96ca8fed4f796b8779d04842c60645e7e833015751349c0810bbb1b83c6111a0f011f6020fc54d300095eba4a44a1f246649412355e1a396480253090ef7e0000000005600000000005ffffffffb29173d2dfc176a678df96963044fffa2750434d4d28dfe996dd57f2b443a5bfce4e65c1dbe52087a18cdf58d1e8189ed43bd1e9eccffa305f35bc5b28148d94924e8438c5366d3004e62b37270ee3610f23f4a1ceccf6b3aa1bcbd23bd00ddfa94acb0c1f4c6a60402940daa684000c47670e9fffb2916d1a7dd7c180923c35f4a067ad16a4bfa715b54fcf55ce19cc3a615edda0aa3e8c1cb1bd798e0220e157fc5d63724793a2a8d02202400466
def blockCodesOffsets : Nat := 0x4385b870b70de3a1aa2c327985ef5078260c3cc185582f5f0579e09b3c0fbb81f7703c86072b40ce7819cf031da063b40c768189103122062440c48816c101f0a0173bfebc7d43efa87df50fbea1f7d43efa87df50fbea1f7d43efa87df50fbea1f7d43efa87df50fbea1f7d43efa87df50fbe9607cd80f8c35f035bd3ee7a7dcf4fb9e9f73d3ee7a7dcf4fb9e9f73d3ee7a7dcf4fb9e9f73d3ee7a7dcf4fb9e9f73d3ee7a7dcf4fb9e9903d04c79722f264ddb36bb66d76cdaed9b5db36bb66d76cdaed9b5db36bb66d76cdaed9b5db36bb66d76cdaed9b5db36bb66d76cdaed739d9bdbb02975ae8e8231d0463a08c74118e8231d0463a08c74118e8231d0463a08c74118e8231d0463a08c74118e8231d0463a08c73f4ce70b9cc07394446fda6dd99dbb33b759a6e722dc6e1b67d36cfa6d898dad61b4ecb69d96d2aada48db47cb68a36d146da1d9b43b368766cee2d9dc5b33435f896b8e0d71c1ae3835b966b72cd6801ad0035a006b400d6801ad0035a006b400d6801ad0035a006b400d6801ad00356636acc6d48759dc2332cf6659eccb3d9967b32cf6659eccb3d9967b32cf6659eccb3d9967b32cf6659eccb3d9967b32cf6659eccb3d97b7b2f6f657e8c545585a330b466168cc2d1985a330b466168cc2d1985a330b466168cc2d1985a330b466168cc2d1985a330b466168cc204184083044b5e666bb77176ee2eddc5dbb8bb77176ee2eddc5dbb8bb77176ee2eddc5dbb8bb77176ee2eddc5dbb8bb77176ee2eddc5d598bab3173c82d38059456b28ad6515aca2b59456b28ad6515aca2b59456b28ad6515aca2b59456b28ad6515aca2b59456b28ad6515ac7ab58f56b14d15be3ab19156322ac64558c8ab19156322ac64558c8ab19156322ac64558c8ab19156322ac64558c8ab19156322ac64557362ae6c5560ca5ee94759a8eb351d66a3acd4759a8eb351d66a3acd4759a8eb351d66a3acd4759a8eb351d66a3acd4759a8eb351d66a2bf143a9283334d628984353086a610d4bdb4970b52b5d256ba4ad749579d29f9a53f34a7e694dbd29b7a531b4a63694c6d298da531b4a636945cd28b9a4b0a493ba9277524eea49dd4911c91d5d23aba475748eae91d5d23aba475748eae91d5d23aba475748eae91d5d23aba47574847a908f5147aa1dda43bb4877690eed21dda43bb4877690eed21dda43bb4877690eed21dda43bb4877690eed21dda43bb4877690eed21c4f4389e828b1011020220404408088101102022040440808810110202204044080881011020220404408088101102022040440808810045a008b3d48a78418f0831e1063c20c78418f0831e1063c20c78418f0831e1063c20c78418f0831e1063c20c78418f0831e1063c20c77698eed31c995384a870950e12a1c254384a870950e12a1c254384a870950e12a1c254384a870950e12a1c254384a870950e12a1c25437da86fb50d2ae19a993353266a64cd4c99a993353266a64cd4c99a993353266a64cd4c99a993353266a64cd4c99a993353266a64cd4c996f432de85fadcba7e974fd2e9fa5d3f4ba7e974fd2e9fa5d3f4ba7e974fd2e9fa5d3f4ba7e974fd2e9fa5d3f4ba7e974fd2e9fa5d3f4b81a970352acfc52d94a5b294b65296ca52d94a5b294b65296ca52d94a5b294b65296ca52d94a5b294b65296ca52d94a5b294b65296ca522e4a45c9353725a084b410968212d0425a084b410968212d0425a084b410968212d0425a084b410968212d0425a084b410968212d04254f64a9ec8dcc914972292e4525c8a4b914972292e4525c8a4b914972292e4525c8a4b914972292e4525c8a4b914972292e4525c8a4b9132c22658425788254904a920952412a48254904a920952412a48254904a920952412a48254904a920952412a48254904a920952412a481b69036d1eb5c3bd5077aa0ef541dea83bd5077aa0ef541dea83bd5077aa0ef541dea83bd5077aa0ef541dea83bd5077aa0ef541dea83b32c76658d7af19c003380067000ce0019c003380067000ce0019c003380067000ce0019c003380067000ce0019c003380067000ce001977232ee45b768ad7615aec2b5d856bb0ad7615aec2b5d856bb0ad7615aec2b5d856bb0ad7615aec2b5d856bb0ad7615aec2b5d856bb0aae1155c2261c447de08fbc11f7823ef047de08fbc11f7823ef047de08fbc11f7823ef047de08fbc11f7823ef047de08fbc11f7823ef0465c08cb80f4221ca483949072920e5241ca483949072920e5241ca483949072920e5241ca483949072920e5241ca483949072920e5241b4e834d584ec40899e1133c226784428081960f7b41ef683d77078fa0ec141d8283b050760a0ec141d5883ab1075620eac41d5883ab1075620ddd00e7c011310221a04188072580b4100ae401598025c003be00394006f8009d000bc00124000e8001680000
def blockCodesAt (i : Nat) : Nat :=
 if i<736 then
  let a := (blockCodesOffsets >>> (19*i)) % 524288
  let b := (blockCodesOffsets >>> (19*(i+1))) % 524288
  (blockCodesBase >>> a) % 2^(b-a)
 else 0
def blockCoordsBase : Nat := 0x3f9dfcafe47f1ff8efc73f1bf4dfa5fd27e5bf2cf963ca7e51f27f8efc75e33f1978bfc5de2df15f88fc3fe1df0e7ab1d3ae9974bba57d23e8ff477a39d1be4df25f927c5be2cf1638a7c51e27f0ef875c33e1970bf85dc2de15f08f83fc1de0e7837b1bd85ec2b537a93d4969ef4f5a73d38e9c34d7a6ad2de8ef473a37d15e8ab44fa26d11e87f43ba1ce7732018e0c6e624b0e5870c37618b0bd85cc2de0ef073837c15e0ab04f826c12e08f03f81dc0e5852be95e4aee5462a29508a8254029f94f8a7a53a29c94e0a6e526a92d494a49523a91947aa3c51da8e9472a3851ba8d946aa3351928c545ea2e516e8af455a2a50ee873438a1bd0d686942ba15509e84d425a12508e83f41da0e506e7f73f99fbcfae7d53e79f34f967c73df9eecf7263730b9854c266073019804bee5f32f897bcbae5d52e99744b9e5cd2e5971cb865c12df96ecb7253729394949ee4f527993bc9ce4e527193849be4dd26b935499e4cd265931c98a4bf25e92ec9724b723b91cc8de45722a913c89a44b22390fc8764393e117d8bd65e32f115e8ab64011fb0fac7ce3e61cc0e247103851bd0de06ec3721b58da86ce3661b28d906c63621ad8d5c6a634b1a18d0867633719b0ccc66430c14c0a404f427613a09c84dc25b12989484a224f11d88dc46c23311908c445e22e11688ac44622210f887443910dc434212107083041710507a83d01e60ed07643ac1d50ea074839c1cc0e5c3321950c9063831818b0c505a82d01660ad05642ac1550aa054829c14c0a5c2760c705f82ec1520a5051828413a09b045020810208003f01f00f606a03301940c406103001780ba05c02d81680a405102701300970254092045021810a04101c80e006a0330194050025011808804201900c005c02a0130094023008003801b004001800b00240060028006000
def blockCoordsOffsets : Nat := 0xa7b53d694d3878f9c28119a5652ab94548d63730e286dc30413305182540da04501b807001c000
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

def blockStart (g : ℕ) : ℕ := (#[0,194,281,283,285,286,288,289,291,292,294,295,296,297,298,299,300,301,302,365,367,368,369,370,371,372,373,411,412,413,414,415,432] : Array ℕ)[g]?.getD 432

def blockRows (g : ℕ) : List (ℤ × Row) :=
  (Data.cert.extract (blockStart g) (blockStart (g+1))).toList

end Sparse128Rain

namespace Sparse128Rain
def rowMaskTab : Nat := 0xc10001020001fbdd03f78207ef040fde081fbc103f78207e3108fc0e11f81c23f00047e0008f9c811f39003e72007ce400f80801f01003e02007c0400f80801f01003e02007c0400f80801f00023b7ba0708000e10001c2000384000708000d9a811a31922b3a04560008a96ad552d442a5204543108810001020001b39083605106c0004d01001a02002e77405cee80b9dd0173ba02e77405ca400b94801729002e50405ca080b94101728202e02005c0400b80801701002e02005c0400b80801701002e02005c0400b80801701002e02005c0400b80801620002c4000588000b10001620002c4000588000b10001620002c4000588000b10001620002802004ca610994841329002652004ca400994801329002602004c0400980801301002602004c0400980801301002602004c0400980801301002602004c0020810000f00041e00082c624058c480b18901631202c624058c480b18901631202c621058c400b18801631002c620058c400b18801631002c604058c080b00801601002c0200580400b00801601002c0200580400b00801601002c0200580400b00801601002c0200580400b00801601002c0200580400b00801601002c0200580400b00801601002c0200580400b00801601002c0200580400b00801601002c0200580400b00801601002c0200580400b00801601002c0200580400b00801601002c0200580400b00801601002c0200580400b00801601002c001050c420a188414310028620050c400a1880142000284000508000a1000142000284000508000a1000142000284000508000a1000142000284000508000a1000142000284000508000a1000142000284000508000a1000140100280200500400a0080140100280200500400a0080140100204000408000810000e03081c0010319000632000c0400180800301000602000c0200180400300800601000c0200180010300020600040c0008108c1021000031ba00637400c6810184420308800611000c2200184400308800611000c2200184400308800611000c2200184400308000610000c2000184000308000610000c2000184000308000610000c2000184000308000610000c2000184000308000610000c2000184000308000610000c2000184000308000610000c2000184000308000610000c2000184000308000610000c2000184000308000610000c2000184000308000610000c2000184000308000601080c0200180400300800601000c0200180400300800601000c0200180400300800601000c0200180400300800601000c0200180400300800601000c0200180400300800601000c0200180400300800601000c0200180400300800601000c0200180400300800601000c0200180400300800601000c0200180400300800600080c001011000021000041000082000104000208000410000802001000002000002120004240008400010800021000040400080000100000200000310000390000720000e40001c80002d590029a200520000a4000148000290000520000a40000c4000188000310000620000c4000188000310000620000c40001880003100002040003200003a0000740000e80000c200009000012000024000034000034000068000038000068000030000020000040000080000100000200000400000800001000002000004000008000010000020000040000080000100000200000400000800001
def rowMask (j : ℕ) := packedEntry rowMaskTab j 23
end Sparse128Rain

namespace Sparse128Rain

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

end Sparse128Rain

namespace Sparse128Rain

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

end Sparse128Rain

namespace Sparse128Rain
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem blocks_supported (g : ℕ) (hg : g<32) : admissible rowMask (blockStart g) (blockRows g) := by
 apply quickAdm_sound
 interval_cases g <;> decide +kernel

lemma rows_filtered (g s : ℕ) (hg : g<32) : inShape s (sourceStates (slimRows rowMask s (blockStart g) (blockRows g))) =
  inShape s (sourceStates (blockRows g)) := inShape_slim rowMask s (blockStart g) _ (blocks_supported g hg)
end Sparse128Rain

namespace Sparse128Rain.Radix
open Sparse128Rain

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

end Sparse128Rain.Radix

namespace Sparse128Rain.Radix
open Sparse128Rain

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

end Sparse128Rain.Radix

namespace Sparse128Rain.Radix
open Sparse128Rain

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

end Sparse128Rain.Radix

namespace Sparse128Rain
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
end Sparse128Rain

namespace Sparse128Rain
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

end Sparse128Rain

namespace Sparse128Rain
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
end Sparse128Rain

namespace Sparse128Rain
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
end Sparse128Rain

namespace Sparse128Rain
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

end Sparse128Rain

namespace Sparse128Rain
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
end Sparse128Rain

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

namespace Sparse128Rain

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

end Sparse128Rain

namespace Sparse128Rain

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

end Sparse128Rain

namespace Sparse128Rain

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
    (hd : 6/25 ≤ density w adj ∧ density w adj ≤ 1253/5000) :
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
  · change 0 ≤ ((1253:ℚ)/5000)*h0 + (-((1:ℚ)/9)*t 0 1 + (-((1:ℚ)/9)*t 0 2 +
      (-((1:ℚ)/9)*t 1 0 + (-((1:ℚ)/9)*t 1 2 + (-((1:ℚ)/9)*t 2 0 + (-((1:ℚ)/9)*t 2 1 + 0))))))
    nlinarith only [hsum,bound']

end Sparse128Rain

namespace Sparse128Rain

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

end Sparse128Rain

namespace Sparse128Rain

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

theorem union_valid (w : V → ℚ) (hw : ∀ v, 0 ≤ w v) (color : V → Fin 3)
    (adj : V → V → Prop) (hs : ∀ a b, adj a b → adj b a) (r : Pattern)
    (hg : r.mask < 2 ^ nbits r.colors.length) (hm : colorMask r.colors < 2^nbits r.colors.length)
    (i j : Fin r.colors.length) (hu : ∀ a b, E_vertex w (fun v => χ (adj v a ∨ adj v b)) ≤ 1/2) :
    0 ≤ termsEval (X w color adj) (terms (.union2 r i.val j.val)) := by
  change 0 ≤ termsEval _ (uterms ..)
  rw [uterms_value w color adj hs r _ hg hm i j]
  exact named_nonneg w hw _ fun σ a => mul_nonneg (χ_nonneg _) (mul_nonneg (by norm_num)
    (sub_nonneg.mpr (hu (a j) (a i))))

end Sparse128Rain

namespace Sparse128Rain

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

end Sparse128Rain

-- Reused finite rational rounding argument from the merged Left to Solve reduction:
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos128.erdos_128.R1.H2.R2.H2.R2.lean
-- The rounding proof is existing project work, not new mathematics in this submission.



namespace Sparse128Rain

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

theorem distinct_to_all [Nontrivial V] (G : SimpleGraph V) (h : ∀ x y : V, x ≠ y →
    2*(G.neighborSet x ∪ G.neighborSet y).ncard < Fintype.card V) :
    ∀ x y : V, E_vertex uniformW (fun v => χ (G.Adj v x ∨ G.Adj v y)) ≤ 1/2 := by
  intro x y
  have cap (u v : V) : 2*(G.neighborSet u ∪ G.neighborSet v).ncard ≤ Fintype.card V := by
    by_cases huv : u=v
    · subst v; obtain ⟨z,hz⟩ := exists_ne u
      rw [Set.union_self]
      have hle : (G.neighborSet u).ncard ≤ (G.neighborSet u ∪ G.neighborSet z).ncard :=
        Set.ncard_le_ncard Set.subset_union_left
      have := h u z hz.symm; omega
    · exact (h u v huv).le
  rw [union_measure]
  have hp : (0:ℚ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hp).mpr
  have hq : (2:ℚ) * (G.neighborSet x ∪ G.neighborSet y).ncard ≤ Fintype.card V := by
    exact_mod_cast cap x y
  linarith

end Sparse128Rain

namespace Sparse128Rain

open SparseHalfSample SparseHalfGraph Finset

variable {V : Type} [Fintype V]

end Sparse128Rain


namespace Sparse128Rain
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

theorem triMark_eq (r : Pattern) (ks : List (Fin r.colors.length)) :
    triMark r (ks.map Fin.val) = markMask r.mask r.colors.length ks := by
  induction ks with
  | nil => rfl
  | cons i ks ih => simp only [List.map_cons,triMark,markMask,ih]

theorem tgroup_value (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (hs : ∀ a b, adj a b → adj b a) (r : Pattern) (mask : ℕ)
    (hg : r.mask < 2 ^ nbits r.colors.length) (hm : mask < 2^nbits r.colors.length)
    (ks : List (Fin r.colors.length)) (z : ℚ) :
    termsEval (X w color adj) (tgroup r mask (ks.map Fin.val) z) = named w
      (fun σ a => (χ (obsP color adj r mask σ a) *
        (3* E_vertex w (fun v => χ (∀ i ∈ ks, adj v (a i))))) * z) := by
  rw [named_const,←marked_sum w color adj hs r mask hg hm ks]
  simp only [tgroup,colors3,List.map_cons,List.map_nil,termsEval,atom,triMark_eq,Fin.sum_univ_three,List.sum_cons,List.sum_nil]
  ring

theorem E_union3 (w : V → ℚ) (P Q R : V → Prop) :
    E_vertex w (fun v => χ (P v ∨ Q v ∨ R v)) =
      E_vertex w (fun v => χ (P v)) + E_vertex w (fun v => χ (Q v)) +
      E_vertex w (fun v => χ (R v)) - E_vertex w (fun v => χ (P v ∧ Q v)) -
      E_vertex w (fun v => χ (P v ∧ R v)) - E_vertex w (fun v => χ (Q v ∧ R v)) +
      E_vertex w (fun v => χ (P v ∧ Q v ∧ R v)) := by
  classical
  unfold E_vertex
  repeat' first | rw [← Finset.sum_add_distrib] | rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hp : P v <;> by_cases hq : Q v <;> by_cases hr : R v <;> simp [χ,hp,hq,hr]

theorem trterms_value (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (hs : ∀ a b, adj a b → adj b a) (r : Pattern) (mask : ℕ)
    (hg : r.mask < 2 ^ nbits r.colors.length) (hm : mask < 2^nbits r.colors.length)
    (i j k : Fin r.colors.length) :
    termsEval (X w color adj) (trterms r mask i.val j.val k.val) =
      named w (fun σ a => χ (obsP color adj r mask σ a) *
        (3*(1/2 - E_vertex w (fun v => χ (adj v (a i) ∨ adj v (a j) ∨ adj v (a k)))))) := by
  simp only [trterms,eval_append]
  have e := tgroup_value w color adj hs r mask hg hm
  have e0 := e [i] (-1)
  have e1 := e [j] (-1)
  have e2 := e [k] (-1)
  have e3 := e [i,j] 1
  have e4 := e [i,k] 1
  have e5 := e [j,k] 1
  have e6 := e [i,j,k] (-1)
  simp only [List.map_cons,List.map_nil] at e0 e1 e2 e3 e4 e5 e6
  rw [show termsEval (X w color adj) [atom (3/2) r mask] = I (X w color adj) r mask*(3/2) by
        simp [termsEval,atom,mul_comm], I_eq_named,←named_const,
      e0,e1,e2,e3,e4,e5,e6]
  repeat' rw [←named_add]
  congr 1; funext σ a
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq,forall_eq_or_imp]
  rw [E_union3]
  ring

theorem triple_valid (w : V → ℚ) (hw : ∀ v, 0≤w v) (color : V → Fin 3)
    (adj : V → V → Prop) (hs : ∀ a b, adj a b → adj b a) (r : Pattern)
    (hg : r.mask < 2 ^ nbits r.colors.length) (hm : colorMask r.colors < 2^nbits r.colors.length)
    (i j k : Fin r.colors.length) (hij : mixedGuard r i.val j.val=true)
    (hik : mixedGuard r i.val k.val=true) (hjk : mixedGuard r j.val k.val=true)
    (hu : ∀ a b c, color a ≠ color b → color a ≠ color c → color b ≠ color c →
      ¬adj a b → ¬adj a c → ¬adj b c →
      E_vertex w (fun v => χ (adj v a ∨ adj v b ∨ adj v c)) ≤ 1/2) :
    0 ≤ termsEval (X w color adj) (trterms r (colorMask r.colors) i.val j.val k.val) := by
  rw [trterms_value w color adj hs r _ hg hm i j k]
  apply named_nonneg w hw
  intro σ a
  by_cases ho : obsP color adj r (colorMask r.colors) σ a
  · have hh := mixed_obs color adj hs r i j hij σ a ho
    have hh' := mixed_obs color adj hs r i k hik σ a ho
    have hh'' := mixed_obs color adj hs r j k hjk σ a ho
    exact mul_nonneg (χ_nonneg _) (mul_nonneg (by norm_num)
      (sub_nonneg.mpr (hu _ _ _ hh.1 hh'.1 hh''.1 hh.2 hh'.2 hh''.2)))
  · simp [χ,ho]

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

theorem uniform_triple_cap [Nonempty V] (color : V → Fin 3) (G : SimpleGraph V)
    (hu : ∀ a b c, color a ≠ color b → color a ≠ color c → color b ≠ color c →
       ¬G.Adj a b → ¬G.Adj a c → ¬G.Adj b c →
       2*(G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < Fintype.card V)
    (a b c : V) (hab : color a ≠ color b) (hac : color a ≠ color c) (hbc : color b ≠ color c)
    (nab : ¬G.Adj a b) (nac : ¬G.Adj a c) (nbc : ¬G.Adj b c) :
    E_vertex uniformW (fun v => χ (G.Adj v a ∨ G.Adj v b ∨ G.Adj v c)) ≤ 1/2 := by
  rw [uniform_pred]
  have hset : {v | G.Adj v a ∨ G.Adj v b ∨ G.Adj v c} =
      G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c := by
    ext v;simp only [Set.mem_ofPred,Set.mem_union,SimpleGraph.mem_neighborSet,G.adj_comm a v,G.adj_comm b v,G.adj_comm c v,or_assoc]
  rw [hset]
  apply (div_le_iff₀ (by exact_mod_cast Fintype.card_pos : (0:ℚ)<Fintype.card V)).mpr
  have hh : 2*((G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard:ℚ) < Fintype.card V := by
    exact_mod_cast hu a b c hab hac hbc nab nac nbc
  linarith


end Sparse128Rain

namespace Sparse128Rain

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
  densityRange : 6/25 ≤ density w G.Adj ∧ density w G.Adj ≤ 1253/5000
  unionBound : ∀ a b, color a ≠ color b → ¬G.Adj a b → E_vertex w (fun v => χ (G.Adj v b ∨ G.Adj v a)) ≤ 1/2
  tripleBound : ∀ a b c, color a ≠ color b → color a ≠ color c → color b ≠ color c →
    ¬G.Adj a b → ¬G.Adj a c → ¬G.Adj b c →
    E_vertex w (fun v => χ (G.Adj v a ∨ G.Adj v b ∨ G.Adj v c)) ≤ 1/2

/-- Reduction to the weighted row-positivity and checked finite certificate. -/
def NumericSound (cert : List (ℤ × Row)) : Prop :=
  ∀ (V : Type) [Fintype V] [Inhabited V] (w : V → ℚ) (color : V → Fin 3) (G : SimpleGraph V),
  (∀ u v z, G.Adj u v → G.Adj u z → G.Adj v z → False) → Context w color G →
    intEval (X w color G.Adj) (capped cert)<0

theorem finish_H2 (cert : List (ℤ × Row)) (hv : NumericSound cert)
    (rows : ∀ (V : Type) [Fintype V] [Inhabited V] (w : V → ℚ) (color : V → Fin 3) (G : SimpleGraph V),
      Context w color G → ∀ r∈cert, 0 ≤ (r.1:ℚ)*termsEval (X w color G.Adj) (terms r.2)) :
    OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1_H3_R1.H1 := by
  intro V _ G color n e N P p hcf hproper _ hn12 hedlo hedhi _ _ hp21 hp10 hpmax hpmin _ _ _ _ _ hunion _ _ _ _ hrain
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
  have hhi : density uniformW G.Adj ≤ 1253/5000 := by
    rw [uniform_edge_density];apply (div_le_iff₀ (sq_pos_of_pos hpos)).mpr
    have hh : 10000*(G.edgeSet.ncard:ℚ) < 1253*(Fintype.card V:ℚ)^2 := by exact_mod_cast hedhi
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
    uniform_pair_cap color G hunion,uniform_triple_cap color G hrain⟩
  have neg := hv V uniformW color G htri ctx
  have nn := capped_nonneg (X uniformW color G.Adj) cert (fun t => induced_nonneg _ hw _ _ _ _)
    (rows V uniformW color G ctx)
  exact (not_lt_of_ge nn) neg

end Sparse128Rain

namespace Sparse128Rain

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
theorem block_verdict : verdict totalE = true := by decide +kernel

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

end Sparse128Rain

namespace Sparse128Rain.Radix
open Sparse128Rain

theorem record_bounded {sid : ℕ} (r : Record) (h : bounded sid r) :
    ∀ q∈recordGhost r, q.1<2^nDigits sid := by
  cases r with
  | failed | zero => simp [recordGhost]
  | datum m k bs => exact ghost_bounded _ _ h

end Sparse128Rain.Radix

namespace Sparse128Rain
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

end Sparse128Rain

namespace Sparse128Rain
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
end Sparse128Rain

namespace Sparse128Rain.Radix
open Sparse128Rain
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

end Sparse128Rain.Radix

namespace Sparse128Rain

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

end Sparse128Rain

namespace Sparse128Rain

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

end Sparse128Rain

namespace Sparse128Rain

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

end Sparse128Rain

namespace Sparse128Rain

def hGuardB : Row → Bool
  | .harmonic r B k T => decide (hChecks r B k T)
  | _ => true

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem hGuards : Data.cert.toList.all (fun s => hGuardB s.2) = true := by decide +kernel

theorem hCertCheck {z : ℤ} {r : Pattern} {B : Fin 3} {k : ℕ} {T : ℚ}
    (h : (z,Row.harmonic r B k T) ∈ Data.cert.toList) : hChecks r B k T := by
  exact of_decide_eq_true (List.all_eq_true.mp hGuards _ h)

end Sparse128Rain

namespace Sparse128Rain

def rootFits (r : Pattern) := decide (r.mask<2^nbits r.colors.length ∧ colorMask r.colors<2^nbits r.colors.length)

def lightChecks (entry : ℤ × Row) : Bool :=
  let z := entry.1
  match entry.2 with
  | .addMarg r => rootFits r
  | .mass r _ _ | .density r _ => decide (0≤ z) && rootFits r
  | .union2 r i j => (decide (0≤ z) && rootFits r && decide (i<r.colors.length ∧ j<r.colors.length)) && mixedGuard r i j
  | .triple r i j k => (decide (0≤ z) && rootFits r && decide (i<r.colors.length ∧ j<r.colors.length ∧ k<r.colors.length)) &&
    (mixedGuard r i j && mixedGuard r i k && mixedGuard r j k)
  | _ => decide (0≤ z)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem lightGuards : Data.cert.toList.all lightChecks = true := by decide +kernel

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
  | triple r i j k =>
    simp only [lightChecks,Bool.and_eq_true,rootFits,decide_eq_true_eq] at hh
    rcases hh with ⟨⟨⟨hz,hg,hm⟩,hi,hj,hk⟩,⟨hij,hik⟩,hjk⟩
    exact mul_nonneg (by exact_mod_cast hz) (triple_valid w ctx.nonneg color G.Adj (fun _ _ => G.adj_symm)
      r hg hm ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩ hij hik hjk ctx.tripleBound)
  | harmonic r B k T =>
    exact mul_nonneg (by exact_mod_cast (of_decide_eq_true hh : 0≤ z)) (harmonic_valid w ctx.nonneg ctx.massOne
      color G ctx.proper ctx.heavy r B k T (hCertCheck hmem))
  | host r =>
    exact mul_nonneg (by exact_mod_cast (of_decide_eq_true hh : 0≤ z)) (host_pos w ctx.nonneg color G.Adj r)
  | profile r p u =>
    exact mul_nonneg (by exact_mod_cast (of_decide_eq_true hh : 0≤ z)) (profiles _ _ _ _ hmem)
  | square r f u =>
    exact mul_nonneg (by exact_mod_cast (of_decide_eq_true hh : 0≤ z)) (squares _ _ _ _ hmem)

end Sparse128Rain

namespace Sparse128Rain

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

end Sparse128Rain

namespace Sparse128Rain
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

end Sparse128Rain

namespace Sparse128Rain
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

end Sparse128Rain

namespace Sparse128Rain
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

end Sparse128Rain

namespace Sparse128Rain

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

end Sparse128Rain

namespace Sparse128Rain

open SparseHalfSample SparseHalfGraph

variable {V : Type} [Fintype V]

theorem subKernel_symm (w : V → ℚ) (G : SimpleGraph V) (c : ℚ) (f g : V → ℚ) :
    Q (fun u v => w u*w v*(χ (G.Adj u v)-c)) f g = Q (fun u v => w u*w v*(χ (G.Adj u v)-c)) g f := by
  apply Q_symm
  intro u v
  rw [G.adj_comm u v,mul_comm (w u) (w v)]

theorem profile_graph_test (w : V → ℚ) (hnorm : ∑ v, w v=1) (G : SimpleGraph V)
    (hn : ∀ f : V → ℚ, (∀ v, 0 ≤ f v ∧ f v ≤ 1) → 1 ≤ 2*L w f → 1/25 < Q (K w G.Adj) f f)
    (hρ : density w G.Adj ≤ 1253/5000) (q : V → ℚ) (hq : ∀ v, 0≤ q v ∧ q v≤ 1) (R : ℚ) (hR : 0<R) :
    0 ≤ E w (fun x : Fin 2 → V =>
      4*q (x 0)*q (x 1) * (χ (G.Adj (x 0) (x 1)) - 4/25) +
      ((1253/5000:ℚ)-4/25)/R * (2*q (x 0)-1-R) * (2*q (x 1)-1-R)) := by
  let s : V → ℚ := fun v => 2*q v-1
  let B := Q (fun u v => w u*w v*(χ (G.Adj u v)-(4:ℚ)/25))
  have hL : L w 1 = 1 := by simpa [L] using hnorm
  have hh (f : V → ℚ) (hf : ∀ v, 0≤ f v ∧ f v≤ 1) (hm : L w f=1/2) : 0 < B f f := by
    change 0 < Q _ _ _
    rw [Q_center,hm]
    have h := hn f hf (by rw [hm]; norm_num)
    change 1/25 < Q (fun u v => w u*w v*χ (G.Adj u v)) f f at h
    linarith
  have hB : B 1 1 ≤ 1253/5000-4/25 := by
    change Q _ _ _ ≤ _
    rw [Q_center, hL]
    rw [ordered_density_eq] at hρ
    change Q (K w G.Adj) 1 1 - 4/25*1*1 ≤ _
    linarith
  have h := SparseHalfProfile.profile _ B hL (subKernel_symm w G _) hh s
    (fun v => ⟨by dsimp [s]; linarith [(hq v).1], by dsimp [s]; linarith [(hq v).2]⟩)
    (1253/5000-4/25) R hR (by norm_num) hB
  let Z : V → ℚ := fun v => 2*q v-1-R
  have hLZ : L w Z = L w s-R := by
    change (∑ v, w v * (s v-R)) = (∑ v, w v*s v)-R
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hnorm,one_mul]
  have eZ : (∑ u, ∑ v, w u*w v*(((1253/5000:ℚ)-4/25)/R*Z u*Z v)) =
      ((1253/5000:ℚ)-4/25)/R * (L w Z)^2 := by
    change _ = _*(∑ v, w v*Z v)^2
    rw [pow_two]
    simp only [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    ring
  have eqn : E w (fun x : Fin 2 → V =>
      4*q (x 0)*q (x 1)*(χ (G.Adj (x 0) (x 1))-4/25) +
      ((1253/5000:ℚ)-4/25)/R*Z (x 0)*Z (x 1)) =
      B (1+s) (1+s)+ ((1253/5000:ℚ)-4/25)/R *(L w s-R)^2 := by
    rw [E_pair w (fun u v => 4*q u*q v*(χ (G.Adj u v)-4/25)+((1253/5000:ℚ)-4/25)/R*Z u*Z v)]
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [eZ,hLZ]
    congr 1
    change _ = ∑ u, ∑ v, w u*w v*(χ (G.Adj u v)-4/25)*(1+s u)*(1+s v)
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    dsimp [s]; ring
  exact eqn.symm ▸ h

end Sparse128Rain

namespace Sparse128Rain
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

end Sparse128Rain

namespace Sparse128Rain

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

end Sparse128Rain

namespace Sparse128Rain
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

end Sparse128Rain

namespace Sparse128Rain
open SparseHalfSample SparseHalfGraph
variable {V : Type} [Inhabited V] [Fintype V]

def pConst (R x y : ℚ) : ℚ := -4*(4/25)*x*y + ((1253/5000)-(4/25))/R*(2*x-1-R)*(2*y-1-R)
def pVal (R x y e : ℚ) : ℚ := 4*x*y*(e-4/25) + ((1253/5000)-(4/25))/R*(2*x-1-R)*(2*y-1-R)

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

end Sparse128Rain

namespace Sparse128Rain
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
    (hd : density w G.Adj ≤ 1253/5000) (r : Pattern) (tab : List Probe) (R : ℚ) (hR : 0<R)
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

end Sparse128Rain

namespace Sparse128Rain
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
    (hd : density w G.Adj ≤ 1253/5000) (r : Pattern) (tab : List Probe) (R : ℚ)
    (h : guardedProf (.profile r tab R)=true) :
    0 ≤ termsEval (X w color G.Adj) (terms (.profile r tab R)) := by
  simp only [guardedProf,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  exact profile_valid w hw hw1 color G hc hfree heavy hd r tab R h.1.1.1 h.1.1.2 h.1.2 h.2
end Sparse128Rain

namespace Sparse128Rain

set_option maxRecDepth 10000 in
theorem mem_cert_guard (pred : Row → Bool)
    (guard : ∀ i : ℕ, i<432 → pred (Data.cert[i]!).2 = true)
    (z : ℤ) (r : Row) (h : (z,r) ∈ Data.cert.toList) : pred r = true := by
  obtain ⟨i,hi,he⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp h)
  have hc : Data.cert.size = 432 := rfl
  have hh := guard i (hc ▸ hi)
  simp only [getElem!_pos Data.cert i hi,he] at hh
  exact hh

theorem h2_from_numeric (numeric : NumericSound Data.cert.toList)
    (Gs : ∀ i : ℕ, i<432 → guardedSq (Data.cert[i]!).2 = true)
    (Gp : ∀ i : ℕ, i<432 → guardedProf (Data.cert[i]!).2 = true) :
    OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1_H3_R1.H1 := by
  apply finish_H2 Data.cert.toList numeric
  intro V _ _ w color G ctx
  apply all_rows w color G ctx
  · intro z r tab rad hmem
    exact profile_of_guard w ctx.nonneg ctx.massOne color G ctx.proper ctx.triangle ctx.heavy ctx.densityRange.2
      r tab rad (mem_cert_guard guardedProf Gp z _ hmem)
  · intro z r f u hmem
    exact square_of_guard w ctx.nonneg color G.Adj (fun _ _ => G.adj_symm) ctx.unionBound
      r f u (mem_cert_guard guardedSq Gs z _ hmem)

end Sparse128Rain

namespace Sparse128Rain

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

end Sparse128Rain

namespace Sparse128Rain

end Sparse128Rain

namespace Sparse128Rain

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
theorem completeSq : (Data.cert.all fun j => linearSq j.2) = true := by decide +kernel

theorem squareGuardAt (i : ℕ) (h : i < Data.cert.size) : guardedSq (Data.cert[i]).2=true := by
  apply linearSq_sound
  exact Array.all_eq_true.mp completeSq i h

end Sparse128Rain

namespace Sparse128Rain

set_option maxRecDepth 10000 in
theorem h2_numeric_profile (numeric : NumericSound Data.cert.toList)
    (Gp : ∀ i : ℕ, i < 432 → guardedProf (Data.cert[i]!).2 = true) :
    OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1_H3_R1.H1 := by
  apply h2_from_numeric numeric _ Gp
  intro i hi
  have hh : i < Data.cert.size := (show Data.cert.size = 432 by decide +kernel) ▸ hi
  simpa only [getElem!_pos Data.cert i hh] using squareGuardAt i hh

end Sparse128Rain

namespace Sparse128Rain
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prof21 : guardedProf (Data.cert[21]!).2=true := by decide +kernel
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
  · exact prof21
  · rfl
  · rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pblock1 : ((List.range 24).all fun j => guardedProf (Data.cert[24+j]!).2)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pblock2 : ((List.range 24).all fun j => guardedProf (Data.cert[48+j]!).2)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pblock3 : ((List.range 24).all fun j => guardedProf (Data.cert[72+j]!).2)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pblock4 : ((List.range 24).all fun j => guardedProf (Data.cert[96+j]!).2)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pblock5 : ((List.range 24).all fun j => guardedProf (Data.cert[120+j]!).2)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pblock6 : ((List.range 24).all fun j => guardedProf (Data.cert[144+j]!).2)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pblock7 : ((List.range 24).all fun j => guardedProf (Data.cert[168+j]!).2)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pblock8 : ((List.range 24).all fun j => guardedProf (Data.cert[192+j]!).2)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pblock9 : ((List.range 24).all fun j => guardedProf (Data.cert[216+j]!).2)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pblock10 : ((List.range 24).all fun j => guardedProf (Data.cert[240+j]!).2)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prof279 : guardedProf (Data.cert[279]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prof280 : guardedProf (Data.cert[280]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prof281 : guardedProf (Data.cert[281]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prof282 : guardedProf (Data.cert[282]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prof283 : guardedProf (Data.cert[283]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prof284 : guardedProf (Data.cert[284]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prof285 : guardedProf (Data.cert[285]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prof286 : guardedProf (Data.cert[286]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prof287 : guardedProf (Data.cert[287]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pblock11 : ((List.range 24).all fun j => guardedProf (Data.cert[264+j]!).2)=true := by 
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
  · exact prof279
  · exact prof280
  · exact prof281
  · exact prof282
  · exact prof283
  · exact prof284
  · exact prof285
  · exact prof286
  · exact prof287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prof288 : guardedProf (Data.cert[288]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prof289 : guardedProf (Data.cert[289]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prof290 : guardedProf (Data.cert[290]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prof291 : guardedProf (Data.cert[291]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prof292 : guardedProf (Data.cert[292]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prof293 : guardedProf (Data.cert[293]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prof294 : guardedProf (Data.cert[294]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prof295 : guardedProf (Data.cert[295]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prof296 : guardedProf (Data.cert[296]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prof297 : guardedProf (Data.cert[297]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prof298 : guardedProf (Data.cert[298]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prof299 : guardedProf (Data.cert[299]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prof300 : guardedProf (Data.cert[300]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pblock12 : ((List.range 24).all fun j => guardedProf (Data.cert[288+j]!).2)=true := by 
  apply List.all_eq_true.mpr;intro j hj;have h := List.mem_range.mp hj
  interval_cases j
  · exact prof288
  · exact prof289
  · exact prof290
  · exact prof291
  · exact prof292
  · exact prof293
  · exact prof294
  · exact prof295
  · exact prof296
  · exact prof297
  · exact prof298
  · exact prof299
  · exact prof300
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
theorem pblock13 : ((List.range 24).all fun j => guardedProf (Data.cert[312+j]!).2)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pblock14 : ((List.range 24).all fun j => guardedProf (Data.cert[336+j]!).2)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prof364 : guardedProf (Data.cert[364]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prof365 : guardedProf (Data.cert[365]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prof366 : guardedProf (Data.cert[366]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prof367 : guardedProf (Data.cert[367]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prof368 : guardedProf (Data.cert[368]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prof369 : guardedProf (Data.cert[369]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prof370 : guardedProf (Data.cert[370]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prof371 : guardedProf (Data.cert[371]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pblock15 : ((List.range 24).all fun j => guardedProf (Data.cert[360+j]!).2)=true := by 
  apply List.all_eq_true.mpr;intro j hj;have h := List.mem_range.mp hj
  interval_cases j
  · rfl
  · rfl
  · rfl
  · rfl
  · exact prof364
  · exact prof365
  · exact prof366
  · exact prof367
  · exact prof368
  · exact prof369
  · exact prof370
  · exact prof371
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
theorem pblock16 : ((List.range 24).all fun j => guardedProf (Data.cert[384+j]!).2)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prof409 : guardedProf (Data.cert[409]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prof410 : guardedProf (Data.cert[410]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prof411 : guardedProf (Data.cert[411]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prof412 : guardedProf (Data.cert[412]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prof413 : guardedProf (Data.cert[413]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prof414 : guardedProf (Data.cert[414]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pblock17 : ((List.range 24).all fun j => guardedProf (Data.cert[408+j]!).2)=true := by 
  apply List.all_eq_true.mpr;intro j hj;have h := List.mem_range.mp hj
  interval_cases j
  · rfl
  · exact prof409
  · exact prof410
  · exact prof411
  · exact prof412
  · exact prof413
  · exact prof414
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
theorem profData_valid (i : Nat) (hi:i<432) : guardedProf (Data.cert[i]!).2=true := by
  have h : ∀ k : Fin 18, ((List.range 24).all fun j => guardedProf (Data.cert[24*k.val+j]!).2)=true := by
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
    · exact pblock17
  let k : Fin 18 := ⟨i/24,by omega⟩
  have hh := List.all_eq_true.mp (h k) (i%24) (List.mem_range.mpr (by omega))
  have idx : 24*k.val+i%24=i := by dsimp [k];omega
  simpa only [idx] using hh
end Sparse128Rain
namespace Sparse128Rain.Radix
open Sparse128Rain

def PacketProof := {p : ℕ×ℕ // PieceSound p.1 p.2}

def Covers (l : List PacketProof) := ∀ g : Fin 32, ∀s : Fin 23,
  (filteredBlock g.val s.val).isEmpty=true ∨ (g.val,s.val)∈l.map Subtype.val

theorem exact_H2_of_cover (l : List PacketProof) (h : Covers l) :
    OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1_H3_R1.H1 := by
  apply h2_numeric_profile _ profData_valid
  apply numeric_of_pieces
  intro g hg s hs
  rcases h ⟨g,hg⟩ ⟨s,hs⟩ with hv | hm
  · exact vacuous_piece g s hg hs hv
  · obtain ⟨⟨⟨i,j⟩,hp⟩,_,he⟩:=List.mem_map.mp hm
    change (i,j)=(g,s) at he
    cases he
    exact @hp

end Sparse128Rain.Radix

namespace Sparse128Rain.Radix
open Sparse128Rain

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

end Sparse128Rain.Radix

namespace Sparse128Rain.Radix
open Sparse128Rain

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

end Sparse128Rain.Radix

namespace Sparse128Rain.Radix
open Sparse128Rain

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
  -4*(4/25)*u*v + ((1253/5000)-(4/25))/R*(2*u-1-R)*(2*v-1-R)

def profileRound (M : ℤ) (u v R : ℚ) :=
  if R.num>0 then
    let A:=2*u.num*R.den - (u.den:ℤ)*(R.den+R.num)
    let B:=2*v.num*R.den - (v.den:ℤ)*(R.den+R.num)
    quotientUp (M*(-3200*u.num*v.num*R.num*R.den + 453*A*B))
      (5000*u.den*v.den*R.num.toNat*R.den)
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

end Sparse128Rain.Radix

namespace Sparse128Rain.Radix
open Sparse128Rain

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

end Sparse128Rain.Radix

namespace Sparse128Rain.Radix
open Sparse128Rain
def relocWords : Nat := 0x7800e001a0030005800a001200200038006000a0010001800200020000007800e001a0030005800a001200200038006000a0010001800200020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f801e003a007000d801a0032006000b8016002a0050009801200220040007800e001a0030005800a001200200038006000a0010001800200020000007800e001a0030005800a001200200038006000a0010001800200020000007800e001a0030005800a001200200038006000a0010001800200020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038006000a00100018002000200000038006000a00100018002000200000038006000a00100018002000200000038006000a0010001800200020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b8036006a00d00198032006200c00138026004a009001180220042008000b8016002a00500098012002200400038006000a00100018002000200000038006000a00100018002000200000038006000a00100018002000200000038006000a00100018002000200000038006000a0010001800200020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f003c007400e001b0034006400c0017002c005400a001300240044008000f001c0034006000b001400240040007000c00140020003000400040000007000c00140020003000400040000007000c00140020003000400040000007000c00140020003000400040000007000c00140020003000400040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000998132026204c00918122024204800898112022204400818102020204000198032006200c0011802200420080009801200220040001800200020000001800200020000001800200020000001800200020000001800200020000001800200020000001800200020000001800200020000001800200020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005b00b4016402c005300a40144028004b00940124024004300840104020001b0034006400c001300240044008000b001400240040003000400040000003000400040000003000400040000003000400040000003000400040000003000400040000003000400040000003000400040000003000400040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c00f001d0038006c00d00190030005c00b00150028004c00900110020003c007000d0018002c00500090010001c00300050008000c00100010000000c00100010000000c00100010000000c00100010000000c00100010000000c00100010000000c00100010000000c00100010000000c00100010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049009001040200009001000040000049009001040200009001000040000049009001040200009001000040000049009001040200009001000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005400a00110020001400200010000005400a00110020001400200010000005400a00110020001400200010000005400a00110020001400200010000000400000010000000400000010000000400000010000000400000010000000400000010000000400000010000000400000010000000400000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e00180028004000600080008000000e00180028004000600080008000000e00180028004000600080008000000e00180028004000600080008000000200000008000000200000008000000200000008000000200000008000000200000008000000200000008000000200000008000000200000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000100000004000000100000004000000100000004000000100000004000000100000004000000100000004000000100000004000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000020000000800000020000000800000020000000800000020000000800000020000000800000020000000800000020000000800000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000008000000200000008000000200000008000000200000008000000200000008000000200000008000000200000008000000200000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
end Sparse128Rain.Radix

namespace Sparse128Rain.Radix
open Sparse128Rain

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

end Sparse128Rain.Radix

namespace Sparse128Rain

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

end Sparse128Rain

namespace Sparse128Rain.Radix
open Sparse128Rain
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

end Sparse128Rain.Radix

namespace Sparse128Rain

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

end Sparse128Rain

namespace Sparse128Rain

def directStart (s : ℕ) := field (packedEntry shapeTemplates s 74) 13 13
def directSlots (s : ℕ) := 2^(field (packedEntry shapeTemplates s 74) 9 4)
def directLayout (s : ℕ) : Bool :=
  decide (denseShape (directStart s)=s ∧ directStart s + directSlots s ≤ 7997) &&
  (List.range 23).all (fun k => decide (directStart k ≤ directStart s ∨
    directStart s + directSlots s ≤ directStart k))

set_option maxHeartbeats 0 in
theorem layout_checked : (List.range 23).all directLayout = true := by decide +kernel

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

end Sparse128Rain

namespace Sparse128Rain.Radix
open Sparse128Rain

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

end Sparse128Rain.Radix

namespace Sparse128Rain.Radix
open Sparse128Rain

end Sparse128Rain.Radix

namespace Sparse128Rain.Radix
open Sparse128Rain

abbrev Tile := ℕ × List ℕ

def factor (t : Tile) : ℤ := shiftProd 1 t.2 <<< (64*t.1)

end Sparse128Rain.Radix

namespace Sparse128Rain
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
end Sparse128Rain

namespace Sparse128Rain.Radix
open Sparse128Rain

def rec2 (C : List (ℤ × Row)) (s : ℕ) : List Record :=
 (C.flatMap fun p=>fastEmit2 (emitRecord s) (10*p.1) p.2).filterMap id

theorem rec2_eq (C : List (ℤ × Row)) (s : ℕ) : rec2 C s = rawRecords C s := by
  simp only [rec2,fastEmit2_eq,←fastRecords_eq,fastRecords]

end Sparse128Rain.Radix

namespace Sparse128Rain.Radix
open Sparse128Rain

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

end Sparse128Rain.Radix

namespace Sparse128Rain
def hopWords : Nat := 0x41326223534363144434542444344400312242133323330021122200110000004434542444344414342434142414143131516444544464344434542444144422422254325444542444344414243434425142425261526442544454144434541333236413443444133424342434242433414351333343543341245434442444233332422333234423233244233434343351425233433333335142523343334400211254004434440034243414241414213131412131216421213144243414341222223212122254122212341224242422413242224132422231222222312234001100001323134400110034002414141131113123332333112111211111112400002222131323230000121200000014003122421333233300211222001100000809080a0809080b0809080a0809081409090a0a09090b0b09090a0a09091444080a080a080b080b080a080a082408340a0a0a0a0b0b0b0b0a0a0a0a144434540809080b0809080b080908340809082409090b0b09090b0b0909245409092444080b080b080b080b08230844083408340b0b0b0b0b0b0b0b33514252334333440809080a080908440809080a0809081409090a0a0909216409090a0a09091434080a080a08120854080a080a082408240a0a0a0a224132420a0a0a0a22312234080908000809084408090834080908140909113109092333090911210909112408000822081308230800081208000814003122421333233300211222001100000044345424443444143424341424141431315164445444643444345424441444224222543254445424443444142434344251424252615264425444541444345413332364134434441334243424342424334143513333435433412454344424442333324223332344232332442334343433514252334333333351425233433344002112540044344400342434142414142131314121312164212131442434143412222232121222541222123412242424224132422241324222312222223122340011000013231344001100340024141411311131233323331121112111111124000022221313232300001212000000140031224213332333002112220011000000433343233323233455546343533353244445533443434334544444445444531434245335433333244434443434344314243434242424331444344424342424214543533343234335354565355523433155556531434353445555654465446324452453455533433445345545553453141434532443243334344454344424441233354323333333226545552253334325352555252545333445455534545553121235433543453324442463343433432424354535244543243424442434343422433333334333433145455531553353223535452243454322453535224535552243333322433343314531553455315322223545242245433444344534443444002313432533232311551163354523330000455325333523345444442553435315251515154535232435244435454543141425342535353314241444143424241133233323232333213521453545234311331153232323332135446521452343112511332535353311351135252525451111141125353533243424342435243400132323131313230000234313331323121225352513353312342555121235330000152315252523002400001545252300002525151515351414242414142524003323331323131321213143233313331222123312232323223122352231223300110033002313131121112111251123000012120000151300211222001100000809080908090809080a080b080a080b0809080908090809080a080c080a080d0809080908090809080a080b080a080b0809080908090809080a080c080a08000a0a0b0b0a0a0b0b0a0a0b0b0a0a0b0b0a0a0c0c0a0a0d0d0a0a0c0c0a0a0d0d0a0a0b0b0a0a0b0b0a0a0b0b0a0a0b0b0a0a0c0c0a0a21330a0a0c0c0a0a21210809080908090809080c080c080d080d0809080908090809080c080c080d080d0809080908090809080c080c081208230809080908090809080c080c081208120c0c0c0c0d0d0d0d0c0c0c0c0d0d0d0d0c0c0c0c0d0d0d0d0c0c0c0c0d0d0d0d0c0c0c0c224333330c0c0c0c313131430c0c0c0c222222330c0c0c0c223122220809080908090809080a080b080a080b0809080908090809080a0800080a08130809080908090809080a080b080a080b0809080908090809080a0800080a08000a0a0b0b0a0a0b0b0a0a0b0b0a0a0b0b0a0a11330a0a23230a0a21210a0a23330a0a0b0b0a0a0b0b0a0a0b0b0a0a0b0b0a0a11110a0a11230a0a11210a0a1111080908090809080908000823081308130809080908090809081208120812082308090809080908090800080008000813080908090809080908000812080008000033233313231313212131432333133312221233122323232231222222312233001100330023131311211121111111230000121200000013002112220011000009090909090909090b0b0b0b0b0b0b0b09090909090909090d0d0d0d0d0d0d0d09090909090909090b0b0b0b0b0b0b0b090909090909090913332333132313130b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b3333434333333333333343433333333309090909090909090d0d0d0d0d0d0d0d09090909090909090d0d0d0d0d0d0d0d09090909090909092333233323232323090909090909090923332333232323230d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d334333333343333343433343434333433343333333433333334333333343333309090909090909090b0b0b0b0b0b0b0b0909090909090909132313131323131309090909090909090b0b0b0b0b0b0b0b090909090909090913231313132313130b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b233323332323232333333333233323330b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b233323332323232323332333232323230909090909090909131323231313131309090909090909092323232313132323090909090909090913132323131313130909090909090909131323231313131313332333132313133333334323331333234323331323232333433333133323331333233313231313233323432323132313332333132313131333233313231313080a080c080a0800080a080c080a0821080a080c080a0812080a080c080a0822080a080c080a0800080a080c080a0811080a080c080a0800080a080c080a08000a0a0c0c0a0a21210a0a0c0c0a0a21210a0a0c0c0a0a31310a0a0c0c0a0a31310a0a0c0c0a0a21210a0a0c0c0a0a21210a0a0c0c0a0a21210a0a0c0c0a0a2121080c080c08120812080c080c08220822080c080c08120812080c080c08220822080c080c08120812080c080c08120812080c080c08120812080c080c081208120c0c0c0c223122220c0c0c0c313131310c0c0c0c222222220c0c0c0c223122220c0c0c0c223122220c0c0c0c313131310c0c0c0c222222220c0c0c0c22312222080a0800080a0800080a0811080a0811080a0800080a0800080a0800080a0800080a0800080a0800080a0811080a0811080a0800080a0800080a0800080a08000a0a11210a0a11110a0a21210a0a21210a0a11210a0a11110a0a21210a0a21210a0a11110a0a11110a0a11210a0a11110a0a11110a0a11110a0a11210a0a111108000812080008000800081208000800081208120812081208120812081208120800080008000800080008000800080008000812080008000800081208000800002112220011000021213131212121211222122212121212223122222231222200110000001100001121112111111111000012120000000000211222001100000033233313231313212131432333133312221233122323232231222222312233001100330023131311211121111111230000121200000013002112220011000021334343333333332121314321332133314331433133434331313131313131432133214321333333212121212121213321333143213321332121313121212121123323332323232322223333223323331222123312122323222222222222223312122333122323231222233312122323121212121212122312221222121212122243333333433333313131433143334322222233224333332231222222312233224333332243333331313143313131432222223322222233223122222231222200231313132313131111112323231323000000131323131300110000132313130011000000231313111111111111112300000000000000130011000000110000113323332323232321212133233323331133113323232323212121212133233311111133112323231121112111111123111111111123112311211121111111110013232313131313000023231313131312121223121323231212121212122323000000230013131300000000000013130000121200000013000012120000000000332333132313132121314323331333122212331223232322312222223122330011003300231313112111211111112300001212000000130021122200110000080a080a080c080e080a080a080c0815090b090b090c090e090b090b090c0935080a080a080d080f080a080a080d0825090b090b090d090f090b090b090d0925090a090a090d090e090a090a090d0946090b090b090d090e090b090b090d0945090a090a090d090f090a090a090d0935090b090b090d090f090b090b090d0935080b080b080c080f080b080b080c0836090b090b090c090f090b090b090c0935080b080b080d080f080b080b080d0825090b090b090d090f090b090b090d0925090b090b090d090f090b090b090d0936090b090b090d090f090b090b090d0946090b090b090d090f090b090b090d0936090b090b090d090f090b090b090d0913080a080a080c080e080a080a080c08250c0c0e0e0c0c0e0e0c0c15450c0c3525080a080a080d080f080a080a080d08250d0d0f0f0d0d0f0f0d0d25350d0d25350a0a0a0a0d0d0e0e0a0a0a0a0d0d15350d0d0e0e0d0d0e0e0d0d35460d0d45450a0a0a0a0d0d0f0f0a0a0a0a0d0d25350d0d0f0f0d0d0f0f0d0d44350d0d4545080c080f080c080f080c0825080c08250c0c0f0f0c0c0f0f0c0c25550c0c3635080d080f080d080f080d0835080d08250d0d0f0f0d0d0f0f0d0d34550d0d25350d0d0f0f0d0d0f0f0d0d15460d0d36460d0d0f0f0d0d0f0f0d0d23460d0d36350d0d0f0f0d0d0f0f0d0d13460d0d36360d0d0f0f0d0d0f0f0d0d34440d0d3435080a080a080c080e080a080a080c0815090b090b090c090e090b090b090c0915080a080a08250835080a080a08250815090b090b09350945090b090b09350925090a090a090e090e090a090a09250925090b090b090e090e090b090b09350945090a090a09450956090a090a09350935090b090b09340945090b090b09350935080b080b080c0835080b080b080c0815090b090b090c0945090b090b090c0935080b080b08350845080b080b08460825090b090b09240945090b090b09350925090b090b09130956090b090b09460936090b090b09230956090b090b09460946090b090b09130956090b090b09460925090b090b09240934090b090b09240925080a080a080c080e080a080a080c08150c0c0e0e0c0c0e0e0c0c15250c0c1525080a080a08250835080a080a08250815144535353535354525252535253525150a0a0a0a0e0e0e0e0a0a0a0a242515250e0e0e0e0e0e0e0e34452525352515350a0a0a0a243535350a0a0a0a2525152534443445445545553455454535453535080c0814080c0835080c0825080c08150c0c24450c0c35350c0c15250c0c1525081408350825083508250825082508152434244534454555243535453545352513332446232523351313152536251515234533453535353523451525352515251323353513133535252525252525151524443434343434552424244524453535080a080a080c080e080a080a080c08360b0b0b0b0c0c0e0e0b0b0b0b0c0c2545080a080a080f080f080a080a083508350b0b0b0b0f0f0f0f0b0b0b0b263525350a0a0a0a0e0e0e0e0a0a0a0a263626360b0b0b0b0e0e0e0e0b0b0b0b463536560a0a0a0a0f0f0f0f0a0a0a0a364625460b0b0b0b0f0f0f0f0b0b0b0b34352546080b080b080c080f080b080b080c08360b0b0b0b0c0c0f0f0b0b0b0b0c0c3646080b080b080f080f080b080b084608360b0b0b0b0f0f0f0f0b0b0b0b243525250b0b0b0b0f0f0f0f0b0b0b0b364636460b0b0b0b0f0f0f0f0b0b0b0b334636560b0b0b0b0f0f0f0f0b0b0b0b234636460b0b0b0b0f0f0f0f0b0b0b0b23332346080a080a080c080e080a080a080c08350c0c0e0e0c0c0e0e0c0c25360c0c3535080a080a080f080f080a080a082508350f0f0f0f0f0f0f0f44553535453525450a0a0a0a0e0e0e0e0a0a0a0a362526460e0e0e0e0e0e0e0e26362636352526350a0a0a0a0f0f0f0f0a0a0a0a362525460f0f0f0f0f0f0f0f4444444644454545080c080f080c080f080c0836080c08460c0c0f0f0c0c0f0f0c0c25360c0c3635080f080f080f080f08130835082508250f0f0f0f0f0f0f0f34343435453525350f0f0f0f0f0f0f0f33463636464636560f0f0f0f0f0f0f0f33333336333536560f0f0f0f0f0f0f0f23233636234636460f0f0f0f0f0f0f0f3333333344443345080a080a080c080e080a080a080c08250b0b0b0b0c0c0e0e0b0b0b0b0c0c1525080a080a08350846080a080a082508250b0b0b0b344545450b0b0b0b353525350a0a0a0a0e0e0e0e0a0a0a0a263615360b0b0b0b0e0e0e0e0b0b0b0b263515360a0a0a0a253626460a0a0a0a252515250b0b0b0b343434560b0b0b0b34353535080b080b080c0846080b080b080c08360b0b0b0b0c0c12450b0b0b0b0c0c1525080b080b08350846080b080b084608250b0b0b0b242424450b0b0b0b353525250b0b0b0b234636460b0b0b0b364636460b0b0b0b334633460b0b0b0b334636560b0b0b0b232323460b0b0b0b234625460b0b0b0b232323230b0b0b0b34233435080a080a080c080e080a080a080c08250c0c0e0e0c0c0e0e0c0c34250c0c3535080a080a08240835080a080a08250825243424353445354524453535253525250a0a0a0a0e0e0e0e0a0a0a0a242515360e0e0e0e0e0e0e0e34343436343535350a0a0a0a242424460a0a0a0a2425252524342426344524452434353524352525080c0824080c0835080c0825080c08250c0c34450c0c34350c0c34250c0c1535082408350824083508240825082508252434243534452445242435353545352524463636344636562446364624463646333333463445333533333336342515352423243624232446242435252424152534443434444434443444343434443435080a080a080c080e080a080a080c0826090c090e090c090e090c0935090c0935080a080a080d0845080a080a080d0825090d0924090d0945090d0935090d0925090a090a090d090e090a090a090d0926090d090e090d090e090d0946090d0956090a090a090d0956090a090a090d0946090d0934090d0945090d0935090d0935080c0816080c0826080c0816080c0826090c0936090c0945090c0926090c0946080d0826080d0836080d0835080d0836090d0924090d0945090d0935090d0936090d0946090d0936090d0926090d0936090d0923090d0936090d0926090d0946090d0913090d0936090d0926090d0936090d0913090d0923090d0913090d0936080a080a080c080e080a080a080c08250c0c0e0e0c0c0e0e0c0c15450c0c2625080a080a080d0835080a080a080d08250d0d34550d0d45450d0d25350d0d25350a0a0a0a0d0d0e0e0a0a0a0a0d0d26360d0d0e0e0d0d0e0e0d0d15460d0d26250a0a0a0a0d0d11350a0a0a0a0d0d25250d0d44550d0d44450d0d44350d0d2545080c0826080c0835080c0816080c08360c0c16450c0c26350c0c16160c0c2625080d0826080d0835080d0835080d08360d0d34340d0d34550d0d34550d0d36350d0d23560d0d36560d0d26260d0d26460d0d23230d0d23450d0d23260d0d26460d0d13130d0d13360d0d26260d0d26360d0d23340d0d23340d0d23230d0d2335080a080a080c080e080a080a080c0815090c090e090c090e090c0925090c0915080a080a08250835080a080a0836081509240945093509450935093509350925090a090a090e090e090a090a09360926090e090e090e090e0900092509350915090a090a09250956090a090a0936091509340945093409450934093509350935080c0816080c0826080c0825080c0826090c0916090c0945090c0925090c0926082608350826082608160825083608150924092409240945092409450946092509130946093609360926094609360936092309230936093609230926093609460913091309130936091309350936093609130924091309130913092409130925080a080a080c080e080a080a080c08150c0c0e0e0c0c0e0e0c0c24450c0c1525080a080a08140835080a080a08250815142414352435354514252535253525150a0a0a0a0e0e0e0e0a0a0a0a142515150e0e0e0e0e0e0e0e24242425352515250a0a0a0a141414350a0a0a0a2525151514443445243524551414254525352515080c0814080c0835080c0825080c08260c0c24240c0c24450c0c24450c0c2625081408140814083508140835083608151424141424352445141425351635251514241414363636562626264626463636232423242335233523232323362526251313141413131313131325252636151524342424343434342424242424342425080a080a080c080e080a080a080c08260c0c0e0e0c0c0e0e0c0c11360c0c2636080a080a08000846080a080a08360826002212361135114500002535263525250a0a0a0a0e0e0e0e0a0a0a0a263626360e0e0e0e0e0e0e0e22362626363626460a0a0a0a123626360a0a0a0a2636263634362626443626463436263626362636080c0836080c0826080c0816080c08260c0c11460c0c26460c0c16160c0c1636080008360826082608160836082608262434242426262646161616361636262600362626262626361616162616261616233333462336364623462636363626361323233613363646132626362636262613332323232323461313133613362626080a080a080c080e080a080a080c08360c0c0e0e0c0c0e0e0c0c11360c0c2625080a080a08110846080a080a08360836115522554545454511551135453525350a0a0a0a0e0e0e0e0a0a0a0a223626460e0e0e0e0e0e0e0e22222226222526460a0a0a0a223622360a0a0a0a2236264622222236445522452222222644352245080c0811080c0826080c0816080c08360c0c11110c0c11350c0c11160c0c1636081108110826082608110816082608361134113411451145111111112635163511222236112626361136162626261626112222361125113611221126262616361122233611261136131326362626262623333333232323332333233323232336080a080a080c080e080a080a080c08260c0c0e0e0c0c0e0e0c0c00360c0c2626080a080a08000846080a080a08360815001245450000454535353535353525250a0a0a0a0e0e0e0e0a0a0a0a123626360e0e0e0e0e0e0e0e12122626123626360a0a0a0a121212360a0a0a0a1236153612121226121212363412453534122535080c0800080c0826080c0816080c08260c0c00000c0c00260c0c16160c0c1626080008000800082608000825082608260000242400000000000035351626252500121226002626360016162616261616003312262336124600001626163616160012122600001236000015261626162613232323131323231313132313131326080a080a080c080e080a080a080c08000c0c0e0e0c0c0e0e0c0c24340c0c2425080a080a08140824080a080a08140815143424242424244514141435143525250a0a0a0a0e0e0e0e0a0a0a0a122212360e0e0e0e0e0e0e0e22222222343422350a0a0a0a121212120a0a0a0a2412242524342424343424342434242424342425080c0800080c0811080c0800080c08260c0c11240c0c11240c0c11110c0c11250800081408000800080008140800081514241414242424241414141414241415002212121111113600000026002616161122222211111122112211221111112600121212000012120000001200000016002212121124112200001412001100000000312242133323330021122200110000003323331323131321213143233313331222123312232323223122222231223300110033002313131121112111111123000012120000001300211222001100000809080a0809081309090a0a09091333080a080a082308230a0a0a0a2231223308090833080908130909112109091123080008120800081300211222001100000033233313231313212131432333133312221233122323232231222222312233001100330023131311211121111111230000121200000013002112220011000008090809080a080b08090809080a08000a0a0b0b0a0a0b0b0a0a23330a0a23230809080908130823080908090813081313332323232323331313132313231313090909090b0b0b0b09090909122212120b0b0b0b0b0b0b0b22222222333322220909090912121212090909092312231223332323333323332333232323332323080a0800080a0811080a0800080a08000a0a11230a0a11230a0a11110a0a1111080008130800080008000813080008001323131323232323131313131323131300221212111111220000001200110000112222221111112211221122111111110012121200001212000000120000000000221212112311220000131200110000000021122200110000002212121123112200001312001100000809081209091122080008120011000000221212111111220000001200110000000011000008121112001300000000000000
def hopShapes : Nat := 0x1caf00e4700723443118018aad8935102b220150f00a66c0533061d95406c900363c01a1a00d8a202840014180090a20182000408002000000000000
def genWords : Nat := 0x222d688000000000000445911000000000000088b1b20000000000001116348000000000000222c689000000034210445911000000008462088b1b2000000010c481116348000000021900a22c689000032107654445ad100000cea8462088b1b200001d590c48111634800003b229900a22c689000832107654485ad100010cea8462088b1b200021d590c48111634800043b229900a22c68900085274163044d8ec6000a870ec42088b5a200021d884150d1164440003c3229890222c6900008675342014458d121350ec420a8688b22202a5e1914c481116348054c33a9a100a22c689b732a61098544859610632a41096f4c8ab1ab262e951d8c48113634d3b2a5d4c1908222d688ab98675410324458d917512ec8a460288b1a2400000000000110244400000000000022046c80000000000004408d200000000000008811a24000000008c4110236400000000189022046900000000032014408d12000000420a86881222000000114c48110234800000029a100a204689000006210543480911000000c8a62408811a400000194d080510234480002a3b1890224469a0000675410324408d900000ec8a46028811a2400000000000110036400000000000022006900000000000004400d120000000002408801a40000000000805100344800000001890224069a0000000010324400d900000000046028801a240000001040c9200364000000021180a20068900000000000044001200000000000008800224000000000005100044800000000100a400090000000000012450011400000000024089002240000000000011000048000000000002240009
def triWords : Nat := 0x188b18a258848ac222360520b1182569242c250559448b0120d62822b215119602a8831446412b012918501a8028c40192340a5190498c05446418a22129180518800d344055a000e88
end Sparse128Rain

namespace Sparse128Rain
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
theorem hopNibs_verified : (List.range 65).all hopGoodNib = true := by decide +kernel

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

end Sparse128Rain

namespace Sparse128Rain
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
end Sparse128Rain

namespace Sparse128Rain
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
theorem geoH0 : hopGeometry 0=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH0_0 : hopTile 0 0=true := by decide +kernel
theorem allHops0 : hopGeometry 0=true ∧ ∀ j<directSlots 0, hopCheck 0 j=true := by
  refine ⟨geoH0,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH0_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem geoH1 : hopGeometry 1=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH1_0 : hopTile 1 0=true := by decide +kernel
theorem allHops1 : hopGeometry 1=true ∧ ∀ j<directSlots 1, hopCheck 1 j=true := by
  refine ⟨geoH1,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH1_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem geoH2 : hopGeometry 2=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH2_0 : hopTile 2 0=true := by decide +kernel
theorem allHops2 : hopGeometry 2=true ∧ ∀ j<directSlots 2, hopCheck 2 j=true := by
  refine ⟨geoH2,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH2_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem geoH3 : hopGeometry 3=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH3_0 : hopTile 3 0=true := by decide +kernel
theorem allHops3 : hopGeometry 3=true ∧ ∀ j<directSlots 3, hopCheck 3 j=true := by
  refine ⟨geoH3,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH3_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem geoH4 : hopGeometry 4=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH4_0 : hopTile 4 0=true := by decide +kernel
theorem allHops4 : hopGeometry 4=true ∧ ∀ j<directSlots 4, hopCheck 4 j=true := by
  refine ⟨geoH4,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH4_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem geoH5 : hopGeometry 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH5_0 : hopTile 5 0=true := by decide +kernel
theorem allHops5 : hopGeometry 5=true ∧ ∀ j<directSlots 5, hopCheck 5 j=true := by
  refine ⟨geoH5,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH5_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem geoH6 : hopGeometry 6=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH6_0 : hopTile 6 0=true := by decide +kernel
theorem allHops6 : hopGeometry 6=true ∧ ∀ j<directSlots 6, hopCheck 6 j=true := by
  refine ⟨geoH6,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH6_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem geoH7 : hopGeometry 7=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH7_0 : hopTile 7 0=true := by decide +kernel
theorem allHops7 : hopGeometry 7=true ∧ ∀ j<directSlots 7, hopCheck 7 j=true := by
  refine ⟨geoH7,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH7_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem geoH8 : hopGeometry 8=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH8_0 : hopTile 8 0=true := by decide +kernel
theorem allHops8 : hopGeometry 8=true ∧ ∀ j<directSlots 8, hopCheck 8 j=true := by
  refine ⟨geoH8,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH8_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem geoH9 : hopGeometry 9=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH9_0 : hopTile 9 0=true := by decide +kernel
theorem allHops9 : hopGeometry 9=true ∧ ∀ j<directSlots 9, hopCheck 9 j=true := by
  refine ⟨geoH9,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH9_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem geoH10 : hopGeometry 10=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH10_0 : hopTile 10 0=true := by decide +kernel
theorem allHops10 : hopGeometry 10=true ∧ ∀ j<directSlots 10, hopCheck 10 j=true := by
  refine ⟨geoH10,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH10_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem geoH11 : hopGeometry 11=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH11_0 : hopTile 11 0=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH11_1 : hopTile 11 1=true := by decide +kernel
theorem allHops11 : hopGeometry 11=true ∧ ∀ j<directSlots 11, hopCheck 11 j=true := by
  refine ⟨geoH11,fromHopTiles (N:=2) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH11_0
  · exact tileH11_1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem geoH12 : hopGeometry 12=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH12_0 : hopTile 12 0=true := by decide +kernel
theorem allHops12 : hopGeometry 12=true ∧ ∀ j<directSlots 12, hopCheck 12 j=true := by
  refine ⟨geoH12,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH12_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem geoH13 : hopGeometry 13=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH13_0 : hopTile 13 0=true := by decide +kernel
theorem allHops13 : hopGeometry 13=true ∧ ∀ j<directSlots 13, hopCheck 13 j=true := by
  refine ⟨geoH13,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH13_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem geoH14 : hopGeometry 14=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH14_0 : hopTile 14 0=true := by decide +kernel
theorem allHops14 : hopGeometry 14=true ∧ ∀ j<directSlots 14, hopCheck 14 j=true := by
  refine ⟨geoH14,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH14_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem geoH15 : hopGeometry 15=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH15_0 : hopTile 15 0=true := by decide +kernel
theorem allHops15 : hopGeometry 15=true ∧ ∀ j<directSlots 15, hopCheck 15 j=true := by
  refine ⟨geoH15,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH15_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem geoH16 : hopGeometry 16=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_0 : hopTile 16 0=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_1 : hopTile 16 1=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_2 : hopTile 16 2=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_3 : hopTile 16 3=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_4 : hopTile 16 4=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_5 : hopTile 16 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_6 : hopTile 16 6=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_7 : hopTile 16 7=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_8 : hopTile 16 8=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_9 : hopTile 16 9=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_10 : hopTile 16 10=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_11 : hopTile 16 11=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_12 : hopTile 16 12=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_13 : hopTile 16 13=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_14 : hopTile 16 14=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_15 : hopTile 16 15=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_16 : hopTile 16 16=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_17 : hopTile 16 17=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_18 : hopTile 16 18=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_19 : hopTile 16 19=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_20 : hopTile 16 20=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_21 : hopTile 16 21=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_22 : hopTile 16 22=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_23 : hopTile 16 23=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_24 : hopTile 16 24=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_25 : hopTile 16 25=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_26 : hopTile 16 26=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_27 : hopTile 16 27=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_28 : hopTile 16 28=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_29 : hopTile 16 29=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_30 : hopTile 16 30=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_31 : hopTile 16 31=true := by decide +kernel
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
theorem geoH17 : hopGeometry 17=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH17_0 : hopTile 17 0=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH17_1 : hopTile 17 1=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH17_2 : hopTile 17 2=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH17_3 : hopTile 17 3=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH17_4 : hopTile 17 4=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH17_5 : hopTile 17 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH17_6 : hopTile 17 6=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH17_7 : hopTile 17 7=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH17_8 : hopTile 17 8=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH17_9 : hopTile 17 9=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH17_10 : hopTile 17 10=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH17_11 : hopTile 17 11=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH17_12 : hopTile 17 12=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH17_13 : hopTile 17 13=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH17_14 : hopTile 17 14=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH17_15 : hopTile 17 15=true := by decide +kernel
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
theorem geoH18 : hopGeometry 18=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH18_0 : hopTile 18 0=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH18_1 : hopTile 18 1=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH18_2 : hopTile 18 2=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH18_3 : hopTile 18 3=true := by decide +kernel
theorem allHops18 : hopGeometry 18=true ∧ ∀ j<directSlots 18, hopCheck 18 j=true := by
  refine ⟨geoH18,fromHopTiles (N:=4) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH18_0
  · exact tileH18_1
  · exact tileH18_2
  · exact tileH18_3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem geoH19 : hopGeometry 19=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH19_0 : hopTile 19 0=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH19_1 : hopTile 19 1=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH19_2 : hopTile 19 2=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH19_3 : hopTile 19 3=true := by decide +kernel
theorem allHops19 : hopGeometry 19=true ∧ ∀ j<directSlots 19, hopCheck 19 j=true := by
  refine ⟨geoH19,fromHopTiles (N:=4) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH19_0
  · exact tileH19_1
  · exact tileH19_2
  · exact tileH19_3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem geoH20 : hopGeometry 20=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH20_0 : hopTile 20 0=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH20_1 : hopTile 20 1=true := by decide +kernel
theorem allHops20 : hopGeometry 20=true ∧ ∀ j<directSlots 20, hopCheck 20 j=true := by
  refine ⟨geoH20,fromHopTiles (N:=2) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH20_0
  · exact tileH20_1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem geoH21 : hopGeometry 21=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH21_0 : hopTile 21 0=true := by decide +kernel
theorem allHops21 : hopGeometry 21=true ∧ ∀ j<directSlots 21, hopCheck 21 j=true := by
  refine ⟨geoH21,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH21_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem geoH22 : hopGeometry 22=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH22_0 : hopTile 22 0=true := by decide +kernel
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

end Sparse128Rain

namespace Sparse128Rain.Radix
open Sparse128Rain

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

theorem routeOk_sound (g s : ℕ) (hg : g<32) (hs : s<23) (hok : routeOk g s=true) :
    PieceSound g s := by
 intro V _ w c adj hp ht
 simp only [routeOk,rec2_eq,Bool.and_eq_true,decide_eq_true_eq] at hok
 obtain ⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,he⟩:=hok
 let rs:=rawRecords (filteredBlock g s) s
 let e:=rs.flatMap recordGhost
 have hm : mass e < radixHalf := by change mass (rs.flatMap _) < _; simpa only [foldBound_eq] using h1
 have hc : code radixBase (routed (directFn s) e) = code radixBase (outList (blockE g s)) := by
   rw [←code_out,←he,foldCode_eq,binEval_routed _ _ _ hm (raw_all_bound _ _)]
 have hsem := val_eq_of_code_eq (fun j => X w c adj (decodeDense j))
      ((mass_routed _ _).trans_lt hm) h3 hc
 rw [←val_out _ _ h2,←hsem,val_routed,←filteredInputs g s hg,←raw_all_val w c adj hp _ s h0]
 unfold linVal
 apply congrArg List.sum
 apply List.map_congr_left
 intro p hp'
 exact congrArg (((p.2:ℚ)* ·)) (directFn_val w c adj hp ht s p.1 hs (raw_all_bound _ _ p hp')).symm

end Sparse128Rain.Radix

namespace Sparse128Rain.Radix
open Sparse128Rain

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

end Sparse128Rain.Radix

namespace Sparse128Rain
open Radix

end Sparse128Rain

namespace Sparse128Rain.Radix
open Sparse128Rain
end Sparse128Rain.Radix

/- # Exact graph certificate assembly for the existing H2 statement

Each packet is independently derived from the typed rows and compared in the Lean kernel against its signed endpoint. The 12-by-23 cover accounts for every row and every feasible colour multiplicity; empty blocks use the structurally proved zero relation. -/
namespace Sparse128Rain.Radix
open Sparse128Rain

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
  routePiece 1 2 (by decide) (by decide +kernel),
  routePiece 1 7 (by decide) (by decide +kernel),
  routePiece 1 8 (by decide) (by decide +kernel),
  routePiece 1 9 (by decide) (by decide +kernel),
  routePiece 1 11 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack4 : List PacketProof := [
  routePiece 1 12 (by decide) (by decide +kernel),
  routePiece 1 13 (by decide) (by decide +kernel),
  routePiece 1 16 (by decide) (by decide +kernel),
  routePiece 1 17 (by decide) (by decide +kernel),
  routePiece 1 18 (by decide) (by decide +kernel),
  routePiece 1 19 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack5 : List PacketProof := [
  routePiece 2 7 (by decide) (by decide +kernel),
  routePiece 2 16 (by decide) (by decide +kernel),
  routePiece 2 17 (by decide) (by decide +kernel),
  routePiece 2 19 (by decide) (by decide +kernel),
  routePiece 3 7 (by decide) (by decide +kernel),
  routePiece 3 16 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack6 : List PacketProof := [
  routePiece 3 17 (by decide) (by decide +kernel),
  routePiece 3 19 (by decide) (by decide +kernel),
  routePiece 4 7 (by decide) (by decide +kernel),
  routePiece 4 16 (by decide) (by decide +kernel),
  routePiece 4 17 (by decide) (by decide +kernel),
  routePiece 4 19 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack7 : List PacketProof := [
  routePiece 5 7 (by decide) (by decide +kernel),
  routePiece 5 16 (by decide) (by decide +kernel),
  routePiece 5 17 (by decide) (by decide +kernel),
  routePiece 5 19 (by decide) (by decide +kernel),
  routePiece 6 7 (by decide) (by decide +kernel),
  routePiece 6 16 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack8 : List PacketProof := [
  routePiece 6 17 (by decide) (by decide +kernel),
  routePiece 6 19 (by decide) (by decide +kernel),
  routePiece 7 7 (by decide) (by decide +kernel),
  routePiece 7 16 (by decide) (by decide +kernel),
  routePiece 7 17 (by decide) (by decide +kernel),
  routePiece 7 19 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack9 : List PacketProof := [
  routePiece 8 7 (by decide) (by decide +kernel),
  routePiece 8 16 (by decide) (by decide +kernel),
  routePiece 8 17 (by decide) (by decide +kernel),
  routePiece 8 19 (by decide) (by decide +kernel),
  routePiece 9 7 (by decide) (by decide +kernel),
  routePiece 9 16 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack10 : List PacketProof := [
  routePiece 9 17 (by decide) (by decide +kernel),
  routePiece 9 19 (by decide) (by decide +kernel),
  routePiece 10 7 (by decide) (by decide +kernel),
  routePiece 10 16 (by decide) (by decide +kernel),
  routePiece 10 17 (by decide) (by decide +kernel),
  routePiece 10 19 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack11 : List PacketProof := [
  routePiece 11 7 (by decide) (by decide +kernel),
  routePiece 11 16 (by decide) (by decide +kernel),
  routePiece 11 17 (by decide) (by decide +kernel),
  routePiece 11 19 (by decide) (by decide +kernel),
  routePiece 12 7 (by decide) (by decide +kernel),
  routePiece 12 16 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack12 : List PacketProof := [
  routePiece 12 17 (by decide) (by decide +kernel),
  routePiece 12 19 (by decide) (by decide +kernel),
  routePiece 13 7 (by decide) (by decide +kernel),
  routePiece 13 16 (by decide) (by decide +kernel),
  routePiece 13 17 (by decide) (by decide +kernel),
  routePiece 13 19 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack13 : List PacketProof := [
  routePiece 14 7 (by decide) (by decide +kernel),
  routePiece 14 16 (by decide) (by decide +kernel),
  routePiece 14 17 (by decide) (by decide +kernel),
  routePiece 14 19 (by decide) (by decide +kernel),
  routePiece 15 7 (by decide) (by decide +kernel),
  routePiece 15 16 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack14 : List PacketProof := [
  routePiece 15 17 (by decide) (by decide +kernel),
  routePiece 15 19 (by decide) (by decide +kernel),
  routePiece 16 7 (by decide) (by decide +kernel),
  routePiece 16 16 (by decide) (by decide +kernel),
  routePiece 16 17 (by decide) (by decide +kernel),
  routePiece 16 19 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack15 : List PacketProof := [
  routePiece 17 4 (by decide) (by decide +kernel),
  routePiece 17 11 (by decide) (by decide +kernel),
  routePiece 17 12 (by decide) (by decide +kernel),
  routePiece 17 16 (by decide) (by decide +kernel),
  routePiece 17 17 (by decide) (by decide +kernel),
  routePiece 17 19 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack16 : List PacketProof := [
  routePiece 18 2 (by decide) (by decide +kernel),
  routePiece 18 3 (by decide) (by decide +kernel),
  routePiece 18 4 (by decide) (by decide +kernel),
  routePiece 18 7 (by decide) (by decide +kernel),
  routePiece 18 8 (by decide) (by decide +kernel),
  routePiece 18 11 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack17 : List PacketProof := [
  routePiece 18 12 (by decide) (by decide +kernel),
  routePiece 18 13 (by decide) (by decide +kernel),
  routePiece 18 16 (by decide) (by decide +kernel),
  routePiece 18 17 (by decide) (by decide +kernel),
  routePiece 18 18 (by decide) (by decide +kernel),
  routePiece 18 19 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack18 : List PacketProof := [
  routePiece 18 20 (by decide) (by decide +kernel),
  routePiece 19 8 (by decide) (by decide +kernel),
  routePiece 19 16 (by decide) (by decide +kernel),
  routePiece 19 17 (by decide) (by decide +kernel),
  routePiece 19 18 (by decide) (by decide +kernel),
  routePiece 19 20 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack19 : List PacketProof := [
  routePiece 20 8 (by decide) (by decide +kernel),
  routePiece 20 16 (by decide) (by decide +kernel),
  routePiece 20 17 (by decide) (by decide +kernel),
  routePiece 20 18 (by decide) (by decide +kernel),
  routePiece 20 20 (by decide) (by decide +kernel),
  routePiece 21 8 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack20 : List PacketProof := [
  routePiece 21 16 (by decide) (by decide +kernel),
  routePiece 21 17 (by decide) (by decide +kernel),
  routePiece 21 18 (by decide) (by decide +kernel),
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
  routePiece 24 16 (by decide) (by decide +kernel),
  routePiece 24 17 (by decide) (by decide +kernel),
  routePiece 24 18 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack23 : List PacketProof := [
  routePiece 24 20 (by decide) (by decide +kernel),
  routePiece 25 5 (by decide) (by decide +kernel),
  routePiece 25 11 (by decide) (by decide +kernel),
  routePiece 25 13 (by decide) (by decide +kernel),
  routePiece 25 16 (by decide) (by decide +kernel),
  routePiece 25 17 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack24 : List PacketProof := [
  routePiece 25 18 (by decide) (by decide +kernel),
  routePiece 25 20 (by decide) (by decide +kernel),
  routePiece 26 0 (by decide) (by decide +kernel),
  routePiece 26 2 (by decide) (by decide +kernel),
  routePiece 26 3 (by decide) (by decide +kernel),
  routePiece 26 4 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack25 : List PacketProof := [
  routePiece 26 5 (by decide) (by decide +kernel),
  routePiece 26 7 (by decide) (by decide +kernel),
  routePiece 26 8 (by decide) (by decide +kernel),
  routePiece 26 9 (by decide) (by decide +kernel),
  routePiece 26 11 (by decide) (by decide +kernel),
  routePiece 26 12 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack26 : List PacketProof := [
  routePiece 26 13 (by decide) (by decide +kernel),
  routePiece 26 14 (by decide) (by decide +kernel),
  routePiece 26 16 (by decide) (by decide +kernel),
  routePiece 26 17 (by decide) (by decide +kernel),
  routePiece 26 18 (by decide) (by decide +kernel),
  routePiece 26 19 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack27 : List PacketProof := [
  routePiece 26 20 (by decide) (by decide +kernel),
  routePiece 26 21 (by decide) (by decide +kernel),
  routePiece 27 9 (by decide) (by decide +kernel),
  routePiece 27 17 (by decide) (by decide +kernel),
  routePiece 27 18 (by decide) (by decide +kernel),
  routePiece 27 19 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack28 : List PacketProof := [
  routePiece 27 20 (by decide) (by decide +kernel),
  routePiece 27 21 (by decide) (by decide +kernel),
  routePiece 28 9 (by decide) (by decide +kernel),
  routePiece 28 17 (by decide) (by decide +kernel),
  routePiece 28 18 (by decide) (by decide +kernel),
  routePiece 28 19 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack29 : List PacketProof := [
  routePiece 28 20 (by decide) (by decide +kernel),
  routePiece 28 21 (by decide) (by decide +kernel),
  routePiece 29 9 (by decide) (by decide +kernel),
  routePiece 29 17 (by decide) (by decide +kernel),
  routePiece 29 18 (by decide) (by decide +kernel),
  routePiece 29 19 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack30 : List PacketProof := [
  routePiece 29 20 (by decide) (by decide +kernel),
  routePiece 29 21 (by decide) (by decide +kernel),
  routePiece 30 9 (by decide) (by decide +kernel),
  routePiece 30 17 (by decide) (by decide +kernel),
  routePiece 30 18 (by decide) (by decide +kernel),
  routePiece 30 19 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack31 : List PacketProof := [
  routePiece 30 20 (by decide) (by decide +kernel),
  routePiece 30 21 (by decide) (by decide +kernel),
  routePiece 31 2 (by decide) (by decide +kernel),
  routePiece 31 5 (by decide) (by decide +kernel),
  routePiece 31 7 (by decide) (by decide +kernel),
  routePiece 31 8 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack32 : List PacketProof := [
  routePiece 31 9 (by decide) (by decide +kernel),
  routePiece 31 11 (by decide) (by decide +kernel),
  routePiece 31 12 (by decide) (by decide +kernel),
  routePiece 31 13 (by decide) (by decide +kernel),
  routePiece 31 14 (by decide) (by decide +kernel),
  routePiece 31 15 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack33 : List PacketProof := [
  routePiece 31 16 (by decide) (by decide +kernel),
  routePiece 31 17 (by decide) (by decide +kernel),
  routePiece 31 18 (by decide) (by decide +kernel),
  routePiece 31 19 (by decide) (by decide +kernel),
  routePiece 31 20 (by decide) (by decide +kernel),
  routePiece 31 21 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack34 : List PacketProof := [
  routePiece 31 22 (by decide) (by decide +kernel)]
def allPieces : List PacketProof := pack0 ++ pack1 ++ pack2 ++ pack3 ++ pack4 ++ pack5 ++ pack6 ++ pack7 ++ pack8 ++ pack9 ++ pack10 ++ pack11 ++ pack12 ++ pack13 ++ pack14 ++ pack15 ++ pack16 ++ pack17 ++ pack18 ++ pack19 ++ pack20 ++ pack21 ++ pack22 ++ pack23 ++ pack24 ++ pack25 ++ pack26 ++ pack27 ++ pack28 ++ pack29 ++ pack30 ++ pack31 ++ pack32 ++ pack33 ++ pack34
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma pieces_cover : Covers allPieces := by
  intro g; fin_cases g <;> decide +kernel
end Sparse128Rain.Radix

/-- The asserted three-color branch, proved without an unmerged assumption. -/
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1_H3_R1.H1 :=
  Sparse128Rain.Radix.exact_H2_of_cover _ Sparse128Rain.Radix.pieces_cover
