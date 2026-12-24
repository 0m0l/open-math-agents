import OMAReductions.R_Erdos128_erdos_128_R3_H1_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.BitIndices
import Mathlib.Tactic

/- # Erdős 128: sparse halves of three-colourable graphs under the two-neighbourhood bound

This proves the noncovering-pair H2 step in the three-colourable branch of the merged reduction R3.H1.R1.H2.R1. Assume that every half is too dense. A random relabelling of the three colours gives moments of labelled triangle-free graphs on at most six sampled vertices. Colour mass, bounded density, half profiles, harmonic-mean witnesses and positive squares give 399 signed rows (and nine zero-weight padding rows). Their exact kernel-checked combination is negative, a contradiction. The rounding argument for a finite set is adapted from the previously merged reduction cited below. This step does not claim the unrestricted sparse-half conjecture.
-/

namespace Sparse128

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

end Sparse128

namespace Sparse128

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

end Sparse128

namespace Sparse128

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

end Sparse128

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

namespace Sparse128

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

end Sparse128

namespace Sparse128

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

end Sparse128

namespace Sparse128

-- Finite lookup hints, verified against each pattern when used; not axioms.
def colorKeys : Nat := 0xa2da22a25a1aa12a0da1da05a159fa9f29ed9da9c49b29d59aa9a59fd9e59f59cd9a29ad9dd9b59c399a99298d97a96495297594a94593a9249128fc8d48cc8ea8c48b893590a9058e288c8808dd85082399d98599596d94294d97d95596392d90290d8da8248408e587088b93d9159238ed8a88c38fb8cb8d381a81280d7fa7e47d27f57ca7c57ba7a479277c75474c76a7447387b578a78576270c70075d6d06a369a68467265c63462c64a62461857c55454c49c3e43d14943b93a156a54453848c38136948034932869566a6656425ec5e063d5b058356250c5004542e92d14482b129055d4d04a34182512303eb1f01b081d8058157ed7c27cd7fd7d57e37ad78278d75a6a46c07656f070b7bd7957a376d72874377b74b75368d66266d63a5845a06455d05eb55a4a44c03ec1b11f14082312505654f050b4382912b04532d02e869d67568364d60862365b62b63356d52854347032934848b36838057b54b5534933a03b849b3d03e33e249a3d555257454a3bd4923a563265462a67c69c67462264c61038548a36d54256c53034d47832b75277474a79c7bc79474276c7307dc7fc7d481481c8097cc7f17c170a7646f878c7b17816c87596a02ed4522d550a5644f82b54402935ea6445d866c6916615a86395802554102334c85594a01f33e81a88d28f48ca91c93c9148c28ec8b095c97c95499499c98994c97194188a8e487890c9319018488d98209bc9dc9b49f49fc9e99ac9d19a1a14a1ca09a24a29a21a01a19a119a49c99a99e19f99f19b19d99c08228dc8389049299098688e18889449699499819999919519799608a08e98c09119399208c88f88d01b53ea1f54a255c4b823540025358263c5986646896695c86415e82954302b34e85615082d34502e06a275c6b87847a97896e87617087c47e97c98018198117d17f97e07207697407917b97a074877875032d46834b52056954036b4883786006496206716996806286586303a34903b05485785503c84983e03e53cd49d3b53a249555554d57337d36a48d34a32c46054551856b63562d6536255f864b67b67369b2e52d24552b229442850d4e05632522343f81f41a93e94b04a15585ed5c064359058163866b66069075574d77374571876b79b7937bb70d6e07636b06a175878b7807b07db7d37fb7cb7c07f081380881b1ad1f23ed2322543f04a54a855b2922b44202d42e14514d850956058558863b5b85e964066366868832a34c45836c3794895105415683a43b14913c93e14995495515705f06216486296316506706786986a56a875b6d87097607837887a87107417687497517707907987b87c37c87e87d07d87f88008108188d58cd8f38c58988eb91b91393b88d8608e38308218d890b90093095b95397b94b94097099398899b8258288db8588898e09039089288908c18e88c98d18f09109189389439489689509589789809909989bb9b39db9ab9a09d09f39e89fb9a39a89c89b09b89d89e09f09f8a13a08a1ba00a10a18a23a20a283dd3c23c53aa39a3953ad38d39d37236235d34232431c33d30c2fb3753553653352fc30b34531b3232da2ca2c52aa28c2842a527426324a22c2241ec1a41911e41791602452142031d41311181c30e80b82dd2bd2cd29d2642732ad28328b23d2042131c40b90e01d311013024d22322b1e31581781eb1901a31a21ea19522a24c21c17d1dc16328a2ac27c2cc2dc2c126c2a12601351cc11b20c2412000eb1c00b03223443143643743593043392f839c3ac3913c43d93c13893a93992f43313083513713613183413200bd1bc0e31fc2392101131d012825c2992702b92d92c92802a928815b1e01702202492281881e81a01a518d1ed1751641db22d21b24b12d11c1cb0ec0b11b820b1f824028d27b2ab26b2582a02cb2c02db0b50e41bb1141291c81fb20823815c1711d81891a11e921822924825b2682982782892a82b82c82d83253133433032f03383633583732f330033031032134035036037039b3903ab3883983a83c33c03d819d18218516a15414516d13d15312210c0fd0dc0ac0990cd0810681250f510b0c50690800db0980ab0aa0d409d1041240f90850c906014c16c14118419918113916915006d0c10780f11211080900d80a80ad0950d307d0610c81030f81230650790c00910a90d00f010012014b14016b1381481681831801980a508a08d07205c04807503805b05a07404008c0a108903007105805d02807302005907008b0880a005501c01b01405101801301005000d009008000
def colorSkeletons : Nat := 0xfffe000000000001634458d116f76800000014c6202c68db6db5eed400000016e8406c685b6d15e64200016e854c62458d596594e64000016e854c62458d596593e64000014c636e840d8d5b2cb3ddb2000000190a42ac645b6915d524000190a54c60858cdb2c94d520000390a54c60858cdb2c93d52000034c6190a4158cd965b3cc98000190a36e808d8c5b2c14cc90000590a36e808d8c5b2c13cc9000056e8190a2558c596513c40e0019750eca87634458d112c40e00190b6e94c688b1d8ec72c4080214c790b6e811b1db63b1c4040416e990b4c650b1dae571c40204390b6e94c688b1d8ec71bb8e0000001b2a86ec445b5115b3180001b2a94c20c588d96494b3080007b2a94c20c588d96493b30800074c21b2a81d88db2db3aaa40001b2a76e40cd88596414aa840009b2a76e40cd88596413aa8400096e41b2a65d885b2d13a232001b752eca43626458d912a232001b2b6e54c2c8b1595c72a2200614c3b2b6e419b1592bb1a2100816e5b2b4c258b15b1d71a202087b2b6e54c2c8b1595c7199c20001b2879042d5845961149982000bb2879042d5845961139982000b9043b2869d845b29139154001b9530c841616858db129154001b299054c0d0b0db637291400634c1b299041ab0db1db191100a3905b294c098b0d92b7191040a7b299054c0d0b0db637188e8001b9730e6216068d8db7288e8001b279036e0d1b05b631288c00856e1b279025ab05b1d1188a00a5903b276e099b0592b1188880a9b279036e0d1b05b6311807e0001b97530ed634458d114806814c621b9730e2c68db6db1805416e841b9530c6c685b6d118043b97530ec8643634458d1108043b287904374ecd584596110804375b8ed308463610d58d35080436e854c63b930458d596590804287b243916f4cd1165963508042856e634db390435658d5908032190a43b752ecac645b69118025b7952f0ca641632858d2108025b2a76e41950ccd88596410802595b70d2ea461620cd8da50802590a54c61b72e858cdb2c908024a7b2416f914cca165b5c508024a590614db36e833658ea908019b5972d0ea8216308d8d2508019b2a94c21970ec588d96490801997b50f2ca281622c58da10801990a36e81b52c8d8c5b2c108018a9b2214d916ec236595a908018a390816fb34c8b165aec50800e1b2a879750ecec445b5111787e0000001d30ed2b445ad11570e80001d30f46210568db24947068000dd30f46210568db24937068000d4621d30e2568d96db369540001d30d68410d685b24146854000fd30d68410d685b24136854000f6841d30c6568596d1361c2001d752870435a8459191261c2001d3168546308ad5b1c7261400c1463d3168421ad58ebb160c00e1685d3146260ad595d7160420edd3168546308ad5b1c715a320001d2ed8a4315645b211458320011d2ed8a4315645b2113583200118a43d2eca56459691352a4001d952a6e415988591b1252a4001d2f8a546110acdae37252200c3461d2f8a422acd95db150a01038a5d2f460a0acd8eb71502410dd2f8a546110acdae3714b18001d972a8c215888d91b724b18001d2d8a368111ac5ae3124a100e5681d2d8a262ac595d1149101058a3d2d680a1ac58eb11481810fd2d8a368111ac5ae311438e0001d9752a875c445911144308146c21d972a82b88daedb14284168e41d952a66b885aed114203d9752a86ec435c445911104203d2ed8a43748715645b2110420375d8872ae4c35911591350420368e546c3d92a45715b25904202edd2438b69471115db23504202e568c347d38a4455d91590418218b043d75286ab845ae9114105d79528a70c415c285912104105d30d684194a70d685b2410410595d6a72904c15a10d91a5041058b0546c1d7288570d96c9041050dd241698b470a15dadc504105058ac147d3688435d92a904089d59726a90e215c08d912504089d30f462196a90568db2490408997d4a92702e15a30591a1040898b0368e1d5268d70596c1040890fd221478b690235db1a904089038ae169d3468c15db6c50400e1d30ed974a872b445ad1113c0e0001d0edaa871d445b1114380e0013d0edaa871d445b1113380e0013aa87d0ece5445951133498001db50a2e81518c58e3123498001d0faa942118a8db1b7234080c7421d0faa823a8d8edb13088127aa9d0f420e0a8d95b71301812dd0faa942118a8db1b712d24001db70a4c61508cd8e3722d24001d0daa764119a85b1b122c040e9641d0daa663a858ed112904129aa7d0d640e1a8595b11282412fd0daa764119a85b1b1125b20001db750a4354645921142520142c61db70a42a8cdb5db12490164e81db50a26a8c5b5d112403db750a42ec8754645921102403d0edaa8774431d445b1110240375da430ae8c75111d92350240364e942c7db0a4551db15902402edd087ab654319155b13502402e964c743d1aa447559259021821ab287d75042ea845b59112111d7b504a32c81542c5922102111d12d6481b4a30d4c5b14102111b5d6a30528c15310d8e2502111ab2942c1d704c550d9549021112dd08165ab430b155ad450211129aac143d164c4355b629020a1d5b702a52e61540cd9225020a1d12f4261b6a5054cdb149020a1b7d4a50326e1533058e21020a1ab2764e1d502cd5059541020a12fd06143ab6503355ae29020a127aae165d142cc155b545020321d12edb74a432a645ad9111e42001db8e84c63488d591c721e42001ceda878431aa45b19121c0210b843ceda86a3a458e9111a0212ba87ced842e2a45959111842131ceda878431aa45b191116d40001db94e8414c685924141640140c63db8e84298d5aebb114901850a3db4e80a98c5aeb111405db94e8410ca74c685924101405cf0da8a794411d285b1210140595da40e90ac74a11d8dc501405850b40c7dae88531db2a9014050dcea7a985411a14db1a5014050b84c741cfa88474db6c9012841a92a7d94e40e9885b5b111211d9b4e4812ca34c4c5914101211cf2d84a3b481152c5b22101211b5d880e52ac34b1158d4501211a92b40c3d8e4c53159629012112dcea385a9411314dae25012112ba8c341cf84c454db549010c1d5b8e08530634c0d59145010c1cf314063b885052d5b229010c1b9d484e127034b5058d41010c1a9278503d4e0d53059621010c131ce6341a9850354dad49010c127a90385cf40d414db625010541cf30db9484129685adb110f680001db96c6214468d924940e40160e85db8c62688d5b5d710d201830a5db6c60a88cdaeb710c09db96c6210ea94468d924900c09cd0fa6a996211d08db12500c0997da20c70ae94231d91a900c09830b60e9dac68d11d96c500c090fcca9a783611a345b1a100c090b82e961cda68c745b6c100b081a72a9d96c20e888db5b710a21d9b6c2612ea5444cd914900a21cd2f82a5b661150cdb22500a21b7d860c32ae5433158e2900a21a72b60e5d8c2cd115954500a212fcca583a76113345ae2100a212ba6e561cd82cc545b54100941d7b8c0633085442d5922900941cd316085b8630d0d5b14500941b9d662c129054350d8d4900941a7298305d6c0d510d96250094131cc8561a7830b545ad410094129a70583cd60d4345b621008681cd30fb966212868dadb7107fe0000001db975634458d11507fe000000000000234408d10f07680015db96c6214468d9249307680014c621db962c68db6db3076800000000c620046889248e06d40017db94e8414c6859241306d40016e841db946c685b6d1306d400000000e8400c6809240e0642175db8e84c63488d591c710642000000e84c62088d091c6d0640000000e84c62088d091c6c0640000000c62e84018d08e38c05b20019db750a43546459211305b200190a43db74ac645b691305b2000000010a42146409210e0524195db70a4c61508cd8e37105240000010a4c60108c88e36d05200000030a4c60108c88e36c0520000002c610a4028c891c8c0498197db50a2e81518c58e31104980000010a2e80118c08e30d04900000050a2e80118c08e30c0490000004e810a20a8c091c0c040e1db9750eca87634458d111040e0000010eca86234408d10d04080000c6210ea8046889248b0408000020c70ae80231891a8b04040000e8410ca60c6809240b0404000040e90ac60a1188dc4b040200010a42ec86146409210b04020000430ae8c6111189234b038e001bd9752a875c44591113038e001b2a87d974ec445b5113038e000000012a861c4409110e03181b5d972a8c215888d91b7103180000012a8c201888891b6d03080000072a8c201888891b6c0308000006c212a8038888e48c02a41b7d952a6e415988591b1102a40000012a6e401988091b0d02840000092a6e401988091b0c0284000008e412a60b8808e40c02321d9b752eca43626458d91102320000012eca42226408d90d02200000c2612ea4044c89148b0220000060c32ae4033108e28b02100000e4812ca20c4c09140b0210000080e52ac20b1108d44b020200012a86ec421c4409110b02020000872ae4c2191109134b01c21b9d752870435a8459191101c20000012870421a8409190d018200000b2870421a8409190c018200000b043286138408e10c01541d7b9530c841616858db11015400000130c840216808db0d01400000c0633084042d09228b0140000062c12904035088d48b0110000104a32c80142c09220b01100000a30528c0131088e24b0104000128a70c401c2809120b01040000a72904c01a10891a4b00e81d5b9730e6216068d8db7100e800000130e620206888db6d00c00000e08530620c0d09144b00c0000084e127020b5008d40b00a0000102a52e60140c89224b00a00000a50326e0133008e20b0088000126a90e201c0889124b00880000a92702e01a30091a0b007e001db97530ed634458d113007e001d30edb9752b445ad113007e0000000130ec234408d10e007e000000000000034400d10a006800000d30e620206888db6c006800000c62130e046889248c0068000000000620006880db69005400000f30c840216808db0c005400000e84130c0c6809240c0054000000000840016800db090042000130ec8642234408d10b00420000ed308462210d08d34b0042000000008642034400d1080042000000008462010d00d3480040000000008462010d00d3470040000000006284002d00da6700320000112eca42226408d90c0032000010a432ec146409210c0032000000000a42026400d909002400012f0ca640232808d20b002400010d2ea460220c88da4b002400000000a640032800d208002400000000a460020c80da48002000000002a460020c80da4700200000000260a4004c80d367001800012d0ea820230888d24b001800010f2ca280222c08da0b001800000000a820030880d248001800000000a280022c00da08001000000004a280022c00da0700100000000480a2014c00d307000e0000130eca86234408d10c000e000012a870ec1c4409110c000e000000000a86034400d109000e0000000000000044001106000800000006a820030880d24700080000000620a8006880db6700080000000000200008801245000400000008a640032800d20700040000000840a6016800db070004000000000040002800120500020000000a8642034400d10700020000000a4286026400d907000200000000004200440011050002000000000000000400010300000000000004200044001104000000000000040200280012040000000000000240004080112400000000000002040008801244000000000000004200210012240000000000000024000500114400000000000000000004000102000000000000000000008001220000000000000000000000000100000000000000000000000000
def colorSwaps : Nat := 0x12491482291288
def shapeTemplates : Nat := 0x3e780060000000edcbaf8e2834000372ea61dbc39014000edcba9876e0e49300032ea1d950f43921b0edcba87654390e594f72ea61d90c8443989200000000000010d80140000000261d841680c0000008765430e5b04c0000261d950c296e4b000098764321025c148000000000000094004000000000543021182c000000010c840648120000000543210092928000000000000022003000000000021006902800000000084000a64900000000000000200080000000000000042090000000000000008004000000000000000000
def directTargets : Nat := 0xf9e7cefe57f23f8ffc77e39f1bf4dfa5fd27e5bf2cf963ca7e51f27f8efc75e33f1978bfc5de2df15f88fc3fe1df0e7563a75d32e9774afa47d1fe8ef473a37c9be4bf24f8b7c59e2c714f8a3c4fe1df0eb867c32e17f0bb85bc2be11f07f83bc1ce0dec6f617b0ad4dea4f525a7bd3d69cf4e3a70d35e9ab4b7a3bd1ce8df457a2ad13e89b447a1fd0ee8733b9900c706373125872c3861bb0c585ec2e616f077839c1be0af055827c13609704781fc0ee072c295f4af25772a31514a845412a014fca7c53d29d14e4a705372935496a4a524a91d48ca3d51e28ed474a3951c28dd46ca35519a8c9462a2f51728b7457a2ad152877439a1c50de86b434a15d0aa84f426a12d09284741fa0ed0728373fb9fccfde7d73ea9f3cf9a7cb3e39efcf767b931b985cc2a613303980cc025f72f997c4bde5d72ea974cba25cf2e6972cb8e5c32e096fcb765b929b949ca4a4f727a93cc9de4e7272938c9c24df26e935c9aa4cf266932c98e4c525f92f49764b925b91dc8e646f22b915489e44d225911c87e43b21c3e117d8bd65e32f115e8ab64011fb0fac7ce3e61cc0e247103851bd0de06ec3721b58da86ce3661b28d906c63621ad8d5c6a634b1a18d0867633719b0ccc66430c14c0a404f427613a09c84dc25b12989484a224f11d88dc46c23311908c445e22e11688ac44622210f887443821b10d084841c20c10588283d41e80f307683b21d60ea87503a41ce0e6072c3321950c9063831818b0c505a82d01660ad05642ac1550aa054829c14c0a584ec18e0bf05d82a414a0a3050827413608a041020410007e03e01ec0d406603281880c206002f01740b805b02d01480a204e026012c094049022810c08404101c80e006a03301900a004a023011008403201800b8054026012008804001c00d004001800a0040018008002000
def canonSelectors : Nat := 0x19bcd6673398cce633197cce633197cc65f2f96cce633197cc65f2f96cc65f2f96cbe5b2d95ca64f2790c9e43218ac9e43218ac862b1583c9e47258dc96371f88c96371f88c7e231382c9e4b238dc963f1b88c963f1b88c7e271182c86371b8bc7e331986c7e331986c761f0f81c9e4b258fc8e371b88c963f1f89c6e231182c86371f8cc6e2f1986c7e331d87c661b0f81c863f1b8cc6e331786c7e3b1987c661f0d81c56231186c461b0d84c4e1f0f85c3e170b80c9e4b258fc963f1f89c8e371b88c6e231182c86371f8cc7e331d87c6e2f1986c661b0f81c863f1b8cc7e3b1987c6e331786c661f0d81c56231186c4e1f0f85c461b0d84c3e170b80c863f1f8ec6e331987c6e331987c5e1b0d81c56231387c461b0f85c461b0f85c36130b80c56271187c461f0d85c461f0d85c36170980c1e0b0581c16070380c16070380c0e03017fffffffffffffffffffffffffffffffffff7afffffffffffffffffffffffffffffffefb79fffffffffffffffffffffffffffffdf7ff79fffffffffffffffffffffffffffbf5f2f978fffffffffffffffffffffffff7dfffffff79ffffffffffffffffffffffefd7cffffef978ffffffffffffffffffffdfbff7cffdf3ff78ffffffffffffffffffbedf2f97bbe5eef777ffffffffffffffff7dffffffffffffffff79fffffffffffffefd7cfffffffffffffef978fffffffffffdfbff7cfffffffffffdf3ff78fffffffffbedf2f97bfffffffffbe5eef777fffffff7efffffff7cfffffff7cfffffff78ffffefb7cffffef97bffffef97bffffef777ffdf7ff7cffdf3ff7bffdf3ff7bffdefff77bd5e6f378bcde2f177bcde2f177bc5deef76badd2e971ba5c6e36bba5c6e36bb8daed764ba5cae76eb9dbae169b9dbae169b85a6d563ba5cee56eb9dc2dd69b9dc2dd69b85aad363b8dbadd6cb85b6db67b85b6db67b7da2d162ba5cee770b95badd69b9dc2e16ab75a6d363b8dbae16db75b2db67b85b6df68b6d9ed162b8dc2dd6db75b6d967b85bedb68b6da2cf62b5da6d367b4d9ecf65b55a2d166b459acd61ba5cee770b9dc2e16ab95badd69b75a6d363b8dbae16db85b6df68b75b2db67b6d9ed162b8dc2dd6db85bedb68b75b6d967b6da2cf62b5da6d367b55a2d166b4d9ecf65b459acd61b8dc2e16fb75b6db68b75b6db68b659ecf62b5da6d568b4d9ed166b4d9ed166b3d96cd61b5daad368b4da2cf66b4da2cf66b3d9acb61b258ec762b1d8ac561b1d8ac561b1586c360afd7abd5baf56eb751af56ebb58aed62b550af576b758aed6ab150add62b153ad55aad4daf576bb5aadd62b150add62b556ac54ead4dadd6ab156ac55aa74da8d42a14da85369b49af56ebb58aed62b550add46b550ad542b34eaed6ab556ae55eaf4fac542ad4dabd3eab4baed6ab957ad55aaf4fac542af4fab536ab4bad566af55abd56a54ca853a9f4ba7d2e9948af576b758aed6ab150aed6ab556ae55eaf4fadd6aa350ad566a14eac55aa14dabd569f4baed72b557ad55ead4fad55eb355abd4aab4cac55ea14fab5569b4ba853e9d4ba7d329748add62b153ad55aad4dac542ad4dabd3eab4bac55aa14dabd569f4ba9d369b49a95329948ad55eaf52acd56ab4cab53eab4caad32a94aab5569f4caad52994aa6d2e9748a652a9547af576bb5aadd62b150aed6ab957ad55aaf4faed72b557ad55ead4fad55eaf52acd56ab4cadd6ab559a8d42a14eac55aaf55a85369f4bac55ead55a853e9b4ba853e9f4ca752e9748add62b556ac54ead4dac542af4fab536ab4bad55eb355abd4aab4cab53eab4caad32a94aac55aaf55a85369f4ba9d36a54ca6d269948ab556ab54a7d32994aa6d2e994aa5d229547add6ab156ac55aa74dad566af55abd56a54cac55ea14fab5569b4bab5569f4caad52994aac55ead55a853e9b4bab556ab54a7d32994aa9d4a9b4ca6d329348a6d32974aa5d2a9147a8d42a14da85369b49a853a9f4ba7d2e9948a853e9d4ba7d329748a6d2e9748a652a9547a853e9f4ca752e9748a6d2e994aa5d229547a6d32974aa5d2a9147a4d229147a451e8f46ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff45fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe8943fffffffffffffe8742fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd13ff43fffffffffffffffffffffffffffffd0fff42fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa0d02813dfffffffffa04fa7f3cfffffffffa04fe7d3cfffffffff9ecf2793bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff44fffffff43fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff43fffffff42ffffffffffffffffffffffffffffffffffffffffe8340ffffe813dffffe813effffe7f3cffffffffffffffffffffffffffffffffffffffffe813fffffe7d3cffffe7b3cffffe793bffffffffffffffffffffd07ff40ffd03ff3dffffffffffffffffffffd03ff3effcffff3cffffffffffffffffffffd03ff3fffcfbff3cffffffffffffffffffffcf7ff3cffcf3ff3b9d4e673369ccda6d319ccde71349c4d26b309cce26f349c4d669309b4d269329acce672f9cce271359bcd269309b4d26b339a4ca672f9b4d669339a4ce652f98cc2612f984be5f2effffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff96cb2592b964ae572affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff94c8e4f2193c864b1f9448a4d2093482491effffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff94c9e472193c96431fffffffffffffffffff9449a452093492411effffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8ec5e2f0f8d44e270c8e4562d0e8cc46250b8e45a2b0e8cc4a230b8dc52290d8c442210affffffffffffffffffffffffffffffffffffffffffffffffffffff94c9e4f2591c86431fffffffffffffffffffffffffffffffffffffffffffffffffffffff9449a4d2491482411effffffffffffffffffffffffffffffffffff8ec5e35138bc3e270c8e45633118b43a250bffffffffffffffffffffffffffffffffffff8e45a33128ac3a230b8dc5231108a436210affffffffffffffffff8ec6a2f138bc4e1f0cffffffffffffffffff8e4662b118b44a1d0bffffffffffffffffff8e4662d128ac461d0bffffffffffffffffff8dc6229108a4421b0a84c160aff82bfdfef98440a08fd823f5fcf88441204fd823f9faf883c0602fb81bf1f8f78441208fe813f5faf883c0606fc80bedf8f783c0e02fc80bf1f6f78340200fa803e9f4f6ffffffffffffffff2dffffffffffffffff2cffffffffffffffff2cffffffffffffffff2bffffffffffffffff2cffffffffffffffff2bffffffffffffffff2bffffffffffffffff2afffffffffffffe5328fffffffffffffe4722fffffffffffffe4f26fffffffffffffe4320fffffffffffffe4f26fffffffffffffe4320fffffffffffffe4b24fffffffffffffe3f1efffffffffffca7ff28fffffffffffc9fff26fffffffffffc8fff22fffffffffffc87ff20fffffffffffc9fff26fffffffffffc97ff24fffffffffffc87ff20fffffffffffc7fff1efffffffff8ec72391bfffffffff8bc562d14fffffffff8bc5a2b14fffffffff87c3a1d0dfffffffff8d4663318fffffffff89c462510fffffffff89c4a2310fffffffff8642e170afffffff29fffffff28fffffff27fffffff26fffffff27fffffff26fffffff25fffffff24fffffff23fffffff22fffffff21fffffff20fffffff21fffffff20fffffff1ffffffff1effffe3b1cffffe391bffffe2f15ffffe2d14ffffe3519ffffe3318ffffe2711ffffe2510ffffe2f16ffffe2b14ffffe1f0effffe1d0dffffe2712ffffe2310ffffe190bffffe170affc77ff1cffc73ff1bffc6bff19ffc67ff18ffc5fff15ffc5bff14ffc4fff11ffc4bff10ffc5fff16ffc57ff14ffc4fff12ffc47ff10ffc3fff0effc3bff0dffc33ff0bffc2fff0a84c2211078441e0f0682c0a090182406070082c1205018240e03007fbf5fafb7f3f1f8fa82c1209038140603007fbf5fcfc7ebedf8fa7fbf9fafc7ebf1f6fa7cbe1f0f77c3ddeef67abd1e8f17a3c5e2ec7a3c9e6ef79bbde0eb7a3cde4ef79bc1deeb78bbddeed783b9dcea7a3cde6f0793bddeeb78bbde0ee77bb5dcea78bc1deee77bb9daea763add6ea75ba9d4e974385cedd73b75c8d670b79c0d970365bed373b81cadb73371c6d56eb65b6d76e361b4d273b81ccdc72b6dc6d56eb65b8d86db5db4d27237dc6da71b69c4d46b34daad26ab49a8d17439dc2dd73b91bad673b95c0db7338db8d570b81bcd97037db2d36eb6db2d76e369b0d273b99c0dc72b8db6d57238dbeda71b89b4d46eb71b2d86db69aed26b355a6d26ab51a4d1683359ac367b2592be66b2996c1663158ebc66b2d94c16631d8abc61b0582bf6130180ba67b3198c26732190bd64b158ec0643118cbb64b1d8ac06431988bb5f2f178ba5eaed76b97439dcee470b75bad673b95cce37036db8d573b99cae370371b6d57238dc6e26fb69b4d470b81c0df6f365b2d36eb6db8da6cb5db0d26eb71b6da6cb61aed26b355aad469b49a4d1683359ec966b0d92be66b2998c565b058ebc67b319cc86630990bd64b1590c463b018cbb66b2d98c7653058abc61b0584c060afd80ba64b1d90c662b0188bb5f2f17abb5e2e976b96833d9ac966b2586be67b3998c86632184bd66b3194c565b1d82bc64b218ac463b1980bb66b3196c76531582bc64b218ec662b1180bb61b0982c060b017eba5f2f578bb5e2ed74b95c2dd6eb45bad168af5bad56cb25b2c966ae5bad96ab25b2cd64ae5a2c964b059ac562ad5bad96cb35aac964ae5a2c966b1592c162ad5a2cd64b1592c560ad57ab95cad572b55aacfffffffffffffffffffffffffffffffffea5fffffffffffffffffffffffffffffffffe8ffffffffffffffffffffffffffffffffffe8ffffffffffffffffffffffffffffffffffe89fffffffffffffffffffffffffffffffffe8ffffffffffffffffffffffffffffffffffe8dfffffffffffffffffffffffffffffffffe8dfffffffffffffffffffffffffffffffffe86fffffffffffffffffffffffffffffffffe8ffffffffffffffffffffffffffffffffffe8dfffffffffffffffffffffffffffffffffe8dfffffffffffffffffffffffffffffffffe86fffffffffffffffffffffffffffffffffe89fffffffffffffffffffffffffffffffffe86fffffffffffffffffffffffffffffffffe86fffffffffffffffffffffffffffffffffe84fffffffffffffffffffffffffffffffffe8fffffffffffffffffffffffd52a2ffffd447cfffffffffffffffffffffffffffffffffe8cffffffffffffffffffffffd4497ffffd2e77fffffffffffffffffffffffffffffffd4c8effffffffffffffffffffffd509fffffd427bfffffffffffffffffffffffffffffffd3c8bffffffffffffffffffffffd3e91ffffd2a74ffffffffffffffffffffffffea6ffffffe8effffffffffffffffffffffd50a1ffffd3e7bffffffffffffffffffffffffe9effffffe8bffffffffffffffffffffffd3e95ffffd2274ffffffffffffffffffffffd549bffffd3688ffffffffffffffffffffffd469affffd3479ffffffffffffffffffffffd4898ffffd3085ffffffffffffffffffffffd0682ffffd0472fffffffffffffffffffffffffffffffffe8ffffffffffffffffffffffffffffffffffe8cfffffffffffaa7fea2fffffffffffa8bfe7cfffffffffffa8bfe97fffffffffffa5ffe77fffffffffffffffffffffffffffffa9bfe8efffffffffffffffffffffffffffffa7bfe8bfffffffffffaa3fe9ffffffffffffa87fe7bfffffffffffa7ffe91fffffffffffa57fe74fffffffffffffffea6fffffffffffffffe8efffffffffffffffe9efffffffffffffffe8bfffffffffffaa3fea1fffffffffffa7ffe7bfffffffffffa7ffe95fffffffffffa47fe74fffffffffffaabfe9bfffffffffffa6ffe88fffffffffffa93fe98fffffffffffa63fe85fffffffffffa8ffe9afffffffffffa6bfe79fffffffffffa0ffe82fffffffffffa0bfe72fffffffffffffffffffffffffffffffffe89ffffffffffffffffffffffd4497ffffd2e77fffffffffffa8bfe97fffffffffffa5ffe7752a3d1e89479f1187747a30f877449dcee6efffffffffffffffffffffffffff5526d3688ffffffffffffffffff5327942954da052c76fffffffff532853c95fffffffff4da59027647a351a86471ed16744722cf674441d8ec6dffffffeaaffffffe9bffffffe9bffffffe88ffffd4c9bffffd3c81ffffd4296ffffd2a76ffa9bfe9bffa87fe96ffa7bfe81ffa57fe7647a391c88469ed167646a2cf676431d0e86d54aa150a35428d4e995429d469951a6532875127d429a4fa0d3a8050a7540944d2012875512853e9a50a813a944fa7506804d25100753e1ecf6793d9e0f4713d9e8f0713c9c4e26bfffffffffffffffffffffffffffffffffe8ffffffffffffffffffffffffffffffffd4c8efffffffffffffffffffffffffffffa9bfe8efffffffffffffffffffffffffff5526d3688fffffffffffffffffffffffffff54a89447cfffffffffffffffffffffffffff5427d427bfffffffffffffffffffffffffff542853e7bfffffffffffffffffffffffffff51a693479fffffffffffffffffffffffffffffffffe8cfffffffffffffffffffffffffffffffd3c8bfffffffffffffffffffffffffffffa7bfe8bfffffffffffffffffffffffffff522613085fffffffffffffffffffffffffff5125d2e77fffffffffffffffffffffffffff4fa452a74fffffffffffffffffffffffffff4fa552274fffffffffffffffffffffffffff41a090472fffffffffffffffffffffffffffffffffe8dffffffffffffffffffffffd509fffffd427bfffffffffffffffffffffffffffffa7bfe8bffffffffffffffffff5327942954da052c76fffffffffffffffffffffffffff5427d427bffffffffffffffffff55291468351a0d4078fffffffffffffffffffffffffff53a753a7affffffffffffffffff4da6134824ca012871ffffffffffffffffffffffffe9effffffe8bffffffffffffffffffffffd4e9dffffd3a7affffffffffffffffffffaaffe9cffa73fe8affffffffffffffffff4f2713a934c1f92073ffffffffffffffffff53279368150a552c76ffffffffffffffffff4da6132804d2092871ffffffffffffffffff4f271307e4ea4d2073ffffffffffffffffff409f9007d401f4fe6ffffffffffffffffffffffffffffffffffe8dfffffffffffffffffffffffffffffffd3c8bfffffffffffaa3fe9ffffffffffffa87fe7bfffffffff532853c95fffffffff4da590276fffffffffffffffffffffffffff542853e7bfffffffffffffffffffffffffff53a753a7afffffffff5528d4883fffffffff51a810678fffffffff4da693082fffffffff4ca510071fffffffffffffffe9efffffffffffffffe8bfffffffffffffd569cfffffffffffffd388afffffffffffa9ffe9dfffffffffffa77fe7afffffffff4f2753893fffffffff4c240fc73fffffffff5326d3c81fffffffff50a592a76fffffffff4f261387efffffffff4ea412673fffffffff4da653080fffffffff4d2510471fffffffff40a00fc7dfffffffff401fcfa6ffffffffffffffffffffffffffffffffffe86ffffffffffffffffffffffd3e91ffffd2a74fffffffffffa7ffe91fffffffffffa57fe7447a351a86471ed16744722cf674441d8ec6dfffffffffffffffffffffffffff51a693479ffffffffffffffffff4da6134824ca012871fffffffff4da693082fffffffff4ca51007144a190c84441e50a7244214f272439d4ea6bffffffea4ffffffe98ffffffe98ffffffe85ffffd3c98ffffd387effffd3a90ffffd2673ffa7bfe98ffa77fe90ffa73fe7effa4ffe734622d1685459e9147345a28f473429cce66c5127d3e8350a693a8050a7534805025128754ba452a824aa09267d4b241287f4a1fd24704ba5522824b251207f4aa4d047d4a248fe703b9d0e8723b1c4e66f3b1cce26f3a9c0e06afffffffffffffffffffffffffffffffffe8fffffffffffffffffffffffffea6ffffffe8efffffffffffffffea6fffffffffffffffe8effffffeaaffffffe9bffffffe9bffffffe88fffffffffffffffffffffffffffffffffe8cffffffffffffffffffffffffe9effffffe8bfffffffffffffffe9efffffffffffffffe8bffffffea4ffffffe98ffffffe98ffffffe85ffffffea9ffffffea2ffffffea2ffffffe7cffffffea8ffffffe9fffffffea1ffffffe7bffffffea8ffffffea1ffffffe9fffffffe7bffffffea3ffffffe9affffffe9affffffe79ffffffea2ffffffe97ffffffe97ffffffe77ffffffe9fffffffe91ffffffe95ffffffe74ffffffe9fffffffe95ffffffe91ffffffe74ffffffe83ffffffe82ffffffe82ffffffe72fffffffffffffffffffffffffffffffffe8dffffffffffffffffffffffd50a1ffffd3e7bfffffffffffffffe9efffffffffffffffe8bffffd4c9bffffd3c81ffffd4296ffffd2a76fffffffffffffffffffffffffffffffd3c8bffffffffffffffffffffffd4e9dffffd3a7afffffffffffffd569cfffffffffffffd388affffd3c98ffffd387effffd3a90ffffd2673ffffffea8ffffffe9fffffffea1ffffffe7bffffd54a3ffffd4883ffffd46a0ffffd0678ffffffea7ffffffe9dffffffe9dffffffe7affffd3699ffffd3080ffffd3494ffffd0471ffffd4ca1ffffd3c95ffffd3696ffffd0276ffffd369affffd3082ffffd3294ffffd0071ffffd3c9dffffd3893ffffd3090ffffcfc73ffffd0280ffffcfc7dffffd007fffffcfa6ffffffffffffffffffffffffffffffffffe8dffffffffffffffffffffffffe9effffffe8bfffffffffffaa3fea1fffffffffffa7ffe7bffa9bfe9bffa87fe96ffa7bfe81ffa57fe76fffffffffffffffffffffffffffffa7bfe8bffffffffffffffffffffaaffe9cffa73fe8afffffffffffa9ffe9dfffffffffffa77fe7affa7bfe98ffa77fe90ffa73fe7effa4ffe73ffffffea8ffffffea1ffffffe9fffffffe7bffffffea7ffffffe9dffffffe9dffffffe7affaabfea3ffa8ffea0ffa93fe83ffa0ffe78ffa6ffe99ffa6bfe94ffa63fe80ffa0bfe71ffa9bfea1ffa6ffe96ffa7bfe95ffa07fe76ffa7bfe9dffa63fe90ffa73fe93ff9fbfe73ffa6ffe9affa67fe94ffa63fe82ffa03fe71ffa07fe80ffa03fe7fff9fbfe7dff9f7fe6ffffffffffffffffffffffffffffffffffe86ffffffffffffffffffffffd3e95ffffd2274fffffffffffa7ffe95fffffffffffa47fe7447a391c88469ed167646a2cf676431d0e86dfffffffffffffffffffffffffff522613085ffffffffffffffffff4f2713a934c1f92073fffffffff4f2753893fffffffff4c240fc734622d1685459e9147345a28f473429cce66cffffffea3ffffffe9affffffe9affffffe79ffffd3699ffffd3080ffffd3494ffffd0471ffa6ffe99ffa6bfe94ffa63fe80ffa0bfe7144a211087431e50a7543214f275421c8e46b5128542a04fa693a944fa75349441a0100754ba552c9448a09207f4aa4d2892411f4fe704ba592a944aa51269248a41047f411fcfa703b9d8ec753a1c4e6703a1cce270391bcde6afffffffffffffffffffffffffffffffffe89ffffffffffffffffffffffd549bffffd3688fffffffffffaabfe9bfffffffffffa6ffe8854aa150a35428d4e995429d469951a653287fffffffffffffffffffffffffff5125d2e77ffffffffffffffffff53279368150a552c76fffffffff5326d3c81fffffffff50a592a765127d3e8350a693a8050a753480502512875ffffffea2ffffffe97ffffffe97ffffffe77ffffd4ca1ffffd3c95ffffd3696ffffd0276ffa9bfea1ffa6ffe96ffa7bfe95ffa07fe765128542a04fa693a944fa75349441a01007552a3d1e7c47a25187747a3112773e1dcee6e47a351c7b46a1916744722d10763d9d0ec6d47a391a7b47221167646a2d0c743d9d8e86d3e1ecf6783d9e4f4713d9e8f2713c1c4e26bfffffffffffffffffffffffffffffffffe86ffffffffffffffffffffffd469affffd3479fffffffffffa93fe98fffffffffffa63fe855127d429a4fa0d3a8050a7540944d2012875fffffffffffffffffffffffffff4fa452a74ffffffffffffffffff4da6132804d2092871fffffffff4f261387efffffffff4ea4126734ba452a824aa09267d4b241287f4a1fd2470ffffffe9fffffffe91ffffffe95ffffffe74ffffd369affffd3082ffffd3294ffffd0071ffa7bfe9dffa63fe90ffa73fe93ff9fbfe734ba552c9448a09207f4aa4d2892411f4fe7047a351c7b46a1916744722d10763d9d0ec6d44a191079432110a72442150e753c9c8ea6b4622d167a45a15147345a290a733d1cce66c3b9d0ec713a1c8e66f3b1ccea70389bce06afffffffffffffffffffffffffffffffffe86ffffffffffffffffffffffd4898ffffd3085fffffffffffa8ffe9afffffffffffa6bfe79512853e9a50a813a944fa7506804d2510075fffffffffffffffffffffffffff4fa552274ffffffffffffffffff4f271307e4ea4d2073fffffffff4da653080fffffffff4d25104714ba5522824b251207f4aa4d047d4a248fe70ffffffe9fffffffe95ffffffe91ffffffe74ffffd3c9dffffd3893ffffd3090ffffcfc73ffa6ffe9affa67fe94ffa63fe82ffa03fe714ba592a944aa51269248a41047f411fcfa7047a391a7b47221167646a2d0c743d9d8e86d4622d167a45a15147345a290a733d1cce66c44a210c794421d0a754321508723c9d4e46b3b9d8e8713b1d4e6703a1cce46f389c0de6afffffffffffffffffffffffffffffffffe84ffffffffffffffffffffffd0682ffffd0472fffffffffffa0ffe82fffffffffffa0bfe723e1ecf6793d9e0f4713d9e8f0713c9c4e26bfffffffffffffffffffffffffff41a090472ffffffffffffffffff409f9007d401f4fe6ffffffffff40a00fc7dfffffffff401fcfa6f3b9d0e8723b1c4e66f3b1cce26f3a9c0e06affffffe83ffffffe82ffffffe82ffffffe72ffffd0280ffffcfc7dffffd007fffffcfa6fffa07fe80ffa03fe7fff9fbfe7dff9f7fe6f3b9d8ec753a1c4e6703a1cce270391bcde6a3e1ecf6783d9e4f4713d9e8f2713c1c4e26b3b9d0ec713a1c8e66f3b1ccea70389bce06a3b9d8e8713b1d4e6703a1cce46f389c0de6a371b4da6b369acd86a369b0d66a359a8d4693419ccc6632998ca6532198ca6532194c86431988c2612f184bc5e2c984be602e180b85d2c184c05f2e180ba5c2c178b85c2d174b65b2b984c0602e97cb85c2c178b85d2d970b45b2b978ba5c2d970b65a2b964b0582b960ae572b7fffffffffffffff29fffffffffffffe55297ffffffffffcabff297ffffffff954a85428fffffff2afffffff297fffe552a7fffe5428ffcabff2a7fca9ff2894ca45228948a2512813c9c4e25938964b23138984d24934924a229389a4c2493494492292c9249239289048221389a4d2513092492292c924a241248e482212c9449241249047221188a4522114884421ffffffffffffffffffffffffffffffffff217fffffffffffffffffffffe41207fffe401ffffffffffffc83ff207ffffffffffc81ff1f8e06e371a8dc6836198dc6c34198d46633197ffffffffffffffffffffffffff90480401fffffffffffffffffff8f8763d1d0f4743c1cfffffffff8f87a3b1d7ffffffff8f4783a1c8c45c2e160c0562d148c05a2b148bc542a147ffffff20fffffff207ffffff207ffffff1fffffe3e1effffe3b1d7fffe3d1e7fffe3a1cffc7dff1effc7bff1e7fc77ff1d7fc75ff1c8c46030178b8562d150b85a2b150b05229140e06e371a0dc6a36198dc6c35198d06633190c45c30158b8582d148c05a2f150ac522a140c4602e158c05e2d150b85a2c148ac54291409c4c26120984825118984a2411890462311084401f0f8783e1e0f074381b0d86436190d060361a0c86032180c05fffffff857ffff0b053fe16ff8502a140a04c241108838220f080342210078341c0d06830160a0482411ff0381c0c07030180a04018080200
end Sparse128

namespace Sparse128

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

end Sparse128

namespace Sparse128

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

end Sparse128

namespace Sparse128.Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def colorTable : Array (List (Fin 3)) := #[[],[0],[0,0],[0,0,0],[0,0,0,0,1],[0,0,0,1],[0,0,0,1,1],[0,0,0,1,2],[0,0,1],[0,0,1,1],[0,0,1,1,2],[0,0,1,1,2,2],[0,0,1,2],[0,1],[0,1,2],[0,1,2,2],[0,2],[1],[1,1],[1,1,2],[1,1,2,2],[1,2],[1,2,2],[1,2,2,2],[2],[2,2]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def patternTable : Nat := 0xc801ec8016c8014c800cc800ac00c0c0080c0040c0038c0030c0028c0020c0018c0010c0008c0006c0002b800bb8003b8001b8000b0003a8032a8030a8028a8020a801ca801aa8012a800ea8001a001ea000ea000ca0006a0002a0000980069001e9000a88380883408830088280882408820088180881408810088080880408802888020880188801088008880068800480038800308002c8002880024800208001c800148000c7801e7800e7800d7800c7800b7800a78006780037800278001780007000670005700047000370002700017000068038680306802c6802868024680206800c6800168000600386003260030600206001e6001c600186001460012600105851c58056503c05038a50388503805031e5031c50318503145031250310503005028e5028c5028a5028850282502805021e5021c50218502165021450212502105020650204502005001e5001c5001850012500104801e4801c4801848012480104800040006400044000240000383c03838838380383103830038200381f8381f0381e0381c0381b0381a8381a03818838180381203811038100301f8301f0301e0301c0301b0301a8301a0301883018030120301103010028038280302802028000203c0203802030020200180001001410000083800834008300082c0082800824008200081800814008100080c00808008040080300802008010080040800000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def smallQ : Nat := 0xd0407ea2645170a784800006c0000620000011247738d6f9925b58152d44d123ec3b550946c3058ee291f429d31f35b6a7d41052114ea1568c2d625c6abd4030aa9095f4a826fe793b3aca0482d2353b588374d253d6b0c90dd2614dbb28f55d3825a12c052a7109f5110230c354e72b402188d1fae3123a01582e58ba2cbb2529716b3596238d85f3a4b6105797414951526803ae4c1695d2020d348181cb86903e23c1ce91163293b7661843c46a210a823ca1bf1bac5e43309ba0669e23bdc43179ecf44e970c29976627abc4815dc9813e84446aaed5683510d28f5912a79a12291e2dea8f09f3fb94135da427d512afdbd1aaa68804ab92328ae259583723a544654a2c414370d19053e8611ba97755ecbb4f664a902284bdb99e8a68a271692050bcf05ccab9a961a29bbe3e22366c80472185e65546fe5751bfe3c980c9384e26bc1856dd3eb8f2b0964b8a5ae64372b2549fed09dcc6f8d84874329c1500c1dd1b06d85d2a6344ff46d7bae9500e8714681af2cb6c3238d5888215f842ba874b4b39e2b49f2aff18782e29749532dd52aaa50ac0f991791322a0b9d527ef502bd2b8fe02fa0340064e98212fc0ec89f2bea364d592687790e423582535d2697bea605f8d21de3a94595ca0df5d515ac4b04ca908069f2a131cca6495f28028104019d2401164618c5408c175892ef4e230f39231a40a8326f345854cc6fba652b78871e46f885e889219964d18e4eaca2d328fd462ccb24e95ea41f3510ed90026cab1f7d1011e38859397994044270338604bf14918c2b45752046046454fef17066caa8e189f26c77296b52c708aaf75fc641a15801e1b8f090cd73d411087ccce4461ae8e6858015838ee8a9987924cc3c884bd1f825e8fa3cae3579226d1ba3fb815a1321eaed9661256916e6b960886c7e822d0222b911cf88801b1ca1516555983a10065bd8e0294221803213ad6d01f9db81f819a2f7ca62fe7e111d2f9567304cc9790a4737488de1a284ddb34059801022cd89a55b18b170dcd5c9f90958a945cd934d28bd4067c8a2619953278fb993c7da4c332945abda8783378a2b8ac04e8553030ba82e5f542f6bdc3f4d0e1a69f1004ce4402467ccec8126c52bd07544d428efd4d4f64e0b824701f05c425f05c4d925951b4ff00143a45d33f40d1e9e04fc691e8ac9426c132081f9e02bc331b394d42c32843279e60d2014b06f1990ccffa7cfbce091e7a80c17f452d5fc55ca55160ddb32b63f8906af29a00ee77dcc3008be8443370a0126b14654ff0fc3ec5572ecc627b7e04bd688cfbd78ae5d3a0185505ffbd4ad70b741d141c30103959fead071b488c4625ab9be7a1b024a86d4a64bd8ca4055c8105352097154783cde521fd446618e4b1bcbbf467527a2ab87e3040dcb719d7978f3a40a16d5067f9e8351928a0b86c0691c959625107baac43017ea5df3aa02d206b56944828897238ca6e08137482bb19494e7a414356e148cd08e32f44b5635406841e273afaa5ec7b5281dd4cd0b9100929a835b9f4e68f7c444a0d15b52911c78e44f1ca205e3be2a1dd70e368a855f04d005d610330209b3ab982686ac31a1fd08d690bf0ab44659f7c02fb1e16f8fb088558812dab414f661101f38937be9552e17ae8c94e02a0cd1b95774f3106c964fed41af30a0d7988ab326c5599350ee14087d0728dce3b4ab45291a3bbb15bb7e403b6c2d66c6d3590f9148fa584107c24ad4e607a9710ae2bd4c63c7c63590e68d6b6c3fe258028bc2059899001c62033e0f9f2e82a0761651354710daadd800d4ec1390424dc7fc80471d4881f54fc3ec2133b68859b358ba222411936650d8988f650a80caf345590d96772a90adbc391bd92a84669e0518950ceacc408a695119ee20a21fe89458098888bc8e38fd2d39bd0c91c280242b212fe6e6056d911a59e5abf1ec0108d246a0e8b12c678c9fae474d2f55a3635365b0d80e6b62a98eda3f6f2684324290bd8ca038c96000eec8b7053807989232ea2a3b8a808436f1a2a9b327931f60a2037021762913c28a09ec8d0abacb363ef844aa2b23f488a8eb2d503d23445a681a29c09a0572f4894db393d5f32181e7208088c89515841d17ec2a16150846e4b5910849cd73c7d96ad17e3f9236c024031cd405e22576f76f068eeb8042c6402163154c038aa601c835812a1558892e4237147d8041a7a22025eed00498b2427dc8abd57d073b1601cab496f56040ebf922e79191011c103753d902d54412966214741480721483889f2230afe02bff8a20d518f9f60a1893ca255ed719796c4a59cb4ed803a3036aec2af374944474228d55205511043adf519bc9448281d18af4514e22b892edba842e82076b3ebbdf04481e06c96dd067161611135534cb614cb2170a46cdca88415b8d7485c11777d6785ed157ff75c88e3a6544d267a7131bfea057d943c474b191ea70507085442801740be8551daccf33de1059ef0843b599d27e515190ff589f9452643fd50117550da06a604010c63076522f8a10ae52050fe1dcc66cf13c83d89c149e833b054980d7d0c0ed285a58f46f4282630ef603c80d2cdae344ef20c1245c11569008c611f855a40431847d38ee10ad6dfb866be4a4627d2148bcb31e1dd58f0eec2917950764152d204856902440ec82928a5bea3787d8a296fc8de1f5019f46aef9449993f4a09af263989ff0b02c9875a54abb1d090f73569a1f42833235c42c7c541781e8c784d41f991415a0f60e1e6d14662c4a331641c3cd976125508d4034be0e9303919a2717788484535024ec40bd32d5063caa0d537869551a922c658f91eb00af9044d541235dec687c6948b07478d4f98408a9050500f297d83c977a2da92853e034b3304dfa45097a52337ba2080d8687a066414ff7c07a9918e010d17a3ed43b696235f2ae1af9568451f160ce5da44f3a61190cd186ec38467ca414b1f1279f2880379c801bce2049f7e024fbe821b4281058d27a99761273288b93ab989561446f6f900000103745e8000004000000
private def largeQ : Nat := 0x3f6271a05d923d34042466bf802d7adb102fa6a0c201a931c740c554fb883073396b09a37274200a4ce8b406b69c64835aeea1b04c229fda0bde922bc0aa1df5181426b87502a2c8e9601e61ebdc12795e9480a8012ff005554776013463d5c1475ee768067a17b1016b923ba9321981948d942d199070c886720d94c4321056f72ed0567a95ba0a9997e11df1b0cd205abddca41ae8b4929a6ad4fef07bf40c2a26a8c15140999d0fe933363b2907ad7fc620389575dc46a30dcc90f2745c310eace0da43712db9c7b1ffbeb82b81434b0139b883e30528da9c026168078176fddfd0ab4d336e14925242451c389b18a33b994d144f81c9207fea456c07e4638d81f80a9190424dc11e07a1e36d43cfe86b4812e321c102566754e0ba2a0594072e43fb80ba3362b02709444e091642324047f4704801602f4f00aed9f3e
private def denQ : Nat := 0x9502f8ffd2a05f1ff2540be3fc773593ff12a05f1fc3b9ac9ff09502f8fc1dcd64ff05f5e0ffc0ee6b27f02faf07fc0773593f01312cffc0098967f001312cfc0026259f0007a11fc001312cf0003d08fc000989670001e847c00061a7f0001312cc0003d08f0000c34fc0002625900007a11c0001869f00004e1fc0001312c00003d08c0000c34f0000270fc000061a700000f4200000270f00000031c0000006300000000400000000
private def denIDs : Nat := 0x7e69219a39a79e09279e79a59a49e48639e29679a69a39e79a08e79268679209a79a79e48277a39a69e79e48a49659e49269249a79e49db71d08311a65969a69869a69769969159668f69569a61a58f61368d61a61965a69a69949739469961a65865a61365a61765051969869765869a6593d869a69969a69a69769855769a68a5da6995d769a65969a65949a69969065a65a59a65a59a69769a69369269a65965861a69a69561549868b1d065769a6585da65a61969a69a69a69a3966995196196966596996976594da65755a69659969a59a69969a3d92d868a69961255865969a69861251a65a65a69669a69a6976516935d95cb49a6995da5d365968565451a5d245a5d75da6995915da61a65a68f59369969955968a69a59969865a61865151a59769a61965a69355569069655955a55a59365865869269a69a3d565965a61069965a51a5d761a65069659765a69a51969a69a6595d769a61a3da69961955865a69a39315669065a19568e65a65765669849a69869a49949a61769a6582d569968969a65a69a51a65668e1594d769969a69169755a59a6976974d96965975985da65a61a41269838e69a65665960c21a69a49a5976156955cb6174da65565a65a69a65665469961969a59a69a69965a69765669a69969969965765369a69a69969945969a69869a69a59a65961951a61665865869a61a65a69959a69665a65a49a69569865a6195d96985d65d965769a65a65965969969a69265969969449969a41869755a51269a65861a69965a5d664a290416559618699059000
private def phIDs : Nat := 0x6e4b8ee2b86e0b7edeb76dcb6edab66d8b5ed6b5403b52d3b4ad1b42cfb3acdb32cbb2ac9b22c7b1ac5b12c3b0ac1b02bfafabdaf2bbae802ae6b8adeb6ad400
private def rqNum (i : ℕ) : ℤ :=
 let z := if i<693 then packedEntry smallQ i 25 else packedEntry largeQ (i-693) 35
 if z%2=0 then (z/2:ℕ) else -((z/2:ℕ):ℤ)-1
private def rqDen (i : ℕ) := packedEntry denQ (packedEntry denIDs i 6) 34 + 1
private def rqGood (i : ℕ) := decide ((rqNum i).natAbs.Coprime (rqDen i))
private def rqTile (g : ℕ) := (List.range 16).all fun k=>rqGood (16*g+k)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rqTiles (t : Fin 48) : rqTile t=true := by fin_cases t <;> decide +kernel
private theorem rqProof (i : ℕ) (h : i<766) : (rqNum i).natAbs.Coprime (rqDen i) := by
 have hp := List.all_eq_true.mp (rqTiles ⟨i/16,by omega⟩) (i%16) (List.mem_range.mpr (by omega))
 change rqGood (16*(i/16)+i%16)=true at hp
 have e : 16*(i/16)+i%16=i := by omega
 exact of_decide_eq_true (e ▸ hp)
private def rq (i : ℕ) : ℚ := if h:i<766 then
 ⟨rqNum i,rqDen i,by simp [rqDen],rqProof i h⟩ else 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def probeTypes : Nat := 0xccb00bcc8bc8008cc5c05005cc20023eb02b028ce5ae58e516502591f2df01fcdc01ccd9b59a19699319199019cd3953253010ccdb0d34d00dcc7047cc4004cc1881081001cea66a02a027ce4ca4ba4a642a42241e4024ce1021cde99e85e75e61e51e11e0de01ecdb01bcd8c587d8598558398018cd29d281249241201200fccca8c5cc00ccc9009cc66c6006cc3703003cc07804c0440000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rt (i : ℕ) : Pattern :=
 let a:=packedEntry patternTable i 20
 ⟨colorTable[a >>> 15]?.getD [], a%32768⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def pt (i : ℕ) : Probe :=
 let a:=packedEntry probeTypes i 12
 ⟨⟨(a%64)%3, Nat.mod_lt _ (by decide)⟩,(a%64)/3,rq (packedEntry phIDs (a >>> 6) 10)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def fv (q : List Pattern) (v : List Nat) : List (Pattern × ℚ) := List.zipWith (fun p i => (p,rq i)) q v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
(723917,.addMarg (rt 0)),
(985063,.profile (rt 0) [pt 4,pt 58,pt 92] (rq 687)),
(723917,.addMarg (rt 1)),
(6962379117,.addMarg (rt 115)),
(-7294288718,.addMarg (rt 114)),
(-1125630064,.addMarg (rt 19)),
(-13352552300,.addMarg (rt 129)),
(7831858665,.addMarg (rt 127)),
(-95661958,.addMarg (rt 123)),
(-4393671874,.addMarg (rt 63)),
(18406170893,.addMarg (rt 62)),
(-2665620951,.addMarg (rt 60)),
(44138877120,.addMarg (rt 113)),
(29605866261,.addMarg (rt 112)),
(-53488570826,.addMarg (rt 111)),
(1069077339,.addMarg (rt 110)),
(41370824261,.addMarg (rt 109)),
(-23769500998,.addMarg (rt 108)),
(3664279909,.addMarg (rt 107)),
(-34992777196,.addMarg (rt 106)),
(-31774350055,.addMarg (rt 105)),
(1457486162,.addMarg (rt 104)),
(9426383241,.square (rt 124) (fv [(rt 0),(rt 193),(rt 152)] [4,5,6]) none),
(11890216011,.square (rt 60) (fv [(rt 154),(rt 199),(rt 193),(rt 153)] [7,8,9,10]) none),
(-1164401053,.addMarg (rt 69)),
(22188608606,.addMarg (rt 68)),
(6639480252,.addMarg (rt 67)),
(-24893182326,.addMarg (rt 66)),
(7784200028,.addMarg (rt 65)),
(3346281796,.square (rt 19) (fv [(rt 151),(rt 192),(rt 191),(rt 150)] [11,12,13,14]) (some (1,0))),
(-8363873401,.addMarg (rt 29)),
(4482331471,.addMarg (rt 28)),
(-4289358610,.addMarg (rt 27)),
(10944764530,.host (rt 102)),
(124447020054,.host (rt 103)),
(11578167058,.square (rt 172) (fv [(rt 13),(rt 16),(rt 18),(rt 6)] [15,16,17,18]) none),
(6879028314,.square (rt 171) (fv [(rt 10),(rt 16),(rt 17),(rt 7)] [19,20,21,22]) none),
(17025443426,.mass (rt 76) 2 true),
(2411600759,.mass (rt 73) 2 true),
(583398045,.mass (rt 70) 2 false),
(7884175882,.square (rt 131) (fv [(rt 159),(rt 162)] [23,24]) none),
(18781907109,.square (rt 136) (fv [(rt 7),(rt 16),(rt 18)] [25,26,27]) none),
(9460756947,.square (rt 130) (fv [(rt 157),(rt 160),(rt 163)] [28,29,29]) none),
(134273138644,.square (rt 133) (fv [(rt 11),(rt 16),(rt 18)] [30,31,32]) none),
(29913661656,.mass (rt 92) 0 true),
(2344660020,.mass (rt 91) 0 true),
(3078077935,.mass (rt 81) 1 true),
(9532603305,.square (rt 130) (fv [(rt 163),(rt 12),(rt 14)] [33,34,35]) none),
(13559629275,.square (rt 131) (fv [(rt 160),(rt 9),(rt 11)] [36,37,38]) none),
(6066916279,.square (rt 115) (fv [(rt 147),(rt 184),(rt 182)] [39,40,41]) none),
(14542950621,.square (rt 132) (fv [(rt 162),(rt 163),(rt 14)] [42,43,44]) none),
(144361624431,.square (rt 135) (fv [(rt 157),(rt 9),(rt 18)] [45,46,47]) none),
(84156090728,.square (rt 133) (fv [(rt 165),(rt 14),(rt 18)] [48,49,50]) none),
(67722148347,.square (rt 133) (fv [(rt 165),(rt 9),(rt 18)] [51,52,53]) none),
(190670897222,.square (rt 132) (fv [(rt 163),(rt 16),(rt 18)] [54,55,56]) none),
(3805456140,.square (rt 131) (fv [(rt 165),(rt 9),(rt 16)] [57,58,59]) none),
(78647924,.square (rt 131) (fv [(rt 159),(rt 11),(rt 14),(rt 162)] [60,61,62,63]) none),
(103415128892,.square (rt 134) (fv [(rt 165),(rt 9),(rt 16),(rt 163)] [64,65,66,67]) none),
(36486990688,.square (rt 132) (fv [(rt 157),(rt 162),(rt 14),(rt 159)] [68,69,70,71]) none),
(52435701329,.square (rt 135) (fv [(rt 165),(rt 9),(rt 16),(rt 7)] [72,73,74,75]) none),
(86489142930,.square (rt 139) (fv [(rt 162),(rt 165),(rt 16),(rt 12)] [76,77,78,79]) none),
(45289571350,.square (rt 137) (fv [(rt 162),(rt 165),(rt 9),(rt 16)] [80,81,82,83]) none),
(48612714040,.square (rt 134) (fv [(rt 163),(rt 165),(rt 16),(rt 14)] [84,85,86,87]) none),
(16551003333,.square (rt 131) (fv [(rt 157),(rt 166),(rt 18),(rt 7)] [88,89,90,91]) none),
(81170441251,.square (rt 138) (fv [(rt 159),(rt 165),(rt 16),(rt 14)] [92,93,94,95]) none),
(45384751823,.square (rt 140) (fv [(rt 165),(rt 7),(rt 16),(rt 157)] [96,97,98,99]) none),
(36898220517,.square (rt 131) (fv [(rt 159),(rt 7),(rt 14),(rt 160)] [100,101,102,103]) none),
(14021980171,.square (rt 133) (fv [(rt 157),(rt 163),(rt 14),(rt 7)] [104,105,106,107]) none),
(246855375807,.square (rt 139) (fv [(rt 159),(rt 165),(rt 12),(rt 16)] [108,109,110,111]) none),
(10587090772,.square (rt 132) (fv [(rt 163),(rt 7),(rt 14),(rt 157)] [112,113,114,115]) none),
(41799323225,.square (rt 132) (fv [(rt 159),(rt 163),(rt 9),(rt 12)] [116,117,118,119]) none),
(164780504651,.square (rt 131) (fv [(rt 166),(rt 14),(rt 18),(rt 160)] [120,121,122,123]) none),
(19622356424,.square (rt 130) (fv [(rt 159),(rt 166),(rt 18),(rt 12)] [124,125,126,127]) none),
(50908664637,.square (rt 114) (fv [(rt 147),(rt 144),(rt 180),(rt 185)] [128,129,130,131]) none),
(18650301157,.square (rt 114) (fv [(rt 0),(rt 144),(rt 182)] [132,133,133]) none),
(8610251817,.addMarg (rt 101)),
(-103663831878,.addMarg (rt 100)),
(28640764016,.addMarg (rt 99)),
(4281987959,.addMarg (rt 98)),
(15295327501,.addMarg (rt 97)),
(-169044987622,.addMarg (rt 96)),
(58735579801,.addMarg (rt 95)),
(3115785139,.addMarg (rt 94)),
(2777425705,.addMarg (rt 93)),
(-5857186573,.addMarg (rt 92)),
(3806332610,.addMarg (rt 91)),
(-64771664749,.addMarg (rt 90)),
(-17641981324,.addMarg (rt 89)),
(6174799477,.addMarg (rt 88)),
(5763691348,.addMarg (rt 87)),
(-18409629845,.addMarg (rt 86)),
(9617888542,.addMarg (rt 85)),
(17639770520,.addMarg (rt 84)),
(3420812373,.addMarg (rt 83)),
(25939849933,.addMarg (rt 82)),
(20492092524,.addMarg (rt 81)),
(9219426633,.addMarg (rt 80)),
(17394239133,.addMarg (rt 79)),
(2896461764,.addMarg (rt 78)),
(13517897977,.addMarg (rt 77)),
(-5187385162,.addMarg (rt 76)),
(173418313,.addMarg (rt 75)),
(-14040249479,.addMarg (rt 74)),
(15836675581,.addMarg (rt 73)),
(-9055012147,.addMarg (rt 72)),
(-4053501218,.addMarg (rt 71)),
(3230875963,.addMarg (rt 70)),
(7354107605,.union2 (rt 99) 4 2),
(140787045845,.union2 (rt 96) 2 1),
(38937301292,.union2 (rt 96) 3 1),
(42421597690,.union2 (rt 95) 3 0),
(15659613133,.union2 (rt 95) 4 3),
(12761226993,.union2 (rt 94) 2 1),
(54685188579,.union2 (rt 94) 4 2),
(28303843514,.union2 (rt 93) 4 2),
(100923502266,.union2 (rt 92) 4 2),
(11160583355,.union2 (rt 91) 4 2),
(10728491050,.union2 (rt 90) 2 1),
(13034533578,.union2 (rt 88) 2 0),
(58546390141,.union2 (rt 88) 3 0),
(8522289671,.union2 (rt 86) 2 0),
(27100536332,.union2 (rt 86) 4 1),
(30990410221,.union2 (rt 85) 4 1),
(23553836526,.union2 (rt 84) 2 0),
(156806464231,.union2 (rt 84) 3 0),
(43057352187,.union2 (rt 83) 2 1),
(86746041379,.union2 (rt 83) 3 0),
(29924931235,.union2 (rt 83) 3 1),
(85143732918,.union2 (rt 81) 2 0),
(111957639379,.union2 (rt 81) 2 1),
(3174700619,.union2 (rt 81) 4 3),
(37281202077,.union2 (rt 80) 3 1),
(2383266946,.union2 (rt 80) 4 3),
(982363944,.union2 (rt 79) 2 0),
(27585887336,.union2 (rt 76) 4 3),
(3971595365,.union2 (rt 75) 4 3),
(16154532420,.union2 (rt 74) 2 0),
(33820329716,.union2 (rt 73) 2 1),
(33828965881,.union2 (rt 73) 3 1),
(61300097,.union2 (rt 72) 3 0),
(11361470369,.union2 (rt 71) 2 0),
(8047233059,.square (rt 63) (fv [(rt 196),(rt 193)] [134,135]) (some (2,0))),
(38223834387,.square (rt 63) (fv [(rt 196),(rt 195)] [136,137]) (some (2,0))),
(6066203291,.square (rt 131) (fv [(rt 0),(rt 160),(rt 11)] [138,139,139]) none),
(2576747472,.square (rt 132) (fv [(rt 0),(rt 159),(rt 9)] [140,141,142]) none),
(62559399566,.square (rt 133) (fv [(rt 0),(rt 162),(rt 12)] [143,144,145]) none),
(70385245160,.square (rt 135) (fv [(rt 0),(rt 159),(rt 9)] [146,147,148]) none),
(56579564567,.square (rt 132) (fv [(rt 0),(rt 163),(rt 12),(rt 14)] [149,150,151,152]) none),
(19215026611,.square (rt 134) (fv [(rt 0),(rt 162),(rt 14),(rt 163)] [153,154,155,156]) none),
(65315662791,.square (rt 63) (fv [(rt 0),(rt 193)] [157,158]) (some (2,0))),
(689913236,.square (rt 62) (fv [(rt 0),(rt 194)] [159,160]) (some (2,1))),
(11539915420,.square (rt 62) (fv [(rt 0),(rt 196)] [161,162]) (some (2,1))),
(16660108935,.square (rt 62) (fv [(rt 0),(rt 195),(rt 194)] [163,164,165]) (some (2,1))),
(8827312932,.square (rt 62) (fv [(rt 0),(rt 196),(rt 195)] [166,167,168]) (some (2,1))),
(11204266760,.square (rt 115) (fv [(rt 119),(rt 117),(rt 183)] [169,170,171]) none),
(5422170308,.square (rt 114) (fv [(rt 119),(rt 117),(rt 143)] [172,173,174]) none),
(678275055,.square (rt 189) (fv [(rt 165),(rt 167),(rt 16)] [175,176,177]) none),
(231423792063,.square (rt 188) (fv [(rt 165),(rt 13),(rt 17),(rt 159)] [178,179,180,181]) none),
(11292736514,.square (rt 189) (fv [(rt 161),(rt 164),(rt 167),(rt 13)] [182,183,184,185]) none),
(41182746860,.square (rt 187) (fv [(rt 164),(rt 13),(rt 15),(rt 158)] [186,187,188,189]) none),
(57645922217,.square (rt 114) (fv [(rt 120),(rt 118),(rt 143),(rt 145)] [190,191,192,193]) none),
(37558781453,.square (rt 189) (fv [(rt 164),(rt 165),(rt 14),(rt 16)] [194,195,196,197]) none),
(4942872304,.density (rt 64) true),
(10603383093,.square (rt 114) (fv [(rt 192),(rt 120),(rt 117),(rt 144)] [198,199,200,201]) none),
(24325608929,.harmonic (rt 19) 0 2 (rq 688)),
(9150749435,.square (rt 115) (fv [(rt 117),(rt 141),(rt 179)] [202,203,203]) none),
(61754119110,.square (rt 115) (fv [(rt 147),(rt 144),(rt 185),(rt 117)] [204,205,206,207]) none),
(23182016770,.square (rt 114) (fv [(rt 118),(rt 117),(rt 149),(rt 185)] [208,209,210,211]) none),
(157429663,.square (rt 115) (fv [(rt 120),(rt 141),(rt 179),(rt 117)] [212,213,213,214]) none),
(42744243788,.square (rt 114) (fv [(rt 207),(rt 206),(rt 205)] [215,216,217]) none),
(67419445218,.square (rt 137) (fv [(rt 200),(rt 201),(rt 202)] [218,218,219]) none),
(32811353504,.square (rt 137) (fv [(rt 0),(rt 202)] [220,221]) none),
(6296673707,.square (rt 133) (fv [(rt 200),(rt 12)] [222,223]) none),
(41258809942,.square (rt 130) (fv [(rt 202),(rt 16),(rt 18)] [224,225,226]) none),
(10614239615,.square (rt 130) (fv [(rt 157),(rt 165),(rt 166),(rt 202)] [227,228,229,230]) none),
(55452496539,.square (rt 132) (fv [(rt 201),(rt 202),(rt 12),(rt 11)] [231,232,233,234]) none),
(27679612182,.square (rt 137) (fv [(rt 200),(rt 202),(rt 157),(rt 160)] [235,236,237,238]) none),
(22296567372,.addMarg (rt 59)),
(17245841739,.addMarg (rt 58)),
(7427307343,.addMarg (rt 57)),
(-4483198160,.addMarg (rt 56)),
(6079032425,.addMarg (rt 55)),
(-129445958,.addMarg (rt 54)),
(57589564298,.addMarg (rt 53)),
(-99497302224,.addMarg (rt 52)),
(59894332623,.addMarg (rt 51)),
(-15210656260,.addMarg (rt 50)),
(-2483830733,.addMarg (rt 49)),
(-4836523690,.addMarg (rt 48)),
(16607687056,.addMarg (rt 47)),
(20484028445,.addMarg (rt 46)),
(3529105633,.addMarg (rt 45)),
(931259379,.addMarg (rt 44)),
(-10605113891,.addMarg (rt 43)),
(-118169316,.addMarg (rt 42)),
(22374800157,.union2 (rt 56) 3 1),
(18740673820,.union2 (rt 55) 4 2),
(1844036770,.union2 (rt 54) 4 3),
(13805128888,.union2 (rt 48) 3 0),
(80223627821,.union2 (rt 48) 3 2),
(25610025027,.union2 (rt 47) 3 2),
(95712129353,.union2 (rt 47) 4 2),
(3537608367,.union2 (rt 46) 4 1),
(9037642475,.union2 (rt 45) 4 1),
(21138957933,.union2 (rt 44) 3 2),
(7132660100,.union2 (rt 43) 3 1),
(3405530817,.union2 (rt 42) 4 2),
(33867260784,.square (rt 127) (fv [(rt 4),(rt 3)] [23,24]) (some (2,1))),
(348993190356,.square (rt 129) (fv [(rt 195),(rt 193)] [239,240]) (some (2,0))),
(896246087,.square (rt 130) (fv [(rt 0),(rt 202),(rt 157)] [241,242,243]) none),
(8190824574,.square (rt 130) (fv [(rt 0),(rt 200),(rt 163)] [244,245,246]) none),
(12460440932,.square (rt 132) (fv [(rt 0),(rt 200),(rt 157)] [247,248,249]) none),
(33975493267,.square (rt 135) (fv [(rt 0),(rt 201),(rt 7)] [250,251,252]) none),
(20442420802,.square (rt 131) (fv [(rt 0),(rt 200),(rt 157)] [253,254,255]) none),
(68896124258,.square (rt 133) (fv [(rt 0),(rt 201),(rt 7)] [256,257,258]) none),
(88921458006,.square (rt 132) (fv [(rt 0),(rt 202),(rt 11)] [259,260,261]) none),
(9644251365,.square (rt 130) (fv [(rt 0),(rt 202),(rt 157)] [262,263,264]) none),
(177277405786,.square (rt 139) (fv [(rt 0),(rt 201),(rt 7)] [265,266,267]) none),
(27741155218,.square (rt 139) (fv [(rt 0),(rt 202),(rt 14)] [268,269,270]) none),
(61228145040,.square (rt 135) (fv [(rt 0),(rt 200),(rt 157),(rt 201)] [271,272,273,274]) none),
(8158543910,.square (rt 130) (fv [(rt 0),(rt 202),(rt 157),(rt 159)] [275,276,277,278]) none),
(122885272187,.square (rt 136) (fv [(rt 0),(rt 201),(rt 7),(rt 200)] [279,280,281,282]) none),
(6792153765,.harmonic (rt 115) 2 2 (rq 689)),
(66929158600,.harmonic (rt 114) 2 2 (rq 689)),
(18434368845,.square (rt 127) (fv [(rt 0),(rt 195)] [283,284]) (some (2,1))),
(277180441,.square (rt 133) (fv [(rt 200),(rt 162),(rt 12)] [285,286,287]) none),
(99294925220,.square (rt 135) (fv [(rt 202),(rt 157),(rt 18)] [288,289,290]) none),
(42798686668,.square (rt 137) (fv [(rt 202),(rt 162),(rt 16)] [291,292,293]) none),
(94946384369,.square (rt 138) (fv [(rt 201),(rt 162),(rt 12),(rt 7)] [294,295,296,297]) none),
(18291318347,.square (rt 132) (fv [(rt 165),(rt 12),(rt 18),(rt 200)] [298,299,300,301]) none),
(60793010613,.square (rt 132) (fv [(rt 200),(rt 202),(rt 163),(rt 11)] [302,303,304,305]) none),
(7577823684,.square (rt 115) (fv [(rt 148),(rt 205),(rt 203),(rt 183)] [306,307,307,306]) none),
(2406730903,.square (rt 130) (fv [(rt 200),(rt 201),(rt 11),(rt 163)] [308,309,310,311]) none),
(89829183261,.square (rt 135) (fv [(rt 202),(rt 12),(rt 14),(rt 159)] [312,313,314,315]) none),
(18335288150,.square (rt 133) (fv [(rt 157),(rt 163),(rt 7),(rt 201)] [316,317,318,319]) none),
(20008149222,.square (rt 137) (fv [(rt 200),(rt 160),(rt 165),(rt 9)] [320,321,322,323]) none),
(177043441844,.square (rt 136) (fv [(rt 165),(rt 12),(rt 18),(rt 201)] [324,325,326,327]) none),
(17368042633,.square (rt 132) (fv [(rt 202),(rt 159),(rt 12),(rt 11)] [328,329,330,331]) none),
(6951353247,.square (rt 133) (fv [(rt 200),(rt 159),(rt 12),(rt 11)] [332,333,334,335]) none),
(17076030402,.square (rt 132) (fv [(rt 202),(rt 159),(rt 9),(rt 7)] [336,337,338,339]) none),
(32642034864,.square (rt 133) (fv [(rt 201),(rt 157),(rt 163),(rt 11)] [340,341,342,343]) none),
(3331681232,.square (rt 114) (fv [(rt 147),(rt 183),(rt 207),(rt 143)] [344,345,346,347]) none),
(31958671420,.square (rt 139) (fv [(rt 202),(rt 157),(rt 165),(rt 9)] [348,349,350,351]) none),
(24810199579,.square (rt 135) (fv [(rt 201),(rt 157),(rt 18),(rt 16)] [352,353,354,355]) none),
(63846883881,.square (rt 131) (fv [(rt 201),(rt 166),(rt 18),(rt 9)] [356,357,358,359]) none),
(8566436978,.profile (rt 140) [pt 3,pt 10,pt 13,pt 24,pt 44,pt 59,pt 61,pt 66,pt 77,pt 84,pt 92,pt 94,pt 99,pt 101] (rq 741)),
(7024171545,.profile (rt 139) [pt 4,pt 8,pt 16,pt 30,pt 33,pt 51,pt 56,pt 60,pt 67,pt 72,pt 84,pt 93,pt 96,pt 97,pt 100] (rq 742)),
(10941586717,.profile (rt 138) [pt 0,pt 8,pt 13,pt 24,pt 41,pt 44,pt 59,pt 60,pt 67,pt 68,pt 78,pt 88,pt 93,pt 94,pt 99] (rq 743)),
(11732639838,.profile (rt 139) [pt 0,pt 8,pt 16,pt 24,pt 33,pt 51,pt 56,pt 60,pt 67,pt 72,pt 88,pt 93,pt 96,pt 99,pt 100] (rq 744)),
(4089702163,.profile (rt 138) [pt 0,pt 10,pt 13,pt 24,pt 41,pt 44,pt 59,pt 61,pt 67,pt 68,pt 78,pt 88,pt 92,pt 94,pt 99] (rq 743)),
(5004180906,.profile (rt 139) [pt 4,pt 10,pt 15,pt 29,pt 41,pt 44,pt 56,pt 61,pt 64,pt 72,pt 84,pt 92,pt 96,pt 97,pt 101] (rq 745)),
(3011418698,.profile (rt 134) [pt 0,pt 8,pt 16,pt 24,pt 33,pt 44,pt 59,pt 60,pt 67,pt 75,pt 79,pt 88,pt 93,pt 94,pt 99,pt 100] (rq 746)),
(17300947830,.profile (rt 136) [pt 4,pt 10,pt 16,pt 21,pt 30,pt 39,pt 49,pt 53,pt 56,pt 61,pt 64,pt 72,pt 84,pt 92,pt 96,pt 97] (rq 747)),
(2061668129,.profile (rt 139) [pt 0,pt 8,pt 14,pt 25,pt 34,pt 51,pt 59,pt 60,pt 67,pt 78,pt 88,pt 93,pt 94,pt 99,pt 100] (rq 748)),
(2993209428,.profile (rt 134) [pt 4,pt 10,pt 13,pt 30,pt 41,pt 44,pt 59,pt 61,pt 64,pt 78,pt 80,pt 84,pt 92,pt 94,pt 97,pt 101] (rq 749)),
(1418026876,.profile (rt 137) [pt 4,pt 10,pt 13,pt 30,pt 41,pt 46,pt 59,pt 61,pt 64,pt 68,pt 78,pt 87,pt 92,pt 94,pt 99,pt 100] (rq 690)),
(2145836441,.profile (rt 135) [pt 4,pt 10,pt 16,pt 18,pt 30,pt 33,pt 44,pt 53,pt 59,pt 61,pt 64,pt 72,pt 84,pt 92,pt 96,pt 97,pt 100] (rq 750)),
(496046648,.profile (rt 137) [pt 4,pt 8,pt 13,pt 30,pt 35,pt 47,pt 59,pt 60,pt 67,pt 68,pt 78,pt 85,pt 93,pt 94,pt 99,pt 100] (rq 751)),
(2419106695,.profile (rt 133) [pt 4,pt 10,pt 16,pt 18,pt 30,pt 33,pt 51,pt 53,pt 56,pt 61,pt 64,pt 72,pt 79,pt 84,pt 93,pt 96,pt 97] (rq 752)),
(5814428777,.profile (rt 133) [pt 0,pt 8,pt 13,pt 23,pt 24,pt 33,pt 44,pt 55,pt 59,pt 60,pt 67,pt 78,pt 79,pt 88,pt 93,pt 94,pt 99] (rq 753)),
(1099714887,.profile (rt 135) [pt 4,pt 8,pt 16,pt 18,pt 30,pt 33,pt 51,pt 53,pt 59,pt 60,pt 65,pt 74,pt 84,pt 93,pt 96,pt 97,pt 100] (rq 754)),
(633762672,.profile (rt 133) [pt 0,pt 10,pt 16,pt 23,pt 24,pt 33,pt 51,pt 55,pt 57,pt 60,pt 67,pt 72,pt 79,pt 88,pt 93,pt 94,pt 99] (rq 755)),
(335842221,.profile (rt 132) [pt 4,pt 8,pt 16,pt 18,pt 30,pt 33,pt 50,pt 53,pt 59,pt 60,pt 64,pt 76,pt 79,pt 84,pt 93,pt 96,pt 97,pt 100] (rq 756)),
(596862957,.profile (rt 132) [pt 0,pt 8,pt 16,pt 19,pt 24,pt 33,pt 51,pt 53,pt 59,pt 60,pt 67,pt 78,pt 79,pt 88,pt 93,pt 94,pt 99,pt 100] (rq 691)),
(1824704261,.profile (rt 132) [pt 0,pt 8,pt 16,pt 23,pt 24,pt 33,pt 48,pt 53,pt 59,pt 60,pt 67,pt 73,pt 79,pt 88,pt 93,pt 94,pt 99,pt 100] (rq 692)),
(1129031848,.profile (rt 135) [pt 0,pt 8,pt 16,pt 20,pt 30,pt 36,pt 51,pt 54,pt 59,pt 60,pt 67,pt 78,pt 88,pt 93,pt 94,pt 99,pt 100] (rq 757)),
(439514143,.profile (rt 131) [pt 4,pt 10,pt 16,pt 22,pt 30,pt 40,pt 44,pt 53,pt 59,pt 61,pt 64,pt 68,pt 72,pt 79,pt 84,pt 89,pt 93,pt 94,pt 97] (rq 758)),
(4944419098,.square (rt 125) (fv [(rt 4),(rt 152)] [360,361]) (some (2,0))),
(37964065090,.square (rt 129) (fv [(rt 3),(rt 155)] [362,363]) (some (2,0))),
(8299209215,.square (rt 123) (fv [(rt 5),(rt 4),(rt 156)] [364,365,366]) (some (1,0))),
(28861860183,.square (rt 127) (fv [(rt 3),(rt 156),(rt 155)] [367,368,369]) (some (2,1))),
(16707323280,.square (rt 126) (fv [(rt 5),(rt 155),(rt 194)] [370,371,372]) (some (1,0))),
(42905992303,.square (rt 126) (fv [(rt 4),(rt 152),(rt 194)] [373,374,375]) (some (1,0))),
(3574188865,.square (rt 127) (fv [(rt 3),(rt 152),(rt 194)] [376,377,378]) (some (2,0))),
(55325757545,.square (rt 128) (fv [(rt 4),(rt 3),(rt 193)] [379,380,381]) (some (1,0))),
(27432872925,.square (rt 127) (fv [(rt 156),(rt 195),(rt 193)] [382,383,384]) (some (2,0))),
(5227961638,.square (rt 123) (fv [(rt 4),(rt 3),(rt 193),(rt 194)] [385,386,387,388]) (some (1,0))),
(13798168293,.square (rt 127) (fv [(rt 155),(rt 152),(rt 193),(rt 194)] [389,390,390,389]) (some (2,1))),
(5806087683,.square (rt 124) (fv [(rt 3),(rt 155),(rt 194),(rt 193)] [391,392,393,394]) (some (2,1))),
(15797314814,.square (rt 132) (fv [(rt 0),(rt 201),(rt 7),(rt 159)] [395,396,397,398]) none),
(55081090443,.square (rt 114) (fv [(rt 192),(rt 144),(rt 207),(rt 182)] [399,400,401,400]) none),
(3693071456,.square (rt 123) (fv [(rt 0),(rt 5),(rt 155)] [402,403,404]) (some (1,0))),
(32321657653,.square (rt 125) (fv [(rt 0),(rt 3),(rt 152)] [405,406,407]) (some (2,0))),
(109426310198,.square (rt 127) (fv [(rt 0),(rt 156),(rt 195)] [408,409,409]) (some (2,1))),
(12622626117,.square (rt 129) (fv [(rt 0),(rt 4),(rt 155)] [410,411,412]) (some (2,0))),
(3153633664,.square (rt 127) (fv [(rt 0),(rt 152),(rt 193)] [413,414,414]) (some (2,1))),
(32417449262,.square (rt 127) (fv [(rt 0),(rt 4),(rt 193)] [415,416,417]) (some (2,1))),
(27088635645,.square (rt 129) (fv [(rt 0),(rt 4),(rt 155),(rt 3)] [418,419,420,421]) (some (1,0))),
(25935454379,.square (rt 123) (fv [(rt 0),(rt 3),(rt 156),(rt 195)] [422,423,424,425]) (some (1,0))),
(2680407173,.square (rt 123) (fv [(rt 156),(rt 155),(rt 193),(rt 0)] [426,427,428,429]) (some (2,0))),
(17945216679,.square (rt 126) (fv [(rt 0),(rt 4),(rt 155),(rt 194)] [430,431,432,433]) (some (2,1))),
(35649210289,.square (rt 115) (fv [(rt 0),(rt 116),(rt 204)] [434,435,436]) none),
(24768907217,.square (rt 175) (fv [(rt 165),(rt 7),(rt 14)] [437,438,439]) none),
(95438893355,.square (rt 173) (fv [(rt 202),(rt 7),(rt 15),(rt 200)] [440,441,442,443]) none),
(8603705995,.square (rt 174) (fv [(rt 162),(rt 165),(rt 6),(rt 16)] [444,445,446,447]) none),
(12085813391,.square (rt 19) (fv [(rt 169),(rt 181),(rt 178),(rt 207)] [448,449,450,451]) none),
(103684605036,.square (rt 171) (fv [(rt 11),(rt 16),(rt 18),(rt 165)] [452,453,454,455]) none),
(22269858298,.square (rt 176) (fv [(rt 202),(rt 8),(rt 9),(rt 6)] [456,457,458,459]) none),
(30599062072,.square (rt 0) (fv [(rt 177),(rt 186),(rt 128)] [460,461,462]) none),
(11046913688,.square (rt 172) (fv [(rt 0),(rt 201),(rt 7)] [463,464,465]) none),
(120941953715,.square (rt 19) (fv [(rt 192),(rt 178),(rt 206)] [466,467,468]) none),
(4892983045,.square (rt 171) (fv [(rt 0),(rt 159),(rt 9),(rt 12)] [469,470,471,472]) none),
(3170684760,.square (rt 172) (fv [(rt 0),(rt 162),(rt 12),(rt 6)] [473,474,475,476]) none),
(67294363950,.square (rt 172) (fv [(rt 0),(rt 200),(rt 6),(rt 13)] [477,478,479,480]) none),
(49811055884,.square (rt 172) (fv [(rt 202),(rt 11),(rt 15),(rt 0)] [481,482,483,484]) none),
(9319215309,.square (rt 0) (fv [(rt 177),(rt 170),(rt 129),(rt 128)] [485,486,487,488]) none),
(235345488013,.harmonic (rt 114) 0 2 (rq 689)),
(17572701437,.square (rt 175) (fv [(rt 201),(rt 162),(rt 165),(rt 202)] [489,490,491,492]) none),
(17260546763,.addMarg (rt 41)),
(-37409971290,.addMarg (rt 40)),
(11343353067,.addMarg (rt 39)),
(-4055839658,.addMarg (rt 38)),
(14749978746,.addMarg (rt 37)),
(-19900552881,.addMarg (rt 36)),
(-12234007646,.addMarg (rt 35)),
(24914934692,.addMarg (rt 34)),
(-8493145521,.addMarg (rt 33)),
(2270298704,.addMarg (rt 32)),
(-10045246346,.addMarg (rt 31)),
(2832904965,.addMarg (rt 30)),
(64244549529,.union2 (rt 40) 4 0),
(14619217201,.union2 (rt 40) 4 1),
(6598233220,.union2 (rt 39) 4 0),
(86013557960,.union2 (rt 39) 4 2),
(5728011818,.union2 (rt 36) 3 2),
(25675974389,.union2 (rt 35) 3 2),
(22173089,.union2 (rt 35) 4 1),
(1903773215,.union2 (rt 33) 4 1),
(5626997653,.union2 (rt 32) 3 2),
(509070580,.union2 (rt 30) 4 2),
(9135440383,.square (rt 62) (fv [(rt 154),(rt 152)] [493,494]) (some (2,1))),
(55163558224,.square (rt 175) (fv [(rt 200),(rt 202),(rt 16),(rt 165)] [495,496,497,498]) none),
(79789836137,.square (rt 173) (fv [(rt 202),(rt 7),(rt 15),(rt 162)] [499,500,501,502]) none),
(2499856991,.profile (rt 174) [pt 4,pt 6,pt 10,pt 12,pt 13,pt 17,pt 30,pt 41,pt 44,pt 59,pt 64,pt 78,pt 84,pt 92,pt 94,pt 99,pt 100] (rq 759)),
(400832493,.profile (rt 173) [pt 4,pt 5,pt 10,pt 11,pt 16,pt 26,pt 31,pt 33,pt 42,pt 51,pt 56,pt 67,pt 72,pt 84,pt 93,pt 94,pt 99,pt 100] (rq 760)),
(2004589767,.profile (rt 173) [pt 2,pt 5,pt 8,pt 11,pt 16,pt 28,pt 31,pt 33,pt 42,pt 51,pt 56,pt 67,pt 72,pt 88,pt 93,pt 95,pt 98,pt 100] (rq 761)),
(1841100858,.profile (rt 172) [pt 4,pt 7,pt 9,pt 12,pt 13,pt 18,pt 30,pt 32,pt 38,pt 43,pt 45,pt 53,pt 59,pt 64,pt 78,pt 84,pt 92,pt 96,pt 97,pt 100] (rq 762)),
(15813657066,.square (rt 62) (fv [(rt 152),(rt 194)] [503,504]) (some (2,1))),
(4453275391,.square (rt 63) (fv [(rt 154),(rt 195)] [505,506]) (some (2,0))),
(12278377436,.square (rt 62) (fv [(rt 153),(rt 196),(rt 194)] [507,508,509]) (some (2,1))),
(7616256840,.square (rt 62) (fv [(rt 152),(rt 197),(rt 194)] [510,511,512]) (some (2,1))),
(1134362922,.square (rt 61) (fv [(rt 152),(rt 194),(rt 193)] [513,514,515]) (some (2,0))),
(19155504500,.square (rt 63) (fv [(rt 153),(rt 196),(rt 193)] [516,517,518]) (some (2,0))),
(713005436,.square (rt 62) (fv [(rt 153),(rt 152),(rt 194)] [519,520,521]) (some (2,1))),
(38726272896,.square (rt 63) (fv [(rt 154),(rt 196),(rt 194)] [522,523,524]) (some (2,0))),
(31411370474,.square (rt 60) (fv [(rt 154),(rt 153),(rt 195),(rt 193)] [525,526,527,528]) (some (1,0))),
(9316046593,.square (rt 60) (fv [(rt 154),(rt 196),(rt 195),(rt 193)] [529,530,531,532]) (some (2,0))),
(63776420893,.square (rt 60) (fv [(rt 154),(rt 199),(rt 198),(rt 152)] [533,534,535,536]) (some (2,0))),
(31234410839,.square (rt 62) (fv [(rt 154),(rt 152),(rt 195),(rt 194)] [537,538,539,540]) (some (1,0))),
(40221156221,.square (rt 173) (fv [(rt 0),(rt 162),(rt 12),(rt 200)] [541,542,543,544]) none),
(201403984142,.square (rt 0) (fv [(rt 177),(rt 186),(rt 128),(rt 170)] [545,546,547,548]) none),
(7424875196,.square (rt 176) (fv [(rt 0),(rt 202),(rt 165),(rt 8)] [549,550,551,552]) none),
(463579901,.square (rt 171) (fv [(rt 0),(rt 200),(rt 6),(rt 159)] [553,554,555,556]) none),
(11168652140,.square (rt 172) (fv [(rt 0),(rt 201),(rt 7),(rt 159)] [557,558,559,560]) none),
(643937706,.square (rt 60) (fv [(rt 0),(rt 153),(rt 194)] [561,562,563]) (some (2,0))),
(30907886053,.square (rt 63) (fv [(rt 0),(rt 152),(rt 193)] [564,565,566]) (some (2,0))),
(13191399578,.square (rt 62) (fv [(rt 0),(rt 152),(rt 196)] [567,568,569]) (some (2,1))),
(3844609900,.square (rt 62) (fv [(rt 0),(rt 154),(rt 195)] [570,571,572]) (some (2,1))),
(8297967733,.square (rt 62) (fv [(rt 0),(rt 153),(rt 196)] [573,574,575]) (some (2,1))),
(22772093810,.square (rt 60) (fv [(rt 154),(rt 199),(rt 193),(rt 0)] [576,577,578,579]) (some (2,0))),
(62544001352,.square (rt 62) (fv [(rt 0),(rt 152),(rt 193),(rt 153)] [580,581,582,583]) (some (2,1))),
(50002479095,.square (rt 62) (fv [(rt 0),(rt 152),(rt 193),(rt 197)] [584,585,586,587]) (some (1,0))),
(544627245,.square (rt 60) (fv [(rt 0),(rt 153),(rt 194),(rt 196)] [588,589,590,591]) (some (2,0))),
(19478030332,.square (rt 60) (fv [(rt 0),(rt 152),(rt 193),(rt 196)] [592,593,594,595]) (some (2,0))),
(4942872304,.density (rt 26) true),
(10123826253,.square (rt 19) (fv [(rt 121),(rt 117),(rt 144),(rt 184)] [596,597,598,599]) none),
(2670024858,.square (rt 19) (fv [(rt 122),(rt 149),(rt 206)] [600,601,602]) none),
(3142660163,.square (rt 21) (fv [(rt 0),(rt 153),(rt 194),(rt 196)] [603,604,605,606]) (some (1,0))),
(18219460734,.square (rt 115) (fv [(rt 191),(rt 20),(rt 147)] [607,608,609]) none),
(1678555186,.square (rt 190) (fv [(rt 0),(rt 200),(rt 6)] [610,611,612]) none),
(9114926888,.square (rt 187) (fv [(rt 0),(rt 200),(rt 6),(rt 7)] [613,614,615,616]) none),
(215643082390,.square (rt 114) (fv [(rt 2),(rt 20),(rt 142),(rt 145)] [617,618,619,620]) none),
(40048635574,.harmonic (rt 19) 1 2 (rq 689)),
(14991247676,.addMarg (rt 25)),
(-16822610550,.addMarg (rt 24)),
(6565442459,.addMarg (rt 23)),
(-550479545,.addMarg (rt 22)),
(5261742456,.union2 (rt 22) 4 3),
(26243581426,.square (rt 62) (fv [(rt 0),(rt 4),(rt 194)] [621,622,623]) (some (2,1))),
(24482932213,.square (rt 62) (fv [(rt 0),(rt 4),(rt 196)] [624,625,626]) (some (1,0))),
(7903292405,.square (rt 63) (fv [(rt 0),(rt 4),(rt 194)] [627,628,629]) (some (2,0))),
(11388251514,.square (rt 60) (fv [(rt 0),(rt 4),(rt 196),(rt 193)] [630,631,632,633]) (some (2,0))),
(11813993510,.square (rt 60) (fv [(rt 0),(rt 4),(rt 196),(rt 194)] [634,635,636,637]) (some (2,0))),
(4261829933,.square (rt 62) (fv [(rt 4),(rt 196),(rt 193),(rt 0)] [638,639,640,641]) (some (2,1))),
(3657756045,.square (rt 115) (fv [(rt 20),(rt 116),(rt 168),(rt 146)] [642,643,644,645]) none),
(5898880470,.profile (rt 190) [pt 1,pt 7,pt 8,pt 13,pt 18,pt 24,pt 33,pt 44,pt 53,pt 59,pt 63,pt 67,pt 70,pt 78,pt 83,pt 86,pt 90,pt 92,pt 96] (rq 763)),
(1326884187,.profile (rt 189) [pt 4,pt 5,pt 10,pt 16,pt 23,pt 27,pt 31,pt 37,pt 51,pt 55,pt 56,pt 62,pt 67,pt 71,pt 72,pt 81,pt 84,pt 91,pt 93,pt 94] (rq 764)),
(2032953118,.profile (rt 188) [pt 4,pt 5,pt 10,pt 16,pt 17,pt 23,pt 30,pt 31,pt 41,pt 44,pt 52,pt 55,pt 56,pt 63,pt 64,pt 69,pt 72,pt 82,pt 84,pt 90,pt 93,pt 94] (rq 765)),
(34793744907,.square (rt 62) (fv [(rt 4),(rt 154),(rt 152)] [646,647,648]) (some (2,1))),
(761813019,.square (rt 187) (fv [(rt 0),(rt 200),(rt 6),(rt 158)] [649,650,651,652]) none),
(12961947059,.square (rt 63) (fv [(rt 0),(rt 4),(rt 154)] [653,654,655]) (some (2,0))),
(50648536931,.square (rt 62) (fv [(rt 4),(rt 153),(rt 152),(rt 0)] [656,657,658,659]) (some (2,1))),
(15098893270,.square (rt 62) (fv [(rt 4),(rt 153),(rt 194)] [660,661,662]) (some (2,1))),
(5351329387,.square (rt 62) (fv [(rt 4),(rt 152),(rt 193),(rt 196)] [663,664,665,666]) (some (2,0))),
(21435670895,.square (rt 62) (fv [(rt 4),(rt 154),(rt 195),(rt 194)] [667,668,669,670]) (some (1,0))),
(16411130324,.square (rt 63) (fv [(rt 4),(rt 196),(rt 193),(rt 153)] [671,672,673,674]) (some (2,0))),
(19235811214,.square (rt 63) (fv [(rt 4),(rt 195),(rt 193),(rt 153)] [675,676,677,678]) (some (2,0))),
(805878566,.square (rt 60) (fv [(rt 0),(rt 153),(rt 194),(rt 4)] [679,680,681,682]) (some (2,0))),
(11929222492,.square (rt 62) (fv [(rt 0),(rt 4),(rt 152),(rt 197)] [683,684,685,686]) (some (2,1)))
]
end Sparse128.Data

namespace Sparse128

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

end Sparse128

namespace Sparse128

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

end Sparse128

namespace Sparse128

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

end Sparse128

namespace Sparse128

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

end Sparse128

namespace Sparse128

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

end Sparse128

namespace Sparse128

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

end Sparse128

namespace Sparse128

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

end Sparse128

namespace Sparse128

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

end Sparse128

namespace Sparse128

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
end Sparse128

namespace Sparse128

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

end Sparse128

namespace Sparse128

def descendingBits (b : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => if b.testBit n then n :: descendingBits b n else descendingBits b n
inductive Wire where
  | compact (c : List (Fin 3)) (g b : ℕ)
  | spill (s : State)
  deriving DecidableEq, BEq, Repr, Inhabited

end Sparse128

namespace Sparse128
def tableOfGeo : Nat := 0x40414142434342444345464648404a484c494547464b494c484a404d4e4e509e5250545155a357a54041594240555c565d45de58dd4d4d4f4e53515450529e5b565c584ddc5ddb455557a359da42a5414063646466a268666a676b9d6d9b6f7071726f6b756c7677d96ed8637a8f7c8d7e7f80817e888485864086878488898a848c7e8d868f407a917b9293d77dd6969798d59a6f9bd49d9e83d3a0d2a2a3a4a54063656469676a6668a2746c756e63d176d0776b6d9d71cf729b706f907b917d96ce92cd9383a0cca440a5cba3a297ca98c99e9d9a9b6f7a7c8f80c8818d7f7e89c78ac6408f8c8d7e8885848788848686404086868483858487887e7d7f7b7a7c81807a7e8c8d8a89c58fc4406f6e706c6b6d72716b6766686463646a6667777666756b6c646e636f9a9b9897c39dc29e9392c1917a7bc07d96a2bfa3be83a0a5a4634058415655574259555150524e4d4e545051455d505c55564e584d49484a4645464c4849434243414041444243494b4c4745464a48404d5848565b5c465d455153544f4d4e52509e4359425755a341a54040a4a5a083bda3bca2967dbb7b9091ba92939eb99db897989b9a4d636eb76c7475b6767767696a6563646866a2b571726d6b9d709b6f40b48fb3898a8d8c45b280817c7a8f7f8d7e888742858884418640404186428887848583458d8c8f40b18ab0897e7f7d81af807b7c7a4d9b9a9d9eae98ad97a2a3aca563a4aba08393aa92a9967d917b7a6f706e72a8716c6d6b77a776a6636e756c6b6768666a676664646363a5a4a3a2a1a09f839e9d9c9b4d9a99989796957d9493927b9190408f8e8d458c8b8a898842874140868584838281807f7e7d7c7b7a63796e7877766c7574737271706f6e6d6c6b676a6968676665646340415842625956575545615d604d585c56555152505451504e4e4d4d5f585e455d565c5b5a42594140585756555154535251504f4e4d494a484c4948464645494c4b4a49484746454343424443424141401314141516161517161819191b13141b1518181a191d18151b141320212123243a233b20292a382c132c392a13293d3f3c24373e361320222126203b233a242f3f3d3e13353c332429382a392e2a2c2c13132c2c2a292b2a2d1324232521202127232024323730293f363e20131b1c1918191e1b181615161413141715161f1d151a1819141b13133435312f3d333c1828263b2220213a23242e391538292a142c1313142c15132d2a2b2918373236203430312924252327282321212020353433183231302f2e152d14132c2b2a29282726252423222120131c1b1e1f1b1919181f1e1d1c131b1a191816161517161514141307080809070a090b070c120d1107110f12070c0e12100712111107070f110d0c0d120f0c0a090a0807080b09070710090e0c1208110707080f090c0f0d0d0c0c091008070f0e0d0c0a0a090b0a0908080701020203010103060101030302010202030101050304010302020100000000000000000000000000
def compactMaps : Nat := 0xedbca9786453201edbca9786453201edacb9687354102edbac9768435021ecbda8796251403ebdca7986420531ecadb8697152304ebdac7968402351ebadc7698042315ebadc7698042315debca9453786201debca9453786201deacb9354687102debac9435768021cebda8251796403dbeca4953720861ceadb8152697304dbeac4935702681becda7240896513dbcea4593270816aecdb6130897524dbcae4539207186beadc7042698315dbaec4395072618aebdc6031798425dbace4359027168dcbea5493281706bedca7420986531dcaeb5394182607bedac7402968351dbaec4395072618beadc7042698315cdbea5281493706bdeca4720953861cdaeb5182394607bdeac4702935681bdcea4270593816bdcea4270593816adceb3160594827bdcae4207539186bdaec4072395618bdaec4072395618adbec3061495728bdace4027359168cbaed2185074639baedc0742631985bcaed2074185639badec0472361958acbed1063285749badce04273165989e786d453bca201d9453ebca7862019e687d354acb102d9435ebac7680218e796c251bda403d4953beca7208618e697c152adb304d4935beac7026817e896b240cda513d4593bcea2708166e897a130cdb524d4539bcae2071867e698b042adc315d4395baec0726186e798a031bdc425d4359bace0271685d493c281bea7064d953b720eca8615d394c182aeb6074d935b702eac6814d593b270cea8164d593b270cea8163d594a160ceb8274d539b207cae1864d395b072aec6184d395b072aec6183d495a061bec7284d359b027ace1682c581b470dea93645d932b70c81ea61c582a360deb94745d392b07c18ae60b472a361dec958453d920b71c8a6e2c185b074aed63943d950b72a61ec81c285a063bed74943d590b27a16ce80b274a163ced859435d902b71a6c8e987e654d32c1b0ab7420edca986531986e753d41c2a0bb7402edac968351976e843d50b2a1cb7042eadc698315897e652c14d3b0ab4720deca953861896e751c23d4a0bb4702deac935681798e642b05d3c1ab4270dcea593816698e731a05d4c2bb4207dcae539186796e840b23d5a1cb4072daec395618697e830a14d5b2cb4027dace359168876e921c50b4a3db0742aedc631985786e920b41c5a3db0472adec361958687e910a32c5b4db0427adce316598eadcb6987310542ecbad8769215043e6987adcb310542e8769cbad215043ebdca7986420531ecbda8796251403dceba5943821760cedba8521976430594d382c17e6b0a4b720d953eca861e7986bdca420531e8796cbda251403593d481c26e7a0b4b702d935eac681ecdba8976521430ecdba8976521430dbeca4953720861cebda8251796403495d372b08e6c1a4b270d593cea816daecb3954610872cebad8215769043d3954aecb6108728e769c215bad043395d461a08e7c2b4b207d539cae186d4953beca7208618e796c251bda40395d438e76c21ba08c521e976dba430e8976cdba521430e8976cdba521430493d570b26e8a1c4b072d395aec618394d560a17e8b2c4b027d359ace168d5943ceba8217608e976c521dba43094d537e86b20ca18c251e796bda40393d546e87a10cb28c215e769bad0439d543e876cba2109d543e876cba210cbeda2851740963cbeda2851740963285c174b09e6d3a42b705d93c81ea6caedb1852630974cbead2815704693c1852aedb63097487e692c15b04ad3185c263a09e7d4b42b075d39c18ae6c2851beda74096387e962c51b40da385c219e76d43ba085c219e76d43ba0baedc0742631985cbaed2185074639b0742aedc631985876e921c50b4a3daedcb6310987542dcbae5439218076a0631bedc7429858769e215c04b3adbedca7420986531dcbea549328170698e765d43c21ba0c8521edba976430074b263a19e8d5c420b753d91c8a6eb2740ceda851963879e625c14b0d3a74b209e86d53ca1852c197e64d3b0aa1630cedb8529748796e251c40b3dacedba8521976430dceba594382176097e864d53b20ca1c8251ebda79640363a109e87d54cb28521c976e43d0ba96e873d54a10cb2c8215ebad7690439e876d543cba210d9543ecba876210281c570b46e9a3d40b723d95a61ec8182c560a37e9b4d40b273d59a16ce8c5821deba94376089e765c21d43ba082c517e96b40da382c517e96b40da381c526e97a30db482c157e69b04ad38c521e976dba43095d438e76c21ba0072b461a38e9c5d402b735d91a6c8eb4720deca953861897e652c14d3b0a72b408e96c51da3825c179e64b0d3aa3610decb9548728976e521c43d0badecba9543876210decba954387621087e962c51b40da3c2851beda74096361a308e97c52db48251c796e40b3da86e971c52a30db4c2815bead7046938e976c521dba430d5943ceba82176070b426e98a31dc5821c576e90b4a3d7b420e986dca531954d387e62c1b0a60a317e98b42dc58215c769e04b3ad76e980b42a31dc5c2185baed0746397e986b420dca531d5493cbea2817066a310e987dcb5429543d876e21c0ba6e987a310dcb542d5439cbae218076e9876dcba543210e9876dcba543210543d921c80b7a6e0b742a631edc985453d920b71c8a6e0b472a361dec958354d910a62c8b7e0b427a316dce598251c840b73d9a6e04b723a61d95ec8152c830a64d9b7e04b273a16d59ce852c814d93b70ea628c517b40e96da351c823d94a60eb728c157b04e69ad35c821d943eba76059d438c21e76ba0042b731a65d9c8e042b731a65d9c8e42b705d93c81ea6285c174b09e6d3a54d932c81b70ea62c851b740eda96331a605d94c82eb72851c740b96e3da53d941c82a60eb72c815b704ead6935d943c821eba7605d943c821eba76040b723d95a61ec8281c570b46e9a3d4b720d953eca861594d382c17e6b0a30a614d95b72ec82815c704b69e3ad43d950b72a61ec82c185b074aed6394d953b720eca8615d493c281bea7063a610d954ecb8725943d821c76e0ba3d954a610ecb8725d439c218bae076d9543ecba8762109e876d543cba21020b741c85a63ed9218c507b46a3e9d2b740c851eda963549d328c17b0e6a10a632c85b74ed92185c074b63a9ed21c850b74a63ed921c850b74a63ed92c851b740eda96354d932c81b70ea61a630c852edb9745493d281c70b6ea1c852a630edb97454d392c18b07ae6c8521edba97643098e765d43c21ba00a631b742edc9855439d218c07b6ae0b742a631edc985543d921c80b7a6eb7420edca986531987e654d32c1b0aa6310edcb9875429876e543d21c0baedcba9876543210edcba9876543210000009453786201000009453786201000009354687102000009435768021000008251796403000004953720861000008152697304000004935702681000007240896513000004593270816000006130897524000004539207186000007042698315000004395072618000006031798425000004359027168000009786453201000009786453201000009687354102000009768435021000008796251403000007986420531000005493281706000007420986531000008697152304000007968402351000005281493706000004720953861000005394182607000007402968351000005182394607000004702935681000005821943760000005821943760000007698042315000007698042315000004270593816000004270593816000006987310542000008769215043000003160594827000004207539186000007986420531000008796251403000005943821760000008521976430000004395072618000007042698315000004072395618000004072395618000004720953861000005281493706000003061495728000004027359168000008976521430000008976521430000004953720861000008251796403000003610954872000005218439076000003954610872000008215769043000009543876210000009543876210000002185074639000000742631985000002074185639000000472361958000002740851963000002581470936000001063285749000000427316598000002851740963000002851740963000001630852974000002518407396000001852630974000002815704693000008521976430000005943821760000000631742985000002158047369000000742631985000002185074639000007420986531000005493281706000006310987542000005439218076000009876543210000009876543210000000000453201000000000453201000000000354102000000000435021000000000240513000000000240513000000000251403000000000420531000000000130524000000000204153000000000152304000000000402351000000000521430000000000521430000000000031425000000000024135000000000042315000000000042315000000000420531000000000251403000000000310542000000000215043000000000543210000000000543210000000000000120000000000000120000000000000021000000000000102000000000000012000000000000012000000000000201000000000000201000000000000102000000000000021000000000000210000000000000210000000000000000000000000000000
def usedWord : Nat := 0x990482530010482002004c824129800825300100a6412090402412080082130010482002090400400990082410090482002094c82412080482410010426002010400402080080130010082002010400402980082010090402002084ca24129940a2410010426402090480412080080532010482402010400410994482412010482002090482413fff
end Sparse128

namespace Sparse128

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

end Sparse128

namespace Sparse128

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
end Sparse128

namespace Sparse128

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

end Sparse128

namespace Sparse128
/-- Expected signed row totals for 12 blocks of 34 rows, split by colour multiplicities. Each word stores its integer width, occupancy pattern over the shape's canonical coordinates, and signed coefficient digits. All totals are verified from the original rows. -/
def blockCodesBase : Nat := 0xd3b355e9cd2682ffd8a201a9f5ee5fca368669028da3933b07a6368669028b42ac5590c9355a01d77b67d3439a6b94a413eece3b6d5096c72db058146c00197a5a3557eb99e3f7ee3c45168d7b917200d4faf7325e3e16dbb69f99eaf1a900d4faf72f24d552d9790c25ec8e3ed84b5c163e068b0a5cc582cfec3123011de6be586e061e028cde4c456019bc988abfe6f2622b0766f2622b08a6a4f912b19dd249953823d499ab04a62d76ee38204ba83af9267d6dcf0181c8fdb50dfc304f0ed3702e703304ddc4132311a08b41175abf405066793edff226d87d4a037a9e9608b04f254994164e446ca1d1f86357c144dc3af51860560a6edfa4893407ed11bdfb4277d6839cc28ec051d40eead0bbdef2cb70e2c064ec3123f56feb203304ddc4111e21adf2c15f93de1a0053b8e8ba607a685423e12c0267950122c82c45404302b502f01f2e1b5880a49ecdeae01b31006ff61f849d3002b71e0d07552ebdb1ff6053b8e8ba5201679fba14cc960ad7b640fb0f9810181c8fdb50203865f423ada8215e1c67982273000622465136f386dd7c52a5fcb4b8b637acd31d80fd95b37df0dd5774d2723f8375d8c23f8375d870892d366920f80f9b7f40f80f9b7f31cec4adfe023f8375d8759bcaba8730de679825828054c7d905526253da33379311584824e76bd47d05fb929bc04302b503721a3a4601706230d05c0012424a1252a1ca6eb1e5027893513e71dc289ac029f6dffc35669d0e64102a5ed9edb012424a125fc9d8871ec25364fe7c81380bcf200ef7d8020518ca0a34a6019826ee20892a5ec7f98960133ca808db55feb62306ce268612bcd0479607b36bd436533f9bff618fc31abe0a2fd1f0dabe058a44190b06fd6a6a47814fb6ffe20247de517a2d7ef24d5f0092125093280dc3ac558818e2750d8ba669f9e685a8b2de61814fb6ffe18092125092814fb6ffe18144891fffa401401442552213b0690c82c5bb4004baa06d6ea68e4cec1e9a7bfd9c90506991346428c62888345fc9f7c380b6458840f041c037ef2f6be3e26f5756c012156be4a77b530601f707d8079e735fc2375e3721bb5e6c9ff000079e735f988769ccdb79afa2986285edf0134d3893fb9debd8dc7b0c7f601614adc55fcde147fa745e980990e994cc5746f4d1960f57c2cc0c0d3af2148628052765d645d09251e6023b16871ea7f2f905ecc5db37f206023b168720dd262f5fe4213d98964bb7e3376b6e0c003ed8e87ea3877f4166846048904c53c3cf3a897fcb208e0996b3bf7007de49ff50023b168720036c6de379ef78ff8d44c97aca0494d2ba46f618093f7cf19751d3875c669455794d6bea9381b536d0118fc4316bd45c951070c52be86c65a8482b542e045c603bd981a8662307c85ba43a606a1988a1f216e90df752fc1dca2987d3d930984068a905a0f2c58a29a19e8ba889310d534459e8261cdf54fdfb029039066efd19f42645efca1d249a260bf717f11f66e2a899143cace632fc69f948453b3813c5107892d2fa55238804ad5eff800830d5cef2c30eda049da2ac62fa3140162780dc700bafccee20ad626cd2fe0175f99dc30cbf72e4cc0b1b7579920da743f1296552abd5fc00a2f39de5dfffffe98bd9775fbf61eccd5e30977780e57ecf172369359d6cc72422e1973ad5982d93da5856977780e57fd2048c3640aeb393f0fe32fdcb93313a8d0b50be22da1c91408bd9775fc098f962b98e65fb97266048a79d444cfef2ecdc3561eccd5e2e977780e57e977780e58032fdcb932e703c7b4018477f93c69e0a40e419b97effaf7d106c99a68838cfc04be5a09b9407c91ff9992b560fb9dfd2f85d2109ec9398fed499e3ae13a3020cc82c3c2940d82e3bfa78e302651f470a4a0374a70172f4a7dec802570b63b4b92b85b1da5e0c17cf2786009c16403f51de8c21940bac00f3258885e59df660c07b114c6edeffbd30f53320f112eef01cb008591a9db6a22f65dd7f022f65dd7ef87f49dc571867d09917bee774a616603fd2067f4f9fe9033fa7cff4819fd3f171b8de42025dde0395f8042fde58388bd9775fbe45ecbbafe00cbf72e4cb86f3a99d44d17b2eebf80219dab37f445ecbbafdf8173c130b7c58dbabcc8e32fdcb933022f65dd7f0117b2eebf7c8bd9775fbe45ecbbafe00cbf72e4cc065fb97265c81ffd8a4701feb4d75a412d89758af457e2e583b4b141c53ae009e2883c4904e51ba88a08676acdfcc7a3ebc80662b1aef1c3404f97b0bec00909d125200de07dcf0801213a24a31636eaf3241636eaf323c58dbabcc9052e377d59c8dd062ac619d76756b63131a0670af875d9d5ad8c80d9a686a5917b2eebf8025dde0395e3f5cc602f81636eaf32380a40e419b8ebb3ab5b17618d8108a43aecead6c5aef1a4575acebb3ab5b1701b34d0d4c22f65dd7ef81a3fd6b39c4bbbc072be2c6dd5e648029039066d97fec5e6fd15925491db222f65dd7f03ed3734f698fed499e3ad1d17a38a902c3c2940d7161e14a06c0278a20f12813c5107892197ee5c9980cbf72e4cb80a40e419b822f306dab84deb7011ab157c349b7a0abe1a4dbd055f0d26de85df634ca230cbf72e4cc05179cef2ec5179cef2f0145e73bcbbd8bf51df83b4005efbfefafff001cfea318fd7d31cd343267c4eeab84a80a9979b9b00710fbd11fe7b70e2d4c07935a0d0a5c3b2100793d90fa2fb5f786593607b7a017982922000bcc1490f802f305243c0179829221df34c9f34560508329073b64194839dc0aee15ef9c47c3a6880f08097ce6d5cdb0000040009bf647dbd7e15663fb9a0ab31fdcc81c8854f7be5b6b48168ec59187a3b5c26b230f476b6461e8ed510470b496eb2924c3121e893d52d856e68a22225dac841f8baa9de9b6101a6d82004489d57d6e2ac5380090ca1ae1636f30608a1946ab0cc99a5f7309ab3f05e02d7800aae54b1d89b7d42c6439632be5f24be7071a87a4022f10d6527dfbda0e14f33b6ffdea74f19cb2b9180eada1cc5448ea2281bec3121e893e17c83442e12347ee60b032c9a11a699adc712a24074517018095a3c2e800fca44ce71bc4742b5119cb2b9178e245d9dcf1b1d73b5d03ab6873150756d0e629a4751140df48ea2281c048d1fb9830b2a054853841f8baa9cee7fde3a7e9592b0a9ecddbf99c72d71690780e4e5c6792fbc60779b3765ebaf5f5702141c01c9cb8cef89c038e4fb0c594396242dece00f4fdc9d981efa51a97fa008f7320e9b9d4634b53daf84996e41ec56034907b1580d5fb97d69b0c487a24e630ec695c45810b1916c3121e89400a554547f1c607ce381b080d36c1fed17f0cfe3c4509f2003a007b5863c4509f218f11427c78321b59007228b02a4845810b191691a3f7306060d3b70160c86d640237949ebaf9228b02a47b187634adf16042c64619f22c300091a3f7305925bd2be811c607ce3800023757411c607ce37c6242816571890a05962b8edee91601730ac87ca010807e18f11427c7c84acd9ace05596e50180031c26e78f11427c8626df50b1989b7d42c5bd20117886f48045e2200ce5738a006da4f1c180edc1fcc86324dc4f380edc1fcc8c2668538618c3b1a56e032c9a119992705ab9667c8b0c00041f8baa9a4f3df92e795f69b5dd80626160d598261a16900626160d5affdddc786630ec695c4588648fc91621923f1c588648fc71621923f22c5a056d80499f64f5f99f22c2ffe107e2eaa713012713004e911040f80a31cfd411890a0595c6242816591890a05964624281656ae3b7ba45ab8edee91827d28e6ddaf0886b2b092f9c1c69805572a58e92f9c1c69a4be7071a870a799db81c29e676dff83e81ff87b4409db519f5fff9439f98030fa69be5b9d9e244c179f587f9458564b74728c77d290f28ce47394dc72289c70059daa97b5606dba85996368dbc01ba5c0309f9be3c811b37960cbf648194db42837b3837ae118b519d798f652fb6f7f66e8014698dcd2e0bf17913a03d3ca96789c6e497ddffbd3ca9678a2aa2e7976f94471ec9ba06364a19466c71ea29a926c18c35ebf0143f5215f80a31cc8b08fa37b62358c82999c34e2a488c3a00c09442c7585e9a247e5e8edc3a726e7e45d4199f9b6c06be975039b49718155da24b8c0aaecc7ccb99baceb0d95c5f202ada7b1a1e2c365717c7cdb348d0a2055b4f6343b1d798f653042575d8468c8e51c7bf9815657b1fe515b795b5e60d7652f6ab035d94bdaac35d94bdaac1aeca5ed559aeca5ed55c6bb297b5581aeca5ed56019b28cb25912801bd19c89400de8d008d71da0fe2d8e8ba68430a43ba33bcc290ee8cee4e42fbb74c2d8e8ba68398521dd19e18521dd19e04e42fbb74b135a431e2d9efe955acf0596f2336d7003011e80140001b0011fffc10020d00020c04a627719802f78c8285170a336de3664686b3e3ca2b00520720ce7fa7e18b890567c317120b1a1e8d3e42245792da48d6ca25f6ab0d8fbc89c64c0ba8c1018807c5d5f8b9deb716139587544dcf494f040e02903906730c3efcf0d8fbc89d44363ef2276b0a5a32d6bf55ab73a2d231a803063b408ef880ab00d4175f24bc20abe596201e6d23fc37c0ba6895dc308ed8ca936805b7bf85ee159bca1cd700cedb35b3b06201f1757c45cef5b8b0139587544dc1e929e081c00a40e419cdbc187ffaadd14e68816e8a733f84c47726a005ed5260161820f350caa057fdf586083cd1801e1925e7d0f8c79f875031e24de177be6cbab475f8c2326801ba1a01ae04dbbc8baf0246c35e6d614917d178ba04b29d06fe84680bfb9e406bd16db550aa7b78aab642fa5da57784680721544321380ed680acae4917f042b7303e3883bfee9eb4047f86fe66a088de71990602f76cbafc812b0ed653a10b9d47c7f837ab2af30e0a5ef1c9500056ceb18320535ffdae605b1951beba02f76cbafc0aa7b78aab62a9ede2aae000bc15463a37de5644d60135db5f7360d3f781a29891b0d79b460535ffdae5842b3b1cbfa28890e1c160d70247751e48b17a17800275fb583f005f29f236c028529031b20235b22753847977bcb462c7353a89611603bde5ca0774a2c2b980b9c5a81a000318ebf3002534f8d2c602e67de2c1823f9b5b536168ff6dfa6004fec288e03db90f4dac0323e3fdae232ad00253f805c22a2f801193fc076580bddb2ebf40321fb41b40056ceb182e0101e4a22c00bddb2ebefe5c112e39c483d83c7b04330206d805eff004cab7434035c037434035b0a94c27d4b0a94c27d4c0ee94585780ee94585773a818f126f311c550472005e0aa31d86cc98c22c1e2c654e692159d8e5fd0ee94585770ee94585782af130c9bf1666504e0b05eed975f7000003f03f4822402896777859c859980f863ec34ef83cb5615bd8f51c0fa771bb4a4346e37694867af74f0591c1c124672bbd435086649ef3badc208921d5f151be27e5eae7ee30397ab9fb8ba008cd24443555481ee2b58c3fbe93a0124d02208b0dc6ed290d0371bb4a433037581da5dc49516c7e300e5b84580201966e1b8a706c45c9b030071371282cfdbe6a91c33c16fd2e97ade3f2ce58952a8c60b33cb5f55a866f459d650fca3c302372d14b6ea077ff48e06ccafd80cc3629979a51b518f1bc7c7c5758410c25cf09c7392e97ade3f0f86e16499c2339c2735b12a8abd10d613764e983028ec57470eaa286a2301319e3866c2beec1619c2372d14b5c07f118aadbde77ff1a8c86ce4e1f18781dfb2c422a013d38c40c6ce4cc81f4e1d00d43ae635ff030d0c21e0c5ef4aee9357f631488a2be7e9f1488a2bf5336d629ee83506a893b498e906b55461d00d43ae987d69b3c897756c2e8e831535a3dc45c9d1d7bbfd514f76c230b1d28be62ccf2dbdd58c124f667a0f9e6eeb55e455c94ba7eaebc55cbe14657b98d01a80d87048bd93e94ca66c97806d08c6ca499f1e1992b926a6aed7da65433f4faa240f675d8f5b48b7cdb2212cb795722c31a19471ef1686db010301845331f88a8a008cea600ffade128028eb4fda1ffdebe9a332200ef51d69fb442f1909f3c9a1786f5751d69fb4300100a864d0d8a66883988538181f8084f9ee63e7ffc1d639e644716ef9b4c7fb6404927eee6f5c984073d28005c185631bb498dcd0260e54c9911015c843638a54300a8eb805c185631805c18563227fe1e289eafc8eb9015f9db6dba1ec266a89a0875ddd2a3605c0155c8bd71f00a754004b16f11e07d38d1fb24bc7365eb0605d47af055090475b80382620ff9048edf542cad62f1fe8eb4f738f2e1ac8c670a0b1f69e3368be12042260b5feb120c9f349b0ac7333a3b42bf3b6db7410046025f410ebbba54689d5f4011684eafa008ae095459111313f5afab1604aa2c888804bba767893368c0487aa213c58369b857636c593c7b099aa2668f5d7f62ed0890ad25098e712b88599338d45bf8c5f72438b0b047f1c4832887348dcc0104384784580fe9a1b40805e20d4e1f86935930de0003b65855829c52e5b3225837a6eaa1c7514c74b58e4fc2f610af9f1d77701ce7699d8223747b66950b1fce4f1185b1a0c7225557714deef893bad684bc033016e164083bb0c016045965fae78a6bb44345cef51707c080f583df1cc3ab9cdf75a25de9c3017402c8a89aa8051d69fb437c3b7398b82633e6c27ee05c0155c8a1f4e347ecc52e98cff9a0c1b607689c3e9c68fd9205d47af05c02ea3d782a831b5d3eb7c398d5549f000463a6fe808de5745b1b85942e265cb1c8a697e8098b37976e1cb85de55f8c18a74a660012c5bc46e24057e6ca20aa1569a05840118097e8e6214e0607026e2665ec50dd834581958498a3afcac24c51d806d1f33f90f295f83be39949e3343250da3c884e8800971db4081202bf3650a898251f1317f754cfb0c46523f30e023291f986f8698ee0e7f86ce31993720097929bc7004bc94de40bdf26b64f95cba39beba3d066004cc2cd7c62d59055f99a2e9c6b7a6694d3ff7fd8ffddfeec9fffbeed797d658fdefbcec4a6757d0045a9f4ad0069797ee1f7ebd051b2d82c680c26daf2d413abe8022bcda30121ea9c2ca17132e300ae735c004c59bcbb75e140952e70106859b7ee71dde571cb33f6556b76104fd2e410c465792aa6e0fcf518cc0500a02b9f609c3f4a93ec4e1fa549f81c743fb2132bd0d9bd880ab3cfc3dec025d609fa004a9fc797338342da5fb90d2ebd4e513388421ccf07fcc3c6cf077c7dd8c170e9e43168040ca296090775707f7a38a13a954b019eacbe912d63f9244c8c9d8104d8f53749c6414d1c0e9d5a1f03ee7a1a7c611042e8d1b1be3d66e02bf2d89e33307a655adaee98244d6ec9179858bd528be82576ecc7a919954ac03ee73460c131551fabc1e11b4f46f401253a7d5cbffffffffeb3df815318b78c297593e84fc89b0d2625876243eda0a1c8849d9acf8f5a73b65cf2b7d37a098f587b55068251650ba9ea5abe29c75bf2010127a0ddffbd341e425adb9915921e276f4e73d5707a469f32380a70b13bf014e162780e0459f46f102ef7d7382b174cbb43562e99768973784f101968cecae23d4622cb817e11aae80474b67f292011409c29504306516a33847f49eec48780dd6739d81d932106c8b9af30ce521885c35677094660f910792ce1d50f1a549b9f79828e503c9ec7003450dbede8bfa7fda0d90dc74dca7d9e6e37fa328a2dba4e359caba7b19ad0ceea52aca58ae6ccafec02e4017432798d59e6a4e0009476c1f78c58e660418348f5efc7580586d784903de259958a7fdfffff554fa8282c2560f6965e01f20f0cf17045ceac3e6b3328aa9aeb521a000293bc9b81d6e4b86164e8968caba2cd4025958fa33fa2c7a4f30fa4c072840e24abe89c2758408b14c5a0ebaadbfffd711058eb6707b960e3a83a22bcd94a7bf672cc9ffaa38410140a9ab224e59a459272384b3cf17b2eec0d81be88fec24d1c63310a64e7f7f14bf7a5e487461a60b5e5b0e85acf60457f316b38ee7838baee766d8e99087fafdca1cde5dd0432ee0fa27a19e07fec1917b2eec0e13c0dbe66600edb00c21b076d80610d964d3df39dd17b2eec0e054c7bc7253076d80610e7ffffe9892c36487f12586c91005be8c6ee1b98d761c18e892c3648810a50a9492e02ad4117ee0d8378b3ee0828f684104206f0a8445acf60457e54650161566ea84baba8c34ded5f882c2e4735572b442d9b688bd977606f3bf21be3862836ba2c008bd977606edc46ebb8702836ba2bfedfdfffa2401cd92801f60a8be104c49fe7a38b616c47538b1e1e272c89b1d9edce09bad26be382cfa8474994abd9cffe02cfa8474a1633f7b62c4fc7adf97ca8fe2ce3d222bd19056a3bc862117815dee5aa38ce9990d18b8c89214f3e0c89214f3e01f2054d029f53567ce40c89214f3d835909292e04bc07c67a828ba52b098b616c47538f4ce916de125d6a11a79f42ed1268066b3f7d6f98c8a98f1783017cf4ea1a2ba82c6492e6caf38c042e4894a617854b510e1f0aa9fd46037d4c16c783ea1732c6006ccb1bfda55b8e8cea255b8e8ce980e72f6c2195c72c9a2d888b67b1e5869ef57fc38f000bc7942e62236e13a3bddca1441aaa56878a00c05f3d399b1015b7ae0571cb268c0dd2e16e5b85afddb2e499e9f74a4ff118f44ff6e0026a8c503d1e62bd24983f61b1ba0fd84a9036185d13c56381670fc75596d50beabdbadbe50f462406d92487ba78b3ebda119656aeb41ca13a2bf780a114349180a11434918dd2e16e5c66a8c91d10b0282b11e60d31cd39c9835909292e086307f5760f151a47d19722b77434a1833db8d1926e237100506aa0165c1739fba9518690de26f9926e2371002835500b2d95c72c9a2e1ee14b0999a491a6f0801930ef22b41930ef22b4091a1e6f6bc4bf48570f94dffd2e0c61b352abc857605051e5a24b0d9220288c217087d46358e55d82fcf76c8782fcf76c879739fba952575956bf78064113de67acacf117ac9f4e16259818c42406b615c72c9a2da88c217087864113de685b904cdfc6a2f65dd81c224b0d921fa5cf2d37ba0cc26621ef97def6bfb58e0eca9c7dbf50c2cbb9d2b89afbc25610434fc8224b0d921fa7f8c1e6ce19e9f74a4fa772472b712ce7cfc78b9030eb3e400d637a568195c4909e51960424c42c0c1715dbf3b059d82e9d99e9f74a5015c4909e520d31cd39ca279567ad5d8d31cd39ca141b5d16000d31cd39ca21ee7cce6b86e98fdc3606e98fdc3606e98fdc3606e98fdc35ffefff7fff7ffff7ffff7ffbfffffbfffffbeee8b98de141002e6e1c4838b73da0336041d1658d19314a5cf4e0737768eea8a1d51479a9428ea5fd3a601f20c081fc98513d1824d4413fd3b1c5fa14b954737ed3d9d618f09c8081e9c95e7bb01e2a8c5b4a21c1dfc1236b6f2742f4ab846e42139262e501872c1696e100aa414f39845a4136fb1baf81ca422cfa08222194478b0f5acc83525961f9d03bbc994ed25aaad962f0cdae10e052a17760324c515a39e7ff9dbc307f3ffb8f2aa4d09272c1cb131ee774b897c21e2a0daa9dfab1c197ae9cd97a2c7c03a2efed0552d975c0894f408611647cf88611647d010e24cf5d8ae83e656f209aad666ed9aae6535c489aad666ed9cca5a10852c0d9a630b8f6de694a1262e7343e99592e3819a1eacfc25d81f3db9e88808611647cf8d31cd39c981920f576484b62e062f01920f576483241eaec981920f57653fffffdfdffffffff4442bbd73590083990222033872550331fff60118c073b168b5a2b129d80ad16e434b5cadaa005861d765c88911358003a516811ecf7baf3fcfc436d2c100c1161b4b5a0b68bad6696b80e714f1cbb1ff1d3f00db2beb8ecfd21c5e9c26625560d0eb8ab9e8660e2c658503fc6b1fc028db4d67be21b4293be3d85fe53af17846cb8d07c223afb547c04abe19ad18d786d62dd85e2b2056a01531a6413b469d2960dc2c33141bc172a79aa6381a51793c6153364e6ec1acd2335f3873ed5e2ce7ef57a8a89c43aedcbdd350131ca76cc3c171b5cdea16a244ea3ff65223749cb18c3af59113f06b6ec2473d8806b4837c4b9b26fa8c2852373250675bff182d10929e00107ccd34bf20627bbb82bdb52fad446935d077053c038efa2f7acb4bbf350cfe40b8611d4989ad40365797c04a72102f00b00951f260ce98127f0bec65fd7b8751b28ad807c1719dde091c8bc4b08d26ba0ee098bc2da9c07976e8a4e6ea7ac7fa0a2d85c7cb8a7c450d6f0d82f9fc5e083d9d180c8dcec65d1a3deb130077cd2dc7fc0052563a6f0022b5eb8d8cc367fe9c6375a588c0fe089f566d3b03937022806caf2f70674c093f60f82e33bc13c119bc7415fcdd815f3050ae35b671491568d0123917895fa132aa1bfccbf8d16884c7379d3ada2f5b88d420f695cbf314abef63181f610b8e2c3cfe1b1e8079fc363d0428e38c5ce08cd6b215c15b1a26dd94736fe35c35bf0e02772cd5ee0aac3cfe1b1e7b895777a9c606b7eae1008cd6b216015b1a26de519e24366025c1ce0c88ddeefdaaad912454c16728e54287f1e94236638d280f0ed0120aa0d6278c6e8e83af87cbead7465ba93b97c0cb355090a4618fc6b341b4a9414c831592aeab00cb47733f87bedd6f7c8152eb70fee01593801d27dd45aa03196c55f1ca87198d36e4da08516d0866856089a1123f23a41e41c684e0c7708c9a2c0c886a0198f1e40965448989a48a02a25155b90669e17b4d952b69e1df10af4dd6889a3eb91d21f5d01fbd59f58ffb564ff9d68fae9f00047ebb83d2339cd61feeafe7e005744c0460d7f99a958e6b439c884bdb6fa8a04d91799909bba7ea4e188d799a961c9be98584a9e8cc3ee427bc320e154ec70c189da899146081cdfd5ce46b76cb45a5edb7d44ed53f16df5840e6feae6d53f16df6040e6feae8e578d68b0577551a7f6e6b439c883b90866bb077210cd763b90866baf3e31317623b8a42a1ee240a3fdac76853203464bdb6fa8a260729a8f857797584e395e35a2be5a51b67b196946d9ec81c82b86321912c37d3e2b459d2ec2743b2f5d0382ed6eeba1dd483c3e318b9e9160fc3b02e9edd5ea350a253e10c6864c91e2e3a05cb456ca82e5a2b65385cb456ca8fffdfe5f7fe3fecd4d401b363250ad7c2c768031f7c9827f315185c49c2b7ded1b47a0571306e51022a515aea85dc8a58cd5417612a2f3f177e19d54e9b7af52c0cb28abe11659ca5dfe0488e0b1193c0d6874e162c4eb072f2ee891c0a92682e400d10dfe3794d3c9f9d98e0817815857c0d3115fc64fffffd530dcafc57190bab855d8be277c51c17c4ef8a322f89df146700184009fea9ec2891157c82f1da3439a423867cbee3f4bc902687906d81e9a68bfc01405a55d1814c14c66156bb02b8b4ba650f84f4bf5ef01f97b36e1c30d586243c0998654b9d0ce8e0fbbd30ae2b102bf02a6af96ac733c803ed4200aceabce8b11fadc8954c2ab7fb6ddb07d64489a8c0d3115fc646fefffd590bab85600bc25f87afed85d00725f9f5003ff3c8361d807d53822afdc485e0655831841afc3ccac37018b85015200183455773022c176511c0c5c280a8fe10163b99c78519d175dd015fdd2996406fbc39efba1b5388002f82a45f9a2881b5388002f8823d440806239d29edfd986970a08781b538800300e9eccd7ed8312d6a60b58420ae92cb224818f6a95892063daa58547c854527807efcb32ae39fe3f2d6e184a0fe0a302e903f3daf8283abf4c681cd920b3a381b5388002e3ca6b017f5a7b748781a1393003923f9f01329ccf0598ecfc8a980c472648a6e0b621d0c8061b785b89096c8d24000151403d84a6067a63b40f909263f0ade1c5a35740614be03008d606bfcdeee202faa16c926033d31da0816e1ea5b63607b119f057819b306ecd81b5388002f86d4e2000c01b5388003006d4e2000c01b5388002f8da9c40017e1b538800300c6c83d4bde1e7558157806d4e2000be1b5388002f8ba40fcf6c01b538800300555856601e767813aee40ba40fcf6be09415999bc0d236c6975e01fbf2ccac06d4e2000c01b5388002f84a0acccdde09415999bc00ffad1f558d084d7cc098ba40fcf6c1042859702210eade3419833f7ebc7120c6e62e2e481f8700706817481f9ed7e4e4a28e4778ba40fcf6c01025602da3b08319f42ce11dc9e8c6805c7ada053e11ce53452c02faa16c926033f4ebbae0083f82e896012f6e0187861ab0c4878378f6de7e38f86beaf2e618f86b4008069a4a944b83a02755468026f61e88ce20c2afd81f81524d05c80535a899e0e04f193ca3a606988afe32368ff837d47ddda7ffff3f83f7fe03ffdfabffea9fdb11bdc065d6114ea20258e8559adc2b315b80ef81cb28abe48044ad90f63212973aeeffe062e9699ad91390b04da401beb78e6b2415d3fbf68c1bb541109f844b283281311dfef76d162d740c74c6014faad0035a88acbbeb740e039f9ff1e0f5b74a621c0264dd6cd80683b13655003824cdfba83f5f8a6843c09c226e18781dbe9f430811e963dd9500c98d20c91c3c00af4a40182a5e2feae0421b43bf8403ef160a5444468532ea2064842f1c94126dc07f08a12973aef00058833b7cb384b26caf24f0099375b35e04a0acccde10cc9f4e5a60bb3f7bcda7039aa0f56300c7f691ee5406fade39ad248a21729c30d562e34be00224c9afaf81906acf38c046b202d65705aa6616f5a0f29ce26e400333093a898085c33765a00e5262d528effdbe7fffdbff8f57081f04464b4595500a299024f21aa4223a3f7dd42dc47d3d0fc08382c293a43c0884afd0f97fab72680408588c1e429e24c3a93dba8e82d94668038a057fff4d1738e556c100488699d90048869a018ee623d7440d01476f7615bab363e7a7ec8044d96c0b4414aa0e872704d95862b9411365b02d114a768bc5ab29a1f2a66d0b7da2b71cf4f7ef5b22112a70d3efdf8b385971c5c83e909562c254eda8b9200006006caf79ad90bd850114c606b6b4b2a5d7c19db641ff8aa977cd4c2d4b48ca87a2102ff56249aa48e68ce0f2d8781d7b00c247af721fd1b418b0b7162b2d1cce20b6756c15eef389435ee6f389435ee91ca88187566a5a4d77345a3daabd625ba09f3e22ce9a2c21bf436e3cfd6dd0fb3d1603406dc27d32d69dd95cb1dc6dc91d36dbc4733f01d81060e1e085fd8eb6a7deb5e356edeaac63bf54af3135a747370e1e7caf800bd5946ec67411207dc0beab414d403a8f222a087defd7e478316d726b4c361456d669ec7fde329ef5e507e14430fd0c66c81aa30d0ef63d694052c0883fc535bde0a06761e94444756a631c1d2180ef3981288e8d49c2c0ca0b9ea08b7230222e44359ac052c6f059306956010a9fd198ea72cfc81c01c8ba216f014a6bf784051d764c2c09145bd00316d73d99b9c41885b6957c4017199c5398ecfcdac2801b229654a7c3f7fd86f08309cb90da783d3d1c9896155354333cf713a9f642e438fa695800329dd26a78916ea9ddb98657bb0aa9617ecc08987839a483a6688d85e4dde1896317d6868d057de201804e7c89b91006483be0dc890cdf2006c331575443b090cdf2006a1069e36f4c8549ca5dab4594398889181920ef837206483be0dd7464a8da6c8c6e9072ee28b14e394aee0ab922e66391da97eee3412c07bcd6e31ba41cbb8a321d6e418e10f7b377a7a21a83b9c73960657e143658195f850e03d54fe888844bdadd6678593036a96e34abd0ba320847ecd79b034abd0ba3185f091c624056ab5bce110eaac19ab2a139f226e4404e7c89b90e0a33c38d8f847324756d60175b6b4dc7b60c67fffb6bba1938607c8397820079e00342ad4e639f55e20d66047bfe0e8e4ccb6584e0c75feb806382e31ed02842c42300d1d46ced2b20647f49e4ac0f3f3ad79b0191fd2792ac0664f9ac6b97562bed5d40cda9d765fe025c0de125056dceb4344056dceb4343049ebdad5e8248c43a167c11180b6d5a0223016dab4044602db5660f274aac66c1ccff79cbb8144a280a70005d6dad370021ea7e58cb8032057177d4afe739dbc00e5d5014ad9f26a3225964eb231d4daf3a71cc6f9835c078e0816506298be5392920c12e2f43bea298d564e3e44e9dbb3be80700a8d4526369d9e87419328f52ff65e7fb552940974b1c48db24cc0ba5f69cedeec78852bb97cc84b71e4d41d7e546cc1728867249e72b5bb1e77b32e3da6c434029e5f905809de790166dc834106a74c021887a2bb05f9f40fb441c17754434013ccf3264753a5bb16aee65170c776804b8cc659ec39dda9a1fc04b8cc659f002a0b20d0307a841dc143ff74fb32a8ecbcafa7d9547584feb2524a3747255fac66815c40b6099c5294483d45f5c524c0952fe1c2c8c431c4d293c7fa5a57bf556ecaa340a276753fd4684142b63d55e8895ea0a3e904ea1797a2a7d16a1b6b278b9440941afda52f54511b05c59d278b9440940dd39a9b7f009a4fc57a11c9e33fb7357df004e08f26b693956aa0ba756d07ea022fb123f76be5371186841fa8b45a02ddac09700987d902ae01d9733bfdf5b935ffb7da228b7b6784e408470e2f179f3f6bd21b84d585dd64a1056f40ec433cb2bf770144957230fc28c9a7e8bf0758a9f6b130625a67a6004d27e2bd01f7a080fce300bc27c0c00d4b6645382901f6dc6c5007d5c0b057ec47ebe5000e13bcec051934fd1800af90ca198c280994edb1522af43d8015f219432c1c699b2dd686db210e3dbfae10d62211da144fb342a1e3c834e73b6977e60194aea54f61802ca1761023aa1b19480ff6aa426f225b3e85fe128cc0d730d7f9e2eadc81c8bd1c3d4111f894863864f7d884603e08f6a9c047645e04a325aaca2b40806ea574780333e7d3546115bc5471e113cd37c5001798eedc9082fc449afe3ebfe28994595564e9c405a4144bc7c2e1e96e6100ba4efed6f3af4c2ae7d82e93bfb5c025d6ed167e31c1503b371ef323e3e404a98631d3c024ff502960127fa814c105f889360105f88935fc46da26006c20bf1126bf20bf1126c008db44c00cc463a216fa8001e20cefd0b87a5b98405c3d2dcc1c2aa96b424e1554b5a12805b52dc2cb864f7d884602079b362ce02693f15e803951564be072a2ac97bc23d2d56750072a2ac97c08d52da1d5809b60a2fb82daefe8d3e142132ced442ecbd2a4280e5456a32c072a2b51982234c692e6077426d1c98b2e3a3aaf01dd09b47260ee84da39300ddc596bc82a9ca9da3c156deba7e847eed7ca6f02be43286613990786ebc3ebfd5ff3e78767353ab0faff57fd2041d64bc98c0af90ca198057c8650cc015700ecb9815f21943300af90ca1960f823daa700f823daa6f83e08f6a9c03e08f6a9be1f047b54e007c11ed5381ed080142202df70eb4be0d7df7353707c11ed53807c73b71304020a561e000b6a5b859705b52dc2cc004d27e2bd01f047b54de0f823daa7005b52dc2cc02da96e165c04d27e2bce01349f8af41d6afd9bf480ab80765cffffffbffffffffcfffffffdfcff9dfbcffe1814f3cccd9ebc3ba1368e4c3ba1368e5073ef938b4c3ba1368e503d1ddd33dd3483d47450b2e3a3aaf0f3545a701d6c136e325079aa2d380d2c16669e20cde55f81bd52e6fd932c8806f81aa0b7b323e1d259da49b4503ba1368e4c2bf7e0d6ec7c11ed53807c11ed537c19b43bbbecd7d6f3cbd05f92a323101cb43a2c00ba61e01af03ef4101fa03ef4101f9c9bdb674d915dcbbc082c82fc449b0295832d9dfc6dfa2ef1d051934fd17c17b754d32c0df7c877f02da96e166031e9350cb0374e6a6e0015f219433002e23ba9ec98ee5dde3015f219433015f2194330f28b734c115b4b5fba9c09a4fc57a017b754d3302da96e165c1349f8af3c417e224d8004d27e2bd3f7fffefb1b7fc7e5a227b00ce9bc1647383ce31e63ac290406abb537e68ed3247909c1a49c62f741af990ebec1a45e9ac19417be068f101a49c62f732c207c69f1010140b18cacfe6a7f0640fbb8b88d70ce1e21fff39d3607e0c81f7815b6668dc4412dbb8424c7ff5cb82060d479c8d0038c50d7a239c6286bd12256f76abb708b9022b02f0606b6fbdd85318693fe0298c349feffb3a38014da2054c65980885aeb012f3db6e0b440a98cc30110b5d5825e7b6dbed102a632ec0442d7580979edb702d102a6330c0442d7560979edb6f0e04b53a587307f298c2d102a63304e1cd0dda05d2135c090180885aeac30110b5d6015aa0a40ecafd70e9571e56e0de5ad4e959eef902f69469cc028d4bd907c6143be491c104aadd90004bcf6db80025e7b6dbc5a2054c6600c0383e8bc7228da75102f925a9ab4a83d25a3fca83d25a3fc180885aead507a4b480030110b5d60a83d25a3fc134b8ed32d776a5c800d776a5c80103d1d528a5d85245e9c9e0ae44f577028d4bd90822d618440a2f9303efdec59789005bc6143be49205a2054c660541e92d2002552528d7c4217cf17ac1cc57c8a301b3a9d5b1c65cc018c702f92518f8c2f925a9ab4a83d25a3fd507a4b4800180885aeac782c1a469c180885aead09868d01a2393b5f2b4c2f92518f902f925a9ab8da3a64e29dd36f5d9ee0a83d25a4001b57bbd8e0314b9735dd507a4b47fc2ff827133c4217cf17b0a83d25a40021827365ac0979edb70004bcf6db7dc3993fadadd36f5d9ee32d122a9501d36f5d9eddaa9aa00e5c45670541dc314b9735e02ff82713405a2054c660541e92d20012a92946bc842f9e2f5c398af91460d54d50073252d7c5b25daa9aa00e602a0f4969005a2054c65c541e92d1fc12a92946c04217cf17b01cc57c8a2fc5fd4de1fe0a003b6ab3b4fd3e65fbe2ad1f5d4541e92d200a83d25a3fe7a3aa514964163721920cf4b8e12cf507a4b48004e1cd0dda0417a892b6e7a3aa514984e1cd0dda0a83d25a3fe4e1cd0dd9e5a2054c6612e18b71796f4754a293066c29c789031172dd0c066c29c788e145347b5f07a3aa514965a2054c660210be78bd6210be78bd84217cf17ae1175eff3203ec30bbd307ebeb0022e0e62be45160655a454b07ebeb002308a316023be2f6ea5d0f01cc57c8a300c0442d756180885aeb00e62be45166cd91c5f6bc33acd51e6c252aa42bd9db3c7e08405e6fc0f36129552345912c8e32ffa0a746008405e6fbcf361295519e6c252aa42bd9db3c8057b3b678fc1080bcdf7bcd84a55483cd84a55472918019c8caf676cf201c1d34721004202f37de08405e6fbcf36129551b45912c8e42ffa0a745e08405e6fc1fc1bfff9eda237bff62345e447ecd48c4887900871e4abc6b283f92d59726a08a3dabc19480cd12e7523e37cc00956a6a87d1741009587c5bd3e5b0e01597f4d00620d1657e041791892493c8f7debe5ba49b39fc5ad0c94b7d8532bed408fa1027e13fe3f6209006b63f1bcaca6da515015b166a445403ca4600210179bef12543454c6a1b6d368325859cd2ce4871315d1e2b06d53b5bdf0c09d8689d9a3afbde26e99889af1c46236a38d1e217d87c476c55a09964f456f79d32de2ea0e49a27a677132ad9c4f6a18c096a12b67928c305a537a331f3aeb6d79c582d37c4c49478e20e4d539317afa404ab53543e438c7fc3a5811a6dd01d34366abed9c2abf426321c86a8d969e6509dc2cbb83993cae83d91c5c52df807ba3b0b4661c187c7f281b3e7a2a40192f4d444f04f917c02c6320a22104f002fce76c8ac1b35046851b5ab8519c379594db49015c0904092456b6f44b03252df614a9070ab07fa64e89888b395015b166a87d41f3431602bbab05b709f84ff8fe054c9a1015041200d6c7e087f378c6408e65f332f814b55e887004202f37e00fdf9520e016f9219caa0f7476168cc6eab6bf5107ba3b0b46740e5ca5eaa1a0bd26558ca13b85976e3755b5fa881ee8ec2d1a03dc32cfa503e6ba9a7ce15eced9e400b45ae7cc78334eaf86707ba3b0b4687b4f725da71ee8ec2d1a0c3664e6b706eab6bf50e57eaaac6a7055e908dac10fe6f18c7c1c858826210f6135ccf45fceb68bc3802953eb8b1292efe5db003b18e32a818048e3892007f136b111451e1ad6de554c69d2a804a4739ad401910430dec47511d93061a0d1cd61f0df20fdd92164c851164c87f378c6400a44d8e3c4055e908dab8cc52dcfb7074dde2041856e53ac3431b5833262e10fe6f18c8087f378c63e16ac4af7b300fe26d6219d5457fb79c7ba3b0b46809dd1d138f18048e389182d7679d7acda78d93b4064bd35113b05c456d1718f6d6ae7e90063a800c5804202f37e00a9c2bf1399b047dc362066296e7db648b1b5151b02ac6160c98735f67627016bb3cebd8087f378c6308e65f333001cf5bcf82ffffffffffffffffffbffffffffffffffffff5f4dce8fe169075b07ee71f7947a861c87ba3b0b466b3deca5fd880ee65d4307ba3b0b46694ebbd8596d09c0677c9cd062c537e87f378c640b6ab6d520f4e3d2db2170397297aa8640998a36148c48878fe61b32735b60cf844bf5839217d481e476ebbdfe00c82133ac6606887d96053f0cf1aa7928b001d869d25ed33e0c9da0c39585eeb9d54167833aa25491163dc11c98c8700c58e6eab6bf5114a8fb3d5f66eab6bf5104dd6b96e10282c17ea6968d5a050b03cd8667de74116d41e8094a0e57f2646ca2c1118b83a624be62c4556c7184478048e5641294cb5275b0007ed381d8fcfe866666979f42ef904fc5870e14f7342a6deeeef4cd046ca2c1116eb20cae55f15f7c5a93e6a63a8ddd89509b307900c2d0c72483806e7aec64f7358094023997cccbefffdfe5f7ffffffdd13f24d2b90731a2774305711cf0a27e49a5722255921a167dfc6155805711cf09a7e49a571d3f24d2b90731a27744398d13ba182b88e784e7e49a57209f92695c7c2e35c2279cc689dd112781aa3000ae239e1305711cf09a7e49a571e255921a187dfc6155705711cf0a3f837fff2f7adcf05604fc934ae391a8796300589d715fbe416309db200d758659d963c20f41f03cf63e0b0029ce63950788b4464e05e35e7d5813b481f8385683f7db2c9203a338f8a9449931c161a39d1e8049894b1004fc934ae40cc0aab44b09a3ddf18002b88e784c2b1fb841c13f24d2b8f37433ff190947458e26c2b1fb841c140e08b3c327e49a572027e49a57203d7a9669b963c20f42021238737c90ad18b717c9a589ce9d851157e71469b944c698416309db20c519c20aa2694e36ae70f241e9128416309db1cb1e107a0f8416309db43aa4dca05e0e662ad31d63c20f4200549f086ec0fb1b80b2e58f083d0805aab6e8f80cc0aab44c270724f79e41b6bf230c2f1af3eab95a0fdf6cb0961d62b8627e49a571c53ab1fcb7abdd1eeaec50f92ab6803c2325d7cc660555a260fdc85131f07ba5ef12e13887f9bac211e5ad5582c7841e840baab6763606c63f81c005711cf0a00b30bf274065e2f515006074db470b1e107a102c7841e83f0ac7ee106e1cc689dd103ec6e02cc0731a27744016617e4e64967f56410b1e107a0f8563f70837092a5f1b1e58f083d07cb1e107a0f8360898fac1ce535364858f083d07c124e9e44842b462dc60026415c49e58f083d080398d13ba2074d5dff780b1e107a103c29f9f36c2738692d592274b3fa7111bd366d658f083d07cb1e107a1010f3e5741b2c7841e84058f083d08096dcbb23a05483b80030493a7911e58f083d080b1e107a0f822e7ead5b0e6344ee863d0588572c23c293af5963c20f41f0777f575560378749d10660555a2580ee4e156f356a69e628040db109700ae239e14163c20f4202c7841e83e58f083d07c4fc934ae407d8dc05980777f575580b1e107a0c2eaad9d8e025fb37e83ff7f5ffdffbbfdffdebfcd7ecffffbffeffbd7cf63c20f42020b184ed90178d79f560b1e107a0f9058c276c8a61a4aa64e58f083d0801fc4249e58eaa11ab8c0f241e9128416309db1c0a7db761b963c20f4200493a7912009274f223c9f92695c783f6e27ec44bf380db2610d2b6c8702a41dc0018cda4ac8980bc6bcfab0416309db20cead5d4738cc0aab44c08630b71d08fe0b151502a4f84375993c3db27c19815568964a5817bd9c9203a338fb3ebd41c6c0f241e91262b2cb4b03058e6a990b81e7b1f05813811bebde1cc689dd0d036f014e02688531af73763a1cde617556cec70c35b095420731a277431a0dfb64c017556cec6c5bfb1cbed7effdeb9ec1e63c962c1e63c966b557cc3da27a2da2702dea125302dea1252ac1e63c95d83cc792c2c1e63c959f9b8c7d43f3718fa782dea1252ac1e63c962c1e63c95cbb9f0469eb557cc3e28376fecd227a2da2682dea125282dea125282dea12537983ffe72583cc792c06e82d0cbe854a2936435aabe61ec03e21051f1fbe7e517c45e38ceff0396e381826a3b96c94c72927d81c842b743f601deaaff9453bb2a7f61d65d67adc1841c06b7291f5184ec01d06669f2dc2af57d0433ea6764077768059c5fb3dab903c214a0beca2091455e016f5092940777132643ad14f06cd9447b81a8160f31e4ace97b1b40323294f5a1e219ec1a248d45a5a3f0544ff8fc35f24f49f7d223aa2bec2aaadf07b125c4e74e7a0f7bd75dd1733db7df38895f87205b8398d5d35dd09fbc08ca53d68810a3f366709828c97e7586150043c93b497668911d515f5d3978c36cf3b0237892c09629f5a868ba7729206837b23fc7b6f37918039a3f09603461731620db82eb060533abf5f5d4db7bbf3423e97e3504077e44d68063bdf626418ebe4b1801ddc4c98c3d55f10c91d65d67ae08d61c7cc405aa548bc0321bef137164451e8a08e180ca100f2704d7f08356600f342db06ce0c239ae260e17452e443c583cc792b28bb994880562c2223f016f509298000398d8200a29105b404743217f00a1aacfb0c82d74c20011d0c8600c82d74c1f160f31e4b03f3718fa825dcf8234c3a2ec0a765c716388dd0266fff1c42d3d90870ffe054b30a5cd86e36c6ff0ad2f40116ab52549bbdcc52c574193ed1c10caad4531d1a1a44bdaef3c080b08c342452e3ce7aa1301d31ff50d076934045c2434535dac04fd8dcac0162a701f00e7d84c5c0a56092accf277f42f802dea1252c3a2ec0a751c7a3492283eadbd47b410dda4911094bf151f253636bc9cb8fb35b93410fa6b51d0dc0236a0ae8327da415d064fb475b4b482f4076934045b1e31abcd2051ed70cc40e137828cd56749aa43113d16d13804fd8dcab110d29b1505423b287707b3feb62c5be9646e502dea12530000398d8100a29105b801986e3c800a1aacfacc82d74c1f00661b8f1cc82d74c20016f5092940b7a8494b044df1b7cbffffffffffffffffffff7edffffffffffffbf7340c334963c3858b25845d3e4f5e6d0266fff1c1cf778959c01e0d8d771d9000fd6e99a6dad601e8a6bd44d85a30bad833c499888c97c373b244292c0fb7127e4c84eb253636bc9fa0396b098751c62376f279ac468352c30991310e72a3d30430af7314e359100777b7e299f18129b1b5e50253636bc9ceccc9a1e43b2001fadc030f31460003fc4a6f0022d6b0a300a4d6502002935940732b03380a1933ad4f73320b5d308017675369b05ecf967203f3718fa717cca5be4d13e9d0e675b41af017db5a7319d80fb8f72aa039e64edfb04d55d910012ab861cb1daa3586b0519a347c30dd709d2d01ddda01672ee3a3be6d700d0c3044fb02d41ec389a72d5f0e7993b7f0c91fcf84400a25f82cc6b18bbb102558cec79c00cc371e400330dc78c0b7a8494b02dea12531fffffffefffffffb9bc5a3eff5a4be36d9600413b8303c5a3eff5e11875d8c247cfb56580413b82fbf800001259aa552e00b45c0c3000c12b634001ba6faf82f3893fce67ec0d1ede0b951c323384a8b332580ffa2f4308154b57a2a016d15b25f979c0826009eb321b04edef622c8a098220a56a110af0cc50404301184e4968afea8c98220a56a0497c6db2b1e2d1f7fb04eb95a6c0c24be36d960745c998034ca8e101401ddc6f4a90528f9dd0980453c6f741d17266010006095b19d307791c5b802d17030b0031523a9e5ca8e191a10e21249918f87dbd08812d52665ce29f914cf0c7859bd2d0000041d873008a78dee61d1726600cbce24ff3a1756cbb68b008afc8fce00b03e84ecb951c32338010ec572c43884926483d0a7d8450038e7e0cb84a8b3325700ad58ef101d7bd998ec2d4c13018012dbe1df3063fa4fcde03c4770e0c0e6f52b95979c0826002f38104bfe5e702097fcbce0413000f168fbfd8275cad3606125f1b6cb053f6472558f26dea09809502b77d61e2d1f7fad2dc33afce1e2d1f7faf1e2d1f7fae78b47dfebcb50ebcfe22d43af3f881e2d1f7fae1e2d1f7fac3c5a3eff60f168fbfd70f168fbfd83c5a3eff5c78b47dfec0a7ec8e4ac3c5a3eff603c5a3eff5c78b47dfeb9f7c5aae0314fd91c95829fb2392b078b47dfeb8f168fbfd814fd91c95829fb2392ac3c5a3eff58a7ec8e4ac05d6b328be1e2d1f7fb053f64725582eb599460fffffefffffffff0daaefff00defb0002b50004f92cce370064b338e0026cd07d80064b338e16f75b17100117008170ee9fc6db402c935223cf8ea97ca33cd60b617002c93522476b4af4e42e93633d0f3d23a5711d723ee6933382c6f4bfc05926a448774fe36d9c08b8040b8011700816c0136683ec01649a911cebd691b8f03a9b4bd2c05eecee9400c96671c0045c0205c017bb3ba4c045c0205c011700816c05926a448007c06b46d8fe2ea6038cfbd0c1e177549b2c063f8ba981001f01ad1c297f1cde4101778b3332a5fd6cb91f558da62b2a5fd6cb90a25a240642948d64a20045c0205b0117008170a25a240641662bf3a1d4a46b250f16dec5ee91fffbfcbed7fff5a09a26208338e60906e01e01eb4a73c2898820ce444c410671e898820ce418241b8076c120dc03c01eb4a73c460906e01d83d694e78607ad29cf15103f185344c410671c36de3a7ad149ee7c174ca5547e6900692e5ed63dfe4ea836e131b63d2fbcce478084adbb3e5e347d8817d853e0341ecbe87417f979f830b11accbeccd8211051e0347ba79cf0d821108860610cdb8f4d06f698bd9ca3c39c2920242f5773d056f937b9ecd40bd3609054778e74bc03d694e788898820ce4104a0f1838028c5fa7c424c5e87e67d217f91b57cbe357594c01a56aa633cf688b184ec7d129ba69c6d0090b6b0ad5ad2a790739694308c37f560cffc898820ce4147bd96630060906e01e060906e01e0a3decb318030483700f0a3decb317c30483700eca3decb317c07ad29cf0c07ad29cf0ca3decb317c44c410671c30483700ec60c22651fdc6253e278104a0f1837d04a0f1837d04a0f1837e4c5e87e6805f1abaca5c0f8d4173f0623727c75cf688b184f01c822da4c01938b9085171a1823a3029e3ebd7306d0090b6ac85cebfef2c4cca64a5b07d129ba6a03079ef51104380157fbc73969430902bdc8142e05c24b843cc07ad29cf1147bd9662fc30483700eca3decb317c03d694e78430483700ec0f5a539e1ca3decb318003d694e78807ad29cf13fffffd3ffc1529009490129fffffe0094b0095441283c60e0183089947f71894f89e041283c60df0a317e9f1096faf2569b03e3505cfc188dc9f1d714aa7994dc064e2e42140a78faf5cc9317a1f99f25b91f23789317a1f9a0039bd4063f1b40242dab28f7b2cc5f51ef6598c028f7b2cc5f0695aa98d00695aa98cf0c120dc03c07141d55272b56b4a9e4290420e06707208b69302173affbcb133299296c09b30be2b7090bd5dcf41ce5a50c240dfd5833ff17092e10f301eb4a73c479faf1003fd1f260a8aecf24b01ecbf71d7a1f6329a54530d077d0ca3e1d27f8c9ffce02963331ff927c9d7c4eb7df3453fc00000a3832387870e02b6d3dc501c580cbfd7ff623929ac1abc7c5caa040d49514a096a5ba9eb00b83609ae8c056da7b89eaa8d3455fb355c37c4379f9f142350048bbd4b1bef90ab3271bb459314cb01687998d17d35fcbc032e206ffc657b25e3557a6837ac6422a3d0636b7083031caa2f4f78f9a375c6a3626adb067d17ab76fb3932b91cf60000c58e3eea156bc3734d22ca1afb7af32b91cf5ff6c4d5b60d01687998d180b43ccc68be4db31338e75c72774be5951d97862404bbb6f90985a1e66345f2d0f331a3028975542acdce701995b044dab7c02315d9e49603b6a0bb770a15d9e49603f361922e29f418dadc20c2cbf71d7a2040dff8caf703ad4a3b281037fe32bdb0b3545c0bc5d829d4a8e2ec14ea548ffeff0f05f0017f0014eec40010c200002100053687998d17caecf24b01e576792580f2d0f331a2fe335e0ca980aecf24b020e77f3e2fd02bb3c92c081687998d17cb43ccc68bf8f8e5706b040999234c7ef58c845480b43ccc68be576792580f2d0f331a2fb0b3545c0bd057c81cec6e33d4dd5ab32a55a12d03ef061c0daf3cfc825aee36f795f29451971ea6701687998d18250300b2ba0654ab4259f366c022f85c3d14829a2d0e5b9b07ddb8ef3c0108c7f9fd14348bc41b1e32951410089200a99714348bc41c50d22f106f1e32951410836854f4440a2d0e5b9b6275782b6b07ddb8ef3c099ac8a3965aff3d6c0b0a2d0e5b9c6275782b6c07ddb8ef3b133591472b0108c7f9fe14348bc41c1e3295140f089200a9987e6effba8a2d0e5b9c0516872dcde01a03c2ba5885f68abcb00be6eebcb7834d9821f1e1e619a1fb7867c7d14a8000b604532e0dca8c0b9561b40a537618f8d9268670253de12b7c1a87508096841b42a7a2196fa250c64e2259eaafe2012e00236d814348bc41b879ac38e11009d341c7c9802d8114cb627fcfd40ac91a1ea5298013e92a6ecf8146d04e84e3c207dd35a828c79971e41a0ab78dd3853e3e3a9de0a2d0e5b9b8516872dce011dbcf2fbf81bf8acf150118af2b8e4039dc8cd65e03eedc779e01a1d2781c00389153f1793df008ebd80a2d0e5b9b821e826d99e1088455b66028b4396e7005fd6aacf186c649385000e58ebc7938206c7d36d0005f7ad0d986b2121a98e081b1f4db403eedc779de0f4395896981f76e3bcf00108c7f9fd80fbb71de7802118ff3fb97c8955b89822f5a46a398a1a45e20de15cd3219640066299551e2006635f4d86c8e6d25b82d0eac6d9d8145a1cb73803eedc779e00fbb71de76006340ac5e004231fe7f8051b413a1381a1d2781c02869178837c853557f7a88bac093b238c8e5322456bc469b295d8c835db06706d1326b3ca0287ce909400070f24868077068b2ea03058d784e582f4f65fc16051b413a140a22530f78e9f96698ee582bdcd84a70098272326d8ee4720035812bfc7e3ee073f24ce3a607a4af5c37849eaad8c000d457c3ec998532e7eb08084d9d076406ee00451fe45bbc9ef4c0690ee271c61e3295140f82d8b9cda7807ddb8ef3c00fbb71de761a164e56eb8a4be6383d0068749e06f91b607790383b2a97bd7009fcf252e1807a4af5c38024f556c6000bd1d79b319378957b696093d55b17f86ee00451fe127aab630003515f0fb263225339b6b828b4396e7003eedc779e00fbb71de7600b604532e02d8b9cda7603eedc779d82bf40f339002118ff3fc077777d770614348bc41b827f8253fd027f8253fd0002d8114cb6051b413a1401a1d2781bedfffffffffffffddb7f9ffffdfbffdff7fcd8eaa30f400552c84e6d9a2c654ee183464093d55b17f9609ff4434c56c9bad78e3b962dc867127aab62ffc3c58cea102ad29df61c6626af5e2a0702ba9e43799ad510cafd5e7c2d4f10127aab63005bee539a26317d99ddf1049eaad8c0062d23ed9983342bc88279cc81c8b6f0f3c6ddf4c8e9cb428b3f127aab62ff849eaad8c00516872dcde28b4396e700d601ca6ce273933c6ec02609c8c9b613e6c8f5ab098272326e13c3997bb413fc129fe7e4ff04a7f9f1ac1c4b8080cf8fa2950034205781488faa5663d707ddb8ef3b81f76e3bcf004231fe7f642f41005cb0b166521238712af75e3028da09d0a00970011b6c1d0832356e06a2be1f64c9fe094ff4007ddb8ef3c03eedc779d80b604532e025c0046dae02118ff3fc051b413a1380b604532ddfffffffecbffffd2a77f1a5e28e45267ccdf012905ca206b3ef63c141d7c213479ea7d4f1a7b029461ec0d0a7d4f1a7b0a7d4f1a7ae6048c16dd08a4cf99be05ca68083da37f1a5e28e37f1a5e29045267ccdf045267ccdee766f36cfe612905ca20828a73ec5ece0fdff85127a90fd3a462fc1f14d06bd5da28813c02d4e84e0e73712cc1bf8d2f1479e9a5c1743155e677b981222666f7497f690cff7757bc74d281222666f73065d31982306bd5da28734d35bad80031e4a3510155e677b973cf0b8c15d2cf7d3518c1bf8d2f14734d35bad80263a75af030c34d6570c155e677b98031e4a351022933e66f71bf8d2f1470d34d6eb5f055b85b6a7155e677b972005c389e0127a90fd393f72644ec648f0a642d31bf8d2f14806bd5da28806bd5da28713c02d4e83291e94ca1c155e677b9797f690cff71bf8d2f148757bc74d28155e677b971222666f73055b85b6a87bfdbddeb0601d5fd18f0cc6e0b8cc30d3595c4771e0df0da735f18666ebb0ecf25e08191928826331b51178700bfe9947b8031e4a3510356090da602002295ec7155e677b975b4981206c9798391f7b33b530f41362e959b878033ee7631409dba7d798d727680d0c3caee4097434d35bad7ffef7f40e8f12bbf6ea40031e4a3510063c946a20031e4a350fe401110af022933e66f7ba715a52c72002295ec755799dee5f155e677b980678021847669561e9d82a7627c4235f498371a434d35bad7f2cf7d3518b2cf7d3518c1ff503a590031e4a3510031e4a350f4288420c8722933e66f8ba715a52c722933e66f897de1bebd0155e677b97155e677b98669561e9d82005c389df468f9e5ff7001ffe0a2af2ebefdffeff77effff7dccff000515ab6fd65c0ad5b7eb3030d3595c48a454d3e1ffa91534f880061a6b2b88e03db860abb34d35bad800d34d6eb6000d7abb451113d64c16801bf8d2f1478c34d65711c69a6b75b0144a9a572c8bebe81b8bf9a69add6bfc69a6b75b003e8ae8df4306141ccc103839cdc4b3059efa6a31864e979341b035eaed14401af5768a1e5fda433fde37f1a5e2903dfedeef5837c0bc1a3fc27805a9d06155e677b9837c0bc1a40055799dee600ab70b6d4e13c02d4e844f4d2e0ba1855799dee60eaf78e9a501222666f7409e016a7418a47a5328702abccef72e757bc74d280aaf33bdcb980757f463c488999bdce055b85b6a80663705c66033fefe7dbbffffc14e81412be4b3e1c1427cc683eb692978180c8c1dd9899fd9434800b7c9220ca3019183bb4133fb2868f816f92441983812d40a670787075c203019183bb306032307768f870509f31c133fb286900267f650d1f107d6d252f0197880902211647296e1b806bb71153f0778fd4c8f6dc9f01e289d14ad8d574801516454f5f00b7c9220cc180c8c1dd9c3019183bb41f0e0a13e63004232bbb441333665d280133fb2869004ccd99749f04cfeca1a3e41f5b494bc0035897d41400f82f2675c02c68441f0600fed96495022688eeeb3809e87095c4004c2e9dc20160d87948ec035db88aa00224a02de00019ac5d83dea2514637d4009133193df80f57fc3efa29f7fe967e83a4273badcc064eb2aa580985f9a741b1cc205b65d039840e12cd02666ccba5004ccd99749f04cfeca1a40099fd94347c08e19f556e094b6206164011f4c566400a4fc980bdc2666ccba4f8289f44084406752b4a5401333665d280bad335c54b839b2cb6a4701f0c81971002df24883300ea40f77658111647f2eb04246818656044591fcbb00c146f080601765959a8f02acd970e46022427314d00f214765bd80c1c2ba3bc066b625c8800e6cb2da9200d81697629f8bfa93c1ee140076d56769b07cc9b7c55a0002b8e39cdc6a0293f2602f803fb659256070310ce27c06a5042fa1c3a556df5e306e01f10a5013f32f6d3403fb659255c08fa62b31f044591fcbb002c21288e80790a3b2dee63c3ba7ab3dad60af9a1c66386e9d57a120ac8a7014fbff4b3f40e6cb2da91c39b2cb6a4801fef93b5bc6850c089437d6c7016fc01b02d2ec5413b4b640b2008909cc53403070ae8ef0e909ceeb7306c0b4bb14cd9b238a897867580ab5f1cfc27760ad288ea76d149a8621128581cc61eb40156716be39f84f0abba4968cc346bab69682f0c68a140006f5427d7c73f09dc6be39f84f040dfac79f740dfac79f81037eb1e7dcb68a4d43105b4526a187092d23959b3f1484223f4523138f9108d916489bc5058c8f36705710d3201527f398314e1706e072540c0a55e6e98c15a511d4c7cb8f0aa380dbd56be9635f1cfc2779af8e7e13c02b061d552681bf58f3f030569447538c15a511d4cb4d5d74c725b4526a18808c81c42d7815a007b48060ad288ea8297e04d3d71a9d26f67c1037eb1e7e081bf58f3ee222f11d8b322535b6f1a0c1837f983c44a160731840dfac79f7206fd63cfc08942c0e630968f5caa7842215f89971128581cc588942c0e62c24b48e566a32ca80d9740ac1875549b261e3ebe28523138f90e15c434c80646c8b244dd84c595e9c81165d06787280e37471880b8370392982640704ac460ad288ea83e5c78551b09f3b890f812d1eb954ec968f5caa7840dfac79f725a3d72a9e2eddb3b0ded037eb1e7e02f4f73f4482da29350c416d149a861de9934dd1905f4582778b25a3d72a9dac43b33a0e174d72d147e40dfac79f766a437cc6e0ef16d9d68ce05e40dc80649e7d282325ffaaed3fc1af9f462e0a0c348b31e2f4f73f44706d6c4f5db964a0ffefac44a1607316109e78e3670e05e40dc787e2b7ae0fc6f0ceb3178f4c9a6e8c704a63e02cd865bb0b19dc968f5caa780f81f7df9705c851a30dac0dd97c9c0e05e40dc7e1d4a883ef00575ec0e8a12d1eb954ec00360ce73e59283ffbec1128581cc604279e38da0353b8e98a0168d96113b6f5ffe6bbedbfbaefaee7f37efffb6fabf5000532d1eb954ede9934dd190aa8d30ccc7008dc2ead39037eb1e7dc968f5caa784a3c761bff396472d293818d5ef67f1fcd36744b8149c327314053400eda22aba67aaaa014d003b6868200c1439f0cdb143bb39016f58e09e06fd63cfc081bf58f3ef40dfac79f79037eb1e7dd037eb1e7e040dfac79f7206fd63cfc1037eb1e7e081bf58f3ee80cd9951a7101038618008e5490ec207cb8f0aa3629d8cc07a31f2e3c2a8e295f8a6886ce8239e107029d8cc07a31128581cc5877748fd2914afc5344382395243b07283e5566978a763301e9044a1607318016e00cf3f0e379192b1bbf66d17db7bfef414d7ac246d60355bb93d6d8720b0da7621a4c6c4de70d263626f46b41e84fce35a0f427e6c3f17e1ee6a1f8bf0f7367068a1029af5848dac0130b4e0d7be2bd61236afc355bb93d6e06ab7727adb43498d89bcea1e44dd7260562e567e8d90d263626f428791375c96158b959fa382bd61236b0057ac246d6008941acbfc61aaddc9eb6c355bb93d6d8985a706be004bf4718c6811283597f9003a9cd964210d263626f428791375c96158b959fa39b5132c3ac01b5132c3abf86931b137a086931b1379d43c89bae4b943c89bae4c36a2658757eda89961d5fd0d263626f39b5132c3ac035a0f427e6e35a0f427e70a1e44dd72612ed7dd626012ed7dd625e6d44cb0eb006b41e84fce0976beeb12f2d415ea0160020e002a05a600cab30200840005730b4e0d7be57ac246d5f930b4e0d7c10d263626f3c3498d89bd0355bb93d6e08941acbfc818d8f5d395d0f226eb930a1e44dd725958b959fa36a1e44dd725958b959fa38009004040985624055d51e16f6516f375069c632a77042d4aedb919e86aedb919e886d70a38aa06d70a38a9e012db3542a012db3542ce00dc20515db7233d0dd51e16f65065e6c68c87c3d82fcc42f65e6c68c87cee53f9fa342de6ea0d38c576dc8cf434192569b73078233fd9374192569b72cf0467fb2700878ca9787c576dc8cf441e08cff64dc214c50b40a3aa3c2deca0aedb919e873aa3c2deca0aedb919e8815db7233d1105abb84fa039b2873f06d979b1a321f2de6ea0d38cb79ba834e3416aee13e7c36b851c54f65e6c68c88036b851c54f1966b4e24611d826ec16c149331ebcec0096d9aa16416aee13e8036b851c550416aee13e7e0b57709f40416aee13e7c56d026b11815b409ac45d05abb84f9f0dae147154056d026b117416aee13e7c56d026b1181b5c28e2a7c36b851c5501e08cff64dc416aee13e80d173ac73e0358a9e7123416aee13e80012db3542c6f5b5ee1be0158e0002004268febb0020040005505abb84f9f82d5dc27d0105abb84f9f5032bce041c56d026b1172514c8dd51c56d026b1180fde1a16eb11d826ec16c1e08cff64e084f437f20f0dae14715406d70a38a9f0dae1471540358a9e71240d62a79c48cc3a10000034ec080aa404cae21c04293f6a3140071295d3f01c370869301c08068e94039fb3e5ba4033dfeb8b62af598caf6e8e973bf564582d46aa014eabec91d7d313e44c655c80ab1a9e060043555ebd88ef2c8195e0386e10d25c368a4be8e824e13b1e7d013dd3623ad1fe9ed958f40e1b84349001c3708692c17cce90051042fc9b9808070dc21a50fe7ffebaaa3f1a1dbf71fdbfb9835017e189b84306e0586f162de1c8d7b7e821ecef0ebc5ec5c9ce8a019b36722b0c145e17f9c20fb1a96e2c71fcdf28ac0d5852059bcb6a65f15c823945db5d3c4a6cf6158a10fde2c3c4434144616dc039e89e84b80ab6c26f50007ed209ef80256369ad604151c141ed7820d8b0265756f6ed9a48870401fa071e9cc4fcac19b5f70d9528ef6aaaa904d444470fb19c522e596c2be11282440a6d91af4fc3c92e948db4bd59ed690c052361a4c0124fe985ef05ac71841ab56e5d5a1dc014746052570aa9464670c2fd270126c0018c6320c0134c5928fb021e4255c10b8e1564ec008bb902ba809e35653a4f051d00f5aa009a0b404b0051d00f5abc1bac800184069e7ef49bc0ad34fd20016c3ba91bfc0d37a08044019471850d004517ec293062faf0979c246a7839ec027e4a46c6c18bebc25e80be2a6a893c0109a462a50c8be76d1c40ad34fd1f7086feda9c741d6e37e48acda5f55d1d94c9125fbad67c7a688f7571920040303bad8423b2467099679f04eaa0053b1c086436023700379ac95c82224b0060707c3267c65c00de6b2571495e18164644e88d1e0b301c03df8a78511336ed18921ae522b1800a2d199c7019bfc7e43f081945873117406ac4dd044bf51c3ac0f3133f5f70badcad8f8c23e32b3bbf03b8db79b475bf0cc00060692a00a3cf2938b7370201163fd86eb019bfc7e44048716d50b30c54d9faf8019ea267d430a812cdfad0134c5928fc0a812cdfacd5ba599d7ab02a2de98790300c6c6adf0727061631c2f4d1d141c0479d31c74c0e79e05c470018c6320bc14b668c6680edaa7da5e0029aae11b801145fb0a53ff7ff3fffbfff9bfed33ffdfffb797bac611895451e4714e4ed82d3324a71c939fbd4bc6ed78756a808ea7d3a9a06f7bba0e930741efae17cae345793300224af2fd4c59e18aa1cb243ae44d0406d949c25a404352c5d75ca6408db2ff077be7e2570a6b57d31f40684e51250013c0c354f417de57bc120acab85160f09c6e7f384c1775cf156802db57597fc0531ad447804d3a14b990c86fd48184238de9c48607f1fe087341262bc2965c4b8f2b2a33048e1119bdc2fbcaf78241265f97451c47b1cfa78c095bd25a1ec1337050183164cc377d400cd1ee535305dd73c55a01775cf1567184a3792910ad7bb493c3080eecb39a025cd86888f0bef2bde08c4997e5d1480d1eb2a981c12384466f804cdc140611ffff7effdf677700aa889f979758a5daca59684f3546567a0670b2857e01e080a31610b396542fc2025f441e37022590d729e4c0b12f26bc7c0835e2de06538c182d9ac37535dffc1d2b6ab602556f14e57643cf3a830c347af577c40278e8655fa076c2fb8444b91573f37085a46d8809859430e32d9845d35a00162949f23cb78acc847de38276c1d9876001b2e1e1bdfefffe7552b7b6d670c37adda0ff24616cbe0a3ec164eee6200c0a1c0fde9ac0a1c0fde9b008229ab47f0006f074c37456713a706a00d9efa090601506095b5f81506095b5f405cbc9cbfb005cbc9cbfac47247d7279833ca97406a40ce1650afc0044b21ae53cd8ab6b4280c74d027cb6106879839e5641476f0c0bc07aef1d99dd806692c0005449e8d5b6ebc073947935ac08f0f0a12a832da8f1439003f60c975686d32015f5a80e41058e21c2d8e762a7bc088167ec00c138de09db0c6095fc4b8f441c63b026cc2ae9c3241980a1c0fde9b02200af5700841c63b026d00c410b66dac1663a042a0c0c158508b6c09d3576b12001999d26120293640a9b1c11f5f21f910167b0c6536c01756c4b2840a1c0fde9b003f6ed61c4c1506095b5f41506095b5f8008408def34008408def38008408def38008408def3421eca509a9c058cfd134c02e39e28625011da3a8fc6c008408def38008408def345bcef2da3fc2c795222ebc2c795222ec221a0035d64424a380c1d0120fca9addb014f50f895dc2abac3ae13c0909261fcb403f60c975641c2dcc995b803fea77c0005bcef2da4002c795222ec02c795222ebc015a7330a8022cf94a9f2c18073376930079eb368e7537468487e1039196f83f8c0e5379ff1dc08762cf8ab09e96d7f82100e8dec3c32027d5cd2820c0909261fcb801f9752a1bc06c2c59a2bc03f60c97568029792a30cc045e1d6224014f50f895dc04cd86271a003a8a6d191001f9752a1c00e8dec3c320005fd80409c2ce16f457c404ecab4aa9027d5cd2820c04087ed59ac2949f23cb7c008408def3801756c4b28801f9752a1bc03f6ed61c4c071288e3c58008408def34029792a30cc03f6ed61c4c008408def34008408def3bdfe63fffffb3fffc9eb3bffdcbffe03ffec1dd6544a0b513b0e0e629934001a1ef1dec00d0f78ef9304dbd66402a2505a89dcc136f598fca89416a27800082077000000005376c60113fa17dd7377d5d07d46960de708f222ce6c6008ececbffd00ce1650afc6f188c33e7c861919a187b1455a135f6e17875a7b20130cb7a4e9ea091510601b508cc6f7933c028e693b29405064b5cd480a8bc85793f091ef200f2500475ce7d72ffffecebef91ece09e06bc5050defc3fc87e12d10066a9ceb2ea518df122251ec674f5e50ec2785d23881dcc1b7a34dc60b48dfb7f2c456896170184b2cdbb0709c9943b5b63b1f98a6f0328f93069387293ce143cc17a2674e86e3eaf19ab04769e600b880d87b1e3008ed3cc01836a8fa46e31323fd0ff005d23881dcc2f3536dff604769e600c023b4f3005811da79802c08ed3cc019ffbf7fdf4f683cb8faa870b8e2004cd53e93086a76317704f28d99e3654fec6cfc66307c60d68e261b1ad9b174036c38dfa2dbe5e86dfe40c1a7ff9e10fd1dfa6843f477ead2d99c7260e31ddb9527fcbdbeef1e0b4b6929f1851fad3f9d00a7031c01f826614fadd63b5322717f0452c14a4580e2762bc1a001349f8aeed1dcfb5a3d686f0071c26b8071d0cba0c7b34d759049ce2d1ec9068022e408a00076fbbc81148462102e5f503c184980bc46808e2180d25f88080f88439dac77cb30419c10d68313e7026aaf3efa0062c48fd576022b12e77e008bbeea3bc236a41f427820de0b232800466f34e7ffffffff54e30467b0c9bca815b9bafa35c97ef5f46b92fe20381a0b4c41b2b006027311d5b680381eb8ccea0d958030283c0317d36be81d21bc974c42ca16051d69fb433e7096cfbdc5225814822baad61a760beb098006f714898163446937188346bb62c61f8438cf2205e06f274082f03793a0385081ce4b401781bc9d0201ffee7e0e207ffb9f8390aa6de3398e5018f1ab72068651af9ae342182d34405608e8e6902a3eb3a1c6041c0b2f4865018f1ab718aabc9201a00152e9470c04d1766c74e00b98a593c06451a5267000b98a593b8a17c2d04e811134c84ca13d82a222a640975d3ed38017314b2782c688d26e408346bb62c82d7484eb7804d1766c75040975d3ed4002e62964ee1baf555cbc06451a5266e20d1aed8b1843d1602ace005cc52c9e0a09d4a73b814e063803f8389d8af0682f03793a038bc0de4e81007ffb9f8390bc0de4e81007ffb9f8388bc0de4e80e16a89b366705aa26cd99a33e9ca2ef80452c14a4580e2762bc1a002693f15de5e51c645d1b33af86a9c0569515100a1f35499befe41397d29a309554ddbd361f0a60659786451a5267013c86d064a40240aeacfce7a903781fa2eae1a118823861e464daf13090c601318ac04167976ab3d9a107b30480c0c104e5f4a68a1baf555cbc004c666dda6679e325f339833cdffb6674431935fe17947191748359d8c8e198b88642bac01f0a60659810dfd45a3ce02fafb8dfdb70344b725a168595e5478bde6d833580b90f4fc0389aabcfbe8008535f1af01d5f06a22be3f4bce58d008cb003e51ebb795599f00352b422f0e5dfa5debad8d67632386800a0a2fae61876ae2ec8610922aa135023b577b3de00bff605c403e217c6420174c42ca11a2dcf37805825769aba9a09aabcfbe8021c75af9dd81158973bf00563d9302b85e06f274082f03793a0385e06f2740807ffb9f83881ffee7e0e40106fc98ce08da907d09e083782c8ca00119bcd39ffa3f01fffff7f5fd661fffffffe7ffbee7fdd7aa98b4c379b33e1d83801cde1cac0020874a6e53904042008000000000a223f76a90f8044fe1d7df5b260fa84aa03009bbd5e8ce7867c21ef6830a9d8a0d1360073bbd41a1b140d867cfde9f0ccc75000b26cb692008acb7bd031a25b69a04191e289826cb1d0036f3b7e2509b5f00d01bbe3df2980d47d8bb8f00629a2169760069a6cf5c3ffffaf4f25ddf4905d801a5f376951854050002004b92c15ef78296e08b9d585c1173aafd7045ceac17045ceac0b822e755f97045ceac3f9748f99e0ae343025fc691f33c15b48f99e0b4709243f7bbf37250975df21ac19bfed7cce7e66fd4029ae59b952d189a44d3494d126bbf3f64a00983893a99a2ae5e23181eac8eaa9785004171687929ee0dda913d3844fe0b806444fe0b80625fa91b6f14eb5a38bb171517841e54562309528c05a2754ba023f55592283f142615fe06eedfb8300b8c5ab6020b8c5ab605fffffea3a581160175448539aac889c25d070f1a9970495ed716fc180921758ba8522cb028a7f6b30e1ea9c36020a78237e45045f781a320127e82b7e4a158f02ef4405f5724f0b1cef5658933818c94cfb674274e6c82c133f4699e716ddfad21601b309d93ea601b0f7acbc8a00a3e6b2049fa0adf90bc413a9b7e34cf19c8fd86c965457031a9970495ec9a33cfd6f653e466c62c5bf38a4c858532e775aced4cb9dd6b3b2dbbf5a42c286d7814e410542e022f282bcc4a6c501a8bb4a8eb00eedd5dd23127e82b7e40198a26058cd52a937ed704d56a73dee07c5ca084d0dfe565b23f344ad867280c820dcf65c1561453b6c04470c685db111c31a1770564666ca73008289866b0696e2515fc1d21ce1c08d1441c9645316ddfad216056efc25365127e82b7e40127e82b7e38703400e9f262e9f2641300ce818c0856f744bd5470e565f56b80c627a5133a001244d3850df7ab6e50025dca950f385cf2bcbbff16ddfad215c352cc313bf0abd691f398127e82b7e3230a615089c4b6ebe736012dbaf9cd7d7182a72cdc18ee0f87275429f08c51306804d0b3ec365da3c1330d9eb976240127e82b7e400686c3752c01a1b0dd4c0a246312288316d8a466337e714990ac6df66e003c7e00013d4ed52b880e98c0c5b629199091be154bff031d9407c2c922f6816c316ddfad2160084052d4460afe87759fcad5194aa301417b5fb8c05b77eb4857093f415bf20127e82b7e30ca3c31735c84989129dc487d45079ac33640b0bd428feeece7c00049134e14044258738b039121350973ba65220030bec27d291a001244d3850b08b9ada515d4cc4d746033640b0bd35249c43b42441f3590893001244d384c033a063022ffeffeffffffff77ebce1ffefef7daeeb9037255f161790dc0063d0ee15186df66e003c3f397490de65521081ed101d9f01960245fa7f58ea00cb0bb9a0365e72909659cc342e5739601f3c6b56ff1b7d9b800ee8bb25d0b6ac424c4894ee15484207b4302be1636c4e16f03fa59b034e7ed9894014d6865cf428fa795cab0a158f02ef4402fab92785b7aa57488cc4381a0074f8e4ef84e0c3c329e64c10416f744bd5470d9281ac09e1b7d9b800f0692d34a0978bc682b5494069b371f6d62b54652a8c06d7290f86781a01342cfc0b6efd690b02835ddb9e302e795e5e0000049134e14144b6f0e3665d4cc4d74601409f01e4205b77eb48571a0734606fe1a73f6cc49c16ee504a5a024b3f221b4024fd056fc8049fa0adf8e07bffeffffd3bf8aafb159001373b159001383c42d079f33c42d079f4dc037d10201d125d96a031a828f5382f9253fa39d2df72c8c943d5b106d5718dcbb48bdadf3c1f4373aa124b449be20773cce0e4a9be16049cdbf30db06ef7104f56f20568466eabea9e97ede9c609ceaa38795532d4e081d7472550bc9da5d404d581bbdc413d5205ca1d2f92dea801eafb84fb6b1bb538798fd5f6843a0bfb444ae225822413a86602f6527508933e0ec8407e77cf67be06ef7104f588bf32742e88d853bf32020477d9f045c016110626c7fffffffab9cdda1d125996e19733c9a737687449665b865ccd49abcae299f70f451c3825c4ae8e2e76b008f917d0d093d41968288c03a63c7240e72053423139d42c6fc43440789ffa039c814d093ff55d698e57334cc4a4c5b5a6c447e6651f851ccffbf8e92a5b014edb111f99948014b04e3c2d839cd64f55711f0f1f6f00debeec07283e1bf8955401ba80f10b619fc39df4de0bf9f72f51a69992a6e3e96cd8cb059461b1b415a067e5c93180b702a494a7a84dd4d444e33f873be9c067f0e77d3614733fefe38c206f38976c447e66520272c1e9d690121d174d9405649146be0121d174d93848745d3650090e8ba6ca38616de823e904f72a684361dcafe718904f72a683a1162cfa9e87efa31c03982558b1b2a027af5c688b9e190f00820090e8ba6c9a457ba74eae090e8ba6ca1209ee54d064827b953421209ee54d084827b953418b5a4014208a31f4423a799100ba2f362fb63d2c3807de52e26e8c9f8ab795d81fdbda2d48287fc64222055dcd373680c13ec28e38f1956bf00806be6cfda80019d76236814b04e3c2da368820712e751c3ccd6424a3324fa9837afbb01ca20c28c3582e19fc39df4de5ebb3020092cbde995222800843ce8e62c53e1bc3876d922d5a675b643d325b27e2ade5762fb63d2c3807de52e26e864402e8bcd81fdbda2d48287fc642220f1956bf008157734dcda0304fb0a38e06be6cfda80019d7623684161481a8b926fb275f1012e02666a785454d4cff615153533fd83c2e046271ffdbdcefdede66c99dee277019420141dcf13baa72c1e9d690090e8ba6ca65ebb3020092cbde995220834d8852b68458b3ea7a02558b1b2a078643c020851569b3a5ee090e8ba6c9a7dca3aabbe75b643d3258b48fd93f46090e8ba6ca2e2c3fcd47e27af5c688be0bf9f72f51a69992a6e3e96cd8cb0582d6900508204370390658a31f4423a7b43fb79cfd9cd53f1fd01876d922d5a64827b953421209ee54d0819f9724c601209ee54d08874c67686f87de52e26e8b80f975bcc0a1ff1908883c655afc020cac211d99e0c13ec28e381af9b3f6a020b0a40d4582b8cac3250097013335385454d4cff607ed1e152800f77d9fda6853fff5499af665ec0cc5bd7c89f81a77216d76499af665ebe622c4e573c4d9a2ed94b50205b67a8741b0ee57f38c6c3b95fce2c6c3b95fce3488fb79637b005651ce0d457d52d9a0ac47ab50b45284dec56e51f3123d250448137d2b677a8b09165bcb911e456f094f179af8a74b6d6b831b2e60797f52c66596a6021e80b101967a5a36121de23d560143b46f8f78026c31351b18847b09f48374f1761d2c1c503999fc07e7f3f37f405a450693a7ffffffff5c07c6d66701a7f600e130077b16078204d998281e6150f8ab3ea411bf586353cf15c7570bb83501ca76a210abce7118004fc21c1530ce6ababfffd4032aecfd208ac60de2e828c11497ffa5ba682418c83aa8d8f10f6265aa853ee033bbcc3cd007412714fe143c92afc6e207d9967d4006d193df40c08dcc043941712be74ffc2ebeca7ced226be35c5cc82cb518c85583be1458d5f1c2753dcc461fe4c3f230c27fb0bf94602f49325e85018be7bd50235b71cf4fbca16178dc1189293dad7b00ed5a02a6080317cf7aa040b43ba94e71893289556e0ea07f827de1354b15d0206a4e9a5aeb846fd618d5004105c5ffca1a5800e8dec257cd4fae025b3baec90703981de824811bf58635400e6077a0920ab73fa574709da5cebabc43c65fd472c0d6b6d814803501ca76a1035adb605201664b5532c035b1a2ba428eefd31a9c715fff76e414047b32c17a4ee02d70bd21109861233f03914af905014890faff800374b720b384ed85b53ff0c66e71ac10099aec9f29406cabc9aaa283d813be80e2dd2707a1e5625c68ac6126c80bedb42dd30491ef219bee70bdc289d5483946c425603f59e017ad97d8a117e9f06245249f5b0b23387182ff53088392bfadd740a8ec7bddb82da87da53e035274d2d7581015f863270322d585c10063c04106103c4cd9e8af83052c80c570812d5684c026ebec5cf8038cbb6e49384144a5bcd00eea05333500645ab0b81d8996aa14fb80ceef30f342230488e7e81051296f34020a252de67809c84fc60001d049c53f806d193df40c08dcc043940515f8d74f90d49d34b5d80f16c1c3e5008405ac716052243ebfe008dfac31a9e042ba81842c23fb276ef684f939f07860556817eea20c14b20315c1cac8e239b82082e2ffe60a2bf1ae9f41b2b73c6fac0fe9093f160082b7a462003914af904e11fd93b77b808f66582f5006e96e4168fdffffffffffeffff70cfffdfffffdb739876b57a268276e3dc5ee9b7fd309174ab108c94a6c946dfe58829b77ad413ba3f3e80d204d49e7c1b48370ac823966e7577ee4f20d01c43aa9e17187c2836b27aef2d1b07ff2704437a9e08311fcfc401620123f932bc3177220957c7c798f94580ab96a261fc3052c80c602e40fd02c0c5a4bcd5b4330457ae26902a1ee4deab0f3e7e3565c0217965f8b02843d9957fe6240be113b56203d503185d25c15ab0ce4fc1886d0b44491ce414856d5bc0dc64962964c5f99ca8791c06e96e4163018c520dec02d0e176bc80141e4c8a9de2b8eae17722245c07d112d9dd7648300e95f49b3c55b9fd2ba3043a1d8045c1ad6db0290196829dd61ee63f3729f3033bbcc3cd166abf95ef403a0938a7f052243ebfe0156518b58c04756d8683705f7e40640c05042df6a31044149eca01b464f7d030f3e7e356602cc96aa65802cb743279c11b9808728dffffffffffffffaaaf09151f336b50558148d032036b5347e077a32a1fc6711b30c5b180ac859b86d62025bef05d81ece94899a00a109220f5e10cb87fe60e1ab58b51e172730ff8fbd004d99b25b366690d9ab7b60570dd4fbe60a3a5dcee1806a59032aee1ecd9787f3fffff80016657906cba0caf20d973e04a797abe951ecbd5f4a8fb977f3ed574a06fe7daae981d028079338110ee9379613fe8cdcade0046d2b451c304c1d9cff87575c228bf0eed1b34bc4186c2eb6ef00aeb0d741007f8b919a50245133953460e6a16557b0403067ce680a8c126de5606db9be0e1a5d8dd85897c578f0dbf5607575c228c00385f3101540e407ba0fd82fcfd3a04f80aeb0d740f03e2270616005e49ed6a501f87b2151a8022c378366089431ccffa0f6ddf29b3c1e7196536803b5a45e50b004586f06ca101e60f9df8015468fda70021eb67f0b0014de7bba60f38cb29b401d0800a2ca8022c37836512d9047c790049b750b03c357b988d6b08e78af859007641dbef6607d35168d6476bc9d9daf8742480282f01caab5ad5803d05d6feac1fb44b9ab0085770982f807c9a98c82e157fe1cd378491ddffeec83c3c38c8fc0d31c5790543a466f589e400af1df23682094786b3d245133953480e6a16557ac0c89f0755702094786b3e1987719d4ea082bbaef5081cd42caaf58074acd8b76031f2db3154d1893b60f150e4ff2a9f007c56122d0b03f6208cc4e100017bbb14030ff949f303ce32ca6d00af9669725e0382c6ef68c1180265092059a4002c670bf351b50780456ec202d49d6ebbacc58973f42fb5403564d281c802a350311f01706157c2803ce32ca6cf022b761016cf1feb4b59e809f648ba3000e555ad6ab08cbb09c90606199243f5c1e7196536800e555ad6ac03564d281c809cc6c77bbc0ff2519a70022b761016b0886076a1c00f38cb29b3c08add8405b35aba245a860bbd6cab436045eedd7f8212ac0d13398032c5e6c6403e179aeeca039556b5ab00834eac3ed8032c5e6c630a8c03eccd8085b8dcb02c072aad6b5581648a0ff5e0744057f6a209294856b241d1015fda90139633f43f1d2337ac4f23a466f589e8126c50f847002e5eda0e1005cbdb41c200b97b6838bffffffffffffd9bf9d33ffffef77fffec7198d5c9a6f7fe42891d5d7cec0a316e2128826535363f9c2064b45a163f412249f58276c21cea9e134d44545fc051fec036e3c884de06b086d7dafff56093c4b575ac494aa4472e04378d5e7330546169a66805ecdc2cf427cda0377c5838391dd300096fae2258072c0172054d32c8383dc20ee2e491d9700c63d7b5f01991831176026475b332785d698e5b3b7c304008180197b9688741129f40fe8d9105cbaaf2f1316d012db01975b5b4f7c314ccace5c82da441b0c9000349619e812e9830aeb0011a2088408056d366d111df8ee1bc882ff2e8c89cc999a92c982137b57f648f0a3febfe7d81fc59db451c2f4a6180260099dc55580150107ac568152db5ba0bc2d04e1242685304250bcb051dc83a9ce17b158b6ecc296f4c35320036fb7f7a80b29fe6f84802b07652298576e4ddc74054b6d6e82f00adddbd10e03c3796b0f0018a3aa43f802b776f44300aa945b72600adddbd113ffff7effffffffffae6f2839973537d6c08b13f9505d6779adc5749730929a1b96dc370f3268c0479e0e5ea0108edbf5cf3a970fbac39f57e2e9bc7bab824ac0ac58ea5b9ccf28ee5370d216a923e3bfe89bca0e65cd4df5b022c4fe541759c00079ae82ec82e861003574a247c190fbc60ba0bb20b9acd0e6319f60d834cc84456cc32d56b2c94a05ca5164a502e524875169eab2b97b9bf60018d96b68b18b63c7f4fac47de146e760cad93f5c805d05d905d119bd216fd54c3b398fa0550589bbcd25590474fd1566fba185411bba58a5e5de35c81052c94a05ca5012e86f1ef013315397126c316ffb2638c6f73cac88e93f169b043c4dedea5ff7fffbf4f4d78acc5c7d3c220d06efafc460e3a789505dc5852a7963351eb781ea2f50568b0f3bdf365f3bfcc7fd4c4a82ee2ae94b65ce90635927c2b0e12e79cfb40c4b77641ff65ea399fe60436f2cf20743fe6ee30567133bf25ea399fe58567133bf2159c4cefd7f34d23ad748f589dcf15da4226698dd3ddfc47b97f6f9135863c704fa70831cc0a5dd9d64102bc194476eaf74097793f5fa1a0ba2f2a41e6f102bc194481110297be406c9757a68fc6fe8895b3d18bc2b082d928303abf25c71cefe073953044ee78aed20f9135863c708ef952cb5003f8c084626052eeceb206eaf74097704440a5ef900e5825a79405394c76d6c02944baf66098b20dc0bc068d0c33c8326438f2a7860574e61e34b9e4019f7e3ef8a0a0a7042f95a0280056c13004305423a8011806c9757a68f0e7fff3aa8eb547e4f56d7765410634d57a65bcf0443900cc28eb547e4f56d7765410634d57a65cf3e0d1bf502fe3585058dbb9523ceca9301588fc0ce0907c66360ad64d66ca3806ef87b93891aaaa70c6e0181b8dce7ac8a4a185234036ff2060cfffd54f76c22ff1fac1fd7af18093fb8c06525b4b6e97e8a78b64f580437e94622f20a15b1eaff45fecd339332e13eb5fd5bbb4b55f1f1cf4b6205da
def blockCodesOffsets : Nat := 0x3b24cec933b1caebfe7ae20eb157a079e71cf9c73e6fbb9a6de627f94e7e539f9465e4eef9283e4a0f920be482f920be482f920be482f920be44e78dc4e26e78641ddba776e9ddba77644dd30f73f2dce9b73a6dcc2372b0dc9677259dc8b3722cdc8b3722cdc8b3722cdc8b3718adbca76bacda39b5baad6eab5baad6eab5baad6eab5baad6eab5baad6eab5baad6eab5baad6eab5baad6eab5baad6eab5baad6ca359c7d5faf56b7d3ecb4fb2d3ecb4fb2d3ecb4fb2d3ecb4fb2d3ecb4fb2d3ecb4fb2d3ecb4fb2d3ecb4fb2d3ecb4fb2d3ecb4edad33b749aed22433d1ece8d33a34ce61b3864cd8133220cc8833173cc29b2f31cbc1f2e8ccba332e61cb9872e61cb9872e61cb9872b68caa43281cc559b0ccdc33370ccdc2be7095dc1137044dc0ec302b6c04fb013ec030700c1c030700c1c030700c1c030700c1bf532fd4cbe6fae2ccb62bed8afb62bed7d0b5f42d530b54c2d530b54c2d530b54c2d530b54c2d530b54c2d530b54c2d530b54c2d298b4a62d023b060ab985ae616b985ae616b985ae616b985ae616b985ae616b985ae616b985ae616b985ae616b985ae616b985ad7f6b516ac5769e8ca54d69535a54d69337a49fe8f68a3da28f68a39b68d94a36528d94a35968d65a343e8d0fa343e8d0fa343e8d0fa26e289b89f3e278819e20678819e206761d9c8d272349c8d272349c2a670a99c2a670289c0a270289c0a270289c0a270289c0a26ce49b392574f93baa4eea93baa4eea9339a4a5f9297e4a5f9297e4a5f9297e4a5f9297e4a5f9297e4a5f9297e4a5f9297e4a5f9220248808e7ee34158d05634158d05634158d05634158d05634158d05634158d05634158d05634158d05634158d05634158d05630728c1ca17cf839460e51839460e51839460e51839460e51839460e51839460e51839460e51839460e51839460e51839460e5182b6e0adb7d925eeda7bb69eeda7bb69eeda7bb69eeda7bb69eeda7bb69eeda7bb69eeda7bb69eeda7bb69eeda7bb69eeda7bb69ebc37af0dd52f72e39cb8e72e39cb8e72e39cb8e72e39cb8e72e39cb8e72e39cb8e72e39cb8e72e39cb8e72e39cb8e72e39cb8e729bdca6f6ea75b2f26cbc9b2f26cbc9b2f26cbc9b2f26cbc9b2f26cbc9b2f26cbc9b2f26cbc9b2f26cbc9b2f26cbc9b2f26cbc9b1076c41da34b676d19db4676d19db4676d19db4676d19db4676d19db4676d19db4676d19db4676d19db4676d19db4676d19db4671499c5264c358e74639d18e74639d18e74639d18e74639d18e74639d18e74639d18e74639d18e74639d18e74639d18e74639d18abc62af174265aaf96abe5aaf96abe5aaf96abe5aaf96abe5aaf96abe5aaf96abe5aaf96abe5aaf96abe5aaf96abe5aaf96abe59e9567a555da54f7753ddd4f7753ddd4f7753ddd4f7753ddd4f7753ddd4f7753ddd4f7753ddd4f7753ddd4f7753ddd4f7753ddd4de25378941004efe93bfa4efe93bfa4efe93bfa4efe93bfa4efe93bfa4efe93bfa4efe93bfa4efe93bfa4efe93bfa4efe93bfa4e9e13a784a2e521674859d21674859d21674859d21674859d21674859d21674859d21674859d21674859d21674859d21674859d1fd447f511855457b515ed457b515ed457b515ed457b515ed457b515ed457b515ed457b515ed457b515ed457b515ed457b515ed45185146142ba508024200908024200908024200908024200908024200908024200908024200908024200908024200908024200903c840f20f02339f48e7d239f48e7d239f48e7d239f48e7d239f48e7d239f48e7d239f48e7d239f48e7d239f48e7d239f48e7d238db4e36d33b8ccd5533554cd5533554ca283157cc55f3157cc55f30e98c3a630e98c35330d4cc30130c04c30130c04c30130c04bdff2ef94a74e29998a66629998a62d28c48a27d289f4a24e28598a0c628318a0c628318a09b2826ca09b2826ca09b2826ca09b2826c9cbe22274801e20078801e200787f181e71079c41e5b879161dd9477651dc4077101dc4077101dc4077101dc4077101dc4077101dc4068021835c60d71835c60d71835c5b5316d4c5b5316d4c5b5316d4c5b5316d4c5b5316d4c5b5316d4c5b5316d4c5b5316d4c5b53114e43ac80eb203ac80eb203ac80de3c378f0de3c378f0dcc037300dcc037300dcc036de0db7836de0db7836de0db7836de0db78211b05868161a0567813d804d380e5f0397c0de00342c0c8b0322c0c8b0322c0c8b0322c0c8b0322c0c8b0322c0c8b0322c0c8b0322c0c8b0322c0c8b02c9408e00133804ce0114403ab0073401a30049000a3001dc0021000840000
def blockCodesAt (i : Nat) : Nat :=
 if i<736 then
  let a := (blockCodesOffsets >>> (18*i)) % 262144
  let b := (blockCodesOffsets >>> (18*(i+1))) % 262144
  (blockCodesBase >>> a) % 2^(b-a)
 else 0
def blockCoordsBase : Nat := 0x1fcefe57f23f8ffc77f1bf4dfa5fd27e5bf2cf963ca7e51f27f8efc75e33f1978bfc5de2df15f88fc3fe1df563a75d32e9774afa47d1fe8ef473a37c9be4bf24f8b7c59e2c714f8a3c4fe1df0eb867c32e17f0bb85bc2be11f07f83be0dec6f617b0ad4dea4f525a7bd3d69cf4e3a70d35e9ab4b7a3bd1ce8df457a2ad13e89b447a1fd0ef3b9900c706373125872c3861bb0c585ec2e616f077839c1be0af055827c13609704781fc0ee072c295f4af25772a31514a845412a014fca7c53d29d14e4a705372935496a4a524a91d48ca3d51e28ed474a3951c28dd46ca35519a8c9462a2f51728b7457a2ad152877439a1c50de86b434a15d0aa84f426a12d09284741fa0ed0728373fb9fccfde7d73ea9f3cf9a7cb3e39efcf767b931b985cc2a613303980cc025f72f997c4bde5d72ea974cba25cf2e6972cb8e5c32e096fcb765b929b949ca4a4f727a93cc9de4e7272938c9c24df26e935c9aa4cf266932c98e4c525f92f49764b925b91dc8e646f22b915489e44d225911c87e43b3e117d8bd65e32f115e8ab64011fb0fac7ce3e61cc0e247103851bd0de06ec3721b58da86ce3661b28d906c63621ad8d5c6a634b1a18d0867633719b0ccc66430c14c0a404f427613a09c84dc25b12989484a224f11d88dc46c23311908c445e22e11688ac44622210f887710d084841c20c88283d41e80f307683b21d60ea87503a41ce0e643321950c9063831818b0c505a82d01660ad05642ac1550aa054829c14c84ec18e0bf05d82a414a0a3050827413608a041020410007e03e01ec0d406603281880c206002f01740b805b02d01480a204e0266049022810c08502080e407003501980ca028012808c04402100c806002e015009804a011804001c00d802000c00580120030016000
def blockCoordsOffsets : Nat := 0xa26d1328152f88b8c0ad0ca50a284935086e34c0d586a82ea12604b02200c0038015003c01c000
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

def blockStart (g : ℕ) : ℕ := (#[0, 34, 68, 102, 136, 170, 204, 238, 255, 257, 259, 261, 263, 265, 267, 269, 270, 271, 272, 273, 274, 275, 283, 299, 343, 345, 354, 376, 394, 395, 396, 400, 408] : Array ℕ)[g]?.getD 408

def blockRows (g : ℕ) : List (ℤ × Row) :=
  (Data.cert.extract (blockStart g) (blockStart (g+1))).toList

end Sparse128

namespace Sparse128
def rowMaskTab : Nat := 0x7ef740fdee81fbc003f78007ef000fde001fbc003e7ba07cf740f9c801f30003e00007c0000f80001f00003b7ba076f740edee81dbdd03b7ba076f740e10001c2000384000708000e1000152d442a520054a400a9480150c401e76403c00006c0000d0100173ba02e77405cee80b9dd0173ba02e77405cee80b9dd0173ba02e77405ca400b94801729002e52005ca400b94001728002e50005ca000b94001728002e50005ca000b94001728002e50005ca000b80001700002e00005c0000b80001700002c4000588000b10001620002c4000588000b10001620002c4000588000b10001620002c4000588000b10001620002c4000588000b10001620002c4000588000b10001400002653084ca400994801329002652004ca400994801329002652004c0000980001300002600004c0000980000d01841631202c624058c480b18901631202c624058c480b18901631202c624058c400b18801630002c600058c000b18001630002c600058c000b18001630002c600058c000b18001600002c0000580000b00001600002c0000580000b00001600002c0000580000b00001600002c0000580000b00001600002c0000580000b00001600002c0000580000b00001600002c0000580000b00001600002c0000580000b00001600002c0000580000b00001600002c0000580000b00001600002c000050c480a188414310828620050c400a188014310028620050c400a188014310028620050c400a1880143100286200508000a1000142000284000508000a1000142000284000508000a1000142000284000508000a1000142000284000508000a1000142000284000508000a1000142000284000508000a1000142000284000508000a1000142000284000500000a000014000028000050000081080100000200000380000700000e00001c0000319040608800c0200180000300000600000c0000180000300000600000c00000c6e8018dd0031ba00637400c6e80184400308800611000c2200184400308800610000c2000184000308000610000c2000184000308000610000c2000184000308000610000c2000184000308000610000c2000184000308000610000c2000184000308000610000c2000184000308000610000c2000184000308000610000c2000184000308000610000c2000184000308000610000c2000184000308000610000c2000184000308000610000c2000184000308000610000c2000184000308000610000c2000184000308000610000c2000184000308000610000c2000184000308000601080c0000180000300000600000c0000180000300000600000c0000180000300000600000c0000180000300000600000c0000180000300000600000c0000180000300000600000c0000180000300000410000820001040002000004000008000010000010800021000042000080000100000200000400000390000720000e40000e6000148000290000520000a4000148000280000312000620000c4000188000310000620000c4000188000310000620000c400003a0000740000e80000480000900001200001a00001a00003400001c000030000018000010000020000040000080000100000200000400000800001
def rowMask (j : ℕ) := packedEntry rowMaskTab j 23
end Sparse128

namespace Sparse128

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

end Sparse128

namespace Sparse128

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

end Sparse128

namespace Sparse128
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem blocks_supported (g : ℕ) (hg : g<32) : admissible rowMask (blockStart g) (blockRows g) := by
 apply quickAdm_sound
 interval_cases g <;> decide +kernel

lemma rows_filtered (g s : ℕ) (hg : g<32) : inShape s (sourceStates (slimRows rowMask s (blockStart g) (blockRows g))) =
  inShape s (sourceStates (blockRows g)) := inShape_slim rowMask s (blockStart g) _ (blocks_supported g hg)
end Sparse128

namespace Sparse128.Radix
open Sparse128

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

end Sparse128.Radix

namespace Sparse128.Radix
open Sparse128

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

end Sparse128.Radix

namespace Sparse128.Radix
open Sparse128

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

end Sparse128.Radix

namespace Sparse128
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
end Sparse128

namespace Sparse128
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

end Sparse128

namespace Sparse128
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
end Sparse128

namespace Sparse128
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
end Sparse128

namespace Sparse128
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

end Sparse128

namespace Sparse128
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
end Sparse128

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

/-- Three independent color classes of sizes x≥ y≥ z. If each whole class
with fractional fill from either other class costs more than 1/50, and the
total unordered density is at most 1/8, then every color mass is in
(.29,.355) and the unordered density is strictly above .12. -/
theorem three_color_sizes (x y z p q r : ℚ) (hm : x+y+z=1)
    (hy : y≤ x) (hz : z≤ y) (hx : x<1/2)
    (hp : y/50 < p*(1/2-x)) (hq : z/50 < q*(1/2-x))
    (hr : z/50 < r*(1/2-y)) (he : p+q+r≤ 1/8) :
    29/100 < z ∧ x < 71/200 ∧ 3/25 < p+q+r := by
  have ha : 0 < 1/2-x := by linarith
  have hb : 0 < 1/2-y := by linarith
  have hxlo : 1/3 ≤ x := by linarith
  have h1 := mul_lt_mul_of_pos_right (add_lt_add hp hq) hb
  have h2 := mul_lt_mul_of_pos_right hr ha
  have h3 : ((y+z)*(1/2-y)+z*(1/2-x))/50 <
      (p+q+r)*(1/2-x)*(1/2-y) := by linarith only [h1,h2]
  have h4 : 0 ≤ x*z - (1-x)*(1/2-y) := by
    have := mul_nonneg (show 0≤ 1-2*x by linarith) (show 0≤ y-(1-x)/2 by linarith)
    nlinarith only [this, congrArg (fun t : ℚ => x*t) hm]
  have h5 : 0 ≤ (1-2*x)*(x*z-(1-x)*(1/2-y)) :=
    mul_nonneg (by linarith) h4
  have h6 : (1-x)*(1/2-y) ≤ 2*x*((y+z)*(1/2-y)+z*(1/2-x)) := by
    rw [show y+z=1-x by linarith]
    nlinarith only [h5]
  have h7 := mul_lt_mul_of_pos_left h3 (show 0<2*x by linarith)
  have h8 : ((1-x)/50)*(1/2-y) < (2*x*(p+q+r)*(1/2-x))*(1/2-y) := by
    nlinarith only [h6,h7]
  have h9 := (mul_lt_mul_iff_left₀ hb).mp h8
  have h10 := mul_le_mul_of_nonneg_right he (show 0≤ 2*x*(1/2-x) by positivity)
  have hxhi : x < 71/200 := by
    by_contra! h
    have h11 := mul_nonneg (show 0≤ x-71/200 by linarith) (show 0≤ x+71/200-29/50 by linarith)
    nlinarith only [h9,h10,h11]
  refine ⟨by linarith, hxhi, ?_⟩
  by_contra! h
  have uh := mul_le_mul_of_nonneg_right h (show 0≤ 2*x*(1/2-x) by positivity)
  have h12 := mul_nonneg (show 0≤ x-1/3 by linarith) (show 0≤ x-1/4 by linarith)
  nlinarith only [h9,uh,h12]

end SparseHalfGraph

namespace Sparse128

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

end Sparse128

namespace Sparse128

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

end Sparse128

namespace Sparse128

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

end Sparse128

namespace Sparse128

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

end Sparse128

namespace Sparse128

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

end Sparse128

namespace Sparse128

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

end Sparse128

-- Reused finite rational rounding argument from the merged Left to Solve reduction:
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos128.erdos_128.R1.H2.R2.H2.R2.lean
-- The rounding proof is existing project work, not new mathematics in this submission.

namespace Sparse128.Rounding
open Finset SimpleGraph

lemma two_mul_induce_edgeSet_ncard {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ u ∈ S, #(S.filter (G.Adj u)) := by
  classical
  have h1 : (G.induce (S : Set V)).edgeSet.ncard = #(G.induce (S : Set V)).edgeFinset := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_coe_sort S (fun u => #(S.filter (G.Adj u)))]
  apply Finset.sum_congr rfl
  intro u _
  rw [SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ S))]
  congr 1
  ext v
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
    Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_filter]
  constructor
  · rintro ⟨w, hw, hadj, rfl⟩
    exact ⟨hw, hadj⟩
  · rintro ⟨hv, hadj⟩
    exact ⟨v, hv, hadj, rfl⟩

private lemma induce_empty_edgeSet_ncard {V : Type} (G : SimpleGraph V) :
    (G.induce (∅ : Set V)).edgeSet.ncard = 0 := by
  have : (G.induce (∅ : Set V)).edgeSet = ∅ := by
    ext e
    simp only [Set.mem_empty_iff_false, iff_false]
    induction e using Sym2.ind with
    | _ u v => exact u.2.elim
  rw [this, Set.ncard_empty]

lemma ncard_neighborSet_eq_card_filter {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.neighborSet v).ncard = #((Finset.univ : Finset V).filter (G.Adj v)) := by
  have : G.neighborSet v = (((Finset.univ : Finset V).filter (G.Adj v)) : Set V) := by
    ext u; simp [SimpleGraph.mem_neighborSet]
  rw [this, Set.ncard_coe_finset]

lemma two_mul_edgeSet_ncard {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * G.edgeSet.ncard = ∑ v : V, (G.neighborSet v).ncard := by
  classical
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset, ← G.sum_degrees_eq_twice_card_edges]
  apply Finset.sum_congr rfl
  intro v _
  rw [ncard_neighborSet_eq_card_filter, ← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_eq_filter]

private lemma quad_transfer {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℚ) {a b : V} (hab : a ≠ b) (t : ℚ) :
    let xt : V → ℚ := fun v => if v = a then x a + t else if v = b then x b - t else x v
    (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      2 * t * ((∑ v : V, if G.Adj a v then x v else 0) -
               (∑ v : V, if G.Adj b v then x v else 0)) -
      2 * (if G.Adj a b then (1 : ℚ) else 0) * t ^ 2 := by
  intro xt
  let δ : V → ℚ := fun v => if v = a then t else if v = b then -t else 0
  have hxt : ∀ v, xt v = x v + δ v := by
    intro v
    by_cases hva : v = a
    · subst hva; simp [xt, δ]
    · by_cases hvb : v = b
      · subst hvb; simp [xt, δ, hva]; ring
      · simp [xt, δ, hva, hvb]
  have hsplit : (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    by_cases h : G.Adj u v
    · simp only [h, ↓reduceIte, hxt u, hxt v]; ring
    · simp [h]
  have hlin1 : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) =
      t * ((∑ v : V, if G.Adj a v then x v else 0) -
           (∑ v : V, if G.Adj b v then x v else 0)) := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * x v else 0) =
        δ u * (∑ v : V, if G.Adj u v then x v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have hsum : ∑ u : V, δ u * (∑ v : V, if G.Adj u v then x v else 0) =
        ∑ u : V, ((if u = a then t * (∑ v : V, if G.Adj u v then x v else 0) else 0) +
                  (if u = b then (-t) * (∑ v : V, if G.Adj u v then x v else 0) else 0)) := by
      apply Finset.sum_congr rfl; intro u _
      dsimp [δ]
      by_cases hua : u = a
      · subst hua; simp [hab]
      · by_cases hub : u = b
        · subst hub; simp [hua]
        · simp [hua, hub]
    rw [hsum, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hlin2 : (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    apply Finset.sum_congr rfl; intro u _
    have hcomm : G.Adj u v ↔ G.Adj v u := G.adj_comm u v
    by_cases h : G.Adj v u
    · simp [h, hcomm.mpr h, mul_comm]
    · simp [h, mt hcomm.mp h]
  have hquad : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) =
      -2 * (if G.Adj a b then (1 : ℚ) else 0) * t ^ 2 := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * δ v else 0) =
        δ u * (∑ v : V, if G.Adj u v then δ v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have houter : ∀ f : V → ℚ, (∑ u : V, δ u * f u) = t * f a - t * f b := by
      intro f
      have : (∑ u : V, δ u * f u) =
          ∑ u : V, ((if u = a then t * f u else 0) + (if u = b then (-t) * f u else 0)) := by
        apply Finset.sum_congr rfl; intro u _
        dsimp [δ]
        by_cases hua : u = a
        · subst hua; simp [hab]
        · by_cases hub : u = b
          · subst hub; simp [hua]
          · simp [hua, hub]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    rw [houter]
    have hfa : (∑ v : V, if G.Adj a v then δ v else 0) = if G.Adj a b then -t else 0 := by
      have : (∑ v : V, if G.Adj a v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj a v then t else 0) else 0) +
                    (if v = b then (if G.Adj a v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl a, zero_add]
    have hfb : (∑ v : V, if G.Adj b v then δ v else 0) = if G.Adj b a then t else 0 := by
      have : (∑ v : V, if G.Adj b v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj b v then t else 0) else 0) +
                    (if v = b then (if G.Adj b v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl b, add_zero]
    rw [hfa, hfb]
    have hcomm : G.Adj b a ↔ G.Adj a b := G.adj_comm b a
    by_cases h : G.Adj a b
    · simp [h, hcomm.mpr h]; ring
    · simp [h, mt hcomm.mp h]
  rw [hsplit, hlin2, hlin1, hquad]
  ring

private lemma fractional_round_exact {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∀ (m : ℕ) (x : V → ℚ),
      #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) ≤ m →
      (∀ v, 0 ≤ x v ∧ x v ≤ 1) →
      (∑ v : V, x v) = (k : ℚ) →
      ∃ S : Finset V, #S = k ∧
        ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℚ) ≤
          ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
  intro m
  induction m with
  | zero =>
    intro x hm hbox hsum
    have hall01 : ∀ v : V, x v = 0 ∨ x v = 1 := by
      intro v
      have hnot : ¬ (0 < x v ∧ x v < 1) := by
        intro hv
        have hmem : v ∈ (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
        have hpos : 0 < #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) :=
          Finset.card_pos.mpr ⟨v, hmem⟩
        omega
      rcases hbox v with ⟨h0, h1⟩
      by_cases hz : x v = 0
      · exact Or.inl hz
      · by_cases ho : x v = 1
        · exact Or.inr ho
        · exact (hnot ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
    let S : Finset V := (Finset.univ : Finset V).filter (fun v => x v = 1)
    have hcard : (#S : ℚ) = (k : ℚ) := by
      rw [← hsum]
      have h1 : (∑ v : V, x v) = ∑ v : V, if x v = 1 then (1 : ℚ) else 0 := by
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
      rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine ⟨S, by exact_mod_cast hcard, ?_⟩
    have heq : ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℚ) =
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      push_cast
      have hL : (∑ u ∈ S, (#(S.filter (G.Adj u)) : ℚ)) =
          ∑ u : V, if x u = 1 then (∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℚ) else 0) else 0) else 0 := by
        rw [← Finset.sum_filter]
        apply Finset.sum_congr rfl; intro u _
        have : (#(S.filter (G.Adj u)) : ℚ) =
            ∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℚ) else 0) else 0 := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum]
          simp only [Nat.cast_one]
          rw [Finset.sum_filter]
          have : ∑ v ∈ S, (if G.Adj u v then (1 : ℚ) else 0) =
              ∑ v : V, if x v = 1 then (if G.Adj u v then (1 : ℚ) else 0) else 0 :=
            Finset.sum_filter _ _
          rw [this]
          apply Finset.sum_congr rfl; intro v _
          split_ifs <;> rfl
        exact this
      rw [hL]
      apply Finset.sum_congr rfl; intro u _
      rcases hall01 u with hu0 | hu1
      · simp [hu0]
      · simp only [hu1, ↓reduceIte, one_mul]
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
    exact le_of_eq heq
  | succ m ih =>
    intro x hm hbox hsum
    let F : Finset V := (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)
    have hFm : #F ≤ m + 1 := hm
    by_cases hF0 : #F = 0
    · exact ih x (show #F ≤ m by omega) hbox hsum
    · have hF2 : 2 ≤ #F := by
        by_contra hlt
        have hF1 : #F = 1 := by omega
        obtain ⟨a, haF⟩ := Finset.card_eq_one.mp hF1
        have hmem_a : a ∈ F := by rw [haF]; exact Finset.mem_singleton_self a
        have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp hmem_a).2
        have hother : ∀ v : V, v ≠ a → x v = 0 ∨ x v = 1 := by
          intro v hva
          have hnot : v ∉ F := by rw [haF]; exact Finset.notMem_singleton.mpr hva
          have hnf : ¬ (0 < x v ∧ x v < 1) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
          rcases hbox v with ⟨h0, h1⟩
          by_cases hz : x v = 0
          · exact Or.inl hz
          · by_cases ho : x v = 1
            · exact Or.inr ho
            · exact (hnf ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
        let S1 : Finset V := ((Finset.univ : Finset V).erase a).filter (fun v => x v = 1)
        have hsum_er : ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (#S1 : ℚ) := by
          have : ∑ v ∈ (Finset.univ : Finset V).erase a, x v =
              ∑ v ∈ (Finset.univ : Finset V).erase a, if x v = 1 then (1 : ℚ) else 0 := by
            apply Finset.sum_congr rfl; intro v hv
            rcases hother v (Finset.ne_of_mem_erase hv) with hv' | hv' <;> simp [hv']
          rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsplit_sum : x a + ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (k : ℚ) := by
          rw [Finset.add_sum_erase _ _ (Finset.mem_univ a), hsum]
        rw [hsum_er] at hsplit_sum
        have hxa_eq : x a = (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℚ) := by push_cast; linarith
        have h1 : (0 : ℤ) < (k : ℤ) - (#S1 : ℤ) := by
          have : (0 : ℚ) < (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℚ) := by linarith [ha_frac.1, hxa_eq]
          exact_mod_cast this
        have h2 : (k : ℤ) - (#S1 : ℤ) < 1 := by
          have : (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℚ) < (1 : ℚ) := by linarith [ha_frac.2, hxa_eq]
          exact_mod_cast this
        omega
      obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < #F)
      have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp haF).2
      have hb_frac : 0 < x b ∧ x b < 1 := (Finset.mem_filter.mp hbF).2
      let d1 : ℚ := min (x a) (1 - x b)
      let d2 : ℚ := min (1 - x a) (x b)
      have hd1_pos : 0 < d1 := lt_min ha_frac.1 (by linarith)
      have hd2_pos : 0 < d2 := lt_min (by linarith) hb_frac.1
      let step : ℚ → (V → ℚ) := fun t v =>
        if v = a then x a + t else if v = b then x b - t else x v
      have hstep_sum : ∀ t : ℚ, ∑ v : V, step t v = (k : ℚ) := by
        intro t
        have hdiff : ∑ v : V, (step t v - x v) = 0 := by
          have : ∑ v : V, (step t v - x v) =
              ∑ v : V, ((if v = a then t else 0) + (if v = b then -t else 0)) := by
            apply Finset.sum_congr rfl; intro v _
            dsimp [step]
            by_cases hva : v = a
            · subst hva; simp [hab]
            · by_cases hvb : v = b
              · subst hvb; simp [hva]
              · simp [hva, hvb]
          rw [this, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
        rw [Finset.sum_sub_distrib] at hdiff; linarith
      have hstep_box : ∀ t : ℚ, -d1 ≤ t → t ≤ d2 → ∀ v, 0 ≤ step t v ∧ step t v ≤ 1 := by
        intro t ht1 ht2 v
        dsimp [step]
        by_cases hva : v = a
        · rw [hva]; simp only [↓reduceIte]
          have h1 : d1 ≤ x a := min_le_left (x a) (1 - x b)
          have h2 : d2 ≤ 1 - x a := min_le_left (1 - x a) (x b)
          constructor <;> linarith
        · by_cases hvb : v = b
          · rw [hvb]; simp only [hab.symm, ↓reduceIte]
            have h1 : d1 ≤ 1 - x b := min_le_right (x a) (1 - x b)
            have h2 : d2 ≤ x b := min_le_right (1 - x a) (x b)
            constructor <;> linarith
          · simp only [hva, hvb, ↓reduceIte]; exact hbox v
      have hcard_drop : ∀ t : ℚ, (t = -d1 ∨ t = d2) →
          #((Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)) ≤ m := by
        intro t ht
        let F' := (Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)
        have hsub : F' ⊆ F := by
          intro v hv
          have hv' := (Finset.mem_filter.mp hv).2
          by_cases hva : v = a
          · subst hva; exact haF
          · by_cases hvb : v = b
            · subst hvb; exact hbF
            · have : step t v = x v := by dsimp [step]; simp [hva, hvb]
              rw [this] at hv'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv'⟩
        have hssub : F' ⊂ F := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨hsub, ?_⟩
          intro heq
          rcases ht with rfl | rfl
          · rcases min_choice (x a) (1 - x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.1
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.2
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
          · rcases min_choice (1 - x a) (x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.2
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.1
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
        have hlt : #F' < #F := Finset.card_lt_card hssub
        exact show #F' ≤ m by omega
      let Q : ℚ → ℚ := fun t => ∑ u : V, ∑ v : V, if G.Adj u v then step t u * step t v else 0
      let L : ℚ := (∑ v : V, if G.Adj a v then x v else 0) -
                   (∑ v : V, if G.Adj b v then x v else 0)
      let c : ℚ := if G.Adj a b then 1 else 0
      have hc0 : 0 ≤ c := by dsimp [c]; split_ifs <;> norm_num
      have hstep0 : ∀ v : V, step 0 v = x v := by
        intro v; dsimp [step]; by_cases hva : v = a
        · subst hva; simp
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      have hQ0_eq : Q 0 = ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
        dsimp [Q]; apply Finset.sum_congr rfl; intro u _
        apply Finset.sum_congr rfl; intro v _; rw [hstep0 u, hstep0 v]
      have hQ1 : Q (-d1) = Q 0 + 2 * (-d1) * L - 2 * c * (-d1) ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab (-d1)
      have hQ2 : Q d2 = Q 0 + 2 * d2 * L - 2 * c * d2 ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab d2
      have hcomb : d2 * Q (-d1) + d1 * Q d2 ≤ (d1 + d2) * Q 0 := by
        rw [hQ1, hQ2]
        have hsq : 0 ≤ 2 * c * d1 * d2 * (d1 + d2) := by positivity
        nlinarith
      by_cases h1 : Q (-d1) ≤ Q 0
      · obtain ⟨S, hSk, hSQ⟩ := ih (step (-d1)) (hcard_drop (-d1) (Or.inl rfl))
          (hstep_box (-d1) (le_refl _) (by linarith)) (hstep_sum (-d1))
        exact ⟨S, hSk, hSQ.trans (h1.trans (le_of_eq hQ0_eq))⟩
      · have h2 : Q d2 ≤ Q 0 := by nlinarith
        obtain ⟨S, hSk, hSQ⟩ := ih (step d2) (hcard_drop d2 (Or.inr rfl))
          (hstep_box d2 (by linarith) (le_refl _)) (hstep_sum d2)
        exact ⟨S, hSk, hSQ.trans (h2.trans (le_of_eq hQ0_eq))⟩

/-- Exact finite-`n` zero-loss rational fractional sparse-half rounding theorem. -/
theorem fractional_sparse_half {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℚ)
    (hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1)
    (hsum : ((Fintype.card V / 2 : ℕ) : ℚ) ≤ ∑ v : V, x v)
    (hedge : 25 * (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) ≤
      (Fintype.card V : ℚ) ^ 2) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  set n := Fintype.card V
  set k := n / 2
  by_cases hk0 : k = 0
  · refine ⟨∅, by simp; omega, ?_⟩
    rw [induce_empty_edgeSet_ncard]; simp
  · have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
    have hS_pos : (0 : ℚ) < ∑ v : V, x v := lt_of_lt_of_le hk_pos hsum
    let c : ℚ := (k : ℚ) / (∑ v : V, x v)
    have hc_pos : 0 < c := div_pos hk_pos hS_pos
    have hc_le1 : c ≤ 1 := (div_le_one hS_pos).mpr hsum
    let y : V → ℚ := fun v => c * x v
    have hy_box : ∀ v, 0 ≤ y v ∧ y v ≤ 1 := by
      intro v; rcases hbox v with ⟨h0, h1⟩
      exact ⟨mul_nonneg hc_pos.le h0, by nlinarith⟩
    have hy_sum : ∑ v : V, y v = (k : ℚ) := by
      dsimp [y, c]; rw [← Finset.mul_sum]; field_simp [hS_pos.ne']
    have hy_edge : (∑ u : V, ∑ v : V, if G.Adj u v then y u * y v else 0) ≤
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      apply Finset.sum_le_sum; intro u _
      apply Finset.sum_le_sum; intro v _
      split_ifs
      · dsimp [y]
        have hu0 := (hbox u).1; have hv0 := (hbox v).1
        have hc2 : c * c ≤ 1 := by nlinarith
        nlinarith [mul_nonneg hu0 hv0]
      · exact le_refl 0
    obtain ⟨S, hSk, hSQ⟩ := fractional_round_exact G k n y
      (Finset.card_le_univ _) hy_box hy_sum
    refine ⟨(S : Set V), by rw [Set.ncard_coe_finset, hSk]; omega, ?_⟩
    have h2 := two_mul_induce_edgeSet_ncard G S
    have h25q : 25 * ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℚ) ≤ (n : ℚ) ^ 2 := by
      linarith [hSQ, hy_edge, hedge]
    have h25n : 25 * (∑ u ∈ S, #(S.filter (G.Adj u))) ≤ n ^ 2 := by exact_mod_cast h25q
    omega

/-- Convenience form of `fractional_sparse_half` with mass `∑ x v ≥ n / 2`. -/
theorem fractional_sparse_half_half {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℚ)
    (hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1)
    (hsum : (Fintype.card V : ℚ) / 2 ≤ ∑ v : V, x v)
    (hedge : 25 * (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) ≤
      (Fintype.card V : ℚ) ^ 2) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  apply fractional_sparse_half G x hbox _ hedge
  have h2k : 2 * (Fintype.card V / 2) ≤ Fintype.card V := Nat.mul_div_le _ 2
  have h2kq : (2 : ℚ) * ((Fintype.card V / 2 : ℕ) : ℚ) ≤ (Fintype.card V : ℚ) := by
    exact_mod_cast h2k
  linarith

end Sparse128.Rounding

namespace Sparse128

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
  exact hn (Rounding.fractional_sparse_half_half G f hf hm' (by linarith))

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
  have eqn := Rounding.two_mul_edgeSet_ncard G
  have braces (u : V) :
      (∑ v : V, if G.Adj u v then (1:ℚ) else 0) = (G.neighborSet u).ncard := by
    rw [Rounding.ncard_neighborSet_eq_card_filter]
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

end Sparse128

namespace Sparse128

open SparseHalfSample SparseHalfGraph Finset

variable {V : Type} [Fintype V]

theorem edgeMass_deg (w : V → ℚ) (color : V → Fin 3) (G : SimpleGraph V) (a b : Fin 3) :
    edgeMass w color G.Adj a b = ∑ v, wc w color b v * cdeg w color G.Adj a v := by
  classical
  unfold edgeMass
  rw [E_pair w (fun u v => χ (color u = a ∧ color v = b ∧ G.Adj v u)), Finset.sum_comm]
  apply Finset.sum_congr rfl; intro v _
  simp only [cdeg, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro u _
  by_cases hu : color u=a <;> by_cases hv : color v=b <;> by_cases he : G.Adj u v <;>
    simp [χ,wc,hu,hv,he,G.adj_comm v u]
  ring

theorem edgeMass_swap (w : V → ℚ) (color : V → Fin 3) (G : SimpleGraph V) (a b : Fin 3) :
    edgeMass w color G.Adj a b = edgeMass w color G.Adj b a := by
  unfold edgeMass
  rw [E_pair w (fun u v => χ (color u=a ∧ color v=b ∧ G.Adj v u)),
    E_pair w (fun u v => χ (color u=b ∧ color v=a ∧ G.Adj v u)),Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  rw [mul_comm (w y) (w x),G.adj_comm x y]
  congr 2
  apply propext; tauto

theorem mass_triple (w : V → ℚ) (hw1 : ∑ v,w v=1) (color : V → Fin 3) (a b c : Fin 3)
    (hab : a≠b) (hcb : c≠b) (hac : a≠c) :
    colorMass w color a+colorMass w color b+colorMass w color c=1 := by
  have hh := total_colorMass w color (Equiv.refl (Fin 3))
  simp only [Equiv.refl_apply, Fin.sum_univ_three,hw1] at hh
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all <;> linarith

theorem edge_triple (w : V → ℚ) (color : V → Fin 3) (G : SimpleGraph V)
    (hc : ∀ u v, G.Adj u v → color u ≠ color v) (a b c : Fin 3)
    (hab : a≠b) (hcb : c≠b) (hac : a≠c) :
    density w G.Adj = 2*(edgeMass w color G.Adj a b + edgeMass w color G.Adj a c +
      edgeMass w color G.Adj b c) := by
  have hh := edgeMass_sum w color G.Adj (Equiv.refl (Fin 3))
  simp only [Equiv.refl_apply,Fin.sum_univ_three,edgeMass_diag w color G.Adj hc,zero_add,add_zero] at hh
  have h10 := edgeMass_swap w color G 1 0
  have h20 := edgeMass_swap w color G 2 0
  have h21 := edgeMass_swap w color G 2 1
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all <;> linarith

theorem ordered_three (m : Fin 3 → ℚ) : ∃ a b c : Fin 3, a≠b ∧ c≠b ∧ a≠c ∧ m b ≤ m a ∧ m c ≤ m b := by
  rcases le_total (m 0) (m 1) with x|x <;> rcases le_total (m 1) (m 2) with y|y <;>
    rcases le_total (m 0) (m 2) with z|z
  all_goals first
    | exact ⟨0,1,2,by decide,by decide,by decide,by linarith,by linarith⟩
    | exact ⟨0,2,1,by decide,by decide,by decide,by linarith,by linarith⟩
    | exact ⟨1,2,0,by decide,by decide,by decide,by linarith,by linarith⟩
    | exact ⟨1,0,2,by decide,by decide,by decide,by linarith,by linarith⟩
    | exact ⟨2,0,1,by decide,by decide,by decide,by linarith,by linarith⟩
    | exact ⟨2,1,0,by decide,by decide,by decide,by linarith,by linarith⟩

theorem colors_from_graph (w : V → ℚ) (hw1 : ∑ v, w v=1)
    (color : V → Fin 3) (G : SimpleGraph V) (hc : ∀ u v, G.Adj u v → color u ≠ color v)
    (hn : ∀ f : V → ℚ, (∀ v, 0 ≤ f v ∧ f v ≤ 1) → 1 ≤ 2*L w f → 1/25 < Q (K w G.Adj) f f)
    (hρ : density w G.Adj ≤ 1/4) :
    (∀ i, 29/100 ≤ colorMass w color i ∧ colorMass w color i ≤ 71/200) ∧ 6/25 ≤ density w G.Adj := by
  let m := colorMass w color
  let p := edgeMass w color G.Adj
  have small (i : Fin 3) : m i<1/2 := by
    by_contra! h
    have mass : 1 ≤ 2*L w (onColor color i 1) := by rw [on_mass_one]; change 1≤ 2*m i; linarith
    have hh := hn (onColor color i 1) (fun v => by by_cases h : color v=i <;> simp [onColor,h]) mass
    rw [same_class_zero w color G.Adj hc] at hh
    norm_num at hh
  obtain ⟨a,b,c,hab,hcb,hac,hba,hcb'⟩ := ordered_three m
  have hsum : m a+m b+m c=1 := mass_triple w hw1 color a b c hab hcb hac
  have hden : density w G.Adj=2*(p a b+p a c+p b c) := edge_triple w color G hc a b c hab hcb hac
  have hp (i j k : Fin 3) (hij : i≠j) (hkj : k≠j) (hik : i≠k) : m j/50 < p i j*(1/2-m i) := by
    have he : m i+m j+m k=1 := mass_triple w hw1 color i j k hij hkj hik
    have hp0 : 0 < m j := by linarith [small i, small k]
    let t := (1/2-m i)/m j
    have ht : 0 ≤ t ∧ t≤ 1 := ⟨div_nonneg (by linarith [small i]) hp0.le,
      (div_le_one hp0).mpr (by linarith [small k])⟩
    have hm : 1≤ 2*(colorMass w color i+∑ v, wc w color j v*t) := by
      rw [← Finset.sum_mul]
      change 1≤ 2*(m i + m j*t)
      dsimp [t]; field_simp [hp0.ne']; linarith
    have h := heavy_bound w color G.Adj (fun _ _ => G.adj_symm) hc hn i j hij (fun _ => t) (fun _ => ht) hm
    simp only [← mul_assoc, ← Finset.sum_mul, ← edgeMass_deg w color G] at h
    change 1/50 < p i j*t at h
    have hh := (lt_div_iff₀ hp0).mp (show (1:ℚ)/50 < p i j*(1/2-m i)/m j by
      rwa [← mul_div_assoc] at h)
    linarith
  obtain ⟨hz,hx,he⟩ := three_color_sizes (m a) (m b) (m c) (p a b) (p a c) (p b c)
    hsum hba hcb' (small a) (hp a b c hab hcb hac) (hp a c b hac hcb.symm hab)
    (hp b c a hcb.symm hac hab.symm) (by linarith)
  refine ⟨?_,by linarith⟩
  intro i
  have hi : i=a ∨ i=b ∨ i=c := by
    exact (by decide : ∀ a b c i : Fin 3, a≠b → c≠b → a≠c → i=a ∨ i=b ∨ i=c) a b c i hab hcb hac
  change 29/100 ≤ m i ∧ m i ≤ 71/200
  rcases hi with rfl|rfl|rfl <;> constructor <;> linarith

end Sparse128

namespace Sparse128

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
  unionBound : ∀ a b, E_vertex w (fun v => χ (G.Adj v a ∨ G.Adj v b)) ≤ 1/2

/-- Reduction to the weighted row-positivity and checked finite certificate. -/
def NumericSound (cert : List (ℤ × Row)) : Prop :=
  ∀ (V : Type) [Fintype V] [Inhabited V] (w : V → ℚ) (color : V → Fin 3) (G : SimpleGraph V),
  (∀ u v z, G.Adj u v → G.Adj u z → G.Adj v z → False) → Context w color G →
    intEval (X w color G.Adj) (capped cert)<0

theorem finish_H2 (cert : List (ℤ × Row)) (hv : NumericSound cert)
    (rows : ∀ (V : Type) [Fintype V] [Inhabited V] (w : V → ℚ) (color : V → Fin 3) (G : SimpleGraph V),
      Context w color G → ∀ r∈cert, 0 ≤ (r.1:ℚ)*termsEval (X w color G.Adj) (terms r.2)) :
    OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1.H2 := by
  intro V _ G hcf hdiv hcolor _ _ hlow _ _ _ _ _ hunion he
  classical
  change Sparse G
  by_contra hn
  let : Inhabited V := ⟨hlow.choose⟩
  have hc4 : 4 ≤ Fintype.card V := Nat.le_of_dvd Fintype.card_pos hdiv
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let color := hcolor.some
  have hproper (u v) (h : G.Adj u v) : color u ≠ color v := color.valid h
  have htri (u v z) (huv : G.Adj u v) (huz : G.Adj u z) (hvz : G.Adj v z) : False :=
    hcf {u,v,z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨huv,huz,hvz⟩)
  have hw (v : V) : 0 ≤ uniformW v := by unfold uniformW; positivity
  have hw1 := uniform_mass (V:=V)
  have hhi : density uniformW G.Adj ≤ 1/4 := by
    rw [uniform_edge_density]
    have hpos : (0:ℚ)<Fintype.card V := by exact_mod_cast Fintype.card_pos
    apply (div_le_iff₀ (sq_pos_of_pos hpos)).mpr
    have hh : 8*(G.edgeSet.ncard : ℚ)<(Fintype.card V:ℚ)^2 := by exact_mod_cast he
    linarith
  have hh := heavy_of_no_sparse G hn
  obtain ⟨hclasses,hlo⟩ := colors_from_graph uniformW hw1 color G hproper hh hhi
  have ctx : Context uniformW color G := ⟨hw,hw1,hproper,htri,hh,hclasses,⟨hlo,hhi⟩,distinct_to_all G hunion⟩
  have neg := hv V uniformW color G htri ctx
  have nn := capped_nonneg (X uniformW color G.Adj) cert (fun t => induced_nonneg _ hw _ _ _ _)
    (rows V uniformW color G ctx)
  exact (not_lt_of_ge nn) neg

end Sparse128

namespace Sparse128

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
/-- All 408 rows, split into the computational blocks used by the witness. -/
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

end Sparse128

namespace Sparse128.Radix
open Sparse128

theorem record_bounded {sid : ℕ} (r : Record) (h : bounded sid r) :
    ∀ q∈recordGhost r, q.1<2^nDigits sid := by
  cases r with
  | failed | zero => simp [recordGhost]
  | datum m k bs => exact ghost_bounded _ _ h

end Sparse128.Radix

namespace Sparse128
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

end Sparse128

namespace Sparse128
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
end Sparse128

namespace Sparse128.Radix
open Sparse128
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

end Sparse128.Radix

namespace Sparse128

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

end Sparse128

namespace Sparse128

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

end Sparse128

namespace Sparse128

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

end Sparse128

namespace Sparse128

def hGuardB : Row → Bool
  | .harmonic r B k T => decide (hChecks r B k T)
  | _ => true

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem hGuards : Data.cert.toList.all (fun s => hGuardB s.2) = true := by decide +kernel

theorem hCertCheck {z : ℤ} {r : Pattern} {B : Fin 3} {k : ℕ} {T : ℚ}
    (h : (z,Row.harmonic r B k T) ∈ Data.cert.toList) : hChecks r B k T := by
  exact of_decide_eq_true (List.all_eq_true.mp hGuards _ h)

end Sparse128

namespace Sparse128

def rootFits (r : Pattern) := decide (r.mask<2^nbits r.colors.length ∧ colorMask r.colors<2^nbits r.colors.length)

def lightChecks (entry : ℤ × Row) : Bool :=
  let z := entry.1
  match entry.2 with
  | .addMarg r => rootFits r
  | .mass r _ _ | .density r _ => decide (0≤ z) && rootFits r
  | .union2 r i j => decide (0≤ z) && rootFits r && decide (i<r.colors.length ∧ j<r.colors.length)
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
    exact mul_nonneg (by exact_mod_cast hh.1.1) (union_valid w ctx.nonneg color G.Adj (fun _ _ => G.adj_symm)
      r hh.1.2.1 hh.1.2.2 ⟨i,hh.2.1⟩ ⟨j,hh.2.2⟩ ctx.unionBound)
  | harmonic r B k T =>
    exact mul_nonneg (by exact_mod_cast (of_decide_eq_true hh : 0≤ z)) (harmonic_valid w ctx.nonneg ctx.massOne
      color G ctx.proper ctx.heavy r B k T (hCertCheck hmem))
  | host r =>
    exact mul_nonneg (by exact_mod_cast (of_decide_eq_true hh : 0≤ z)) (host_pos w ctx.nonneg color G.Adj r)
  | profile r p u =>
    exact mul_nonneg (by exact_mod_cast (of_decide_eq_true hh : 0≤ z)) (profiles _ _ _ _ hmem)
  | square r f u =>
    exact mul_nonneg (by exact_mod_cast (of_decide_eq_true hh : 0≤ z)) (squares _ _ _ _ hmem)

end Sparse128

namespace Sparse128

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

end Sparse128

namespace Sparse128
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

end Sparse128

namespace Sparse128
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

end Sparse128

namespace Sparse128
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

theorem square_valid (w : V → ℚ) (hw : ∀ v, 0≤ w v) (color : V → Fin 3) (adj : V → V → Prop)
    (hs : ∀ a b, adj a b → adj b a)
    (hu : ∀ a b, E_vertex w (fun v=>χ (adj v a ∨ adj v b)) ≤ 1/2)
    (r : Pattern) (flags : List (Pattern × ℚ)) (o : Option (Nat × Nat)) (hf : factorFits r o)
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
  apply mul_nonneg (χ_nonneg _)
  cases o with
  | none => exact zero_le_one
  | some ij =>
    obtain ⟨i,j⟩:=ij
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (hu _ _))

end Sparse128

namespace Sparse128

def guardedSq : Row → Bool
  | .square r f o =>
    let m:=colorMask r.colors
    (match o with | none => true | some (i,j) => decide (i<r.colors.length ∧ j<r.colors.length)) &&
    f.all (fun p=>f.all (fun q=>goodJoint r p.1 q.1 m &&
      decide ((jointFlag r p.1 q.1).mask < 2 ^ nbits (jointFlag r p.1 q.1).colors.length ∧
        m < 2 ^ nbits (jointFlag r p.1 q.1).colors.length)))
  | _ => true

theorem square_of_guard {V : Type} [Inhabited V] [Fintype V] (w : V → ℚ) (hw : ∀ v, 0≤ w v)
    (color : V → Fin 3) (adj : V → V → Prop) (hs : ∀ a b, adj a b → adj b a)
    (hu : ∀ a b, E_vertex w (fun v=>χ (adj v a ∨ adj v b)) ≤ 1/2)
    (r : Pattern) (flags : List (Pattern × ℚ)) (o : Option (Nat × Nat))
    (h : guardedSq (.square r flags o)=true) :
    0 ≤ termsEval (X w color adj) (terms (.square r flags o)) := by
  obtain ⟨hf,hg⟩:=Bool.and_eq_true_iff.mp h
  apply square_valid w hw color adj hs hu r flags o
  · cases o with
    | none => trivial
    | some ij => unfold factorFits; exact of_decide_eq_true hf
  · intro p hp q hq
    have hh := List.all_eq_true.mp (List.all_eq_true.mp hg p hp) q hq
    obtain ⟨ha,hb⟩:=Bool.and_eq_true_iff.mp hh
    refine ⟨ha,?_⟩; unfold jointSmall; exact of_decide_eq_true hb

end Sparse128

namespace Sparse128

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

end Sparse128

namespace Sparse128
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

end Sparse128

namespace Sparse128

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

end Sparse128

namespace Sparse128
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

end Sparse128

namespace Sparse128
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

end Sparse128

namespace Sparse128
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

end Sparse128

namespace Sparse128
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
end Sparse128

namespace Sparse128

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
    OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1.H2 := by
  apply finish_H2 Data.cert.toList numeric
  intro V _ _ w color G ctx
  apply all_rows w color G ctx
  · intro z r tab rad hmem
    exact profile_of_guard w ctx.nonneg ctx.massOne color G ctx.proper ctx.triangle ctx.heavy ctx.densityRange.2
      r tab rad (mem_cert_guard guardedProf Gp z _ hmem)
  · intro z r f u hmem
    exact square_of_guard w ctx.nonneg color G.Adj (fun _ _ => G.adj_symm) ctx.unionBound
      r f u (mem_cert_guard guardedSq Gs z _ hmem)

end Sparse128

namespace Sparse128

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

end Sparse128

namespace Sparse128

end Sparse128

namespace Sparse128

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
    (match o with | none => true | some (i,j) => decide (i<t ∧ j<t)) &&
    decide (r.mask <2^nbits t ∧ colorMask r.colors <2^nbits t) &&
    f.all (fun p=>decide (noLow t p.1.mask ∧ p.1.mask <2^nbits (t+p.1.colors.length)))
  | _ => true

theorem linearSq_sound (r : Row) (h : linearSq r=true) : guardedSq r=true := by
  cases r <;> try rfl
  case square r f o =>
    simp only [linearSq,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
    obtain ⟨⟨hf,hr,hm⟩,hp⟩:=h
    apply Bool.and_eq_true_iff.mpr ⟨hf,List.all_eq_true.mpr ?_⟩
    intro p hp0; apply List.all_eq_true.mpr; intro q hq0
    have hh:=weakSquare r p.1 q.1 _ hr hm (hp _ hp0).1 (hp _ hq0).1 (hp _ hp0).2
    exact Bool.and_eq_true_iff.mpr ⟨hh.1, decide_eq_true hh.2⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem completeSq : (Data.cert.all fun j => linearSq j.2) = true := by decide +kernel

theorem squareGuardAt (i : ℕ) (h : i < Data.cert.size) : guardedSq (Data.cert[i]).2=true := by
  apply linearSq_sound
  exact Array.all_eq_true.mp completeSq i h

end Sparse128

namespace Sparse128

set_option maxRecDepth 10000 in
theorem h2_numeric_profile (numeric : NumericSound Data.cert.toList)
    (Gp : ∀ i : ℕ, i < 408 → guardedProf (Data.cert[i]!).2 = true) :
    OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1.H2 := by
  apply h2_from_numeric numeric _ Gp
  intro i hi
  have hh : i < Data.cert.size := (show Data.cert.size = 408 by decide +kernel) ▸ hi
  simpa only [getElem!_pos Data.cert i hh] using squareGuardAt i hh

end Sparse128

namespace Sparse128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf10 : guardedProf (Data.cert[10]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pblock0 : ((List.range 24).all fun j => guardedProf (Data.cert[0+j]!).2) = true := by 
  apply List.all_eq_true.mpr; intro j hj; have h := List.mem_range.mp hj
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
  · exact newProf10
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
theorem pblock1 : ((List.range 24).all fun j => guardedProf (Data.cert[24+j]!).2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pblock2 : ((List.range 24).all fun j => guardedProf (Data.cert[48+j]!).2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pblock3 : ((List.range 24).all fun j => guardedProf (Data.cert[72+j]!).2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pblock4 : ((List.range 24).all fun j => guardedProf (Data.cert[96+j]!).2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pblock5 : ((List.range 24).all fun j => guardedProf (Data.cert[120+j]!).2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pblock6 : ((List.range 24).all fun j => guardedProf (Data.cert[144+j]!).2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pblock7 : ((List.range 24).all fun j => guardedProf (Data.cert[168+j]!).2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pblock8 : ((List.range 24).all fun j => guardedProf (Data.cert[192+j]!).2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pblock9 : ((List.range 24).all fun j => guardedProf (Data.cert[216+j]!).2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf254 : guardedProf (Data.cert[254]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf255 : guardedProf (Data.cert[255]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf256 : guardedProf (Data.cert[256]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf257 : guardedProf (Data.cert[257]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf258 : guardedProf (Data.cert[258]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf259 : guardedProf (Data.cert[259]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf260 : guardedProf (Data.cert[260]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf261 : guardedProf (Data.cert[261]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf262 : guardedProf (Data.cert[262]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf263 : guardedProf (Data.cert[263]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pblock10 : ((List.range 24).all fun j => guardedProf (Data.cert[240+j]!).2) = true := by 
  apply List.all_eq_true.mpr; intro j hj; have h := List.mem_range.mp hj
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
  · exact newProf254
  · exact newProf255
  · exact newProf256
  · exact newProf257
  · exact newProf258
  · exact newProf259
  · exact newProf260
  · exact newProf261
  · exact newProf262
  · exact newProf263
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf264 : guardedProf (Data.cert[264]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf265 : guardedProf (Data.cert[265]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf266 : guardedProf (Data.cert[266]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf267 : guardedProf (Data.cert[267]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf268 : guardedProf (Data.cert[268]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf269 : guardedProf (Data.cert[269]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf270 : guardedProf (Data.cert[270]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf271 : guardedProf (Data.cert[271]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf272 : guardedProf (Data.cert[272]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf273 : guardedProf (Data.cert[273]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf274 : guardedProf (Data.cert[274]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf275 : guardedProf (Data.cert[275]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pblock11 : ((List.range 24).all fun j => guardedProf (Data.cert[264+j]!).2) = true := by 
  apply List.all_eq_true.mpr; intro j hj; have h := List.mem_range.mp hj
  interval_cases j
  · exact newProf264
  · exact newProf265
  · exact newProf266
  · exact newProf267
  · exact newProf268
  · exact newProf269
  · exact newProf270
  · exact newProf271
  · exact newProf272
  · exact newProf273
  · exact newProf274
  · exact newProf275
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
theorem pblock12 : ((List.range 24).all fun j => guardedProf (Data.cert[288+j]!).2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pblock13 : ((List.range 24).all fun j => guardedProf (Data.cert[312+j]!).2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf342 : guardedProf (Data.cert[342]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf343 : guardedProf (Data.cert[343]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf344 : guardedProf (Data.cert[344]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf345 : guardedProf (Data.cert[345]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pblock14 : ((List.range 24).all fun j => guardedProf (Data.cert[336+j]!).2) = true := by 
  apply List.all_eq_true.mpr; intro j hj; have h := List.mem_range.mp hj
  interval_cases j
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact newProf342
  · exact newProf343
  · exact newProf344
  · exact newProf345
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
theorem pblock15 : ((List.range 24).all fun j => guardedProf (Data.cert[360+j]!).2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf394 : guardedProf (Data.cert[394]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf395 : guardedProf (Data.cert[395]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf396 : guardedProf (Data.cert[396]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pblock16 : ((List.range 24).all fun j => guardedProf (Data.cert[384+j]!).2) = true := by 
  apply List.all_eq_true.mpr; intro j hj; have h := List.mem_range.mp hj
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
  · exact newProf394
  · exact newProf395
  · exact newProf396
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
end Sparse128

namespace Sparse128
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem profData_valid (i : Nat) (hi:i<408) : guardedProf (Data.cert[i]!).2=true := by
  have h : ∀ k : Fin 17, ((List.range 24).all fun j => guardedProf (Data.cert[24*k.val+j]!).2)=true := by
    intro k; fin_cases k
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
  have idx : 24*k.val+i%24=i := by dsimp [k]; omega
  simpa only [idx] using hh
end Sparse128

namespace Sparse128.Radix
open Sparse128

def PacketProof := {p : ℕ×ℕ // PieceSound p.1 p.2}

def Covers (l : List PacketProof) := ∀ g : Fin 32, ∀s : Fin 23,
  (filteredBlock g.val s.val).isEmpty=true ∨ (g.val,s.val)∈l.map Subtype.val

theorem exact_H2_of_cover (l : List PacketProof) (h : Covers l) :
    OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1.H2 := by
  apply h2_numeric_profile _ profData_valid
  apply numeric_of_pieces
  intro g hg s hs
  rcases h ⟨g,hg⟩ ⟨s,hs⟩ with hv | hm
  · exact vacuous_piece g s hg hs hv
  · obtain ⟨⟨⟨i,j⟩,hp⟩,_,he⟩:=List.mem_map.mp hm
    change (i,j)=(g,s) at he
    cases he
    exact @hp

end Sparse128.Radix

namespace Sparse128.Radix
open Sparse128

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

end Sparse128.Radix

namespace Sparse128.Radix
open Sparse128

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

end Sparse128.Radix

namespace Sparse128.Radix
open Sparse128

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

end Sparse128.Radix

namespace Sparse128.Radix
open Sparse128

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

end Sparse128.Radix

namespace Sparse128.Radix
open Sparse128
def relocWords : Nat := 0x7800e001a0030005800a001200200038006000a0010001800200020000007800e001a0030005800a001200200038006000a0010001800200020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f801e003a007000d801a0032006000b8016002a0050009801200220040007800e001a0030005800a001200200038006000a0010001800200020000007800e001a0030005800a001200200038006000a0010001800200020000007800e001a0030005800a001200200038006000a0010001800200020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038006000a00100018002000200000038006000a00100018002000200000038006000a00100018002000200000038006000a0010001800200020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b8036006a00d00198032006200c00138026004a009001180220042008000b8016002a00500098012002200400038006000a00100018002000200000038006000a00100018002000200000038006000a00100018002000200000038006000a00100018002000200000038006000a0010001800200020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f003c007400e001b0034006400c0017002c005400a001300240044008000f001c0034006000b001400240040007000c00140020003000400040000007000c00140020003000400040000007000c00140020003000400040000007000c00140020003000400040000007000c00140020003000400040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000998132026204c00918122024204800898112022204400818102020204000198032006200c0011802200420080009801200220040001800200020000001800200020000001800200020000001800200020000001800200020000001800200020000001800200020000001800200020000001800200020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005b00b4016402c005300a40144028004b00940124024004300840104020001b0034006400c001300240044008000b001400240040003000400040000003000400040000003000400040000003000400040000003000400040000003000400040000003000400040000003000400040000003000400040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c00f001d0038006c00d00190030005c00b00150028004c00900110020003c007000d0018002c00500090010001c00300050008000c00100010000000c00100010000000c00100010000000c00100010000000c00100010000000c00100010000000c00100010000000c00100010000000c00100010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049009001040200009001000040000049009001040200009001000040000049009001040200009001000040000049009001040200009001000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005400a00110020001400200010000005400a00110020001400200010000005400a00110020001400200010000005400a00110020001400200010000000400000010000000400000010000000400000010000000400000010000000400000010000000400000010000000400000010000000400000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e00180028004000600080008000000e00180028004000600080008000000e00180028004000600080008000000e00180028004000600080008000000200000008000000200000008000000200000008000000200000008000000200000008000000200000008000000200000008000000200000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000100000004000000100000004000000100000004000000100000004000000100000004000000100000004000000100000004000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000020000000800000020000000800000020000000800000020000000800000020000000800000020000000800000020000000800000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000008000000200000008000000200000008000000200000008000000200000008000000200000008000000200000008000000200000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
end Sparse128.Radix

namespace Sparse128.Radix
open Sparse128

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

end Sparse128.Radix

namespace Sparse128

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

end Sparse128

namespace Sparse128.Radix
open Sparse128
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

end Sparse128.Radix

namespace Sparse128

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

end Sparse128

namespace Sparse128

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

end Sparse128

namespace Sparse128.Radix
open Sparse128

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

end Sparse128.Radix

namespace Sparse128.Radix
open Sparse128

end Sparse128.Radix

namespace Sparse128.Radix
open Sparse128

abbrev Tile := ℕ × List ℕ

def factor (t : Tile) : ℤ := shiftProd 1 t.2 <<< (64*t.1)

end Sparse128.Radix

namespace Sparse128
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
end Sparse128

namespace Sparse128.Radix
open Sparse128

def rec2 (C : List (ℤ × Row)) (s : ℕ) : List Record :=
 (C.flatMap fun p=>fastEmit2 (emitRecord s) (10*p.1) p.2).filterMap id

theorem rec2_eq (C : List (ℤ × Row)) (s : ℕ) : rec2 C s = rawRecords C s := by
  simp only [rec2,fastEmit2_eq,←fastRecords_eq,fastRecords]

end Sparse128.Radix

namespace Sparse128.Radix
open Sparse128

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

end Sparse128.Radix

namespace Sparse128
def hopWords : Nat := 0x41326223534363144434542444344400312242133323330021122200110000004434542444344414342434142414143131516444544464344434542444144422422254325444542444344414243434425142425261526442544454144434541333236413443444133424342434242433414351333343543341245434442444233332422333234423233244233434343351425233433333335142523343334400211254004434440034243414241414213131412131216421213144243414341222223212122254122212341224242422413242224132422231222222312234001100001323134400110034002414141131113123332333112111211111112400002222131323230000121200000014003122421333233300211222001100000809080a0809080b0809080a0809081409090a0a09090b0b09090a0a09091444080a080a080b080b080a080a082408340a0a0a0a0b0b0b0b0a0a0a0a144434540809080b0809080b080908340809082409090b0b09090b0b0909245409092444080b080b080b080b08230844083408340b0b0b0b0b0b0b0b33514252334333440809080a080908440809080a0809081409090a0a0909216409090a0a09091434080a080a08120854080a080a082408240a0a0a0a224132420a0a0a0a22312234080908000809084408090834080908140909113109092333090911210909112408000822081308230800081208000814003122421333233300211222001100000044345424443444143424341424141431315164445444643444345424441444224222543254445424443444142434344251424252615264425444541444345413332364134434441334243424342424334143513333435433412454344424442333324223332344232332442334343433514252334333333351425233433344002112540044344400342434142414142131314121312164212131442434143412222232121222541222123412242424224132422241324222312222223122340011000013231344001100340024141411311131233323331121112111111124000022221313232300001212000000140031224213332333002112220011000000433343233323233455546343533353244445533443434334544444445444531434245335433333244434443434344314243434242424331444344424342424214543533343234335354565355523433155556531434353445555654465446324452453455533433445345545553453141434532443243334344454344424441233354323333333226545552253334325352555252545333445455534545553121235433543453324442463343433432424354535244543243424442434343422433333334333433145455531553353223535452243454322453535224535552243333322433343314531553455315322223545242245433444344534443444002313432533232311551163354523330000455325333523345444442553435315251515154535232435244435454543141425342535353314241444143424241133233323232333213521453545234311331153232323332135446521452343112511332535353311351135252525451111141125353533243424342435243400132323131313230000234313331323121225352513353312342555121235330000152315252523002400001545252300002525151515351414242414142524003323331323131321213143233313331222123312232323223122352231223300110033002313131121112111251123000012120000151300211222001100000809080908090809080a080b080a080b0809080908090809080a080c080a080d0809080908090809080a080b080a080b0809080908090809080a080c080a08000a0a0b0b0a0a0b0b0a0a0b0b0a0a0b0b0a0a0c0c0a0a0d0d0a0a0c0c0a0a0d0d0a0a0b0b0a0a0b0b0a0a0b0b0a0a0b0b0a0a0c0c0a0a21330a0a0c0c0a0a21210809080908090809080c080c080d080d0809080908090809080c080c080d080d0809080908090809080c080c081208230809080908090809080c080c081208120c0c0c0c0d0d0d0d0c0c0c0c0d0d0d0d0c0c0c0c0d0d0d0d0c0c0c0c0d0d0d0d0c0c0c0c224333330c0c0c0c313131430c0c0c0c222222330c0c0c0c223122220809080908090809080a080b080a080b0809080908090809080a0800080a08130809080908090809080a080b080a080b0809080908090809080a0800080a08000a0a0b0b0a0a0b0b0a0a0b0b0a0a0b0b0a0a11330a0a23230a0a21210a0a23330a0a0b0b0a0a0b0b0a0a0b0b0a0a0b0b0a0a11110a0a11230a0a11210a0a1111080908090809080908000823081308130809080908090809081208120812082308090809080908090800080008000813080908090809080908000812080008000033233313231313212131432333133312221233122323232231222222312233001100330023131311211121111111230000121200000013002112220011000009090909090909090b0b0b0b0b0b0b0b09090909090909090d0d0d0d0d0d0d0d09090909090909090b0b0b0b0b0b0b0b090909090909090913332333132313130b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b3333434333333333333343433333333309090909090909090d0d0d0d0d0d0d0d09090909090909090d0d0d0d0d0d0d0d09090909090909092333233323232323090909090909090923332333232323230d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d334333333343333343433343434333433343333333433333334333333343333309090909090909090b0b0b0b0b0b0b0b0909090909090909132313131323131309090909090909090b0b0b0b0b0b0b0b090909090909090913231313132313130b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b233323332323232333333333233323330b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b233323332323232323332333232323230909090909090909131323231313131309090909090909092323232313132323090909090909090913132323131313130909090909090909131323231313131313332333132313133333334323331333234323331323232333433333133323331333233313231313233323432323132313332333132313131333233313231313080a080c080a0800080a080c080a0821080a080c080a0812080a080c080a0822080a080c080a0800080a080c080a0811080a080c080a0800080a080c080a08000a0a0c0c0a0a21210a0a0c0c0a0a21210a0a0c0c0a0a31310a0a0c0c0a0a31310a0a0c0c0a0a21210a0a0c0c0a0a21210a0a0c0c0a0a21210a0a0c0c0a0a2121080c080c08120812080c080c08220822080c080c08120812080c080c08220822080c080c08120812080c080c08120812080c080c08120812080c080c081208120c0c0c0c223122220c0c0c0c313131310c0c0c0c222222220c0c0c0c223122220c0c0c0c223122220c0c0c0c313131310c0c0c0c222222220c0c0c0c22312222080a0800080a0800080a0811080a0811080a0800080a0800080a0800080a0800080a0800080a0800080a0811080a0811080a0800080a0800080a0800080a08000a0a11210a0a11110a0a21210a0a21210a0a11210a0a11110a0a21210a0a21210a0a11110a0a11110a0a11210a0a11110a0a11110a0a11110a0a11210a0a111108000812080008000800081208000800081208120812081208120812081208120800080008000800080008000800080008000812080008000800081208000800002112220011000021213131212121211222122212121212223122222231222200110000001100001121112111111111000012120000000000211222001100000033233313231313212131432333133312221233122323232231222222312233001100330023131311211121111111230000121200000013002112220011000021334343333333332121314321332133314331433133434331313131313131432133214321333333212121212121213321333143213321332121313121212121123323332323232322223333223323331222123312122323222222222222223312122333122323231222233312122323121212121212122312221222121212122243333333433333313131433143334322222233224333332231222222312233224333332243333331313143313131432222223322222233223122222231222200231313132313131111112323231323000000131323131300110000132313130011000000231313111111111111112300000000000000130011000000110000113323332323232321212133233323331133113323232323212121212133233311111133112323231121112111111123111111111123112311211121111111110013232313131313000023231313131312121223121323231212121212122323000000230013131300000000000013130000121200000013000012120000000000332333132313132121314323331333122212331223232322312222223122330011003300231313112111211111112300001212000000130021122200110000080a080a080c080e080a080a080c0815090b090b090c090e090b090b090c0935080a080a080d080f080a080a080d0825090b090b090d090f090b090b090d0925090a090a090d090e090a090a090d0946090b090b090d090e090b090b090d0945090a090a090d090f090a090a090d0935090b090b090d090f090b090b090d0935080b080b080c080f080b080b080c0836090b090b090c090f090b090b090c0935080b080b080d080f080b080b080d0825090b090b090d090f090b090b090d0925090b090b090d090f090b090b090d0936090b090b090d090f090b090b090d0946090b090b090d090f090b090b090d0936090b090b090d090f090b090b090d0913080a080a080c080e080a080a080c08250c0c0e0e0c0c0e0e0c0c15450c0c3525080a080a080d080f080a080a080d08250d0d0f0f0d0d0f0f0d0d25350d0d25350a0a0a0a0d0d0e0e0a0a0a0a0d0d15350d0d0e0e0d0d0e0e0d0d35460d0d45450a0a0a0a0d0d0f0f0a0a0a0a0d0d25350d0d0f0f0d0d0f0f0d0d44350d0d4545080c080f080c080f080c0825080c08250c0c0f0f0c0c0f0f0c0c25550c0c3635080d080f080d080f080d0835080d08250d0d0f0f0d0d0f0f0d0d34550d0d25350d0d0f0f0d0d0f0f0d0d15460d0d36460d0d0f0f0d0d0f0f0d0d23460d0d36350d0d0f0f0d0d0f0f0d0d13460d0d36360d0d0f0f0d0d0f0f0d0d34440d0d3435080a080a080c080e080a080a080c0815090b090b090c090e090b090b090c0915080a080a08250835080a080a08250815090b090b09350945090b090b09350925090a090a090e090e090a090a09250925090b090b090e090e090b090b09350945090a090a09450956090a090a09350935090b090b09340945090b090b09350935080b080b080c0835080b080b080c0815090b090b090c0945090b090b090c0935080b080b08350845080b080b08460825090b090b09240945090b090b09350925090b090b09130956090b090b09460936090b090b09230956090b090b09460946090b090b09130956090b090b09460925090b090b09240934090b090b09240925080a080a080c080e080a080a080c08150c0c0e0e0c0c0e0e0c0c15250c0c1525080a080a08250835080a080a08250815144535353535354525252535253525150a0a0a0a0e0e0e0e0a0a0a0a242515250e0e0e0e0e0e0e0e34452525352515350a0a0a0a243535350a0a0a0a2525152534443445445545553455454535453535080c0814080c0835080c0825080c08150c0c24450c0c35350c0c15250c0c1525081408350825083508250825082508152434244534454555243535453545352513332446232523351313152536251515234533453535353523451525352515251323353513133535252525252525151524443434343434552424244524453535080a080a080c080e080a080a080c08360b0b0b0b0c0c0e0e0b0b0b0b0c0c2545080a080a080f080f080a080a083508350b0b0b0b0f0f0f0f0b0b0b0b263525350a0a0a0a0e0e0e0e0a0a0a0a263626360b0b0b0b0e0e0e0e0b0b0b0b463536560a0a0a0a0f0f0f0f0a0a0a0a364625460b0b0b0b0f0f0f0f0b0b0b0b34352546080b080b080c080f080b080b080c08360b0b0b0b0c0c0f0f0b0b0b0b0c0c3646080b080b080f080f080b080b084608360b0b0b0b0f0f0f0f0b0b0b0b243525250b0b0b0b0f0f0f0f0b0b0b0b364636460b0b0b0b0f0f0f0f0b0b0b0b334636560b0b0b0b0f0f0f0f0b0b0b0b234636460b0b0b0b0f0f0f0f0b0b0b0b23332346080a080a080c080e080a080a080c08350c0c0e0e0c0c0e0e0c0c25360c0c3535080a080a080f080f080a080a082508350f0f0f0f0f0f0f0f44553535453525450a0a0a0a0e0e0e0e0a0a0a0a362526460e0e0e0e0e0e0e0e26362636352526350a0a0a0a0f0f0f0f0a0a0a0a362525460f0f0f0f0f0f0f0f4444444644454545080c080f080c080f080c0836080c08460c0c0f0f0c0c0f0f0c0c25360c0c3635080f080f080f080f08130835082508250f0f0f0f0f0f0f0f34343435453525350f0f0f0f0f0f0f0f33463636464636560f0f0f0f0f0f0f0f33333336333536560f0f0f0f0f0f0f0f23233636234636460f0f0f0f0f0f0f0f3333333344443345080a080a080c080e080a080a080c08250b0b0b0b0c0c0e0e0b0b0b0b0c0c1525080a080a08350846080a080a082508250b0b0b0b344545450b0b0b0b353525350a0a0a0a0e0e0e0e0a0a0a0a263615360b0b0b0b0e0e0e0e0b0b0b0b263515360a0a0a0a253626460a0a0a0a252515250b0b0b0b343434560b0b0b0b34353535080b080b080c0846080b080b080c08360b0b0b0b0c0c12450b0b0b0b0c0c1525080b080b08350846080b080b084608250b0b0b0b242424450b0b0b0b353525250b0b0b0b234636460b0b0b0b364636460b0b0b0b334633460b0b0b0b334636560b0b0b0b232323460b0b0b0b234625460b0b0b0b232323230b0b0b0b34233435080a080a080c080e080a080a080c08250c0c0e0e0c0c0e0e0c0c34250c0c3535080a080a08240835080a080a08250825243424353445354524453535253525250a0a0a0a0e0e0e0e0a0a0a0a242515360e0e0e0e0e0e0e0e34343436343535350a0a0a0a242424460a0a0a0a2425252524342426344524452434353524352525080c0824080c0835080c0825080c08250c0c34450c0c34350c0c34250c0c1535082408350824083508240825082508252434243534452445242435353545352524463636344636562446364624463646333333463445333533333336342515352423243624232446242435252424152534443434444434443444343434443435080a080a080c080e080a080a080c0826090c090e090c090e090c0935090c0935080a080a080d0845080a080a080d0825090d0924090d0945090d0935090d0925090a090a090d090e090a090a090d0926090d090e090d090e090d0946090d0956090a090a090d0956090a090a090d0946090d0934090d0945090d0935090d0935080c0816080c0826080c0816080c0826090c0936090c0945090c0926090c0946080d0826080d0836080d0835080d0836090d0924090d0945090d0935090d0936090d0946090d0936090d0926090d0936090d0923090d0936090d0926090d0946090d0913090d0936090d0926090d0936090d0913090d0923090d0913090d0936080a080a080c080e080a080a080c08250c0c0e0e0c0c0e0e0c0c15450c0c2625080a080a080d0835080a080a080d08250d0d34550d0d45450d0d25350d0d25350a0a0a0a0d0d0e0e0a0a0a0a0d0d26360d0d0e0e0d0d0e0e0d0d15460d0d26250a0a0a0a0d0d11350a0a0a0a0d0d25250d0d44550d0d44450d0d44350d0d2545080c0826080c0835080c0816080c08360c0c16450c0c26350c0c16160c0c2625080d0826080d0835080d0835080d08360d0d34340d0d34550d0d34550d0d36350d0d23560d0d36560d0d26260d0d26460d0d23230d0d23450d0d23260d0d26460d0d13130d0d13360d0d26260d0d26360d0d23340d0d23340d0d23230d0d2335080a080a080c080e080a080a080c0815090c090e090c090e090c0925090c0915080a080a08250835080a080a0836081509240945093509450935093509350925090a090a090e090e090a090a09360926090e090e090e090e0900092509350915090a090a09250956090a090a0936091509340945093409450934093509350935080c0816080c0826080c0825080c0826090c0916090c0945090c0925090c0926082608350826082608160825083608150924092409240945092409450946092509130946093609360926094609360936092309230936093609230926093609460913091309130936091309350936093609130924091309130913092409130925080a080a080c080e080a080a080c08150c0c0e0e0c0c0e0e0c0c24450c0c1525080a080a08140835080a080a08250815142414352435354514252535253525150a0a0a0a0e0e0e0e0a0a0a0a142515150e0e0e0e0e0e0e0e24242425352515250a0a0a0a141414350a0a0a0a2525151514443445243524551414254525352515080c0814080c0835080c0825080c08260c0c24240c0c24450c0c24450c0c2625081408140814083508140835083608151424141424352445141425351635251514241414363636562626264626463636232423242335233523232323362526251313141413131313131325252636151524342424343434342424242424342425080a080a080c080e080a080a080c08260c0c0e0e0c0c0e0e0c0c11360c0c2636080a080a08000846080a080a08360826002212361135114500002535263525250a0a0a0a0e0e0e0e0a0a0a0a263626360e0e0e0e0e0e0e0e22362626363626460a0a0a0a123626360a0a0a0a2636263634362626443626463436263626362636080c0836080c0826080c0816080c08260c0c11460c0c26460c0c16160c0c1636080008360826082608160836082608262434242426262646161616361636262600362626262626361616162616261616233333462336364623462636363626361323233613363646132626362636262613332323232323461313133613362626080a080a080c080e080a080a080c08360c0c0e0e0c0c0e0e0c0c11360c0c2625080a080a08110846080a080a08360836115522554545454511551135453525350a0a0a0a0e0e0e0e0a0a0a0a223626460e0e0e0e0e0e0e0e22222226222526460a0a0a0a223622360a0a0a0a2236264622222236445522452222222644352245080c0811080c0826080c0816080c08360c0c11110c0c11350c0c11160c0c1636081108110826082608110816082608361134113411451145111111112635163511222236112626361136162626261626112222361125113611221126262616361122233611261136131326362626262623333333232323332333233323232336080a080a080c080e080a080a080c08260c0c0e0e0c0c0e0e0c0c00360c0c2626080a080a08000846080a080a08360815001245450000454535353535353525250a0a0a0a0e0e0e0e0a0a0a0a123626360e0e0e0e0e0e0e0e12122626123626360a0a0a0a121212360a0a0a0a1236153612121226121212363412453534122535080c0800080c0826080c0816080c08260c0c00000c0c00260c0c16160c0c1626080008000800082608000825082608260000242400000000000035351626252500121226002626360016162616261616003312262336124600001626163616160012122600001236000015261626162613232323131323231313132313131326080a080a080c080e080a080a080c08000c0c0e0e0c0c0e0e0c0c24340c0c2425080a080a08140824080a080a08140815143424242424244514141435143525250a0a0a0a0e0e0e0e0a0a0a0a122212360e0e0e0e0e0e0e0e22222222343422350a0a0a0a121212120a0a0a0a2412242524342424343424342434242424342425080c0800080c0811080c0800080c08260c0c11240c0c11240c0c11110c0c11250800081408000800080008140800081514241414242424241414141414241415002212121111113600000026002616161122222211111122112211221111112600121212000012120000001200000016002212121124112200001412001100000000312242133323330021122200110000003323331323131321213143233313331222123312232323223122222231223300110033002313131121112111111123000012120000001300211222001100000809080a0809081309090a0a09091333080a080a082308230a0a0a0a2231223308090833080908130909112109091123080008120800081300211222001100000033233313231313212131432333133312221233122323232231222222312233001100330023131311211121111111230000121200000013002112220011000008090809080a080b08090809080a08000a0a0b0b0a0a0b0b0a0a23330a0a23230809080908130823080908090813081313332323232323331313132313231313090909090b0b0b0b09090909122212120b0b0b0b0b0b0b0b22222222333322220909090912121212090909092312231223332323333323332333232323332323080a0800080a0811080a0800080a08000a0a11230a0a11230a0a11110a0a1111080008130800080008000813080008001323131323232323131313131323131300221212111111220000001200110000112222221111112211221122111111110012121200001212000000120000000000221212112311220000131200110000000021122200110000002212121123112200001312001100000809081209091122080008120011000000221212111111220000001200110000000011000008121112001300000000000000
def hopShapes : Nat := 0x1caf00e4700723443118018aad8935102b220150f00a66c0533061d95406c900363c01a1a00d8a202840014180090a20182000408002000000000000
def genWords : Nat := 0x222d688000000000000445911000000000000088b1b20000000000001116348000000000000222c689000000034210445911000000008462088b1b2000000010c481116348000000021900a22c689000032107654445ad100000cea8462088b1b200001d590c48111634800003b229900a22c689000832107654485ad100010cea8462088b1b200021d590c48111634800043b229900a22c68900085274163044d8ec6000a870ec42088b5a200021d884150d1164440003c3229890222c6900008675342014458d121350ec420a8688b22202a5e1914c481116348054c33a9a100a22c689b732a61098544859610632a41096f4c8ab1ab262e951d8c48113634d3b2a5d4c1908222d688ab98675410324458d917512ec8a460288b1a2400000000000110244400000000000022046c80000000000004408d200000000000008811a24000000008c4110236400000000189022046900000000032014408d12000000420a86881222000000114c48110234800000029a100a204689000006210543480911000000c8a62408811a400000194d080510234480002a3b1890224469a0000675410324408d900000ec8a46028811a2400000000000110036400000000000022006900000000000004400d120000000002408801a40000000000805100344800000001890224069a0000000010324400d900000000046028801a240000001040c9200364000000021180a20068900000000000044001200000000000008800224000000000005100044800000000100a400090000000000012450011400000000024089002240000000000011000048000000000002240009
def triWords : Nat := 0x188b18a258848ac222360520b1182569242c250559448b0120d62822b215119602a8831446412b012918501a8028c40192340a5190498c05446418a22129180518800d344055a000e88
end Sparse128

namespace Sparse128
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

end Sparse128

namespace Sparse128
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
end Sparse128

namespace Sparse128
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

end Sparse128

namespace Sparse128.Radix
open Sparse128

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

end Sparse128.Radix

namespace Sparse128.Radix
open Sparse128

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

end Sparse128.Radix

namespace Sparse128
open Radix

end Sparse128

namespace Sparse128.Radix
open Sparse128
end Sparse128.Radix

/- # Exact graph certificate assembly for the existing H2 statement

Each packet is independently derived from the typed rows and compared in the Lean kernel against its signed endpoint. The 12-by-23 cover accounts for every row and every feasible colour multiplicity; empty blocks use the structurally proved zero relation. -/
namespace Sparse128.Radix
open Sparse128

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
  routePiece 0 11 (by decide) (by decide +kernel),
  routePiece 0 12 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack2 : List PacketProof := [
  routePiece 0 13 (by decide) (by decide +kernel),
  routePiece 1 7 (by decide) (by decide +kernel),
  routePiece 1 8 (by decide) (by decide +kernel),
  routePiece 1 9 (by decide) (by decide +kernel),
  routePiece 1 11 (by decide) (by decide +kernel),
  routePiece 1 12 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack3 : List PacketProof := [
  routePiece 1 13 (by decide) (by decide +kernel),
  routePiece 1 14 (by decide) (by decide +kernel),
  routePiece 1 16 (by decide) (by decide +kernel),
  routePiece 1 17 (by decide) (by decide +kernel),
  routePiece 2 2 (by decide) (by decide +kernel),
  routePiece 2 7 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack4 : List PacketProof := [
  routePiece 2 11 (by decide) (by decide +kernel),
  routePiece 2 16 (by decide) (by decide +kernel),
  routePiece 2 17 (by decide) (by decide +kernel),
  routePiece 3 11 (by decide) (by decide +kernel),
  routePiece 3 16 (by decide) (by decide +kernel),
  routePiece 3 17 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack5 : List PacketProof := [
  routePiece 4 5 (by decide) (by decide +kernel),
  routePiece 4 7 (by decide) (by decide +kernel),
  routePiece 4 8 (by decide) (by decide +kernel),
  routePiece 4 9 (by decide) (by decide +kernel),
  routePiece 4 11 (by decide) (by decide +kernel),
  routePiece 4 12 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack6 : List PacketProof := [
  routePiece 4 16 (by decide) (by decide +kernel),
  routePiece 4 17 (by decide) (by decide +kernel),
  routePiece 4 18 (by decide) (by decide +kernel),
  routePiece 5 3 (by decide) (by decide +kernel),
  routePiece 5 7 (by decide) (by decide +kernel),
  routePiece 5 8 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack7 : List PacketProof := [
  routePiece 5 9 (by decide) (by decide +kernel),
  routePiece 5 11 (by decide) (by decide +kernel),
  routePiece 5 12 (by decide) (by decide +kernel),
  routePiece 5 13 (by decide) (by decide +kernel),
  routePiece 5 16 (by decide) (by decide +kernel),
  routePiece 5 17 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack8 : List PacketProof := [
  routePiece 5 18 (by decide) (by decide +kernel),
  routePiece 5 19 (by decide) (by decide +kernel),
  routePiece 6 2 (by decide) (by decide +kernel),
  routePiece 6 4 (by decide) (by decide +kernel),
  routePiece 6 7 (by decide) (by decide +kernel),
  routePiece 6 11 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack9 : List PacketProof := [
  routePiece 6 12 (by decide) (by decide +kernel),
  routePiece 6 16 (by decide) (by decide +kernel),
  routePiece 6 17 (by decide) (by decide +kernel),
  routePiece 6 19 (by decide) (by decide +kernel),
  routePiece 7 16 (by decide) (by decide +kernel),
  routePiece 7 17 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack10 : List PacketProof := [
  routePiece 7 19 (by decide) (by decide +kernel),
  routePiece 8 16 (by decide) (by decide +kernel),
  routePiece 8 17 (by decide) (by decide +kernel),
  routePiece 8 19 (by decide) (by decide +kernel),
  routePiece 9 16 (by decide) (by decide +kernel),
  routePiece 9 17 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack11 : List PacketProof := [
  routePiece 9 19 (by decide) (by decide +kernel),
  routePiece 10 16 (by decide) (by decide +kernel),
  routePiece 10 17 (by decide) (by decide +kernel),
  routePiece 10 19 (by decide) (by decide +kernel),
  routePiece 11 16 (by decide) (by decide +kernel),
  routePiece 11 17 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack12 : List PacketProof := [
  routePiece 11 19 (by decide) (by decide +kernel),
  routePiece 12 16 (by decide) (by decide +kernel),
  routePiece 12 17 (by decide) (by decide +kernel),
  routePiece 12 19 (by decide) (by decide +kernel),
  routePiece 13 16 (by decide) (by decide +kernel),
  routePiece 13 17 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack13 : List PacketProof := [
  routePiece 13 19 (by decide) (by decide +kernel),
  routePiece 14 16 (by decide) (by decide +kernel),
  routePiece 14 17 (by decide) (by decide +kernel),
  routePiece 14 19 (by decide) (by decide +kernel),
  routePiece 15 16 (by decide) (by decide +kernel),
  routePiece 15 17 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack14 : List PacketProof := [
  routePiece 15 19 (by decide) (by decide +kernel),
  routePiece 16 16 (by decide) (by decide +kernel),
  routePiece 16 17 (by decide) (by decide +kernel),
  routePiece 16 19 (by decide) (by decide +kernel),
  routePiece 17 16 (by decide) (by decide +kernel),
  routePiece 17 17 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack15 : List PacketProof := [
  routePiece 17 19 (by decide) (by decide +kernel),
  routePiece 18 16 (by decide) (by decide +kernel),
  routePiece 18 17 (by decide) (by decide +kernel),
  routePiece 18 19 (by decide) (by decide +kernel),
  routePiece 19 16 (by decide) (by decide +kernel),
  routePiece 19 17 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack16 : List PacketProof := [
  routePiece 19 19 (by decide) (by decide +kernel),
  routePiece 20 16 (by decide) (by decide +kernel),
  routePiece 20 17 (by decide) (by decide +kernel),
  routePiece 20 19 (by decide) (by decide +kernel),
  routePiece 21 11 (by decide) (by decide +kernel),
  routePiece 21 12 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack17 : List PacketProof := [
  routePiece 21 16 (by decide) (by decide +kernel),
  routePiece 21 17 (by decide) (by decide +kernel),
  routePiece 21 19 (by decide) (by decide +kernel),
  routePiece 22 4 (by decide) (by decide +kernel),
  routePiece 22 7 (by decide) (by decide +kernel),
  routePiece 22 11 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack18 : List PacketProof := [
  routePiece 22 12 (by decide) (by decide +kernel),
  routePiece 22 16 (by decide) (by decide +kernel),
  routePiece 22 17 (by decide) (by decide +kernel),
  routePiece 22 19 (by decide) (by decide +kernel),
  routePiece 23 2 (by decide) (by decide +kernel),
  routePiece 23 4 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack19 : List PacketProof := [
  routePiece 23 7 (by decide) (by decide +kernel),
  routePiece 23 8 (by decide) (by decide +kernel),
  routePiece 23 11 (by decide) (by decide +kernel),
  routePiece 23 12 (by decide) (by decide +kernel),
  routePiece 23 13 (by decide) (by decide +kernel),
  routePiece 23 16 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack20 : List PacketProof := [
  routePiece 23 17 (by decide) (by decide +kernel),
  routePiece 23 18 (by decide) (by decide +kernel),
  routePiece 23 19 (by decide) (by decide +kernel),
  routePiece 23 20 (by decide) (by decide +kernel),
  routePiece 24 16 (by decide) (by decide +kernel),
  routePiece 24 17 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack21 : List PacketProof := [
  routePiece 24 18 (by decide) (by decide +kernel),
  routePiece 24 20 (by decide) (by decide +kernel),
  routePiece 25 11 (by decide) (by decide +kernel),
  routePiece 25 13 (by decide) (by decide +kernel),
  routePiece 25 16 (by decide) (by decide +kernel),
  routePiece 25 17 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack22 : List PacketProof := [
  routePiece 25 18 (by decide) (by decide +kernel),
  routePiece 25 20 (by decide) (by decide +kernel),
  routePiece 26 5 (by decide) (by decide +kernel),
  routePiece 26 7 (by decide) (by decide +kernel),
  routePiece 26 8 (by decide) (by decide +kernel),
  routePiece 26 9 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack23 : List PacketProof := [
  routePiece 26 11 (by decide) (by decide +kernel),
  routePiece 26 12 (by decide) (by decide +kernel),
  routePiece 26 13 (by decide) (by decide +kernel),
  routePiece 26 16 (by decide) (by decide +kernel),
  routePiece 26 17 (by decide) (by decide +kernel),
  routePiece 26 18 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack24 : List PacketProof := [
  routePiece 26 19 (by decide) (by decide +kernel),
  routePiece 26 20 (by decide) (by decide +kernel),
  routePiece 27 3 (by decide) (by decide +kernel),
  routePiece 27 5 (by decide) (by decide +kernel),
  routePiece 27 6 (by decide) (by decide +kernel),
  routePiece 27 7 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack25 : List PacketProof := [
  routePiece 27 8 (by decide) (by decide +kernel),
  routePiece 27 9 (by decide) (by decide +kernel),
  routePiece 27 10 (by decide) (by decide +kernel),
  routePiece 27 11 (by decide) (by decide +kernel),
  routePiece 27 12 (by decide) (by decide +kernel),
  routePiece 27 13 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack26 : List PacketProof := [
  routePiece 27 14 (by decide) (by decide +kernel),
  routePiece 27 16 (by decide) (by decide +kernel),
  routePiece 27 17 (by decide) (by decide +kernel),
  routePiece 27 18 (by decide) (by decide +kernel),
  routePiece 27 19 (by decide) (by decide +kernel),
  routePiece 27 20 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack27 : List PacketProof := [
  routePiece 27 21 (by decide) (by decide +kernel),
  routePiece 28 17 (by decide) (by decide +kernel),
  routePiece 28 18 (by decide) (by decide +kernel),
  routePiece 28 19 (by decide) (by decide +kernel),
  routePiece 28 20 (by decide) (by decide +kernel),
  routePiece 28 21 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack28 : List PacketProof := [
  routePiece 29 17 (by decide) (by decide +kernel),
  routePiece 29 18 (by decide) (by decide +kernel),
  routePiece 29 19 (by decide) (by decide +kernel),
  routePiece 29 20 (by decide) (by decide +kernel),
  routePiece 29 21 (by decide) (by decide +kernel),
  routePiece 30 5 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack29 : List PacketProof := [
  routePiece 30 7 (by decide) (by decide +kernel),
  routePiece 30 8 (by decide) (by decide +kernel),
  routePiece 30 9 (by decide) (by decide +kernel),
  routePiece 30 11 (by decide) (by decide +kernel),
  routePiece 30 12 (by decide) (by decide +kernel),
  routePiece 30 13 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack30 : List PacketProof := [
  routePiece 30 14 (by decide) (by decide +kernel),
  routePiece 30 17 (by decide) (by decide +kernel),
  routePiece 30 18 (by decide) (by decide +kernel),
  routePiece 30 19 (by decide) (by decide +kernel),
  routePiece 30 20 (by decide) (by decide +kernel),
  routePiece 30 21 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack31 : List PacketProof := [
  routePiece 31 5 (by decide) (by decide +kernel),
  routePiece 31 7 (by decide) (by decide +kernel),
  routePiece 31 8 (by decide) (by decide +kernel),
  routePiece 31 9 (by decide) (by decide +kernel),
  routePiece 31 11 (by decide) (by decide +kernel),
  routePiece 31 12 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack32 : List PacketProof := [
  routePiece 31 13 (by decide) (by decide +kernel),
  routePiece 31 14 (by decide) (by decide +kernel),
  routePiece 31 16 (by decide) (by decide +kernel),
  routePiece 31 17 (by decide) (by decide +kernel),
  routePiece 31 18 (by decide) (by decide +kernel),
  routePiece 31 19 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack33 : List PacketProof := [
  routePiece 31 20 (by decide) (by decide +kernel),
  routePiece 31 21 (by decide) (by decide +kernel)]

def allPieces : List PacketProof := pack0 ++ pack1 ++ pack2 ++ pack3 ++ pack4 ++ pack5 ++ pack6 ++ pack7 ++ pack8 ++ pack9 ++ pack10 ++ pack11 ++ pack12 ++ pack13 ++ pack14 ++ pack15 ++ pack16 ++ pack17 ++ pack18 ++ pack19 ++ pack20 ++ pack21 ++ pack22 ++ pack23 ++ pack24 ++ pack25 ++ pack26 ++ pack27 ++ pack28 ++ pack29 ++ pack30 ++ pack31 ++ pack32 ++ pack33

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma pieces_cover : Covers allPieces := by
  intro g; fin_cases g <;> decide +kernel
end Sparse128.Radix

/-- The noncovering-pair H2 case of the Erdős sparse-half reduction. -/
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1.H2 :=
  Sparse128.Radix.exact_H2_of_cover _ Sparse128.Radix.pieces_cover
