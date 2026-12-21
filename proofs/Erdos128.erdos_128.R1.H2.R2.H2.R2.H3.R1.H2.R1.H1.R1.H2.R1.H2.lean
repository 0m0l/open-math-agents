import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.BitIndices
import Mathlib.Tactic
-- Credit: @damred
-- Parent step: @bigdegenenergy (#312638). Independent certificate; #321472 is not a dependency.
-- This formalizes an independent quarter-density three-colour flag certificate.
-- Six-vertex moment machinery is adapted from damred's earlier two-neighbourhood H2 submission.
-- The fractional-rounding lemma comes from the merged ancestor R1.H2.R2.H2.R2; our certificate
-- requires no neighbourhood-union restriction. No claim for unrestricted #128.
namespace Sparse128
theorem kernelTrue (b : Bool) (h : b = true := by
 set_option maxRecDepth 100000 in
 set_option maxHeartbeats 0 in decide +kernel) : b = true := h
structure Pattern where
  colors : List (Fin 3)
  mask : ℕ
  deriving DecidableEq, BEq, Repr, Inhabited
def bitIdx (i j : Nat) := (max i j) * ((max i j) - 1) / 2 + min i j
def edgeBit (i j : Nat) := 2 ^ bitIdx i j
def allIndices (n : Nat) : List Nat := List.range (n*(n-1)/2)
def edgePairs (n : Nat) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun i => (List.range i).map fun j => (i,j)
def colorMask (cl : List (Fin 3)) : Nat :=
  ((edgePairs cl.length).map fun (i,j) => if cl[i]! != cl[j]! then edgeBit i j else 0).sum
def reqAdj (p : Pattern) (i j : Fin p.colors.length) : Prop :=
  i ≠ j ∧ p.mask.testBit (bitIdx i.val j.val) = true
def fBits (p : Pattern) (mask : Nat) : List Nat :=
  (allIndices p.colors.length).filter fun z => mask.testBit z && !(p.mask.testBit z)
def ieFold (X : Pattern → ℚ) (cl : List (Fin 3)) (req : Nat) : List Nat → ℚ
  | [] => X ⟨cl,req⟩
  | z :: zs => ieFold X cl req zs - ieFold X cl (req ||| 2^z) zs
def I (X : Pattern → ℚ) (p : Pattern) (mask : Nat) : ℚ := ieFold X p.colors p.mask (fBits p mask)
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
    let mask := dropBit (colorMask p.colors) (bitIdx (t+1) t)
    let w : ℚ := -4*(4/25)*u.val*v.val + ((1/4)-(4/25))/R*(2*u.val-1-R)*(2*v.val-1-R)
    [atom w p mask] ++ (if u.col = v.col then [] else [atom (4*u.val*v.val) {p with mask := k ||| edgeBit (t+1) t} mask])
def tri {α : Type*} : List α → List (Bool × α × α)
 | [] => []
 | p::xs => (false,p,p)::((xs.map (fun q=>(true,p,q)))++tri xs)
theorem mem_tri {α : Type*} {p q : α} {s : Bool} (xs : List α) (h : (s,p,q)∈tri xs) :
    p∈xs ∧ q∈xs := by
 induction xs with
 | nil => simp [tri] at h
 | cons z zs ih =>
   simp only [tri,List.mem_cons,List.mem_append,List.mem_map] at h
   rcases h with h | (⟨a,ha,e⟩ | h)
   · cases h; simp
   · cases e; simp [ha]
   · exact ⟨List.mem_cons_of_mem _ (ih h).1,List.mem_cons_of_mem _ (ih h).2⟩
theorem tri_square {α : Type*} (f : α → ℚ) (xs : List α) :
    ((tri xs).map (fun (b,p,q) => (if b then (2:ℚ) else 1)*f p*f q)).sum =
       ((xs.map f).sum)^2 := by
 induction xs with
 | nil => simp [tri]
 | cons x xs ih =>
   have cross : (xs.map (fun q => (2:ℚ)*f x*f q)).sum = 2*f x*(xs.map f).sum := by
     clear ih
     induction xs with
     | nil => simp
     | cons h t ht => simp only [List.map_cons,List.sum_cons]; rw [ht]; ring
   simp only [tri,List.map_cons,List.map_append,List.map_map,List.sum_cons,
     List.sum_append,Bool.false_eq_true,↓reduceIte,one_mul] at *
   change f x*f x + ((xs.map (fun q => (2:ℚ)*f x*f q)).sum + _) = _
   rw [cross,ih]; ring

def sqTerms (r : Pattern) (flags : List (Pattern × ℚ)) (factor : Option (Nat × Nat)) : List Term :=
  let t := r.colors.length
  let mask := colorMask r.colors
  (tri flags).flatMap fun (b,(p,z),(q,w)) =>
    let z:=if b then 2*z else z
    let extras := p.colors.length
    let code := ((edgePairs (t+q.colors.length)).filter fun (i,j) => q.mask.testBit (bitIdx i j)).foldl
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
def roundedTerms (M : ℤ) (ts : List Term) : IntExpr := ts.flatMap fun t =>
  expandIE t.required.colors t.required.mask ⌈(M : ℚ) * t.coeff⌉ (fBits t.required t.absent)
theorem roundedTerms_bound (X : Pattern → ℚ)
    (hi : ∀ t : Term, 0 ≤ I X t.required t.absent) (M : ℤ) (ts : List Term) :
    (M : ℚ) * termsEval X ts ≤ intEval X (roundedTerms M ts) := by
  induction ts with
  | nil => simp [roundedTerms, termsEval, intEval]
  | cons t ts ih =>
    change (M:ℚ) * (t.coeff * I X t.required t.absent + termsEval X ts) ≤
      intEval X (expandIE t.required.colors t.required.mask ⌈(M:ℚ)*t.coeff⌉
        (fBits t.required t.absent) ++ roundedTerms M ts)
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
def reqEvent (adj : V → V → Prop) (n mask : ℕ) (x : Fin n → V) : Prop :=
  ∀ i j : Fin n, i ≠ j → mask.testBit (bitIdx i.val j.val) = true → adj (x i) (x j)
def bitEvent (adj : V → V → Prop) (n z : ℕ) (x : Fin n → V) : Prop :=
  ∀ i j : Fin n, i ≠ j → z = bitIdx i.val j.val → adj (x i) (x j)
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
inductive CanonHint where
  | unchanged
  | mono (i j : ℕ)
  | triangle (i j k : ℕ)
  | rename (target : Pattern) (positions colors : ℕ)
  deriving Repr, Inhabited
def decodeSwaps (n code : ℕ) : Equiv.Perm (Fin n) :=
  (List.finRange n).foldl (fun u i =>
    let j := (code >>> (3*i.val)) % 8
    if h : j < n then (Equiv.swap i (⟨j,h⟩ : Fin n)).trans u else u)
    (Equiv.refl _)
def monoPass (p : Pattern) (i j : ℕ) : Bool :=
  decide (i < p.colors.length ∧ j < p.colors.length ∧ i ≠ j ∧
    p.mask.testBit (bitIdx i j) = true ∧ p.colors[i]? = p.colors[j]?)
def triPass (p : Pattern) (i j k : ℕ) : Bool :=
  decide (i < p.colors.length ∧ j < p.colors.length ∧ k < p.colors.length ∧
    i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ p.mask.testBit (bitIdx i j) = true ∧
    p.mask.testBit (bitIdx i k) = true ∧ p.mask.testBit (bitIdx j k) = true)
instance reqAdjDec (p : Pattern) (i j : Fin p.colors.length) : Decidable (reqAdj p i j) :=
  inferInstanceAs (Decidable (i ≠ j ∧ p.mask.testBit (bitIdx i.val j.val) = true))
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
def pEnt (tab k width : Nat) : Nat := field tab (k*width) width
def colorTemplate (j : ℕ) : ℕ :=
  let k := pEnt colorKeys j 12
  let v := pEnt colorSkeletons (k >>> 3) 104
  field v 0 23 ||| (pEnt colorSwaps (k%8) 9 <<< 23) ||| (v >>> 23 <<< 32)
def cWord : List (Fin 3) → Nat
  | [] => 0
  | c::cs => 1+c.val+3*cWord cs
def colorList (shape : Nat) : List (Fin 3) :=
  List.replicate (field shape 0 3) 0 ++ List.replicate (field shape 3 3) 1 ++
    List.replicate (field shape 6 3) 2
def spreadMask (dense n gather : Nat) : Nat :=
  (List.range n).foldl (fun u i =>
    if dense.testBit i then u ||| (1 <<< (field gather (4*i) 4)) else u) 0
def decodeDense (idx : Nat) : Pattern :=
  let sid := ((List.range 23).reverse.find? fun i =>
    field (pEnt shapeTemplates i 74) 13 13 ≤ idx).getD 0
  let sh := pEnt shapeTemplates sid 74
  ⟨colorList sh, spreadMask (idx - field sh 13 13) (field sh 9 4) (sh >>> 26)⟩
variable {V : Type} [Fintype V] (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
  (hproper : ∀ u v, adj u v → color u ≠ color v)
  (hfree : ∀ u v z, adj u v → adj u z → adj v z → False)
end Sparse128
namespace Sparse128
abbrev Lin (α : Type) := List (α × ℤ)
def lVal (x : α → ℚ) (e : Lin α) : ℚ := (e.map (fun p => (p.2:ℚ)*x p.1)).sum
@[simp] theorem linVal_nil (x : α → ℚ) : lVal x [] = 0 := rfl
@[simp] theorem linVal_cons (x : α → ℚ) (v : α×ℤ) (e : Lin α) :
    lVal x (v::e) = (v.2:ℚ)*x v.1 + lVal x e := rfl
@[simp] theorem linVal_append (x : α → ℚ) (e q : Lin α) :
    lVal x (e++q) = lVal x e + lVal x q := by simp [lVal]
def joinFirst [DecidableEq α] (v : α×ℤ) : Lin α → Lin α
  | [] => if v.2 = 0 then [] else [v]
  | u::us => if v.1 = u.1 then let k := v.2+u.2
                               if k = 0 then us else (u.1,k)::us
               else if v.2=0 then u::us else v::u::us
theorem linVal_joinFirst [DecidableEq α] (x : α → ℚ) (v : α×ℤ) (e : Lin α) :
    lVal x (joinFirst v e) = (v.2:ℚ)*x v.1 + lVal x e := by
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
end Sparse128
namespace Sparse128.Data
private def colorTable : Array (List (Fin 3)) := #[[0,0,0,1,1,2],[0,0,1,1,2,2],[],[0],[0,0],[0,1],[0,0,0],[0,0,1],[0,1,2],[0,0,0,1],[0,0,1,1],[0,0,1,2],[0,0,0,0,1],[0,0,0,1,1],[0,0,0,1,2],[0,0,1,1,2],[0,0,0,0],[1,2],[0,2],[1,2,2],[1,1,2],[0,2,2],[0,1,1],[0,0,2],[1],[2],[1,1],[2,2],[0,1,2,2],[1,1,2,2],[1,2,2,2]]
private def patternTable : Nat := 0xe801ee001ee000de000bf000bf0003f0001c0380c0280c0180c0080f0000e800ee800ce8006e8002183c018340182c018240181c018140180c018040e8000e000ee000ce000ae0006e0003e0002e000118380183001828018200181801810018080c0340c0300c0240c0200c0140c0100c0040c80c0c8080c8040e00009000c900149001c900249002c2800c280242802c2001418004d800ad800cd800ed8014d8016d801e8800a8800c8800e8801288014880168801a8801c8801e88020880228802488026880288802c880308803288038d000ad000cd000ed0014d0016d001e9002090028900309003828020280282803028038c8002c8004c8006c0002c0004c0006b8006b00034000640005a8003a000698003900018800180000781507800068000783c0781d8781c8781c07815c781547814c7814478140780de780ce780cc780ca780c6780c2780c07805e78056780547804e7804c7804a780467804478042780407801e7800e7800c7800678002702707025070238702187020870200701f8700f8700e8700d8700787007070058700507004870038700187000870000681f8680f8680e8680d86807868070680586805068048680386801868008603c0601c0600c060040600005802c5802658022580205801e5800e5800c5800a5800658002580005001e5000e5000c50006500025000048038480184800848000400034000140000380063800238000300002800128000200001800010000085540851c085140851208510080560800e060000204000d28005b8000f8
private def numQ : Nat := 0x6e97b5360840eb5d15a19cd882741e214ec876506f7de98432ea7242d9710f87c4f482756a4ac2ea430f6545649a718e0ec2786b7566b4c6865542178368712821acbe96b53a56c1889f34a81518b971922ada7bd52aad95de8992a20ad9e8893be3b51181376655427b35084324bf92536e314588bf196695b68ed15606ce785c1622151d8a11a21b5ebb6376a07c599fd402574e786c1d20552aa7902c5a4fba1963abec292937965bc00a6512e6fcc891142a04ca550b3b97741d83a866254778ee9e61141797097924a0d44681a84cf340283618c814f2811114064250c543a7687aa1d6b42e99338936a6d86e8de1240b84ea799640181d03952522a4d2822dc4e87e8fe4db1ba3698e1dad15052090d4eb5d709e13a7e92cbe937c179e70c12da4f878b1a11319434a997a45a4fc89a592f944f47219ab480b32d15acb8029e2041ad5ce9e110cb28253d968c548a8a3d1ac7e88ab0e6127b83511d8b29482387695223988b7e4d31e4568728f48f88312678a2165b1e54aa2c87102284b089c53353521887eb8150ca449f3724824647084d7d41e81c8420522b8511658620e0051394e40692d0ed45a538131e60ba4e518b2101c6c52302678cad4b54b1023494073490a4a9848a194b41a802b424e4859172e9212b965f0421eb2f4bac3d87c6243b0a60ea295af35d02a2743c816054324110ca0423a8380e90de5b85cb552843d86e815724699d51a5752174535123621e86480600423893235932061de817234ef8008ca484fd4252c22c26e47b02900cbf41303905a1620890a23c404790520a23249706910c2e8a92562024085a892144284298a11d40d866d010c2415f11a51628b45936d00c0480887c1131483e8690329162d02129a0082a821124e59210914820b47898a0ccf55eb1c90444c46c9116dc1058f1b63ba058d90d61820f8fa8651847b8f680b28a294a301900add9ba9b91b21542e0913746782d8b516c568ac83506a418180602d20088483e0741581cad109a2e8e502e38a4243a85e164ab41a24a0d2034de9562fc73412829032aa42b041134218b08a52c428862a9a14c008670a22822c43d1514cc084352651dc1c48f0250020981e8717cc0f8ac85624ccd8a3091010094530660540943f0510a43840b0c907c0f50f1b55bc00815a2107e1550f02113c1c4e70b605a408171a17042642483a16a0945906604c1548f036672134cf0dd10ace8ce9a935404403a0210a3a80801801e020430360824f4309a64fc054161f11fc0403e81a0fcb350ca1a0020383103606a0b8148ad0080cdab00d4ba9789504e25213514a2a204404968490a28c91702e02a0e48c88d0a8308258012fa0bcf905522c5d8749e200c354cb19500c014b29660252b408cae00a0380b0150c403c608610020b838a060820301700d0427280b0160ec2b8928494f40341103d142cc89704e07a2e4010010225340a8110840dc450070540f42f11a0360e81c8650320d44d0050f212425052344030092060d20d4668060721493c8052621f81080d0040040aa220c26082e89004c3840c80e04c0140a80e0040482510a1620483e9120444140180d0bc05c788230841581284e2b4e54a296d0d81d40326e4aa1882e80102c368e680607a034209520f20046f00225a0f8250060422484480611c2340902a322004ef001080058fc80441a1040903602a2d80084e0340a40700233a5e46f075004008070ed41c0643283e03402c0a87e0342285287a1aa088211513020580902a5020095e8240e41744486605a3382b0ba4a2558630ca24a00c0080501a004a09150340b40282a1323a46d06a2aa538010063ec068010113244741280d10c1c82680138c120148511c41d80280e0e4015b08e200c554b501a2643b8bd0ae5aa23821a85253368328660380447907a1140241d2013127644284c00010807022
private def denQ : Nat := 0x4040242700c183e5f301cc7f9c7c18c130c400
private def denIDs : Nat := 0x8851456953595455548835488158459858868458895494595558195555865555585359895258454958889888589c8466588655519555549c55a8555545580598885c585544388886658936c55e385524c468595595588666188571155588599555565559559985553568595653555865565952565d84555353559958595586855435655555955885458865355558855558588535964968854755a85851538553559558545a58568547585859555855558969655a54a86c6c9494565558258585995888ef9955a5a557885658884d8435458955385866855995865468885485595951884959935588e84955959856555985556555c558955855a88894555854555499885654481869845668355698545595558464559885955558789886851558683f36555595558ac599694684988855a45445659584545586885585656588585855c4595a4a4993585514554818555b1944638a454555959558855955968584543545955858855aa551515669954552588848a956385595689855538d95553649a34584598685158555a9589525952563c5cc5958466858588449553555548845486965555485556681853555864588386555c55545e51455454c545d895c9558536985564843545555695586552548585854558558a53365566c6555858c955b95581565a54858594585948535558584585444684876555540321
private def rqNum (i : ℕ) : ℤ :=
 let z := pEnt numQ i 11
 if z%2=0 then (z/2:ℕ) else -((z/2:ℕ):ℤ)-1
private def rqDen (i : ℕ) := pEnt denQ (pEnt denIDs i 4) 10 + 1
private def rqGood (i : ℕ) := decide ((rqNum i).natAbs.Coprime (rqDen i))
private def rqTile (g : ℕ) := (List.range 16).all fun k=>rqGood (16*g+k)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rqTiles (t : Fin 64) : rqTile t=true := by fin_cases t <;> decide +kernel
private theorem rqProof (i : ℕ) (h : i<1015) : (rqNum i).natAbs.Coprime (rqDen i) := by
 have hp := List.all_eq_true.mp (rqTiles ⟨i/16,by omega⟩) (i%16) (List.mem_range.mpr (by omega))
 change rqGood (16*(i/16)+i%16)=true at hp
 have e : 16*(i/16)+i%16=i := by omega
 exact of_decide_eq_true (e ▸ hp)
private def rq (i : ℕ) : ℚ := if h:i<1015 then
 ⟨rqNum i,rqDen i,by simp [rqDen],rqProof i h⟩ else 0
private def probeTable : Nat := 0xff257f8ffec4f1b0bfa8200cffe867f31bd58767d27e47bf1316312fc467e01bab06d5256a8ffde4fca4bf71ff289fdaae504bd01ff34ceae4fec1bf587ec408f0787830e6924ac61301b7a5698a5034ffd4372d0ff481ee157aa6fe831f38cf9837100f9301f2852bd59307c0327f22af8d27c47be137c412f815ef47fe033bd13f7c6fbc07dd55c5a7d1927b878d637ed98f6893f23e7419ec86f601f9a03d73e0119f589ca834030f3f2ade93faa93d43daa92d08356a0f8757969f260c86e4ebc1b430767555827bd336870f76c1806afd23ea413de838069c031fe888024c81237aa01e808f3c2e6c661b03e71e58cc79a2fcc49c31ef2c672825bd0de503eac583a22a605e48dde0f6366cc71872899ec37900cf530f624f1cf37219e24b4419a306e18040342281ef18c00624d60c6400f145f8823c30b8902f092f82074755e024ded08066db9120183b6926f486dd3dbd1bde84e8e1b7a07c68b8884332178705df99ef86f7a121331b40c40035f42fa511de05864177664781bdd04160615e18af31dc8bee0476e161c4bdb19ba86f6a108d03da1e0642e8c95bb33d98dec80e0e93b13dd806ebc01287875306b0ceb8cdba43ad1bbca4eb0c15633ab0dd50bea4412a17a804770ce9c374c92f60baa82e952f4867a321428de8924966158189724de8874293a01080a4bc00086973a48321ec88290c939f48061e864973c93733dce92e701736079a31cd0ce642f300b9732288d448266c93963c6198098972a1b38010819e204486739433828de4c2636057c317c860e8067e665449c905e4417209498383f2ae3d271c7b8d31c60c230071692f617c50800c1128977a385b8dde8f376338901c40de1cc70c337a0dc280de85f08307e33c1a4be490062c030bbd25de8947223820bbd289ece6f4674621bd0dde826f407753dc09200c44de0b8039c010a5426f4ab7a49321ede8c4c84b7a19bf86de80006700332019000c68061003022b9edf8c2dc4b7d19be06dec06f4237a0bbd0200d4006955639bc993f486f0377709bb0100d500690033c019800c900630030c0180
private def rt (i : ℕ) : Pattern :=
 let a:=pEnt patternTable i 20
 ⟨colorTable[a >>> 15]?.getD [], a%32768⟩
private def pt (i : ℕ) : Probe :=
 let a:=pEnt probeTable i 17
 ⟨⟨(a%128)%3, Nat.mod_lt _ (by decide)⟩,(a%128)/3,rq (a >>> 7)⟩
private def fs (n a b : Nat) : List (Pattern × ℚ) := (List.range n).map fun j=>(rt (pEnt a j 9),rq (pEnt b j 12))
private def ps (n a : Nat) : List Probe := (List.range n).map fun j=>pt (pEnt a j 12)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert : Array (ℤ × Row) := #[(74678219779,.host (rt 0)),
(128232522645,.host (rt 1)),
(137270343497,.host (rt 2)),
(102785999965,.host (rt 3)),
(187959491,.host (rt 4)),
(6225330893,.host (rt 5)),
(44326012456,.host (rt 6)),
(5576864802700,.host (rt 7)),
(150044377237,.host (rt 8)),
(52777008982,.host (rt 9)),
(88973249672,.host (rt 10)),
(26114955650,.host (rt 11)),
(-153666066338,.addMarg (rt 12)),
(-153666066338,.addMarg (rt 13)),
(-3180635311,.addMarg (rt 14)),
(-243815883690,.addMarg (rt 15)),
(676802437057,.addMarg (rt 16)),
(-1060211770,.addMarg (rt 17)),
(-155852468680,.addMarg (rt 18)),
(338786067230,.addMarg (rt 19)),
(-1847105841187,.addMarg (rt 20)),
(20088111922,.addMarg (rt 21)),
(-383291558173,.addMarg (rt 22)),
(2215801317876,.addMarg (rt 23)),
(3614085048,.addMarg (rt 24)),
(-210992008216,.addMarg (rt 25)),
(1562206032325,.addMarg (rt 26)),
(608926437251,.addMarg (rt 27)),
(-2801616316,.addMarg (rt 28)),
(726621751404,.addMarg (rt 29)),
(-751974308627,.addMarg (rt 30)),
(-1392249652193,.addMarg (rt 31)),
(1580670821404,.addMarg (rt 32)),
(-15857075534,.addMarg (rt 33)),
(-1085626322,.addMarg (rt 34)),
(695012940708,.addMarg (rt 35)),
(249922787555,.addMarg (rt 36)),
(-9060033446,.addMarg (rt 37)),
(-802316592079,.addMarg (rt 38)),
(1137796758239,.addMarg (rt 39)),
(-716617353835,.addMarg (rt 40)),
(-60326305658,.addMarg (rt 41)),
(1350920528253,.addMarg (rt 42)),
(-3412416722268,.addMarg (rt 43)),
(-588350748222,.addMarg (rt 44)),
(1867744211,.addMarg (rt 45)),
(-61663332001,.addMarg (rt 46)),
(534799235941,.addMarg (rt 47)),
(-1751345050087,.addMarg (rt 48)),
(244899029587,.addMarg (rt 49)),
(331976643178,.addMarg (rt 50)),
(-1139462692045,.addMarg (rt 51)),
(750778212817,.addMarg (rt 52)),
(-184213348553,.addMarg (rt 53)),
(-1345700016422,.addMarg (rt 54)),
(1631459719865,.addMarg (rt 55)),
(2526263054695,.addMarg (rt 56)),
(-1104647005904,.addMarg (rt 57)),
(-585625780312,.addMarg (rt 58)),
(-2608655916457,.addMarg (rt 59)),
(1745006528065,.addMarg (rt 60)),
(-132770826131,.addMarg (rt 61)),
(2334680263,.addMarg (rt 62)),
(18938238988,.addMarg (rt 63)),
(313063100529,.addMarg (rt 64)),
(-723178387086,.addMarg (rt 65)),
(-65675320914,.addMarg (rt 66)),
(-417372082181,.addMarg (rt 67)),
(531486958878,.addMarg (rt 68)),
(-1073423921571,.addMarg (rt 69)),
(1370320147427,.addMarg (rt 70)),
(408681933421,.addMarg (rt 71)),
(3250745368928,.addMarg (rt 72)),
(-6416372228777,.addMarg (rt 73)),
(2996352765873,.addMarg (rt 74)),
(-10206928795,.addMarg (rt 75)),
(486148493721,.addMarg (rt 76)),
(-2329863412142,.addMarg (rt 77)),
(1808693176568,.addMarg (rt 78)),
(798645071092,.addMarg (rt 79)),
(913650476365,.addMarg (rt 80)),
(316512619427,.addMarg (rt 81)),
(-1437953414903,.addMarg (rt 82)),
(-447845401693,.addMarg (rt 83)),
(2074257797812,.addMarg (rt 84)),
(-649978442576,.addMarg (rt 85)),
(124160745596,.addMarg (rt 86)),
(-475494403955,.addMarg (rt 87)),
(-1206113851929,.addMarg (rt 88)),
(-719547620564,.addMarg (rt 89)),
(636669140175,.addMarg (rt 90)),
(3155098810222,.addMarg (rt 91)),
(-1034248816321,.addMarg (rt 92)),
(3140371499827,.addMarg (rt 93)),
(-3457543112860,.addMarg (rt 94)),
(-1060492710093,.addMarg (rt 95)),
(96039880586,.addMarg (rt 96)),
(798632815094,.addMarg (rt 97)),
(1875150857573,.addMarg (rt 98)),
(-2059150847097,.addMarg (rt 99)),
(-2151080444346,.addMarg (rt 100)),
(349804901873,.addMarg (rt 101)),
(1939758065705,.addMarg (rt 102)),
(950442226903,.addMarg (rt 103)),
(1329426568616,.addMarg (rt 104)),
(-4047477039370,.addMarg (rt 105)),
(-533791942817,.addMarg (rt 106)),
(2412968782575,.addMarg (rt 107)),
(-2900484800766,.addMarg (rt 108)),
(-3330206052093,.addMarg (rt 109)),
(508019958950,.addMarg (rt 110)),
(2394865642148,.addMarg (rt 111)),
(1867744211,.mass (rt 45) 0 true),
(12743960963,.mass (rt 46) 0 true),
(2908871621,.mass (rt 48) 2 true),
(222140835731,.mass (rt 49) 0 true),
(1867744211,.mass (rt 112) 0 true),
(35579698840,.mass (rt 50) 0 true),
(1347001961,.mass (rt 52) 0 true),
(34270553915,.mass (rt 53) 0 true),
(19486498169,.mass (rt 54) 0 true),
(30821435757,.mass (rt 57) 2 true),
(95310778480,.mass (rt 60) 2 true),
(13985041602,.mass (rt 61) 2 true),
(4202424474,.mass (rt 62) 0 true),
(36242395619,.mass (rt 63) 0 true),
(61304786537,.mass (rt 64) 1 false),
(10902152875,.mass (rt 64) 2 true),
(13795222242,.mass (rt 65) 0 true),
(57334868178,.mass (rt 65) 2 true),
(174321749059,.mass (rt 67) 0 true),
(28389269230,.mass (rt 69) 1 true),
(66941949057,.mass (rt 70) 0 true),
(1389275711,.mass (rt 70) 1 false),
(60920633175,.mass (rt 73) 2 true),
(16613496471,.mass (rt 74) 0 false),
(32772001009,.mass (rt 75) 0 true),
(3117871668,.mass (rt 78) 0 true),
(4669360527,.mass (rt 113) 0 true),
(6007069782,.mass (rt 81) 2 false),
(15958445796,.mass (rt 82) 2 true),
(12274848725,.mass (rt 83) 2 true),
(26501683638,.mass (rt 85) 2 true),
(47477215864,.mass (rt 88) 1 true),
(22402687209,.mass (rt 89) 2 true),
(7846463086,.mass (rt 93) 0 false),
(52600449557,.mass (rt 93) 2 true),
(55728580243,.mass (rt 94) 2 true),
(90769089331,.mass (rt 95) 1 true),
(31350767941,.mass (rt 96) 0 true),
(6835696497,.mass (rt 96) 1 true),
(34523898999,.mass (rt 97) 0 true),
(119461574583,.mass (rt 97) 2 false),
(70113193514,.mass (rt 114) 2 false),
(40515344484,.mass (rt 108) 0 true),
(12004845191,.mass (rt 108) 2 false),
(10417094435,.density (rt 15) true),
(105742527849,.density (rt 18) true),
(1216320877827,.density (rt 21) true),
(2916509983298,.density (rt 22) true),
(932129109819,.density (rt 23) true),
(4240847081,.density (rt 115) true),
(669182835404,.density (rt 24) true),
(384644298450,.density (rt 25) true),
(9243062926777,.density (rt 26) true),
(546734409742,.density (rt 28) true),
(1357166406806,.density (rt 30) true),
(2859117544887,.density (rt 32) true),
(1271190941113,.density (rt 33) true),
(2574647519626,.density (rt 35) true),
(2571603040801,.density (rt 36) true),
(82381042450,.density (rt 37) true),
(2272706028477,.density (rt 38) true),
(18572821079092,.density (rt 39) true),
(1820740094904,.density (rt 40) true),
(1258024035016,.density (rt 41) true),
(3191575845491,.density (rt 42) true),
(455501117154,.density (rt 43) true),
(5780709482473,.harmonic (rt 12) 0 4 (rq 0)),
(96772145409,.harmonic (rt 14) 1 2 (rq 1)),
(4895376339938,.harmonic (rt 15) 0 2 (rq 1)),
(754709462113,.harmonic (rt 15) 2 2 (rq 1)),
(2240616290743,.harmonic (rt 15) 0 2 (rq 0)),
(311256084623,.harmonic (rt 15) 2 2 (rq 0)),
(1471081844256,.harmonic (rt 16) 2 2 (rq 2)),
(535931588254,.harmonic (rt 16) 2 2 (rq 0)),
(441642450026,.square (rt 12) (fs 12 0xa1f0f67a3c85cf0773b040ea74 0xf00e00d00c00b00a009008007006005004) none),
(1683869679,.square (rt 12) (fs 6 0x287c3d9e0ee76 0x11010010011011010) none),
(1143330334,.square (rt 12) (fs 12 0x3b1dcf0173c9e8f67c0a1d0ea10 0x1c01b01a019018017015016015014013012) none),
(37298033522,.square (rt 12) (fs 13 0x143e1ecf4790b9e0ee76081d4e80c 0x1f01f01f02002002001f01f01f01e01e01e01d) none),
(461227021349,.square (rt 14) (fs 45 0xa853a994aa451a8942a04fa793a9c4da6932984ba592a9449a49229047a391a8c45a29128843a190a8441a0902803f9f8fa0c 0x3103304403104404304204104003f03e03d03c03c03b03a03603603903803703603501f03403303203103002f02e02d02c02b02a029028027023026025024023022021) none),
(1313858645189,.square (rt 14) (fs 45 0xa853a994aa451a8942a04fa793a9c4da6932984ba592a9449a49229047a391a8c45a29128843a190a8441a0902803f9f8fa0c 0x4006a06906803f06706606506406304601b06206106005f05e05d00905c05b05a05905805705605505405305205103c05004f04e04d04c04b04a049048047046034045) none),
(1523992825869,.square (rt 14) (fs 45 0xa853a994aa451a8942a04fa793a9c4da6932984ba592a9449a49229047a391a8c45a29128843a190a8441a0902803f9f8fa0c 0x8c03808b08a08908808708608508408302b08208106b08007f07e07a07d05d07c07b07a07907807707607502507407304805402807203107107006f06e06d06c06b039) none),
(1755845792919,.square (rt 14) (fs 45 0xa853a994aa451a8942a04fa793a9c4da6932984ba592a9449a49229047a391a8c45a29128843a190a8441a0902803f9f8fa0c 0xaa0a90a803d0a70220490a60a10a50a40a30a20a108d08d0a009f09e09d09c07109b09a09909809703e09604608809506509409306509203809109004908f08e07208d) none),
(2136713452301,.square (rt 14) (fs 44 0x5429d4ca55228d44a15027d3c9d4e26d34994c25d2c954a24d24914823d1c8d4622d14894421d0c854220d0481401fcfc7d 0x690c20c10b60c00bf06e0490be0a908d0b30bd04a09e09e0bc01c0bb0ba0b90440b809e0b70b60b500f0b404d0770b30660350b203f0b10700b00af0ae0ad0ac0ab) none),
(5301773973017,.square (rt 14) (fs 43 0x2a14ea652a9146a250a813e9e4ea71369a4ca612e964aa51269248a411e8e46a3116894421d0a8441a0902803f9f8fa0c 0x800c800e0d20c70a40980d10ce0d00980cf0cf0ce0780980cb0cd0a40cd0cc0cb0ca0a40c90c80c708000e0c609e08409a09409e09a0360c508d0c50c40c3049) none),
(6084795664089,.square (rt 14) (fs 45 0xa853a994aa451a8942a04fa793a9c4da6932984ba592a9449a49229047a391a8c45a29128843a190a8441a0902803f9f8fa0c 0x390f00ef0ee0ed0ec0920280eb0ea0e90e80e70e60dc0680e50e407d0bb0e30860e20470e10e00df0c70de0dd09f0dc0dc0d10db0da0da0d90d80d70d60d50d40510d3) none),
(8604198666844,.square (rt 14) (fs 45 0xa853a994aa451a8942a04fa793a9c4da6932984ba592a9449a49229047a391a8c45a29128843a190a8441a0902803f9f8fa0c 0x480180fe0db0fe0fd0fc0d309a0980c60fb09409409e0a40f70da01e0fa0fb0fa0f900106b0070b00800b00f80f70f60f60f50f40f30f30f20be0be0f10410b103f049) none),
(80184659715,.square (rt 14) (fs 45 0xa853a994aa451a8942a04fa793a9c4da6932984ba592a9449a49229047a391a8c45a29128843a190a8441a0902803f9f8fa0c 0x360940b70c405010310a10b10910b10a1081091080d61071060341041061050341051040360940cb0c40501031020ec0ec1011020ec0ec1010b103f1000b103f0c70ff) none),
(107144708050,.square (rt 14) (fs 45 0xa853a994aa451a8942a04fa793a9c4da6932984ba592a9449a49229047a391a8c45a29128843a190a8441a0902803f9f8fa0c 0x1130e911b11a0f11190fb05306a0530fb1181181170230da04203e1161151140ed11405c1130e91120eb1110b611000500502b11010f10f10e02410d05d02310d05d10c) none),
(789232676464,.square (rt 14) (fs 28 0x542994aa450a813e9d4e26d30974aa512692482391a8c44a210a8441204fe7e 0xb811f0c40941291261281271271261251241231221211200c40840b811f11e10610611e11c11d11d11c) none),
(502898235693,.square (rt 14) (fs 45 0xa853a994aa451a8942a04fa793a9c4da6932984ba592a9449a49229047a391a8c45a29128843a190a8441a0902803f9f8fa0c 0x14013f13e03413d1251170c713c0c711707e0ea13b13a0861391381371361180cb06a1351340a91330fb13213113012f12f03f12e12d12d12c12b07212a04c0fd1160c6) none),
(6479144126,.square (rt 14) (fs 28 0x542994aa450a813e9d4e26d30974aa512692482391a8c44a210a8441204fe7e 0x14411c14511d14b0e514a1401400e514714914914814714614511d14411c142143143142141101101141) none),
(26171991187,.square (rt 14) (fs 45 0xa853a994aa451a8942a04fa793a9c4da6932984ba592a9449a49229047a391a8c45a29128843a190a8441a0902803f9f8fa0c 0x4115014f04114f0be0d21521131520d211311311300710c09e09e15109e02b09e02b15104115014f04114f0be0c314e14e14d0c314e14e14d06706714006706714014c) none),
(128650402243,.square (rt 14) (fs 28 0x542994aa450a813e9d4e26d30974aa512692482391a8c44a210a8441204fe7e 0x330cf08b15515903515815715703503015615610603011e08b1550330cf15315415415303f0e90e903f) none),
(161637234655,.square (rt 14) (fs 45 0xa853a994aa451a8942a04fa793a9c4da6932984ba592a9449a49229047a391a8c45a29128843a190a8441a0902803f9f8fa0c 0x11c14f15d11c15d15203e13415e13403e15e15e15e1260bb10e10e06a10e14510e14506a11c14f15d11c15d1520b211a11a15c0b211a11a15c15b15b03e15b15b03e15a) none),
(66592257140,.square (rt 14) (fs 45 0xa853a994aa451a8942a04fa793a9c4da6932984ba592a9449a49229047a391a8c45a29128843a190a8441a0902803f9f8fa0c 0x8d16316208d1620b91661460e91461660e90e90e912b06116516516416506b16506b16408d16316208d1620b91381611611601381611611600f10f115f0f10f115f005) none),
(132749033157,.square (rt 14) (fs 32 0x5429d4ca55228d409d4e26d30974b25526914823d1c8d4622d14894421d0c854220d007d 0x17109017017117016f16e16e03e03e0b60b616d16c16c16b16a04100816a0081690de0b70b70f11680cd0cd056167002) none),
(653317824395,.square (rt 15) (fs 33 0xa85329548a35127d38994c255269248a4164b1582295e89572210ead562155482409fd520c 0x11f17d08413804910604606b17c17b0360c517a1791780980e10d217717605e07c02517504917417309906a11b027172049) none),
(1291443202268,.square (rt 15) (fs 37 0xa853a994aa451a893e9c4ca612a934924520b258ac114af44ab9108756a19588555aa90481401fd520c 0xde18a0ea06313b1891881870d71850c218318417109317f18707718618509018417118318200d18100e11c18017f06e0b803c12a17e0e3) none),
(1641650295538,.square (rt 15) (fs 33 0xa85329546a24fa7132984aa4d2491482c962b0452bd12ae4421d5aac42aad548240a00fea9 0x180491950a904e0491940290e01640930860621930a91921910e41420840251881900d304118f0fc08718e18d0a418c18b) none),
(3388588262079,.square (rt 15) (fs 36 0x5429d4ca55228d449f4e2612a934924520b258ac114af44ab9108756a19588555aa90481401fd520c 0x19d03d11b06211b19c11e13b18413a06016811b11103613b0a019b0d319a03d11b13005d0ef0500820831990bb1981531971960e5090) none),
(5327275756682,.square (rt 15) (fs 37 0xa853a994aa451a893e9c4ca612a934924520b258ac114af44ab9108756a19588555aa90481401fd520c 0x1091aa1a91a81a71a608f00e19a1a50cf11e02c0f91a21a405609219a1a300702c11f1051a21a10f904315e1a019f0db09f0ee0f619e14f) none),
(5790431612366,.square (rt 15) (fs 35 0x2a14ea652a9146a24fa7132984aa4d2491482c962b0452bd12ae4421d5aac42aad5482409fd520c 0xb30981b60051b50a41481b40681810b10c40231b309d0dc1b21b10bd0bf0951b01af06e1ae0d30bf1810a41081ad1ac1471ab0d3) none),
(10056126317764,.square (rt 15) (fs 37 0xa853a994aa451a893e9c4ca612a934924520b258ac114af44ab9108756a19588555aa90481401fd520c 0x918c12517d1be19b1050c208d1b10c51bd03d0391bc0cd08f16a0861b107a10c05c1bb1ba0f80f107b1b90770b61b81b81b705203c067) none),
(12013345367474,.square (rt 15) (fs 35 0x2a14ea652a9146a24fa7132984aa4d2491482c962b0452bd12ae4421d5aac42aad548240a00fea9 0x1cc0d31cb1ca1460d31c919a01906510c0a20fd1c80d50770681c70761c60691c51c412a1c30491c21040491c10520df0d31c01bf) none),
(20937112807540,.square (rt 15) (fs 37 0xa853a994aa451a893e9c4ca612a934924520b258ac114af44ab9108756a19588555aa90481401fd520c 0x6a1d60a306a0a31d509f0261a31c51d400f1d31d21d10880260481a31c51d41d31d200f1d11d000f0dd1cf18f0881121121ce11d1cd088) none),
(141138797262,.square (rt 15) (fs 37 0xa853a994aa451a893e9c4ca612a934924520b258ac114af44ab9108756a19588555aa90481401fd520c 0x840531be09306104c1cf1df0510241de1dd0491461dc1db10707c1da0051310741d91d814c09a17f07810c1d71720c80230b11ad0da140) none),
(200388250027,.square (rt 15) (fs 37 0xa853a994aa451a893e9c4ca612a934924520b258ac114af44ab9108756a19588555aa90481401fd520c 0x941e40190941dc1e30721470720bb06903e0d71e212f0381410720c80bb0691411e103e0bc02908510c10c0c40381001001e0071071066) none),
(135412649237,.square (rt 15) (fs 37 0xa853a994aa451a893e9c4ca612a934924520b258ac114af44ab9108756a19588555aa90481401fd520c 0x1eb1ec0901eb0900fb1a80b70df0710521e91b91ea17f1e70b71a80df0710521b91ea1e917f1e80480900901a51e706f06f1e61e51e502d) none),
(59012162216,.square (rt 15) (fs 30 0x150a652a91449f4e265309549a492290592c5608a57a255c8843ab10aaa41204fea9 0x1291f21281f105702e0aa05d12903103f08017c1451b611510b00e1280e91f00c71ef1ee0ba1441321ed1c71c9) none),
(41490372784,.square (rt 15) (fs 30 0x150a652a91449f4e265309549a492290592c5608a57a255c8843ab10aaa41204fea9 0x931710bb16a06612608f0921fc1fb1fa1330771f912709108e1f81f71cd1d30a21f60be0f81f515d15b1f41f3) none),
(39667657223,.square (rt 15) (fs 30 0x150a652a91449f4e265309549a492290592c5608a57a255c8843ab10aaa41204fea9 0x1c32032022012001691531251ff0050f91fe00e0c916f07b15412401f0861fd02f05d19b19a06b18413a11705a) none),
(15986210828,.square (rt 15) (fs 30 0x150a652a91449f4e265309549a492290592c5608a57a255c8843ab10aaa41204fea9 0xf81d00be04010405a1de20c17617d1ef03705420b11720a0c006317b17c2090322081b91d72072062050e2204) none),
(133447863226,.square (rt 15) (fs 37 0xa853a994aa451a893e9c4ca612a934924520b258ac114af44ab9108756a19588555aa90481401fd520c 0xa52110ba0a50ba21007207d08b09a0a105513404505620e07d07208b09a0a113404505505608e05305305320f20e20d20d14c1c51c504c) none),
(9705025919,.square (rt 15) (fs 37 0xa853a994aa451a893e9c4ca612a934924520b258ac114af44ab9108756a19588555aa90481401fd520c 0x2180a009221809221708e0ee2160e607f2142150ac18002f0ee08e2160e607f2150ac21418021307a1a71a70c502f0a80a80c5212212080) none),
(96640607142,.square (rt 15) (fs 30 0x150a652a91449f4e265309549a492290592c5608a57a255c8843ab10aaa41204fea9 0xfd21e07d13c0cb0be1341460fb21d07821c0d721b0f81a207314808d0fc00700d01b0bf18106d1f809221a219) none),
(278170842866,.square (rt 16) (fs 24 0x54295449f4ca612a934924164b1452bd12ae442b10aaa41204fea9 0x860f920a07222301f2221532212150461042201ff15421f0ae0e514003d0d80dc149147) none),
(1372355284376,.square (rt 16) (fs 29 0xa853a95449f4ca612a934924164b1452bd12ae442b50cac42aad5482409fd520c 0x802290802281342272260c11e700f0491342282272261e700f0c120e2250b30b31bc0492242240eb0eb1dc) none),
(3262964316079,.square (rt 16) (fs 29 0xa853a95449f4ca612a934924164b1452bd12ae442b50cac42aad5482409fd520c 0x11622d11620d01c11722c15822b15b04801c20d11722c22b15b15821215a0f70f709504822a22a05305303a) none),
(10113215245293,.square (rt 16) (fs 29 0xa853a95449f4ca612a934924164b1452bd12ae442b50cac42aad5482409fd520c 0xfb2300fb03006105a1ad05711f03d05306103005a1ad11f03d05709f09322f22f22e053104104124124065) none),
(14569809972704,.square (rt 16) (fs 24 0x54295449f4ca612a934924164b1452bd12ae442b10aaa41204fea9 0x2503806800f19818c21313d2370c50ef0bd2101832362352342330e805e0310c7232231) none),
(15400681793338,.square (rt 16) (fs 29 0xa853a95449f4ca612a934924164b1452bd12ae442b50cac42aad5482409fd520c 0x280780281470440c723a18b1502391340441470c723a15023918b2261cf10d10d2381340c10c105d05d01f) none),
(23235681359,.square (rt 16) (fs 27 0x2a14ea55127d32984aa4d2490592c514af44ab910ad432ad5482409fd520c 0x7b23c07b03d1000fd0b123b10a15706b10003d0fd0b110a15723b0230bb20006b12712722b22b1e6) none),
(69590477068,.square (rt 16) (fs 24 0x54295449f4ca612a934924164b1452bd12ae442b10aaa41204fea9 0x7e2452441a524324224112d17010d0651a82401c623f0081370dd05213b0ea23e23d1c1) none),
(85251607567,.square (rt 16) (fs 24 0x54295449f4ca612a934924164b1452bd12ae442b10aaa41204fea9 0x18217f0d223116b0b32492482470c823203916d1130a72460600e402809e1400e5066091) none),
(631269669954,.square (rt 16) (fs 29 0xa853a95449f4ca612a934924164b1452bd12ae442b50cac42aad5482409fd520c 0xbd2500bd2251a324f0fa24d24e1630f81a322524f0fa24e16324d05224c11511524b0f819019024a24a12b) none),
(118796450383,.square (rt 16) (fs 29 0xa853a95449f4ca612a934924164b1452bd12ae442b50cac42aad5482409fd520c 0x7425307414b13a25223317818424b03113a14b25223318424b1781ed2510ef0ef12103116816815b15b178) none),
(66360191686,.square (rt 16) (fs 29 0xa853a95449f4ca612a934924164b1452bd12ae442b50cac42aad5482409fd520c 0xe71dc0e70eb21725715d2560cf0a61d62170eb25715d0cf0a625610f2551011012541d60b50b5086086207) none),
(71359597901,.square (rt 16) (fs 29 0xa853a95449f4ca612a934924164b1452bd12ae442b50cac42aad5482409fd520c 0x11625a11608c14c03d0eb07c25925809414c08c03d0eb25925807c0dd04a1ee1ee1320940ee0ee0d20d2049) none),
(72990911905,.square (rt 16) (fs 29 0xa853a95449f4ca612a934924164b1452bd12ae442b50cac42aad5482409fd520c 0x941be0941be03207813325e0d30710220321be0781330d307125e25125d0fa0fa25c02225b25b259259178) none),
(524402591196,.square (rt 179) (fs 18 0x188c36130580bf5f2f578bb5d2e570b75b2d5680c 0x16600f15608b00b08a1e013809518923d2610771a405126018725f) none),
(874603481003,.square (rt 179) (fs 18 0x188c36130580bf5f2f578bb5d2e570b75b2d5680c 0x19d18516914c1911b026504226420f1ea21d05c0da1ae263262171) none),
(1046281096152,.square (rt 179) (fs 15 0x31186c260b017ebe5eaf176ba5cae16ab4 0x490fc26a03026917d0490d30782682672661380d30a4) none),
(2444895836958,.square (rt 179) (fs 18 0x188c36130580bf5f2f578bb5d2e570b75b2d5680c 0x26e26d1120d41cd1500db26c26b11816111c0790710491c60650d3) none),
(20145048122,.square (rt 179) (fs 8 0x6130580bf5dae972b8 0x361b306e26f0361b306e26f) none),
(37596392055,.square (rt 179) (fs 18 0x188c36130580bf5f2f578bb5d2e570b75b2d5680c 0x1031a32722712722710371031a327227127227103727006f06f1dd) none),
(119164528601,.square (rt 179) (fs 18 0x188c36130580bf5f2f578bb5d2e570b75b2d5680c 0x13a11b0840b60840b627513a11b0840b60840b62752740a60a6273) none),
(413214970875,.square (rt 179) (fs 16 0x6230d84c1602fd7cbd5e2ed74b95c2dd6ab4 0x27a2790c71be0c71be0782782770311db0311db0fc1dc276) none),
(48556789426,.square (rt 197) (fs 17 0xc461b0982c05faf97abc5dae972b85bad5680c 0x9a02206527e06527e27d09a02206527e06527e27d27c27c27b) none),
(954060450468,.square (rt 197) (fs 17 0xc461b0982c05faf97abc5dae972b85bad5680c 0x18202228027f28027f19118202228027f28027f1911cd1cd0aa) none),
(1500034803066,.square (rt 197) (fs 8 0x6130580bf5dae972b8 0xac1e22822810ac1e2282281) none),
(2350480484779,.square (rt 197) (fs 16 0x6230d84c1602fd7cbd5e2ed74b95c2dd6ab4 0x28628504a03b04a03b11128428314f1d414f1d405314f04a) none),
(24115658914605,.square (rt 197) (fs 16 0x6230d84c1602fd7cbd5e2ed74b95c2dd6ab4 0x28a2890682120682121052882870bd0f70bd0f722807a05c) none),
(2674219067127,.square (rt 197) (fs 16 0x6230d84c1602fd7cbd5e2ed74b95c2dd6ab4 0xc28f28e0f704a0da02928d28c18f21214f13f28b0c809e) none),
(143344142004,.square (rt 197) (fs 4 0x5c3057eba 0x26f1b326f1b3) none),
(37081170177,.square (rt 197) (fs 16 0x6230d84c1602fd7cbd5e2ed74b95c2dd6ab4 0x2952940eb0940eb09413d29329204311f04311f236291290) none),
(110060008638,.square (rt 197) (fs 17 0xc461b0982c05faf97abc5dae972b85bad5680c 0x11608814d24e14d24e1c811608814d24e14d24e1c809309307c) none),
(168854216097,.square (rt 197) (fs 17 0xc461b0982c05faf97abc5dae972b85bad5680c 0x1ae0f929600b29600b1631ae0f929600b29600b1630580580a5) none),
(144340006823,.square (rt 197) (fs 16 0x6230d84c1602fd7cbd5e2ed74b95c2dd6ab4 0x2992981402061402060e612e2970e52050e520509508a226) none),
(425027212837,.square (rt 197) (fs 16 0x6230d84c1602fd7cbd5e2ed74b95c2dd6ab4 0x1a229d29c29b29c29b0a90cb29a09d25d09d25d0c606e036) none),
(249997142127,.square (rt 198) (fs 16 0x6230d84c1602fd7cbc5dae970b75b2d5680c 0x10029f29516119c07910a0ab18307329e17303e02f07b208) none),
(3992941489831,.square (rt 198) (fs 16 0x6230d84c1602fd7cbc5dae970b75b2d5680c 0x8f2761ff0e12642a21890b71531292a123d2a01c30dc292) none),
(5775340504685,.square (rt 198) (fs 16 0x6230d84c1602fd7cbc5dae970b75b2d5680c 0x2a62a500711f2a41b011704d08a0c509a1ea2a319b0cd28e) none),
(12386746260008,.square (rt 198) (fs 16 0x6230d84c1602fd7cbc5dae970b75b2d5680c 0x2aa0390961590471cc1302a92a813610f05319e2a71152a2) none),
(14359672238590,.square (rt 198) (fs 16 0x6230d84c1602fd7cbc5dae970b75b2d5680c 0x2ae01c1f22652ad10507d0e02ac2ab01f0391310fb1c50b8) none),
(1379424193843,.square (rt 198) (fs 16 0x6230d84c1602fd7cbc5dae970b75b2d5680c 0x2960842112152b115e07727e2b01c11c716a16117f2af0bf) none),
(236337289918,.square (rt 198) (fs 16 0x6230d84c1602fd7cbc5dae970b75b2d5680c 0x1c82b61981c12b51012b42b319017a08f27f2222b224e138) none),
(559486947656,.square (rt 198) (fs 16 0x6230d84c1602fd7cbc5dae970b75b2d5680c 0x6b2bc1630aa2bb0d72ba2b908819d1bf1ab2b82b7040004) none),
(383586162351,.square (rt 198) (fs 16 0x6230d84c1602fd7cbc5dae970b75b2d5680c 0x2c11271302c02b405624c2bf2be1002bd24e17107811811b) none),
(332280177197,.square (rt 198) (fs 16 0x6230d84c1602fd7cbc5dae970b75b2d5680c 0x2710d90650542c318213c2c224508e2361612630e70c3115) none),
(962004504138,.square (rt 198) (fs 16 0x6230d84c1602fd7cbc5dae970b75b2d5680c 0x2230342c72c616a05419d1f02c52c41c109303c29b0b7146) none),
(363634216405,.square (rt 198) (fs 16 0x6230d84c1602fd7cbc5dae970b75b2d5680c 0x17b02906a17c0272a225d09c0991a52ca17e2b91082c92c8) none),
(1002614614683,.square (rt 199) (fs 15 0x31186c260b017ebe5e2ed74b85bad5680c 0x230822d02cf0052ce2cd2cc22526422605a2550c52cb) none),
(5321973653944,.square (rt 199) (fs 15 0x31186c260b017ebe5e2ed74b85bad5680c 0x2d300d06510b2cf18805f0382d21b90b42d10d71ad223) none),
(10616078624695,.square (rt 199) (fs 15 0x31186c260b017ebe5e2ed74b85bad5680c 0x1ce1fb2d510521c0bc1b12d422921d13a06304818d0b4) none),
(52164876201,.square (rt 199) (fs 15 0x31186c260b017ebe5e2ed74b85bad5680c 0xda2d92d82d72d60670bb15f0760c12c4142011193197) none),
(1779522576916,.square (rt 199) (fs 15 0x31186c260b017ebe5e2ed74b85bad5680c 0x2dd2441b30670b42521dc2dc2db08909808d1ae1092da) none),
(214293824328,.square (rt 199) (fs 14 0x188c36130580bf5f2f176ba5c2dd6a0c 0xbb0e22cd1fb1520772230a72df0460e50352de1cc) none),
(72251719943,.square (rt 199) (fs 15 0x31186c260b017ebe5e2ed74b85bad5680c 0x2e32612e225810e1de0bf1a72e10ff19e0281a908f2e0) none),
(526072842460,.square (rt 199) (fs 15 0x31186c260b017ebe5e2ed74b85bad5680c 0x2e514b2e428224c10b12906a06d1a42512b705c2420aa) none),
(260846885231,.square (rt 200) (fs 14 0x186c260afd7cbc5dae970b75b2d5680c 0xe12cc19f2ea1340c72e919f2e812b2e72641642e6) none),
(1014695053574,.square (rt 200) (fs 14 0x186c260afd7cbc5dae970b75b2d5680c 0x514f0252932ee0b32ed12b2ec2eb0c82d62d70c3) none),
(3320309794945,.square (rt 201) (fs 15 0x31186c260b017ebe5e2e970b75b2d5680c 0xa82a712a0eb1720e62f22f11c71cb11e0852f01802ef) none),
(6253404166799,.square (rt 201) (fs 15 0x31186c260b017ebe5e2e970b75b2d5680c 0x220222f60352f50f209e0c82f42f30490720fb0a412b) none),
(88889543942,.square (rt 201) (fs 6 0x184c1602fd74b8 0x2f71f32291f408920f) none),
(92755735161,.square (rt 201) (fs 15 0x31186c260b017ebe5e2e970b75b2d5680c 0x2fb1ce2be0952be0952452fa09709706a2f92f82452e9) none),
(9683012185,.square (rt 201) (fs 15 0x31186c260b017ebe5e2e970b75b2d5680c 0x3001252ff0932ff0930b52fe0ac0ac2241f32fd1852fc) none),
(404449252390,.square (rt 201) (fs 6 0x184c1602fd74b8 0x3020d53012e016e03e) none),
(169930890026,.square (rt 201) (fs 15 0x31186c260b017ebe5e2e970b75b2d5680c 0x30630500513900513920630420d20d0492cd303184013) none),
(95551418641,.square (rt 201) (fs 15 0x31186c260b017ebe5e2e970b75b2d5680c 0x21e0b121e0aa21e0aa1840a430030030930806e218307) none),
(4163467713359,.square (rt 202) (fs 14 0x186c260afd7cbc5d2e570b75b2d5680c 0x731b10901ee04303830b14109519b30a2e92e92c4) none),
(7853353747736,.square (rt 202) (fs 14 0x186c260afd7cbc5d2e570b75b2d5680c 0x1fb2691811632750a305b30c2452270780490a4098) none),
(218111485641,.square (rt 202) (fs 12 0x61b0982bf5f2f174b95c2dd6ab4 0x31030f27f25b04930e30d2ca0450d31ad0af) none),
(289454903198,.square (rt 202) (fs 12 0x61b0982bf5f2f174b95c2dd6ab4 0x29424e0f80ba2462921ee04c0be2472c9103) none),
(450563960534,.square (rt 202) (fs 12 0x61b0982bf5f2f174b95c2dd6ab4 0x7827c14f25d3120fc29b31104a1e4046072) none),
(4409276432945,.square (rt 203) (fs 12 0x61b0982bf5e2e970b75b2d5680c 0x3160b61e73153143130b118b038282047232) none),
(10736876921177,.square (rt 203) (fs 13 0xc3613057ebe5e2e970b75b2d5680c 0x22529708e2a218e1481e62e125031823a099317) none),
(172047191007,.square (rt 203) (fs 13 0xc3613057ebe5e2e970b75b2d5680c 0x31b23d31a0141213190721812860241a820715e) none),
(308386016656,.square (rt 203) (fs 13 0xc3613057ebe5e2e970b75b2d5680c 0x140fe02d1891722d531d21e31c05721c0a1250) none),
(850967282869,.square (rt 203) (fs 13 0xc3613057ebe5e2e970b75b2d5680c 0xbb3211ab1fa3200b70561d131f31e20107210a) none),
(2113292283025,.square (rt 204) (fs 22 0x1a8c469b0da4c268b05a0c067afd9cbe66af174b85b2d5680c 0x21600000002400024e24e1f800024e24e1f81840e60e63233223221f532232208e) none),
(3604069292652,.square (rt 204) (fs 17 0xd46234d86d260b417ece5f33578ba5c2d96ab4 0xd310310322027f1d327f1d32231331333250ad0ad3241a91a9) none),
(51317036339,.square (rt 204) (fs 22 0x1a8c469b0da4c268b05a0c067afd9cbe66af174b85b2d5680c 0x3271fc1fc2091fc19b19b0091fc19b19b009209009009326108108326108108031) none),
(267023260193,.square (rt 204) (fs 16 0x6234d86d260b417ece5f33578ba5c2d96ab4 0x1661663293222c93222c92a71031032cf2022023281c31c3) none),
(322186710265,.square (rt 204) (fs 16 0x6234d86d260b417ece5f33578ba5c2d96ab4 0xdc0dc32c0d82760d827632b1dc1dc31910b10b32a0aa0aa) none),
(54451327875,.square (rt 204) (fs 22 0x1a8c469b0da4c268b05a0c067afd9cbe66af174b85b2d5680c 0xd1b61b625c1b62da2da1e71b62da2da1e725c1e71e728c03003028c0300300c9) none),
(32896119524,.square (rt 204) (fs 16 0x6234da4c268b05a0c067afd7ccd5d2e16ab4 0x1f41f32071d60b719d20b0cd07107f2021c31a122d32e32d) none),
(1544143118824,.square (rt 213) (fs 16 0x6230da4d160b017ece5f33578ba5c2d96ab4 0x2c0ee1963030953323310db0e633005418732f2082d822c) none),
(2575893195396,.square (rt 213) (fs 18 0x188c369309a2c1602fd9cbe66af174b85b2d5680c 0x33400f3340b800510500508900f10508919e12c0d619e12c0d6333) none),
(5043940109090,.square (rt 213) (fs 16 0x6230da4d160b017ece5f33578ba5c2d96ab4 0x33610f33508f0b108e2d92172b415f1f50fd11e1f907d106) none),
(110969345092,.square (rt 213) (fs 16 0x6230da4d160b017ece5f33578ba5c2d96ab4 0x33918f33812518212406528e17f1a50a81930ac337087282) none),
(279936858260,.square (rt 213) (fs 16 0x6230da4d160b017ece5f33578ba5c2d96ab4 0x2bf07e2a10ec0bb18016a24509317133b2c407d32333a0fd) none),
(104943121651,.square (rt 213) (fs 18 0x188c369309a2c1602fd9cbe66af174b85b2d5680c 0x17e33a17e1c70c41b40c430833a1b430820817e08520817e08533c) none),
(978524668567,.square (rt 213) (fs 16 0x6230da4d160b017ece5f33578ba5c2d96ab4 0x33d1ad26b0660800910c50af1f005e09725911224d1d106a) none),
(1123026154181,.square (rt 213) (fs 18 0x188c369309a2c1602fd9cbe66af174b85b2d5680c 0x1fb0f81fb1652ab2312ab21d0f823121d06c1591e906c1591e933e) none),
(322756736989,.square (rt 213) (fs 16 0x6230da4d160b017ece5f33578ba5c2d96ab4 0x34118b3400cd17f0b721e18918213c2d602408633f14c0f9) none),
(245930122866,.square (rt 213) (fs 16 0x6230da4d160b017ece5f33578ba5c2d96ab4 0x16014613102a0612f50021481cc1673421db01d2a51be31a) none),
(619327594059,.square (rt 213) (fs 18 0x188c369309a2c1602fd9cbe66af174b85b2d5680c 0x1331901332650901f00901511901f01512ec0820ff2ec0820ff343) none),
(3192789689871,.square (rt 214) (fs 16 0x61b4984d160afd9cbe66af174b85b2d5680c 0x9834704403002307a34634534517a08f1cd3442cc2f907f) none),
(145976367587,.square (rt 214) (fs 6 0x184d15f3356ab4 0x1ae09f34b34a349348) none),
(169684056744,.square (rt 215) (fs 12 0x61b057ece5f33578ba5c2d96ab4 0x2840680682860bd0bd1e2060060281249249) none),
(610140701330,.square (rt 216) (fs 12 0x61b057ece5f33578ba5c2d96ab4 0x2dd2d207f34c0f019d2870952442890e61a8) none),
(2826335686472,.square (rt 216) (fs 14 0x186c260afd9cbe66af174b85b2d5680c 0x16b2d509134e16b09134e34d34523134d3452311c9) none),
(163403344315,.square (rt 216) (fs 14 0x186c260afd9cbe66af174b85b2d5680c 0x18d06009f35118d09f35135000f06935000f06934f) none),
(243607946757,.square (rt 216) (fs 12 0x61b057ece5f33578ba5c2d96ab4 0x1ee1cb3530ba1861990ef0a800600f337352) none),
(116031454726,.square (rt 216) (fs 14 0x186c260afd9cbe66af174b85b2d5680c 0xf03080620210f00620212a501d1d62a501d1d62ff) none),
(2338191860251,.square (rt 217) (fs 18 0x1a6c369309a2c1683019ebf672f978dc5d36d70da 0xff3560c409404d1db3550a80720c30dd0fe1142570b13540fc14f) none),
(5271686563031,.square (rt 217) (fs 24 0x6a311a6c369309a2c1683019ebf672f99add5e37174db5c369680c 0x21a1881121a91121a907c1651121a907c16507c1650463491581580aa1580aa0aa10b084) none),
(2985266665,.square (rt 217) (fs 18 0x1a6c369309a2c1683019ebf672f978dc5d36d70da 0x35b16d05d09207a35a3592f10781120bb1643580ec0233570f9056) none),
(114654988245,.square (rt 217) (fs 24 0x6a311a6c369309a2c1683019ebf672f99add5e37174db5c369680c 0x3233560e50ce0e50ce11e2450e50ce11e24511e24509835d35c35c1d035c1d01d023e11e) none),
(138165439610,.square (rt 217) (fs 18 0x1a6c369309a2c1683019ebf672f978dc5d36d70da 0x3623612063600a417f1160a023116417f0a135f35e09e00e28e1e6) none),
(711287358609,.square (rt 217) (fs 24 0x6a311a6c369309a2c1683019ebf672f99add5e37174db5c369680c 0x1130d11b01d11b01d16a04111b01d16a04116a04101f36313d13d1cf13d1cf1cf14f0fc) none),
(149204906586,.square (rt 217) (fs 24 0x6a311a6c369309a2c1683019ebf672f99add5e37174db5c369680c 0x36405b07c33a07c33a08622507c33a0862250862250950ca2ad2ad2142ad21421401b086) none),
(674800819982,.square (rt 222) (fs 20 0x6234d86c268b0580cf5faf99add5e37174db5c369680c 0x30d0420ed3670e808c3670e808c12b0641b120119523f19523f36636522a) none),
(2280193835758,.square (rt 222) (fs 10 0x184d160b019ebf6e2e9b6b8 0x36a1cf0303690671562e421736810f) none),
(5380839496268,.square (rt 222) (fs 20 0x6234d86c268b0580cf5faf99add5e37174db5c369680c 0x836c0192330aa08e2330aa08e08401f2e31be36b2b436b2b40cd0eb0f9) none),
(233564749245,.square (rt 222) (fs 10 0x184d160b019ebf6e2e9b6b8 0x2e71001c12b302d23d36e04636d072) none),
(7505559010014,.square (rt 223) (fs 8 0x61b097ebe5e37170da 0x26a2680d701b37036f17c1ef) none),
(7058363545558,.square (rt 223) (fs 18 0x188c36134582c05faf99add5e37174db5c369680c 0x37122a22a17130b35106c06c05c1b50e60e61ae20d2cb2cb1d624f) none),
(992017855727,.square (rt 223) (fs 18 0x188c36134582c05faf99add5e37174db5c369680c 0xcc15915928e01a3721d41d405a2fa1321320230b903903902207d) none),
(285252663452,.square (rt 223) (fs 8 0x61b097ebe5e37170da 0x1a637311e10626626914e1d9) none),
(77836453230,.square (rt 224) (fs 17 0xc461b0982c05faf99add5e37174db5c369680c 0x34009609610409610410402d3210af0af1710af17117107305c) none),
(1006102549269,.square (rt 224) (fs 16 0x6230d84c1602fd7cdd5e37174db5c369680c 0x37523d23d11123d1111113742582581802581801800b8073) none),
(16779291126,.profile (rt 197) (ps 19 0x1201101000f00e00d00c00b00a009008007006005004003002001000) (rq 406)),
(10936967975,.profile (rt 197) (ps 19 0x1201101000f00e01e01d01c01b01a019007006018017016015014013) (rq 406)),
(3405978,.profile (rt 197) (ps 19 0x2b01102a00f00e02901d02801b02701902602502402302202102001f) (rq 211)),
(91105026,.profile (rt 197) (ps 19 0x3603502a03400e03303203103002f02e00702502d00402c002001000) (rq 211)),
(105434905071,.profile (rt 198) (ps 18 0x3a01203901003801e01d03001a02e007006005004037021001000) (rq 347)),
(66079303090,.profile (rt 198) (ps 18 0x3a02b01101000e01e01d01b01a02e00700600502300302100101f) (rq 76)),
(192947098118,.profile (rt 198) (ps 18 0x3a01203901003801e03203001a02e00702500500403b021001000) (rq 98)),
(16724263406,.profile (rt 198) (ps 18 0x3a01203901003801e03d03001a02e00703c005004037021001000) (rq 98)),
(24640171343,.profile (rt 198) (ps 18 0x3f01203901003801e01d03001a01902600600500403703e001000) (rq 406)),
(145077681,.profile (rt 198) (ps 18 0x3a02b01101000e01e01d04401a019026025005043037042041040) (rq 211)),
(73200865,.profile (rt 198) (ps 18 0x4d04c03904b04a04901d04802f02e007025047023037046041045) (rq 211)),
(182355542755,.profile (rt 199) (ps 17 0x2b01101000e01e01d01b02f01900702500502300302104101f) (rq 335)),
(12530717221,.profile (rt 199) (ps 17 0x2b03901000e01e01d03002f02e00704e00500403702100101f) (rq 406)),
(318721933,.profile (rt 199) (ps 17 0x1205805705605501d01b01a01905405305205103705000104f) (rq 211)),
(14695450111,.profile (rt 199) (ps 17 0x2b03901000e01e01d03002f02e00705900500403702100101f) (rq 535)),
(613593410427,.profile (rt 200) (ps 16 0x3a01203901003801e05a03001a02e006005004021001000) (rq 413)),
(1592823314,.profile (rt 200) (ps 16 0x3f02b03904b00e04903201b02f02e00604702300204101f) (rq 143)),
(3222851764,.profile (rt 200) (ps 16 0x3a01201101003801e01d03001a019025005004021001000) (rq 692)),
(141311776,.profile (rt 200) (ps 16 0x3f06301101000e06206106005f05e00600505d00205c05b) (rq 211)),
(8637613728,.profile (rt 200) (ps 16 0x3a01203901003801e06403001a02e006005004021001000) (rq 419)),
(111785483,.profile (rt 201) (ps 17 0x3f01206f06e00e06d06c06b01902606a069068067002066065) (rq 211)),
(9011704132,.profile (rt 225) (ps 16 0x2b01107300e01d01b02f07200700600507100307000101f) (rq 593)),
(4321924787,.profile (rt 225) (ps 16 0x2b01104b00e01d01b02f01900707607502307402104101f) (rq 411)),
(24786172267,.profile (rt 225) (ps 16 0x2b01104b00e01d01b02f01900707907802307702104101f) (rq 486)),
(12805280199,.profile (rt 202) (ps 16 0x3a01207b01000e03201c03001a02e07a00502300200101f) (rq 102)),
(104225721058,.profile (rt 202) (ps 16 0x3a01203901007e03201c03001a02e07d07c02300200101f) (rq 143)),
(39169630370,.profile (rt 202) (ps 16 0x3a01203901003803201c03001a02e08000502300200107f) (rq 406)),
(39489489622,.profile (rt 202) (ps 16 0x3a08101101000e01d01c03001a01902500502302100101f) (rq 406)),
(186771455739,.profile (rt 202) (ps 16 0x3f02b01101000e01d08303001a019082005004021001000) (rq 220)),
(1010820302288,.profile (rt 202) (ps 16 0x3f02b01101000e01d08303001a019084005004021001000) (rq 220)),
(263376642,.profile (rt 202) (ps 16 0x3f02b08d08c08b08a08908802f01908704708608500101f) (rq 211)),
(74624862478,.profile (rt 202) (ps 16 0x3f02b01101000e01d08303001a01908e005004021001000) (rq 124)),
(45898821,.profile (rt 202) (ps 16 0x9409309209103803201c03001a02e00604700409008f000) (rq 211)),
(10500984,.profile (rt 202) (ps 16 0x3f02b03904b00e09b09a09902f01909804709709609501f) (rq 211)),
(996727085520,.profile (rt 226) (ps 15 0x1203901003803201c03001a02e006047004002001000) (rq 102)),
(471989601076,.profile (rt 203) (ps 15 0x3a02b01101000e01d03001a01902500502302100101f) (rq 61)),
(129374560001,.profile (rt 203) (ps 15 0x3a01201101003801d03001a019025005004021001000) (rq 67)),
(129583852257,.profile (rt 203) (ps 15 0x3a01203901003803203001a02e02509e09d09c001000) (rq 350)),
(465883162,.profile (rt 203) (ps 15 0x3a02b0a704b0a60a50a402f0a30a20a10230210a009f) (rq 211)),
(27140451,.profile (rt 203) (ps 15 0xb00af0ae0100ad0ac0ab0aa0a90250a8004002001000) (rq 211)),
(29942575072,.profile (rt 203) (ps 15 0x3a02b01101000e01d03001a0190250050b102100101f) (rq 535)),
(14536907,.profile (rt 227) (ps 14 0xba0b90b80b70380b60b50b402e0060230b30b2000) (rq 211)),
(133518769,.profile (rt 227) (ps 14 0xc40c30c20c10380c00bf0be02e0060bd0bc0bb000) (rq 211)),
(178416456817,.profile (rt 213) (ps 20 0x3a02b01104b00e03201b02e0070cb0ca0c90c80230030020c70c60c501f) (rq 692)),
(149073464,.profile (rt 213) (ps 20 0xd70d60d50d40d30320300d20d10d00cf0050ce0040030020cd0010cc000) (rq 211)),
(20217868,.profile (rt 213) (ps 20 0x3f0120110100e10e00df0de0070060dd0dc0ce0db0030020da0d90cc0d8) (rq 211)),
(18675353610,.profile (rt 213) (ps 20 0x3a02b01104b00e03201b02e0070e40ca0e30c80230030020c70e20c501f) (rq 350)),
(55705678892,.profile (rt 214) (ps 18 0x3a01203901000e01d0300190250dd0050ce0e50210da0410cc01f) (rq 385)),
(3674549526,.profile (rt 214) (ps 18 0x3a02b01101000e01d0300190250dd0050ce0040210da0010c501f) (rq 98)),
(152761167,.profile (rt 214) (ps 18 0xef0ee0390ed0380320ec02e0060dd0eb0ea0040e90e80e70e6000) (rq 211)),
(2363175,.profile (rt 216) (ps 16 0xf601201101000e01d01b0190f50f40230f30f20f10f001f) (rq 211)),
(1495061,.profile (rt 216) (ps 16 0x3f0fc0fb0100380fa01b0f90060f80f70020da0010cc000) (rq 211)),
(1559637716,.profile (rt 228) (ps 15 0x3a1000fb0100380ff0fe0190250230210da0010cc0fd) (rq 124)),
(195915061227,.profile (rt 222) (ps 22 0x3901010600e10501d10401b1030190261020060470ce0230371010210410cc01f) (rq 421)),
(22278607,.profile (rt 222) (ps 22 0x1101011103811010f10e10d10c01910b10200610a109004037108002001107000) (rq 211)),
(75604724,.profile (rt 222) (ps 22 0x1101010600e11d11c11b11a1190191181171161150ce00411410100211311205b) (rq 211)),
(75856426,.profile (rt 222) (ps 22 0x3904b12f03812e12d12c12b10312a12912812712612512412312212112011f11e) (rq 211)),
(137635219,.profile (rt 223) (ps 20 0x13801013700e13601d13501b1190191341331321310231300210410cc01f) (rq 211)),
(64358484,.profile (rt 223) (ps 20 0x3904b14514414303212c14214114013f02504713e13d00313c13b13a139) (rq 211)),
(49434167,.profile (rt 223) (ps 20 0x1101015215115014f14e14d14c14b00700614a0ce1491481471460cc000) (rq 211)),
(66050587974,.profile (rt 224) (ps 19 0x1104b10615515403215303010302e0070060050040030020010c5000) (rq 220)),
(50025263724,.profile (rt 224) (ps 19 0x1104b10615815703215603010302e0070060050040030020010c5000) (rq 220)),
(51523590,.profile (rt 224) (ps 19 0x16516410600e16316213516116001902615f15e15d15c15b15a15901f) (rq 211)),
(5978626317,.profile (rt 224) (ps 19 0x1104b10616816703216603010302e0070060050040030020010c5000) (rq 11))]
end Sparse128.Data
namespace Sparse128
structure State where
  colors : List (Fin 3)
  mask : ℕ
  bits : List ℕ
  deriving DecidableEq, Ord, Repr, Inhabited
def stateVal (X : Pattern → ℚ) (s : State) : ℚ := ieFold X s.colors s.mask s.bits
def states (M : ℤ) (ts : List Term) : Lin State := ts.map fun t =>
  (⟨t.required.colors, t.required.mask,fBits t.required t.absent⟩,⌈(M:ℚ)*t.coeff⌉)
theorem states_val (X : Pattern → ℚ) (M : ℤ) (ts : List Term) :
    lVal (stateVal X) (states M ts) = intEval X (roundedTerms M ts) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change (↑⌈(M:ℚ)*t.coeff⌉:ℚ) * _ + lVal _ (states M ts) =
      intEval X (expandIE t.required.colors t.required.mask _ (fBits t.required t.absent) ++ roundedTerms M ts)
    rw [intEval_append,expandIE_eval,ih]; rfl
def srcStates (C : List (ℤ × Row)) : Lin State := C.flatMap fun p => states (10*p.1) (terms p.2)
theorem source_val (X : Pattern → ℚ) (C : List (ℤ × Row)) :
    lVal (stateVal X) (srcStates C) = intEval X (capped C) := by
  induction C with
  | nil => rfl
  | cons p tail ih =>
    change lVal (stateVal X) (states _ (terms p.2) ++ srcStates tail) =
      intEval X (roundedTerms _ (terms p.2) ++ capped tail)
    rw [linVal_append,intEval_append,states_val,ih]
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
    lVal (finalVal X) e ≤ (upperCost e : ℚ) := by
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
theorem bitIndex_ge_left {n i j : ℕ} (h : n ≤ i) : nbits n ≤ bitIdx i j := by
  apply le_trans (nbits_mono (h.trans (Nat.le_max_left _ _)))
  exact Nat.le_add_right _ _
theorem bitIndex_ge_right {n i j : ℕ} (h : n ≤ j) : nbits n ≤ bitIdx i j := by
  apply le_trans (nbits_mono (h.trans (Nat.le_max_right _ _)))
  exact Nat.le_add_right _ _
theorem prefix_rule (adj : V → V → Prop) (t : ℕ → Prop)
    (ht : ∀ z, nbits n ≤ z → ¬t z) (a : Fin n → V) (b : Fin k → V) :
    (∀ i j : Fin (n+k), i ≠ j → t (bitIdx i.val j.val) →
        adj (Fin.append a b i) (Fin.append a b j)) ↔
      ∀ i j : Fin n, i≠j → t (bitIdx i.val j.val) → adj (a i) (a j) := by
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
    fBits ⟨cl++cs,req⟩ mask = fBits ⟨cl,req⟩ mask := by
  unfold fBits allIndices
  apply filter_range_stable
  · exact nbits_mono (by simp)
  · intro j hj
    have hh := Nat.testBit_lt_two_pow (lt_of_lt_of_le hm
      (Nat.pow_le_pow_right (by decide : 0<2) hj))
    simp [hh]
theorem forb_small (cl : List (Fin 3)) (req mask z : ℕ)
    (hz : z ∈ fBits ⟨cl,req⟩ mask) : z < nbits cl.length := by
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
    ∀ z ∈ fBits p mask, ¬bitEvent adj p.colors.length z a
theorem I_eq_named (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (p : Pattern) (mask : ℕ) :
    I (X w color adj) p mask = named w (fun σ x => χ (obsP color adj p mask σ x)) := by
  unfold I
  rw [ieFold_sound]
  unfold observation χ obsP
  congr 1
  funext σ x
  split_ifs <;> rfl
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
  have hbit (z) (hz : z ∈ fBits root mask) :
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
theorem bitIndex_order {i j : ℕ} (h : j ≤ i) : bitIdx i j = nbits i+j := by
  simp [bitIdx,nbits,max_eq_left h,min_eq_right h]
theorem bitIndex_symm (i j : ℕ) : bitIdx i j = bitIdx j i := by
  simp only [bitIdx,max_comm i j,min_comm i j]
theorem bitIndex_less {i j n : ℕ} (i0 : i < n) (j0 : j < n) (hij : i ≠ j) :
    bitIdx i j < nbits n := by
  have hh (i j : ℕ) (h : j < i) (hi : i < n) : bitIdx i j < nbits n := by
    rw [bitIndex_order h.le]
    have h1 := nbits_mono (Nat.succ_le_of_lt hi)
    rw [nbits_succ] at h1
    omega
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · rw [bitIndex_symm]; exact hh _ _ h j0
  · exact hh _ _ h i0
theorem bitIndex_pair {i j u v : ℕ} (hij : i ≠ j) (huv : u ≠ v)
    (e : bitIdx i j = bitIdx u v) : (i=u ∧ j=v) ∨ (i=v ∧ j=u) := by
  have core (a b c d : ℕ) (hb : b<a) (hd : d<c) (he : bitIdx a b=bitIdx c d) :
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
    bitEvent adj n (bitIdx i.val j.val) x ↔ adj (x i) (x j) := by
  constructor
  · exact fun h => h i j hij rfl
  · intro h p q hpq he
    rcases bitIndex_pair (fun e => hij (Fin.ext e)) (fun e => hpq (Fin.ext e)) he with
      ⟨a,b⟩ | ⟨a,b⟩
    · simpa only [← Fin.ext a, ← Fin.ext b] using h
    · simpa only [← Fin.ext a, ← Fin.ext b] using hs _ _ h
end Sparse128
namespace Sparse128
def edgeAgree {n m : ℕ} (e : Fin n ≃ Fin m) (g h : ℕ) : Prop :=
  ∀ i j : Fin n, i≠j → g.testBit (bitIdx i.val j.val) = h.testBit (bitIdx (e i).val (e j).val)
def bitAgree {n m : ℕ} (e : Fin n ≃ Fin m) (z u : ℕ) : Prop :=
  ∀ i j : Fin n, i≠j → (z=bitIdx i.val j.val ↔ u=bitIdx (e i).val (e j).val)
theorem agree_or {n m : ℕ} {e : Fin n ≃ Fin m} {g h z u : ℕ}
    (hg : edgeAgree e g h) (hz : bitAgree e z u) :
    edgeAgree e (g ||| 2^z) (h ||| 2^u) := by
  intro i j hij
  simp only [Nat.testBit_or,Nat.testBit_two_pow,hg i j hij]
  exact congrArg (fun b => h.testBit (bitIdx (e i).val (e j).val) || b) (decide_eq_decide.mpr (hz i j hij))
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
    (hf : ∀ i j : Fin n, i≠j → f (bitIdx i.val j.val) = bitIdx (e i).val (e j).val)
    (hb : ∀ i j : Fin n, i≠j → b (bitIdx (e i).val (e j).val) = bitIdx i.val j.val) :
    bitAgree e z (f z) := by
  intro i j hij
  constructor
  · intro h; rw [h,hf i j hij]
  · intro h; rw [← hz,h,hb i j hij]
end Sparse128
namespace Sparse128
structure Shape where
  target : List (Fin 3)
  pos : ℕ
  col : ℕ
  fwd : ℕ
  back : ℕ
  deriving Inhabited,Repr,DecidableEq
def look (t : ℕ) (i : ℕ) := (t >>> (4*i)) % 16
def goodShape (c : List (Fin 3)) (t : Shape) : Bool :=
  if hl : c.length=t.target.length then
    let e := (decodeSwaps _ t.pos).trans (finCongr hl)
    let σ := decodeSwaps 3 t.col
    decide ((∀ i, c.get i = σ (t.target.get (e i))) ∧
      (∀ i j : Fin c.length, i≠j →
        look t.fwd (bitIdx i.val j.val) = bitIdx (e i).val (e j).val ∧
        look t.back (bitIdx (e i).val (e j).val) = bitIdx i.val j.val))
  else false
end Sparse128
namespace Sparse128
inductive Pat (α : Type) where
  | empty
  | leaf (rep : ℕ) (xs : Lin α)
  | fork (rep bit : ℕ) (lo hi : Pat α)
  deriving Inhabited
def patVal (x : α → ℚ) : Pat α → ℚ
  | .empty => 0
  | .leaf _ e => lVal x e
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
theorem val_patDump (x : α → ℚ) (p : Pat α) : lVal x (patDump p) = patVal x p := by
  induction p <;> simp_all [patDump,patVal]
def patPack [DecidableEq α] (key : α → ℕ) (xs : Lin α) : Lin α :=
  patDump (xs.foldl (fun r v => insPat (key v.1) v r) .empty)
theorem val_patPack [DecidableEq α] (x : α → ℚ) (key : α → ℕ) (e : Lin α) :
    lVal x (patPack key e) = lVal x e := by
  have hh (t : Lin α) (p : Pat α) :
      patVal x (t.foldl (fun q v => insPat (key v.1) v q) p) = lVal x t + patVal x p := by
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
def descBits (b : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => if b.testBit n then n :: descBits b n else descBits b n
inductive Wire where
  | compact (c : List (Fin 3)) (g b : ℕ)
  | spill (s : State)
  deriving DecidableEq, BEq, Repr, Inhabited
end Sparse128
namespace Sparse128
def tableOfGeo : Nat := 0x40414142434342444345464648404a484c494547464b494c484a404d4e4e509e5250545155a357a54041594240555c565d45de58dd4d4d4f4e53515450529e5b565c584ddc5ddb455557a359da42a5414063646466a268666a676b9d6d9b6f7071726f6b756c7677d96ed8637a8f7c8d7e7f80817e888485864086878488898a848c7e8d868f407a917b9293d77dd6969798d59a6f9bd49d9e83d3a0d2a2a3a4a54063656469676a6668a2746c756e63d176d0776b6d9d71cf729b706f907b917d96ce92cd9383a0cca440a5cba3a297ca98c99e9d9a9b6f7a7c8f80c8818d7f7e89c78ac6408f8c8d7e8885848788848686404086868483858487887e7d7f7b7a7c81807a7e8c8d8a89c58fc4406f6e706c6b6d72716b6766686463646a6667777666756b6c646e636f9a9b9897c39dc29e9392c1917a7bc07d96a2bfa3be83a0a5a4634058415655574259555150524e4d4e545051455d505c55564e584d49484a4645464c4849434243414041444243494b4c4745464a48404d5848565b5c465d455153544f4d4e52509e4359425755a341a54040a4a5a083bda3bca2967dbb7b9091ba92939eb99db897989b9a4d636eb76c7475b6767767696a6563646866a2b571726d6b9d709b6f40b48fb3898a8d8c45b280817c7a8f7f8d7e888742858884418640404186428887848583458d8c8f40b18ab0897e7f7d81af807b7c7a4d9b9a9d9eae98ad97a2a3aca563a4aba08393aa92a9967d917b7a6f706e72a8716c6d6b77a776a6636e756c6b6768666a676664646363a5a4a3a2a1a09f839e9d9c9b4d9a99989796957d9493927b9190408f8e8d458c8b8a898842874140868584838281807f7e7d7c7b7a63796e7877766c7574737271706f6e6d6c6b676a6968676665646340415842625956575545615d604d585c56555152505451504e4e4d4d5f585e455d565c5b5a42594140585756555154535251504f4e4d494a484c4948464645494c4b4a49484746454343424443424141401314141516161517161819191b13141b1518181a191d18151b141320212123243a233b20292a382c132c392a13293d3f3c24373e361320222126203b233a242f3f3d3e13353c332429382a392e2a2c2c13132c2c2a292b2a2d1324232521202127232024323730293f363e20131b1c1918191e1b181615161413141715161f1d151a1819141b13133435312f3d333c1828263b2220213a23242e391538292a142c1313142c15132d2a2b2918373236203430312924252327282321212020353433183231302f2e152d14132c2b2a29282726252423222120131c1b1e1f1b1919181f1e1d1c131b1a191816161517161514141307080809070a090b070c120d1107110f12070c0e12100712111107070f110d0c0d120f0c0a090a0807080b09070710090e0c1208110707080f090c0f0d0d0c0c091008070f0e0d0c0a0a090b0a0908080701020203010103060101030302010202030101050304010302020100000000000000000000000000
def cmpMaps : Nat := 0xedbca9786453201edbca9786453201edacb9687354102edbac9768435021ecbda8796251403ebdca7986420531ecadb8697152304ebdac7968402351ebadc7698042315ebadc7698042315debca9453786201debca9453786201deacb9354687102debac9435768021cebda8251796403dbeca4953720861ceadb8152697304dbeac4935702681becda7240896513dbcea4593270816aecdb6130897524dbcae4539207186beadc7042698315dbaec4395072618aebdc6031798425dbace4359027168dcbea5493281706bedca7420986531dcaeb5394182607bedac7402968351dbaec4395072618beadc7042698315cdbea5281493706bdeca4720953861cdaeb5182394607bdeac4702935681bdcea4270593816bdcea4270593816adceb3160594827bdcae4207539186bdaec4072395618bdaec4072395618adbec3061495728bdace4027359168cbaed2185074639baedc0742631985bcaed2074185639badec0472361958acbed1063285749badce04273165989e786d453bca201d9453ebca7862019e687d354acb102d9435ebac7680218e796c251bda403d4953beca7208618e697c152adb304d4935beac7026817e896b240cda513d4593bcea2708166e897a130cdb524d4539bcae2071867e698b042adc315d4395baec0726186e798a031bdc425d4359bace0271685d493c281bea7064d953b720eca8615d394c182aeb6074d935b702eac6814d593b270cea8164d593b270cea8163d594a160ceb8274d539b207cae1864d395b072aec6184d395b072aec6183d495a061bec7284d359b027ace1682c581b470dea93645d932b70c81ea61c582a360deb94745d392b07c18ae60b472a361dec958453d920b71c8a6e2c185b074aed63943d950b72a61ec81c285a063bed74943d590b27a16ce80b274a163ced859435d902b71a6c8e987e654d32c1b0ab7420edca986531986e753d41c2a0bb7402edac968351976e843d50b2a1cb7042eadc698315897e652c14d3b0ab4720deca953861896e751c23d4a0bb4702deac935681798e642b05d3c1ab4270dcea593816698e731a05d4c2bb4207dcae539186796e840b23d5a1cb4072daec395618697e830a14d5b2cb4027dace359168876e921c50b4a3db0742aedc631985786e920b41c5a3db0472adec361958687e910a32c5b4db0427adce316598eadcb6987310542ecbad8769215043e6987adcb310542e8769cbad215043ebdca7986420531ecbda8796251403dceba5943821760cedba8521976430594d382c17e6b0a4b720d953eca861e7986bdca420531e8796cbda251403593d481c26e7a0b4b702d935eac681ecdba8976521430ecdba8976521430dbeca4953720861cebda8251796403495d372b08e6c1a4b270d593cea816daecb3954610872cebad8215769043d3954aecb6108728e769c215bad043395d461a08e7c2b4b207d539cae186d4953beca7208618e796c251bda40395d438e76c21ba08c521e976dba430e8976cdba521430e8976cdba521430493d570b26e8a1c4b072d395aec618394d560a17e8b2c4b027d359ace168d5943ceba8217608e976c521dba43094d537e86b20ca18c251e796bda40393d546e87a10cb28c215e769bad0439d543e876cba2109d543e876cba210cbeda2851740963cbeda2851740963285c174b09e6d3a42b705d93c81ea6caedb1852630974cbead2815704693c1852aedb63097487e692c15b04ad3185c263a09e7d4b42b075d39c18ae6c2851beda74096387e962c51b40da385c219e76d43ba085c219e76d43ba0baedc0742631985cbaed2185074639b0742aedc631985876e921c50b4a3daedcb6310987542dcbae5439218076a0631bedc7429858769e215c04b3adbedca7420986531dcbea549328170698e765d43c21ba0c8521edba976430074b263a19e8d5c420b753d91c8a6eb2740ceda851963879e625c14b0d3a74b209e86d53ca1852c197e64d3b0aa1630cedb8529748796e251c40b3dacedba8521976430dceba594382176097e864d53b20ca1c8251ebda79640363a109e87d54cb28521c976e43d0ba96e873d54a10cb2c8215ebad7690439e876d543cba210d9543ecba876210281c570b46e9a3d40b723d95a61ec8182c560a37e9b4d40b273d59a16ce8c5821deba94376089e765c21d43ba082c517e96b40da382c517e96b40da381c526e97a30db482c157e69b04ad38c521e976dba43095d438e76c21ba0072b461a38e9c5d402b735d91a6c8eb4720deca953861897e652c14d3b0a72b408e96c51da3825c179e64b0d3aa3610decb9548728976e521c43d0badecba9543876210decba954387621087e962c51b40da3c2851beda74096361a308e97c52db48251c796e40b3da86e971c52a30db4c2815bead7046938e976c521dba430d5943ceba82176070b426e98a31dc5821c576e90b4a3d7b420e986dca531954d387e62c1b0a60a317e98b42dc58215c769e04b3ad76e980b42a31dc5c2185baed0746397e986b420dca531d5493cbea2817066a310e987dcb5429543d876e21c0ba6e987a310dcb542d5439cbae218076e9876dcba543210e9876dcba543210543d921c80b7a6e0b742a631edc985453d920b71c8a6e0b472a361dec958354d910a62c8b7e0b427a316dce598251c840b73d9a6e04b723a61d95ec8152c830a64d9b7e04b273a16d59ce852c814d93b70ea628c517b40e96da351c823d94a60eb728c157b04e69ad35c821d943eba76059d438c21e76ba0042b731a65d9c8e042b731a65d9c8e42b705d93c81ea6285c174b09e6d3a54d932c81b70ea62c851b740eda96331a605d94c82eb72851c740b96e3da53d941c82a60eb72c815b704ead6935d943c821eba7605d943c821eba76040b723d95a61ec8281c570b46e9a3d4b720d953eca861594d382c17e6b0a30a614d95b72ec82815c704b69e3ad43d950b72a61ec82c185b074aed6394d953b720eca8615d493c281bea7063a610d954ecb8725943d821c76e0ba3d954a610ecb8725d439c218bae076d9543ecba8762109e876d543cba21020b741c85a63ed9218c507b46a3e9d2b740c851eda963549d328c17b0e6a10a632c85b74ed92185c074b63a9ed21c850b74a63ed921c850b74a63ed92c851b740eda96354d932c81b70ea61a630c852edb9745493d281c70b6ea1c852a630edb97454d392c18b07ae6c8521edba97643098e765d43c21ba00a631b742edc9855439d218c07b6ae0b742a631edc985543d921c80b7a6eb7420edca986531987e654d32c1b0aa6310edcb9875429876e543d21c0baedcba9876543210edcba9876543210000009453786201000009453786201000009354687102000009435768021000008251796403000004953720861000008152697304000004935702681000007240896513000004593270816000006130897524000004539207186000007042698315000004395072618000006031798425000004359027168000009786453201000009786453201000009687354102000009768435021000008796251403000007986420531000005493281706000007420986531000008697152304000007968402351000005281493706000004720953861000005394182607000007402968351000005182394607000004702935681000005821943760000005821943760000007698042315000007698042315000004270593816000004270593816000006987310542000008769215043000003160594827000004207539186000007986420531000008796251403000005943821760000008521976430000004395072618000007042698315000004072395618000004072395618000004720953861000005281493706000003061495728000004027359168000008976521430000008976521430000004953720861000008251796403000003610954872000005218439076000003954610872000008215769043000009543876210000009543876210000002185074639000000742631985000002074185639000000472361958000002740851963000002581470936000001063285749000000427316598000002851740963000002851740963000001630852974000002518407396000001852630974000002815704693000008521976430000005943821760000000631742985000002158047369000000742631985000002185074639000007420986531000005493281706000006310987542000005439218076000009876543210000009876543210000000000453201000000000453201000000000354102000000000435021000000000240513000000000240513000000000251403000000000420531000000000130524000000000204153000000000152304000000000402351000000000521430000000000521430000000000031425000000000024135000000000042315000000000042315000000000420531000000000251403000000000310542000000000215043000000000543210000000000543210000000000000120000000000000120000000000000021000000000000102000000000000012000000000000012000000000000201000000000000201000000000000102000000000000021000000000000210000000000000210000000000000000000000000000000
def usedWord : Nat := 0xd924825b24904b6412086c92412d924825b20904a6412090002412d904825b0490412092090000002d924824904904b6412094c824120804825b20904a6002000000402000080530010002002010400002980482010080402002086cb2592d964b25b2096436492092492592d904b2530090402012090402410d964b2492496482012096c92412c9f
end Sparse128
namespace Sparse128
def unWord : ℕ → ℕ → List (Fin 3)
  | 0,_ => []
  | n+1,w => if w=0 then [] else ⟨(w-1)%3,by omega⟩ :: unWord n ((w-1)/3)
theorem unWord_ok (c : List (Fin 3)) (n : ℕ) (h : c.length≤ n) :
    unWord n (cWord c) = c := by
  induction n generalizing c with
  | zero =>
    have : c=[] := List.length_eq_zero_iff.mp (by omega)
    simp [this,unWord]
  | succ n ih =>
    cases c with
    | nil => simp [cWord,unWord]
    | cons u us =>
      simp only [cWord,unWord]
      have hpos : 1+u.val+3*cWord us ≠ 0 := by omega
      simp only [hpos,reduceIte]
      congr 1
      · apply Fin.ext; change (1+u.val+3*cWord us-1)%3=u.val; omega
      · have hdiv : (1+u.val+3*cWord us-1)/3=cWord us := by omega
        rw [hdiv]; exact ih _ (by simpa using h)
def qShape (c : List (Fin 3)) : Shape :=
  let w := cWord c
  let cw := colorTemplate w
  let e := pEnt cmpMaps (pEnt tableOfGeo w 8) 120
  ⟨colorList (pEnt shapeTemplates (field cw 0 5) 74),
    field cw 5 18,field cw 23 9, e%2^60,e>>>60⟩
def goodWord (w : ℕ) : Bool :=
  if usedWord.testBit w then goodShape (unWord 6 w) (qShape (unWord 6 w)) else true
def geometryValid := ∀ w : Fin 1093, goodWord w.val = true
end Sparse128
namespace Sparse128
def wordSh : Nat := 0x16ad6b49d674ad274946718d6749c6348cab49d2519c634946548c6309c6318c2308d6749c6348ca718c6308c2348ca308ca34ad274946718d251952318c2718c6308c234946548c63095234ace338c6308ce308c6718c6308c2318c2338c2318c2308c6319d6749c6348ca718c6308c2348ca308ca349c6318c2308c6308ce308c6308c2318c6748ca308ca348c2308c6319ca348c6749d6b49d2519c634946548c6309c6318c2308d251952318c2548d2b38ce318c2338c2319c6318c2308c6308ce308c6308c2318c674946548c63095234ace338c6308ce308c6548d2b38ce34aceb6aceb48ce33ad234946308ce308c6338ceb48d2508c634946549c6318c2308c6308ce308c6308c2318c6718c2338c2318ce33ad234942318d251952308c2318c6708c634946548c67195274ad6749c6348ca718c6308c2348ca308ca349c6318c2308c6308ce308c6308c2318c6748ca308ca348c2308c6319ca348c6749d6718c6308c2318c2338c2318c2308c6319c6308ce308c6338ceb48d2508c634946548c2308c6319c2318d251952319c6549d2b48ca308ca348c2308c6319ca348c6749d6308c2318c6708c634946548c67195274aca348c6749d6319c6549d2b49d674ad6b67b9ce6b1cc6b9ac6b56c5adcc6b16b6adae6b1ad5b16b6b56d7316c5b16b5b16b5b1cc6b16b6adac5ad6c5ad6c6adab5b1ac739ac6b56c5adad5b5cc5b16c5ad6c5ad6c6b56d7316c5b5cc73dcc7356c5b1cd5b5ac5ad6c5ad6c5b16c7356d6ad6c5b5ac6b9cc6b16b6adac5ad6c5ad6c6adab5b1ac7316b5b16b5b16c5b1cd5b5ab5b16d6b1ae6adab5b1ac72d6c5b5ac6b9ac731ae739ea4a5283a4e84a0e849ce73a4e839ce83a5283a12739ce849d2a49d2839ce74a0e84a4e839ce83a4e739d283a1283a4e84a52a314a5290a4294a4298a4294a4290a5294c3108431084308420
def wordMono : Nat := 0x7ffff769eed3bb57321e641ddab9907321ddb3aa4b548664cc40f88133246202c403bb675486a92cc918807101664cc409881eee3d98cb309554a88cd110aa854422880cce19155228223a403f8069118201540219983222244144508033004a222400c800f771ecc2598caa8544068845552a2214466660c88291111112003c00c88a1004a00ccce1914122aa2304021805511d201a403f787ee1d1c1a34aa61c2c281a1530606042b4654a929104b18871d0c225084284840560ca85050249221060a082481881110039e0734986810b4912d92520580892412011e422da859007b407fe0ed0390036a064238045240a020d200b6414906040498081ce0398443018520886090882824414080c8d01128424202c201c7031814400a901191842218041504a001c202a821a0074007ef0fdc1a38746854c08583034aa6140c38560ca81250a09031003a04449108209060ad195220a5492842101428496310c221c7380e6030c22141220324140a411088218230844150860086800fc03a04a00154038468089081284144008c81520b0806300e39e0734086930b01120124905a4894812d91c0228085240604040e0930348029205b23c845900b6a0e400c841b507b407680ffc1ff87b407682da87908b2006d41c8019092d92d244a40d261e0734084920b01120105b21a401490a481c0228081260604040e871d2c6218452a4b46548821424a108405870b4aa6140e1d1e1fb83460c0d0a9810a0c1491082094282c19502481112062007038e16100c609421a0224200a9051002324304a4110883088701cc0610502824406407084a001542180610882a00e810d001fc03f88e900d24554ce1914100aa2304021a233554a888598cbb8f66128845542a2030066228401291113306441400c8889001f103e64cc409aa4b76cea90c4059923100f321eed5cc83dda7ffff769cc83bb57321c40399231016a90ddb3aa4b102664cc40f001e222400c91053306444401288a10066880d542a2116612ee3d98ca221554a88cc02188c100aa4504ce1915500d223a403f007e10d003a082a1842218005504a001c24064a0910503018701cc2210882904430408c851002a424206808942031816100e3a007481881114092c1950a0820924420c16042d0a98303834787ee1d185034aa61c2840528421425220b4654a921844b18871c1038604049828087008a4805241a4016c92012c044920d021e0734984a40b4912d906421c801b50b201e422da81da07b407fe0ffc1da07b406d40c843900b6a16403c8416c82920d20093010386041490280870092d925205a4892412012c046930d021e07038e06302c20152023214404a109081a02038405504a000e800fc21a08601054308486090882904414080c941230886030e03a1c7430896310a121014a10a5494882d19418282092442044400e903142828125832c38585034aa60c0c085a1538747068f0fc01f8074086802a807084a010542180610811902a414400c601c70b0824204a10d0120324140a09108821825208c061844380e081c126060405240b643480a0214903804190836a0e400ed01ff87b416402da879092012490580894812d92d246810d261e07400e81112062082418292214092850583284050a125084308871d2c6291052a4b465810b0606854c281870b4aa7068e1d1e1fc03f806911d2015402188c122aa4504ce18033004a228400c800f11124444882998344668885552a2114406aa1598cb309771e003c00c8889004a00cc45091052222660c0218055118201a403f88e922824554ce1a2034422aa15110a233554acc2598cbb8f881f102664cc40588073246a92d521bb67100e202cc918813103e64cd521aa4b76cf321e641ddab9907321eed5eed3dda7fff07fe0ed01da036a06420c801b5032006420b6414902900498081c10202480404080416c82900524092010082020498081010381c7031806100a9011902200508084010101c202a80500074007e00d0030002a00420304044008200a0006400900440018001c0e3818403180508080810802a4044008c80c101040220022000700180140009001901c202800550060004200a803a0034007e00fc03a003401540384050002a00c0008408c8152022006300e3818402100508080801900a0004804400c1010400300220007040e0930102029205b20a40101024804020c841b5032007680ffc1da032006d40c84100824804040a4016c82920408093010380070088003004100c1011000480280019020205080840184038e0630088015202320084030002a01400384055003400e800fc01f803400e800a801080600154028007080190024014000600070088022004100c1023204400a90108020205080c60184038e001c006004400240064028008201100304010802a00c000d001f8074014002a8070810102100508088011902a406100c601c7040e0810126020204020920149029005b2080410102480408081c126029005240b64190832006d40c80190836a07680ed01ff803f006800d00150021004000a8010002100320048008000c000e0010004000200020064008001200100004001000c0008001c003800c0008004800c80100004002000080210054008001a003f00680080015002100020020001001000320048002000c000e001c002000c00040004004001200200064000800200100010003800c0020004800c8021004000a80100021005400d001a003f000e001000200020002000000100000002000400100000008001c0020000000400040008000000400000008002000800100038001000000000000001000000000000001000000000000000
def shIdx (c : List (Fin 3)) := pEnt wordSh (cWord c) 5 % 23
def inSh (sid : ℕ) (e : Lin State) := e.filter fun p => shIdx p.1.colors == sid
def badMono (s : State) (i j : Nat) := monoPass ⟨s.colors,s.mask⟩ i j
def badAnchor (s : State) : Option (ℕ×ℕ) :=
  if (s.mask &&& (pEnt wordMono (cWord s.colors) 15)) = 0 then none
  else (edgePairs s.colors.length).find? fun ij => badMono s ij.1 ij.2
theorem sum_shapes (X : State → ℚ) (e : Lin State) :
    (∑ i : Fin 23, lVal X (inSh i.val e)) = lVal X e := by
  induction e with
  | nil => simp [inSh]
  | cons p tail ih =>
    let j : Fin 23 := ⟨shIdx p.1.colors, Nat.mod_lt _ (by decide)⟩
    have hh (i : Fin 23) : lVal X (inSh i.val (p::tail)) =
        (if i=j then (p.2:ℚ)*X p.1 else 0) + lVal X (inSh i.val tail) := by
      by_cases h : i=j
      · subst i; simp [inSh,j]
      · have hk : shIdx p.1.colors ≠ i.val := fun e => h (Fin.ext e.symm)
        simp [inSh,h,hk]
    simp only [hh,Finset.sum_add_distrib,ih,linVal_cons]
    simp
end Sparse128
namespace Sparse128
def shapeHit (m : ℕ) (tr : ℤ × Row) : Bool :=
 (terms tr.2).all fun t => m.testBit (shIdx t.required.colors)
def admissible (get : ℕ → ℕ) : ℕ → List (ℤ × Row) → Prop
 | _, [] => True
 | j, p :: q => shapeHit (get j) p = true ∧ admissible get (j+1) q
def sRows (get : ℕ → ℕ) (sid : ℕ) : ℕ → List (ℤ × Row) → List (ℤ × Row)
 | _, [] => []
 | j, p :: q =>
    let tail := sRows get sid (j+1) q
    if (get j).testBit sid then p::tail else tail
lemma inShape_source_cons (p : ℤ × Row) (q : List (ℤ × Row)) (sid : ℕ) :
 inSh sid (srcStates (p::q)) =
    inSh sid (states (10*p.1) (terms p.2)) ++ inSh sid (srcStates q) := by
 simp [inSh,srcStates,List.filter_append]
lemma inShape_miss (m sid : ℕ) (p : ℤ × Row) (h : shapeHit m p = true) (hs : m.testBit sid = false) :
 inSh sid (states (10*p.1) (terms p.2)) = [] := by
 apply List.filter_eq_nil_iff.mpr
 intro v hv
 rcases List.mem_map.mp hv with ⟨t,ht,rfl⟩
 intro he
 have he' : shIdx t.required.colors = sid := beq_iff_eq.mp he
 have hb := List.all_eq_true.mp h t ht
 rw [he',hs] at hb
 contradiction
theorem inShape_slim (get : ℕ → ℕ) (sid j : ℕ) (c : List (ℤ × Row)) (h : admissible get j c) :
 inSh sid (srcStates (sRows get sid j c)) = inSh sid (srcStates c) := by
 induction c generalizing j with
 | nil => rfl
 | cons p q ih =>
   have h1 := h.1
   have h2 := h.2
   simp only [sRows]
   split
   · rw [inShape_source_cons,inShape_source_cons,ih _ h2]
   · rename_i hn
     have hh : (get j).testBit sid = false := Bool.eq_false_iff.mpr hn
     rw [inShape_source_cons,inShape_miss _ _ _ h1 hh,List.nil_append,ih _ h2]
end Sparse128
namespace Sparse128
def blockCodesBase : Nat := 0x7e8ba166ca98c98d5e2d7ccd400514a402f8e205650f579ac7a4de6c19440696f8d300300896c7d8f73ccd3126d9a2775c1d0e00356cf7d5800021f19983a749fdd1d6e0081532eca080689d7042df8b2d8d0a6920004096608cc00fda7b9298010eaeb32af03172d4e95e07341631af8050f943b47ae02c2035971bfffe75be2c16b000ece1db4604e2a82a463f57ffa499260ac2e8393b05396ff9056003fa4c353c2ad89096fd8023e5ea033108909a791011952f6ae50005291ccdf80001e2c16c23f53e6ace6043cf35a9904e64423d5e012a422e570002e8e9a9881596ce8534005207b056985e60aa35efc7b3a1cd1a6f343d8a4360171edb8605f73fff9d5e9d1828b559e9c9e5473b77222501858002289b130d117685e026884e99dafd80a0162bafe8506d9e9650a2e062d6aa13c01f7788af64801502a25406083d763e0b00041b2e2f7019497055b604b87c99481600af3922f460bf4dc080f804f32a3f83200874ee8b280b4907e84be0e70024b31202a62b72c19ffdff6b3e6b6b0f6ca001d2e2481f003d59f5173c020426e70180007102d4a30003556f0d40001ae92474d9ab27c21f89e97a37f4f6b000431a1b178003b61dd140000cdfae1ae0000d4d37a8000701d1e53c70807eceae0001c074795008c98e342bf06c3d530e2800eb81eaf8ccc8aec5a8d3e0121e9803a7012d5e47bc2001b19d3420001c73503dae003e2fb82c300415a424ae00e102e021e00f3f31bdf26022e1ce7aff024ad6e591800059607c30c007452ee3b8012b5810f3b000052ac2280008e702ab8c04ed95f893e00038d9d4330001ce8422e0057114a27b00003b683160000ff0210d3000fff813440095c03f0b200043f8e65760119296cccb28c6755738e0088982a5a8000a0864e8480013bc5c687668dcd46f5780bf57835b7c0002576ec30054aa1eefdc0009de2e3418004ef171a20048493e69fe004ab04bc34027584c7b8586b173fe59b0049ca325dc039bbb370a7a34ca2354b318074a46850100853e552e422092720651802bba37544e0458e5631800064f1d51a2e025d8199e0b017322481d1812a0ccfa6dc05766b4fe561c4e5b559040a5ae3f1c8988197a4bf83001718a1a3580225635e98d0528552092380359a4389d00021240c7d016bb52873940754da3f08800c051063e4c0afcfd1ea1a240a442c723008b825fe6b80049f4478e00252973c35001379e19514014d8ec328200a6d89dfd402421ec9d4c00107b6919570004b5acf48025f7cead54c00f345eeef8014ea6ed1f207d165d72538229f1a657f002a458d92c00a2f54e2418020b6356baf80d6082cc2ac17b342ad4b8003a0693ac4009f9bdfed38029b2401f600b2fbd992ee028b84771780008b1bf63c0165f5cb6a1c0733f027ede0095fada5f0029fa826a240f3d2795aecd2982d4b3fe00090a3cfbaf002fef9bba402983d17a020018f14d9a40005cc3c6c031647acf300b80007bd02113f27f33ffffff893ffe33fffffffffffae71fccb73ee07833c1a35ad305b97d840db5502ef0be4955f68830501e4c11d03f74e393205ca2ec64fdce93e63c1e384184fb542c2481b936aae78a8a2b7c709d56a11ce0001e1c89b6ba119affbfb600e868060b66065207661e7d86ce1cab39f700021aa2f416530d3608e8d003e5ac47077a15d028ab78f00a0f7cc6ff826ad916e6c408291d5ad22628d7f081432f4182c7afd33820eeb8312adffffff7e962b60ea10c024d835944dc23e8a3a632038262c4efa4e6611cf191511e4fe1ee65f9acc21d907050134d9af3d33e7209b6d8642ebd3d3fc516220c8a779be8b112513de6ee8ed5bdc1c89ac348f30fddee1a5c11cd3f4832329ff8091643a9b03abda005660b99e118002c0c1e50b0001b9ed238703e134e4e2320a739e2b0f39b36c942343f37ee5f6e4940004469b6690c4991c88507b94310552451c19a63b4bfec6075145916d03fdfffffbf4242ddbc592bbc43366d236140f00ed3d80244451cbe32521885270de376d1c3e00ab000bc574a135bc991a51676c07418f81c83bf4a6507c0a0008a52d4317e005937bb5e30fa8a7128635000150072d4c3b906dc446cfc4aab5c16650e0b013f7a6b9be25a02929fc6492f977a86028513700be1ee5f9e501fa005124aa731b23935a4fecf068baf303cb2c2671399bd137fffffefc492c62a1ba1c7dd5571b2a00993ddf6c2f1978aa6428df0d582f945be200678e85e39f0023bb90d5cc0023d9b000941a51db3604bb00114898ef6f0d2f7e018726138dcdfa99f7572d9e09da8c30115026582b3010f07ae0f330110a419337000035d341e46915a0d33f180000074d8c4b1c82548568eb00003e42bd2800007c857a4f00003e42bd281a5c4288374319ddbd4e702c001561e6933808be1fe4051f0a0f250ffad334b4193c1c2c0c15cfa3d0e83440fb66c72b0200ccd8464300122267ceb30052325ae6330014bcb63330005fa9cc6e98001871fe2a9f1030b41c514b1261ed5400301ab7ff2063a00081ea33a79b1a56ccae02831a744d8ebbaf00698ff16e581a43944a8b3c00348ab79a3f001f26956260002850b0ee0c0008d90bd3cc00213f75ee08002b44487317002ebc5c343b00124a06a42c0014817b8648001b4adabae70003f27ea45409ad285d390c00625b8b0c8309a3cd6ffb0f01ca26cce2380c3c585a3c8b0a715290c2bc00011dd54d200554e7ec27f80391458dfb48000fbb441ae003b1b22ae5000ca6c00403ff00023baa9a3f06c8162b1d430001fe3a08f404992203fd100001f7cc027f022ef1d0923800011dd54d200fdfe23e1a1820a6ba2e091710c6d7efef0021dc98666e3a713d1770e1ab2d5f688bada83b87ff6fdef02da5fdd7da3c012118ced02061e4cc09abab00b3fa72b23b1a53c8f949ca05a9322e85e71585d39165340fa5f117bc4f00cccdf4d288309ced9d2f9d8de93563a8e82e1e2ef01a0349b0bb036a4d2e2f31ab5d67630cd42a0bf01a84f39f0cad01aec210ed18002cc255237f00ac4e60a5770065f9a53a5d0096cfe1b80700ab354d5323003776937d3c0089a49841e4001fe9145ce30033ff91a5c800062efc5a2e04ee779eb1670b791c2cd1c30fe7e83afc2800eed65ff50800a234d2066b01d2c40b362f0efb65652e801ce3703ad88f0e3462b752d801e56b02b2d300f88fa025d000252ceb573f008a6de96e3c016987c7bc440108631e8023005067b5efbc00086abb8a57008b2418bddb002b13888a7e0038a372251700255f547b600034d82196ec001c986466a7000513dc51900aa1f9927dec0a4f2bb5a5f300fbab869b0f009b4e795e5c0009e8e7da280105f61663a806a46d4e80a81db7df28333b104a86caa81410447ff0943810334f70616c00205c7f90a82336dc91f4cf002325206e8f098ac0e0e794071d8d5456bb0eae77f181280790ea9d2a6bfffffefffffffffffffeffffffffffffffffffb0bdb9fef2b5a4ad8dad9a54e826c7bc0ac6cdefd9445be08a5a3ed189bac578b3d0000309b3898e3c791ed73cad5c7c3b01c4930d03d91e24353672624d8c2b3af58d5d10bbbae28d8bf37de2086d403277d883196b30cb6c234060dcbe41401b72ace87a148b392f8a75cb72ec8c3194c499d33fffff673d31f17bcbc43813cb00c36f05e4f830000022bbdf955c97e263cc58b1993ab282b9bf2e67688757aa43162029e652f0dbc989046a87460a79c5523d00002e77c45f8838d658ddcc00008de8fae2ecab08f44b0baf81eeb3e052b329a58103973e9106e61239ea1cdbb1b0bafb60538151ae6e26601ead0b27f280c1908ea3ff184df96d67803d1130b43ffffffff6c4b48ed5f0c20f61268fd32d3ceecfb2f1adf31ad188109db96e443021f04af9530403e80ad300da423a8ee43c9fe96662f89042ee988441ffa352ac801646c457bfa68d869ca6f1e80962deaf1864c0a508317122f420c018f09b318f0392a2d6c9d0038ab7b548f171b7f5bd7f3481e738bac008f2dc2a4310439f68d6b85eb37e7fff4defe9759a04378b4492b0250ae372653094aa47701810439f68d6c293c5c2461f01ea9ca681f29127ac80df11c0b8f053c29271e7f464550f90181eb6a2863dc7083895a67f30f459bf4df2e36578c8a2ad400153779b7031f674180840a14d0b08670ebcbdd3a370f06649ef040b7177443502b5f1bdef2059ada53d3170542e66c88f334c8c629d00ba3dffe3301f6cb51f99307c4453570b17bbfc48ea7401e4cd63708b300d32f5775708e78b40243d4dc60df551e3f5c8c895ecaa7803f33591b2e8c01ba312cd1db4173cf5ac001a308401d8f016e1e48c173639efdb68f5672f243dc009b71e926773570c9ce1f31f6cb51f994364ea3bfe8f4c783d1f69815ac7312aeb133e2aa13887ee97635a675eaa7bf06444c62cb97ad4461c59e2ebc187afb1334caf965043c6f29273459f033d4cb66ab0818814982f8441e56634de729271e7f4646d9fbe98648ba0fb4bb96f2878462ee0326a953c140b340e998399ca2cdef2e5843d4e2dfabfb6860a814a8f1ea62325cb72b82f56e134211efa8e1f7fc211ccf53c0ab17857bbb61c5d3c91bb291fa8fa60845e72ad58880741b283cf717d910c2ec0673ff3f440f3427242780c29271e7f4633e8b648391707419203aec2098587fbe34241f7303b3610f502d52062f419ae1282fb9dd703e809ddf42baef26d29fa54982a0458271bb6db9848e23b3620ffb05242b73d570d43758a6f2539f538446db5bc1797895374c33430fa987f2147289f3c30cc4af69fc7209c16608b714b3017196007c7baf84c415c4e5e2d4017bbfc48ea8208407d24dc242c5d177ab3f21944562034b1fd0a3e012492316e7b4cfa6d1a2e3000224186200d1278974af09bf08261141201f614c542b37422fd2c20e600e1f1709cb57b244f6fdffeeffeffffeffffefff7fffff7fffff7ffacf96c701de7d2f056ac2445af6c29d770f2857d33a87cdb639b70ea0af59c9b601b3db1361845b043bccf72c4b46b0394e67d3b221cb8ae08201f706327ba2d04155dd573ca32f26cfd16114729443e6885802e1ef05e389cb8da250a6192b859ab585e7e14c67091ba46e73e8006f86affe360e2533c2e260add59cdc700c95318d65e02ec6079a7e00f96c701e0b70853935988f2a6edc8361b6fd26f8d63a9f4bddfc891aa61568de2cb1404b88a7a4619d4f78000a564a76865516fa0058897c7bff25a0ff8abf2c30477d231ae3867bd5a8749a3624c623596ed4b7540aed01687eebec68364fe5e890fcbb0cb080e7954c5459002bd5a0b453e2be012281880df535830ca6fe5d19c370331808455661aff83ebeac24c4012d0661a26d0480c201d83b2fea81f74d871a4c3d7a26642ae571846ba898603b85db690272f1d100782bdff6feca62b42a606356072467abe880768f579c4607779c4d5e600126bddd9807779c4d5e9ffffffffffffffffd9bacbc1a828f15c984e96e315716cf343ef9e73e0575ccfc033be15a0d6e4f286cac7f8056ff1d2e62f631a0174414589697b84a1e59385b08779e89431a7d4a51b82279f0e9ff837076a03a66cfa4c16dda9e2159e59d9405adb52a44830b6128f004be6b50a592c765ab53e65c41b2046e7ded8bb0b6128f004c1fffffbeef6ab2acbe4c2c35bfede200db9fa64d3c8764abf0748965499256c2d980e269380c47a6e60b9fd1061dc9b55cb0fd3b36c817cbdcaf875ea027f94d00f12c3f4f1100308007ef502eae6c29339a68ea5627f76aa4f45c3d6001e2048cf93da54b2791ff8504369eda34f354607a6fc70d42eb3b579ec0f53a3cbad400e41695e82002cc35266c9600daa39ec0c00097f6ed6be00763a3794d71faf3572f15e543a8135161124921731b3c082aec967b277f2090dea2b8685c0fc20b3de0c7ec4eebb87aa790e822c3528a135ee5ea7c154ab6c403d70123f8f7ffffffef81a844bf70b41c1f17d62c4002648a131d6c0cad248810e00a8051ff949c5d1555d18ae000490e32f0f01cabff3db41c318af88e94242203f18c760870d8c636c85004bfb97962cce7a0ff660d3433b0807c4f1cbb1e4518ff10222f2156c7e0366aa684ec545b3c971135d864dd2f105b1c164f7c6025f00aa80462b6712b6bf98a17bc55a17d3680c03e0cb7e392f0391ab273030c3b232138d2b0b91cd2bdd3501a7fd22bb2c00923943293c12bd723a5fdf0a107b80b3ed08b92361732dc1de802b877ec41f2304a0cf00e453bf3eeb00b0c42477930018cf0612fbc6059361fb210606dcb08a41c49daf2caa2cd25c27306e0ac02ae8e6c1dec1349fad7220c8c2616d4570c67da1fb31a800fa7a0a7b9b00248e50ca4dc438aea513ba0107c8c1283402a03bb31df6c244f3561dee04e52f093be4c300b92965494c5efc7b40470c15808b03674438aea513ba01999148a9fac161459b00aec438aea513ba05dc445e9cf9ca05e18c9c3706d8ea5831b0d078a2a2bda106a5dc9b251dcd97cfb88df6c01d01a4f19cc2039b15674982a03bb31df706a5dc9b251dc92916a9517802833a0e2c59c0a3637171420bede9a0aaf803f889c2b2b3c73b1c462d5fc4e2b35d7f251aab09cd748208f56f9a940808fea11f00b3c43d9dfcab35c32a40a05cd9c208bc1b91c101dfd616d97b15c5fb36bd8beccff9582b4e05d0792df7000e73f02df3aec1984be2992acc1bf4a8add5c41f2304a0cf10ee4692930220e014a74381d08dae6a9f29c4f4e052fd35d7e5916fffb3d3044397f78fc98d0b15172f08e88ffef35c01c2efad2c1c00b976ee471dc58311594ced032a994ad63fc95fca42aeae041f2304a0cec0d56848348103e4b60e6b80c257580fe11ac599fc2edfc7067da1fb31a7c4fdf38e12a1c247e10b98cdc608d23c80f900dcc1e0a7d7ca5c53c99e5ccf40374c813e18e8782b203e067da1fb31a7c7a98de8666504e52f093be4c23a83dd0a4b0438aea513b9c9d367ff6986028a2f9b0300c422a28cf8c3c61671ab4ebb0244f3561dedcc9e7e8db87ec4e52f093be50422a28cf8c402433ffcd3950674227d6b8cc1c39be6badf0391f3a4460401c20ba7beb5007fa41618b605d9bd7a1bafc124ad0a68eb014eb3a7726f002b96dc05ae01231ccb6cc1014eb3a7726edbf7ffbbffbefffbffffbffdfffffdfffffdffec2f96d6a815c90c14d7d2c26e945336be79c00cbd008dda2c404fcf0f11f0063925448c9c1ee38cb3d2fd549f99a2478c96a24c42a210f2a3f6c36bfc06d1629f4a88f3650a41468c28d0c6f1edfc59345625b580ba22ef0db9bcf90d5484e58037a0f24e45508131c115b180552edf19fe8c5b290c0159905339a86702904fe477a4729c39eeceefe2e04ce722fa865c428c06b21010408d98b1505c9d480f25fc4c10742f685abc33fda9c054104c681da5eacc79afa51532401571dd9882ece5f34985e0404aa0c271abdc352ee4d928ec5d45e8f5620c5a76ff573ccc32115fe2095004da3b90763c4714941f8e9019872f1f5c2c19872f1f5c3002bb750badcc6ed78531828021f82c1be6bc613e40c1188c1929a110f6605bd92a1c48107334450dffcc2ef90cb7df209fa0eacd0d1c41bad00221d05d6285bbee9026a0c9dcf4a019872f1f5c2c2833a0e2c59c05cb80da463c1162828ed2c005cb80da463c0b9701b48c7c05cb80da4641fffbfcfeffffffffc2963d500782d14b2518b6c3b2a6cda978e13db75e2fa085d1163154655655e5a56847f0823936c3db4235aba4706112421a2b2086d23cedb08077a002963d500768d4309fd080e69e84fb602000211bcd39b1a78e60e86109278e60e861094468d956efbf0468d956efbee042379a736380211bcd39b1be0ffff0611d091c46d1a0bd77d0b8987047081f67575b8365799f5194e3ec6132810e385bfa3a0b95e00add05e38727817d4a782bd1e2b970f55c907212fa6009cc3a243c3b64c0c80f734099e89b86b2c2643bcd006f8cb08a88a689c887ca798b89745f360e1a8165bfa9f200806976b364c596262a088a9eb40596fea7c801e249aede152ae04fd3678cfcd805df43f83f1c1728d538fab5e19e33b4615620b6faba71c22e1ed1dfc6c65d8489e158d59c6239f6c3da7e4124c7ae6a0ef045d4dc41a98981d11374b15f605f529e0af478e83b0ed0899698b91be7c5faba820a5ed4ba82f5d25cab275979723233ca404d7f4c98eaeb82b74178e1ca00ead917a0bdf901b04f883c2627b381dca7c78e5be13cb7c782b48906466aa0a268c5b7cbe0050050054a09869e35ac6d65e266ad1b27b3587ffbae4e1ad804666e73ee7184557c76399900c4b75d574de0ae5c3d57241a6096b3be46fd13d754506bd6e1a5dacd931660909f9110b048243c3b64c0c7800515c8252d83dcd0267a26d98fdc2bc90488262a088a9eb386f3b540835ce1bced5020d7409745f360e1a825d17cd838698596fea7c801e165bfa9f200828bbdd6a0d8ff5f6e646fb04c1bc2078bb7d4632c664f4fc1d814d16fd8e628246cb058d35a1edf126a436363781c5554b660015bce7ba55e42975d5bc471970e081f607e019a0c321bd85c04ab677347f9b817e6e5b5b994bcdf2c5d4e692a04f36a85207322147199f85a20c1c860ce0015bce7ba560d9d4deb3e247cf45e39049ea84663ed25f41b861566144137e5af69a59b096098b9f8c0dece03f9378160d5936b69c3da5462c97ebaa80060174a4512c6ce0e6fc214c97198f432d711cb87d718e7e04b3866830c86f6181aefbd587ad186bbef561eb485e3b64349bbdaf85539d91fc85fd9ea41ac339d1a44ace7f1027665359ca7d94ed6801c227e1855985104e01c95dfaef8b6e2554bf620d960f626f933aad0162be1ba1dec09b15699739460e6fc214c97202a6ff2c1b7060a9bfcb06dc20174a4512c6ce05d29144b1b4084e5b8020aee21396e0082bc06bbef561eb481aefbd587ad1b7efff77ff7ffff7fff87ffbfffffbfffef0001966b345c181af226462a9813fa4b39d23805347cac836f17c25056691b500871f7ae173d573b010c580a52d0b6a90c1f6d6a1900fb9c90d102212700c661a0805808c5e14ae8c82ba75884d9df21eecc8637ec24e2574c666413e85497f4fc0ec79bdf3ad33f690bcd990c29724c59d8348132ece652b7222287396a532d1611b191d037acbc44509854601ea0f24f23650d66a36311b6f71909e0229e7bb9c463229e7bb9c464fc576c8ecb337948cff009f096aff81d25c0426e57a74078922ea51fb69f0240a97eb78f3f3a9ee5720c3d29ddf5f84301086077bce35441a075e5475441a075e5484a319937a78c6b89bcd5eb3859cba6b2eca72f5eede3a83c03357e918c7b48dee814746851df843699536656bd5756f0e7ea2b62515f48dee814746838b485f6860822cd3c212e806656bd5756ef9f0b434ddcf838b485f6860748dee814746848dee8147467459a78425cff22cd3c212e80fffffffffeffffb030ad7e74bd200728022939c80a6eea2ca74003a80cff9a2081b92b6952813aa4bc6e8d80894d3ba61a00d4fbafe1e4024046c9812c029920611ca800c2f8f1e744f5b106f2f589e06ad9458940013ca888cb1be950663913388ba70458d00a85389470b93f4c7e3227c80baa39ee84a87c19c04a850028b94b2c12d0d2b367d9a5801d4067fcd2055ea88a59d800109ca1b5c000ab1287b1f801b718f9d10fe7ffffafc49032919005267dd43978056a3a1bed1320a26f371883e67b0552640b6d18524e842d066207ac2c66e3c91b126cd3602ccee7e2d56400265c2c67000d9b84370a4794c17aad78165b834b8cf4a4bc779702f388ae2045b69f10ded608f607829d1993ac68318dc5c7fb556290c1eb0c63022ee1b093ecc5144c54ac6a668bf81c54210234c243788ce005de28f3d6401d8edc382f89d41625a30a0a3d11908def60553b5398ab625e95fb3186a03b8034bbe78ca0020004038a488f04d180e53c4f865426209141a8bdae8998dd8e435a239f4d4edf1be15d393b1e5b6d96dbae643984fce21cd50d403311dac43884a9fc1ff6c4e498dda6aa7c003d0cce1d15e66a1301576e06210a013eec603862fbabee83470ff009ade799ad195b8f8485a3498d1be3b4d35a164e06a866523650e5e8f87f7c4483ad77975bb6806aa896acefe72619aa8a480673edf3179863805c5ccb07e01291386a260386a6116a8a679409cc6877a4ab51c92b2f824a3928029760014bca780f91029d121d3b448d9275bda662375888a29648944d33e34be24b8216931b00035636ba2f6e6700d06cd520430436f92b0f315740de3f026e668d38d7e21158747946e0075019ff34852fa0769a89068b5fa3f5e5620a0d2e5ba68011035e304d878f2cc6d9dbe7b01b75a9320638a958e244e75272ef7a4c93380484c21e6d079b4c593b04fe3d44c419801120e328b0400ce98d2045838d3ab01984637ce7a1833d80037e6498580b480942ba978f47a2d4079767bb7ce6da6671c17328e8f900168241088a862b15000c16e000cf17493845d83ebafeee86044af039fa6bc302df0ac5815d92d4916bece2af6e6f707ac3f8dfdb6788575fcfdfe6e56289549948e21b2b00274288eb3977192a6398b483be73e62314a294d702aaf00b7dd2e0191f17d0e7624d03d4b2c4e1091a3727fae009040396de6b73ab7b5a6220387714cce800038af5b2d770ef3fb8f19b07b737fb7df38177f3fe83b16a450bde07c8602e643d540d602ecd2044806c0519d3b62b6077422ac7180255b68c126880000eb74c8e65c430dcb615c763665b706ce2d0d99765c268d9a66627178385a65dc2478636860e17d1e01663b0ee766897a5fbcccf800ea033fe69025961f9d4ef601a89c952a6c03929c310a7600b6a0019a1801378aac9138012dd4451a140003be9126d00126509f2fae0000269f0c9e0000bc9e3dd600018fffd089ffffffffffffffdffffdffffffffffffffefee6113af0c361df6b87cf687ae2401e943cc59c54952362780ee1c16e27384693ddc89279a95ff2f55939ff35f430e5e2b047d4bb66a335e3ccd80598381c57bc3ec012fb8dd0b52605cd9482d8802ae0288f76200efe7e26ba000f31fb56c7601cbe9d7856e034a62b65ee581dcaec394440831eb428c4b846474c119ca024b743e482e032b7b97ab0d84195f17cc3d81de82b8386d80ee84558e3007dcd6eb3f61822192f8b34e6bc9f7c73df235a4ac86b287b893d41a345f9c93aa5844ddb655979ac8da000357526ae21bcecf6c0b5b9a2d894a5d061c26f4922fa019cfdb69f03b812da5a9083814c4928ce92591bde3b6e50391b662ca082a187eadc9d62d80b737f343839086ffbeea2d9914e1b8b38e20c35ce31b9fc00d8d85a020108da69a0c338d9138b128138b4abcb568b5a18b47743876127baf677189801171f64ce02d07487f8473908c6747b5900ce25543134a16943a187ac8001d4067fcd20b6609b6cddb8064134179b1805e8aa224c00000b4144107fffffffffbffffff585536079683953a3c3119a7ba4eee7a5b668b7949ccddaf06a6fb5019a8346120c0aad03a13c243c400b4042ef5340f0a6610b68d2d913a91d282d9ad3c2352c723798c7ee362da4fd95fece9564291d2c043420cfc0ddab8132d24a02780fca7396c4738c464c1548e7aea9ccc05e44088cd4b686eff9a0aac7799305a1e82f69dcd6c30823da49c3d85044ab0f7eb544d73854dd1323b749a8259052946532725044ab0f7eb5bfdfffffba6171150a02c0eaee74775e01b70fecc03f038c312cca9812dd3a1aabac831a1c8453614dabdb61b281eae43818ec82c749ca251bc70ac52d6bd3873ff0ee87521825a0d2461204440fdbc62181cbf39bdf00c6e846bc62109831e8899e04296e0ee453c6a75bd8539e1103bd4f0ff716392d65aa9e1117518580a0477d505d9cb881c2ca9e6e2030b7e992a82790b066e1fa504523cf09f32cf0314bcbb11fa6573273600b8fefa0076003c5624f9218c90c4d3b1d7228dc53fc51811ce621114400fe7073159b80e9a36a73ff0811d655e7be0868a909197147c7d10996c05bcd14ffc4819c5a603eade0df10cddcb2096676eb48218244f5d31ea00f0289aa831e3a7b385a080009e61bed93f89e45340472c1578be39326816564b3f71d046808880db78ec2b3c1af532296ad34563e121da2ecfadc014e421423e15fc934587d62ddaf119ab061ba2afd8fd942fcd22153f0033bdb9e870c04e13b9011a23d56823383d89cb77edcd8694e53e0119a00b0df95ca8fe4729a1c8b864257a85a6b320628611f48471667890290cc48405fbc5c1c3cb29f2f28e08463b8a8bf43ba9ce7aa14e1563acb3477d1a4f3c404ea036cfd0902f607f7ddd51d9602ccb90df77c115a77eb9b80364b86cf3bf030b7e992a84391eafac099ecdc2e126872468689a32eeb00a8759c745962cee0d5967dcc52647c6602022bb3e99c02fac6d5a209e230433e7aaa4db103385ed0139c994b2c232c03fc76d6c40d9f62de71fc9bc969552db80c57f9c3308176ba7e9d3e8285d0c91e2dc4edbc6ea60e05f158f03ab303e71e181bf61da6622bb6807a04d28082e05d900dce6931c80cb0a69be6bb64f5f70309a7b4c4af1b8ef0d657a4a72919436bf1f8189847cd890039a7aec7f2a12887c9a85ec2e97cfe784c649e79c4018d02660e3cb5f783637613508840a1fcdbf2a617efac20cf109c19fd339bc044f7625e1df0bc6c010ecc84ccf87c9595c80b356fae87810bae839577115d7ac01d8823c98f8b1a6c2ce889d1ca8023e3a4218e0055d7403df2e2c19495aadb0200065d957583c687e9c1490fcbd2941a2423814cef438060af7f07fc788b89a0aaeb71ecbf777945023f182cda3ec5bf1cda64c588b3368200441427e2074d480a5049425d0c39b6a12b05790326bbc84e0034ca7fac3881c55dc48826c2f93d6e3589800f93f80f37005f03a16fe6008900e8d38c13041fb4c6f0172b364d71b0602a8d47320049f227be617fffffffffffffffffffffffffffffffffffffebe0703ee9f8000535ebb5c195f7af6d5874f62966f48cc2b57cefc0a73828af07441d7d05f6c9f23066069a556ec4e445c37648f858d9297691092f9dfa2800b3ecfef4cde5b99a1f6c8822fcdb7585706e80496a1180c946b7e3e4065039f8f03b3c821818182c04ef327b5cb1a24511b82d108e85667cfb19233df57050f44260e789f196231a7bf403424eae62e7008eb2bc025d222402b14f301fa903538a3986095b477c503664f82ab24ec7efc46208f574636d63c195852099c30e18fc6dabbc2362d6710a705cc6bf3279c17433ecef602ff21a65526c912e45434df3c692f41fbfc5ef1ade6a375081595a8a2c3d3080b235c072271df68d042df36b37e701eb1cbb3b4c9a07c6c34d8444917d7d67f9df3fb722432f9f71b092500b69414a8d73b5c4a8489c12ecd94733c42a29b8f2e55c107f28957bc05572d352df03c83e11587c71fedb97d85074c11bea48003c242db646cbd9d55609130d0225c711cc637e0b69ca800ab9f0da4304b8e851147f065aa5234d03ffffffffffffffffbb80fd1c6f1a518ac30f6be138fce95e637121bedfba3d90e1b3a76bde7157d0f7a24cdadf3a3e8780eae714ef1740b8f4a3284e518ac30f6c0d7e6881f7a400e0f5d6e7cecdc18907f9f84046aee29d2c0c7c9c71b29950628b05b31462b0c3db03b656808c867d39583144688406399752dd8317ec77c87d031f271c6ca50ded9683bc77140fefe21b0c39301e67cd031f271c6cabfe1ffffbb6412a8a507026ef1efed69746632c2c830850dd8a6083ff16688f5cdd7c1f2c3621f8b3189d0cf8d8d3119d8c4251ac1c6ab62bcb0224d25bbf77031cd6486f31240817dfcf4b0f512fab9073543e52fe64d39f20ac50a61c7b3450896573e315bb00088d8834439edda20000bb2d52afff000d3a214ca720dad02db2002b41f72068cf0ba307a5ad5e003a0b75edb103b4fe7001863f74ef2ec8bf5103ec469c9041d2bc763a3b0d35884ff45a0fca3f2db2b5051d7508a6d74007edff75582a0861586f302744b6eb2ef32a5fc2d047ec278642d0b6d876690eb5568743523927f1a3022f22e4b22f5c8b362a8da43dd104edc2e8374838a3127f2ce100506cea2c65e6b75a7711f6edc3fe3c0b6ea636d211036fed6314db2702d42e8f6f0b9d1ea958b44b3cc02ab87b23d845828e4b577ec7f466c007805f0493db0d627705b9a410c9f7e32f052aa0872651ac2264d3e367b81fe4c3a323161d6a307e66a31dd8550a3dfd1f342bf4dacc6d231bd5d3533af64158c0141a935dc011f73cb65249ece75aa1dce847f003fc5b0f9ab34ddb2d38d53c3bc23bacd8d3220ddcc147a8045ab2013c040234403ed9c010cafc60527b0a6a1ce6e5d700cca5e4cb9e0be8a6aa47db01ee64a02ea405bf1349d78f03e8c3d2c2f000dfdef0352d0f7823d2ef8622958462d97107cf4b1491d80706f09ccd1c03fc8cb9dd4e36fc685aae04139400ce702f51bd2bdbba270da6c6c867e4040f6067ad120d22162cba140437a3f030280b8f7b272acc1aefdd1ad01d35e914a735d81a865aabf8080f01301c86d70a179ea42f2629808bfbfe5f030e6d6ada87068b5c08b1c10a1370d5b537392a013e1d970b370dc8f9442fbf7707241865984a7c5097137a03fbc887940118fb740007807975efa731c0d6df31180709c5b511f02476db593cb92cdc9e0b1e901940058145f70480ac3f146f1f4f53f94d1b0cc368a6ae83260f1251d1003d4c5c3152db15efb76ce9843e3e2858da1b035c06d3cb4f208a673bc6f81862f57be0300a6388b911cb2aa7fdad8960436713038f10376955c584170e65bbb80b341023976f3d2b10514c7ee21d1b557053a28a0e3dd928c35739b5db9e065b0147cfba37bb1f9c8c2fd50a2a6b80cb2205087011f7d9073134397faba8037b8e7692310333caa2939a171c25aa6fd35b7d2525ad9422ea7f2242af2aa1438d2bcf1097a6f0bf47099da5578f3f13be76de9288099da5578f40053c297f4256056d7310ef2309e1d2c9165003ac95f10c01ffffffffffffffffffffffffffffffffffffffb0da0619d5323835be329c3a331ff1c452d2019dfe2a0872022449b0b7498d5bfeacb17c197ccc4706ae06ac0de3949c995d3d1c06e57e7e2d7907b3c0e27029e606dee429c06ac7e5e660061e0d39a136b434052bed40a18f80c5d9f122b1a4c05e8f3a9ad4b6cc1fdef070ff7f60d5e9e574e1cec305189a73b7bb9e6d04cee1a73df89efdce9014afb502864014afb5028639500ffac688b0a57da814320679270ddb92c8ed7c74ce0781e13493389c0413b4c38846499adb580991b05984d7cca3725bc68791f243d7d798b60c6e03fb9ea7c58d3a6ef43c134a993642c824ef16df03910541037680f1024f63e8d9fc9c06d7ddd6c463df7d7566e1614b32e7981590d2dd3dad9db67278752fcc70ba8c27707b8a6254024d09318ec39e61e8b4a46076749fdc4b6a4d6ae5bea47a3412a1d497eb65b0ca2e3bda3c0b0a59973cbef27ce4cbcc7d5a08610d1a7966eae4bf32856fb1aaed9881296d57aa59080bdc8a68a194a1a88e282416ca95e8e48effffffff7ffffffddfd7471d3590e8479ef99f5a5555d7aa8095d9704373d5649b8806ba364feb0d6f7ecd496d8b82a79da0318706018f2c5725a99512de993bb1282ccfac3fe73d88419b5f1a1de03cb641d0bdbd4d7f03899b6c422a00df2f0a98807e5cda56c5b7df82dbe46c5b9e4a4c66db29cf12117121addd00e7909c26b819de418ccca1e333a337700987eca26468071ce7612995161da83fd129a30845c6991b5a728c46e9de9f9677a05bd110fa752ce6d36a7a6c56765fb4d9d8ec2d9d3a01028dbf5e6ad233f6083dd270d1b82930b301b03cf844c015c2ea17ff7fe6fbf05b494ea415ebab19e07dab7226cfdaab9ed79016ba77d6dab9581b1a7256cb632e2dc0e836c26315e4ac2e30ab081a19f06ce881dbf78331d0ba0464b36605286c007d77c061950107ae4e1da60b1403214cc45d1534283ec453e4ebd94560b2096abbc9209f060e59ec806dfd4c4b9801903c00ab92862dc6aabb4b0238c567de1c03be1fd3b73004db34d04c17fffffafa28c647ee06e012d5fdea0217a942fb740012235dd46a32476df2f66c2f157460fb5603a5fa573bbc07474e6164400413ba3dbb0002de4f4129460011f99bdd78051544f43e0804106dff62da001ad590424e00f611783a880229983985c6002cb693dbbc00a3b6c5f2280028d2dfdf280015bdb84d1800cf78700302005edd92e3b000254fd51c9c000b6ccb4e7c04577a77318c03097cdabb2e004a530eb24497cc11cce87e06aa1580f730a8d2bac6f52403d5cbcf51d62077d37701560014a8e169b8244ff13ef38208781422677613c6c98824f403c110740ebc715475b243f65b233dbf11c0048babb97e7e4cef4d87d76c4210ae326592020d73e8db801444de65d61c13a5414875e426a1f410988e03def4ca8e841b74d84302fa03b1e68e860e141c1cda4cf8008453f698e60c2ddaa700cc0a79403fd5be001ec027fb9c0201e978171a0a621408dfa00422cc75841a01d091fd7e1a0aada24eeef600eebca4fa960195114b0486030121f68dd00327bf2abbc402c46a8868080a4a566f30e402a42a3652ae084570eecdda038a86855fc8000d5af8cdb4013455c2f2a255ce430ae37ad8462b0efc90a1624818a09a59cfca2f00c67ff2cfc1078a82cd14ba8b8d044e9c63f1605c7803f942ee2ccef90f49860b191f8718c40fec22ba69fa0646bdb09540a85b2aaf7225246d96671032b452ef508754397f08cc31c23ed448a8907820f169153db205aab810925a05d4b7c671be5f26f62a55d462f8a7ecdcc23137da966b083d6230d06dc064a140671f6a05c8da1c934a3f12b8381df8c5820e4fc6363357c9e34c003365cb16aca01369b14a69a6160b3fbd12840430b3520b6605c5bd30706806add7f25bf64cbea4063ffa280f429144e0386173053b24028dcb7702b472371a54247a0737769e4f2e4ff2637403d4194576e762383987dd0ca8a63c018a88e7b401f68ba943e208f7a553bd8a0ac66462471012988f3e51980ec753a273bc1399e699570a0a82a67c3c1602bee213f93e086dedc18ce4064ec72c69d205ca9755605a038edf587f880139e306d11402e360b675c40a126816488a04b8669b216c041d0e789840046474a0244001072392fc52069d3ef63866009ed2833494010d08bcdabdffffffdff9ffff1fffe1ffefffffefffffeff8611467ac28164f0319471b558c02b5b21c000e01ccf6bd5d2b644fef2e6bc19a0856cb8b67cc9de02e3bba315dca9ddfb3432987494ba86c45a66833b9fc1d7d230b4f38bdf824453580378df1405004ab5af7c9800fe127e347ffacb09cffe84305868455f8a00268c8ce4a4016d660c84b00804fe8adcb0001fb0fa2c102c36f50e3ac55b68380b0527bfadb552442dad2486f80f4fefbb2c62024a2a161784e8b6a320a3f0870f64a3f4c015cfa1d6e5000c2bad0cc0007305188c3000812c19843ffff5d353703b943a8c53c1ae196cd6f8bc002316a9d6fa6aebb6ad5bb0186481026a030c90204c9575db56adef579262735d25c25333e6caeb0d43f6b13ed24377f6688428059a3699bd62e0ae6c4e283388ad300e8ee941fb28c484250d02fc55a00d4601645414138aa9cc001ca4c6937b4f386d4ce1005ceddb0205412f823f0205412f823ec164734d838fc16b52ac639b3fefd986914b0d969e2eff941dc348eb586509d862a8da2bc6850039b3ff443002b46ff732380ad1bfdcc9000e6cffd10b899b1c79cb98734555b58b19664b1a4464b266ae2d7bd81664b1a4464a5992c6911932cc963488c9635b7f411f971709197e49f26b6fe823f2db140abad430435b7f411f970d6dfd047e5bfe6fbf05de49aa71222555d5ad030cc0317daee26a1142ad0e97aa3c4f6bb831d73e780b194e9f2a60dac326ba20661e8ac297750c54db233720d13b8eb9bd9b208e3ef7ebc65080823c8852c3220732a1b69b103a3d65d56c2125c7055295b9a99b2416dbea3fb0cc75a95415940b71c1a412e5557bfc4b036f91ad62cce270cc2bdcdcf03d0ac906d260125fa5024e5c092fd2812731fffffec6769ef20405410c1e2884003937f352f90000ec7b9ac30290f92133a0c317f641d82e20b1d309e1fd002a0860f144182542b019e50800e4dfcd4be80001d8f735850b38e7e77d700996bb3b3d85032f324dd2cc21ab65d2bd989178944ffb20d81dabee92380035d17a2a5bf802c46a3ecbac015043078a21004dfbae62ec4031e413e3204003937f352f900004ed3de410d3eb94cdc9e09987246b97b221892968ca1a04df2d936d2e84e9e1e9f5aec26e039db77922ed1f07e442203043b2a11de01c3b9c4baeb442dd2c7ece641315cae57295042cf6d6bbe4808199f5c4ba41a4a2dbe44524e1818dd531c0e7d26d37a678144f8a88d4d8368b07c21ff207783d26ca9c10e69f4b9c400e5670030cc9c4da4e521120e2050923eb03000a4c719979f851c3ecd7b14017e643dc527009e64070995304151cda5ccc860ccf8ad4d400ded906d20960400557dd28f05d2e8b4cb0d092c3b041a9e41599cace23b000a68aeffcad1fa810d1057e885de6b8cdc10030876d8df002f827d96dc6806340254b067801b745bf1b607a7206b899e00dbd90b036ed12293f8da5db8080b188c383c0348839928d6009dd10dcc7a04ddeada87e882683ef8c861036efb017549e7b01f70f574025018dfc81938c7cdb04b3a04bfe586dee0ae2f9767de91743e694dbdeab508022b838b3e42884805dce8a170f29063ee810b8ec81608b83a770deb2e60b6993b772c1107a97d5952412ff3efaef8091dbd85d3822b0a7c715f9696891e648fe48fb0a98ce9c654a152cc2793874cd83b99525a000f068acec1fd07734e0b2b2b27ac1a203d258d7fc2c07b8c2878e76be224d1e3a66d5d9ea0af97da2073342a6b5226c96c1db17b6306481b97a40fc9d094ce92e09a5b81f1a41095dca019af6f9b713093440fd67758db133d0198bc8634d2f161c4332f38f8a0b93905e0414d4011f5861070c0c1aa9d9ed19322451265247c7288f45e23c149b3d3ffa34fd0183850737abc127a5aafd53d18c281fc3f9a06d02d7307f6c40c9102cc71a1b3846e9bbc0120f3eb3582a05b015b98c21c13fcab86b1a6161926d64cf80f4c5d793b4681e1c8a36dac41fef78c7d1000459d90f3d2602345782b5b40518a8be765bc0e3ed3e701f0108193100d6a0613c270f404001e0d27becf03966c501781202cd271895ca02d23e5a0dd77ffffff7fe7fffe7fffe7ffbfffffbfffffbfe18ce7afeb9bf0c22ab7692a29579ac18aba8c6d6d5e421a187322358b62a7bf4d1cfce2421062218798ef6ee79b82250c735e4e776c6271545c436730b96225855f6fd7403925febc37f2faadc0425cd58019684c3e1981e71281454c03b10c583a90b7a50d0e6781c256a328f29870e0f08da89301dd8740984b2f92f82cc1d8bb57e82802fa897ecad61c67a6a97a8800985595ba294e557fbced04f64dcecc1838b1608574022d81a26a7d847aaf1119258a016c623c2c3320dde0ca5833763524466c6ff755c4b488b38f0d084c0151aa1cf13add71148ba843665d76473a8958bf59b94a1204b124b78915ca41cd70610f81e0ea7b862c513b7e68021ea1c5d1a011f6641ca96142300131d6140a7bfd06609135f13934180728340e7200912901e5ef84897a569b0006336cfa2cf80b5069415501056eea1a7a03507a16d5b0259771545787ffffffffffff7e0175eb650fb518e117978fb4708bcbc7d4bd6ca1f6a5ea6064cd371b615e8a3723ac63f36a906fc73113f28228a131646a6b5257dde13c81e6d730135849589c256b5c813cf604876b243180a044f5d6c7f13ab553412510243b59218bfffebe33cbf3ff21777b76e6e33170dd643da1a6d4a4091863a667b25d003da5bfb17160a63ee7e0e9af95a89fd95c4f846b0195c4f846b060440c45c34a1baff063e686ebfc18f99e24e07a4941e24e07a4942c14c7dcfbccae27c23580f12703d249ffffd5e6c2e4dcf5f2126e9304d8e370ac4b9735880ef2481ac81cae27c9f8d8bfc3f44d1362ff0fd1344e18815363caf22aeb32824a80b9c2d23b5102e46d6933080234d11e6c342e70b48ed43cc1f8fdbf7e4b79878f21b783de79ccdd35ddc947c3ea7a9bfc37512c894938aef528303583c8d7c814231db7303a4b6fc0746b6df7eff80bb781c95f8d342ae0f5a9a15707aa6f0392bf2f976396ce9829e49bfcee12242f01884f67b570da1b3b17b2f01884f67bbeba00b6535b888f249187558e6ea9b791c651c7f29ca75fcc8ecc3e3e202d895ea1ba3660e1579d059af77f57e93a5b746d48a2881f0485f1e654044403a6edc0b1cf6159c8a26ad7ed810423d22183118659868d6850f7b1b46ee171182542c140022b9ccfe06184c777cc21e186f3149c029fffeec278910bfc3c457616172fc98017555a73332c12595b3aa1d6da0b1e1b0f3bad44bace549e7fe1ae92cbdcd08374142278910bfc3c83d7c91abe4c8aec2c2e5f94002eaab4e66990ee3045fa57ab5da0691915c4c8a810e4666e0d672915b39bd05583af335d70e7d8d0b2e585c40279434e01f55c7a47e43a1a026168a21c9ec1e490a862caf805589c8503a87b6b71e3073112fb8da88f592a0117f634820f0179a1d778ea6e53efddd96a7167c703c06f02e20cd6b03c843b22981bffede30bdbc35a76f07add13912e305a2d28f8e29400bec3e7014c2ed9fcfaecd365f9923f9fcc122e62b13a86cafea3de7f9f62e2256fb9fcb214f07f3e7c616dc6111285f625ce5bbd7ac083b2ac984d5b32954953a5f0a562ed47c255c6a39e9ff9a40faf5dbee6dcc1df946fa44808bf5e0e80b95c32be0d057c30396459b4b3d70ff3913de6b41d70b1b49c38d1f827a26bf0017a88c79f9ef002f2d21136516f40427f09451fa223e0e3b080130529c1a4554d238553eb88470f2d69ee45a2deed3a94c72c75c71ea1e2d581cc724128083426268de0d56c57b747e28e2abe43f0521fdcf8f0387b8e497bc4d218882a4dcdb0e861f58ac7d081e72a0f20b90812394597da67243af3f9ead01611d1492a0040335588421bfd8e4ebc71b11f02fd54945a7b00a68aceebd871eaa197607d187dddadc51e400a87ebbac13e0a0de006be871ac11e47279d1f82a3c4d2be4e0d7806054f415d17b7896ef49c95a845cf3b2f07cc869ac08d6b44d53f467121942882645e7511fe4b758bf6fedda76e10c30d2037b50498d14913f7f5de4b421daf79bc126f74e9d0830328996df816893e8a4cf314677b0480ef8fb74db4b96102c1c8193c7460003c41a0f9305c8b996a0c9867e4ba67a2401680a5ad2d9870c9a19a6feb16c08f6ff4090905ae0b126c001621cde025c006f850d18d20000342b4533001d3e4149f306dce600905f4d85e58ebe01d2e0313e59736152aa4a3ff2a0c9e431a21934b7c6bb2d3c591690076bc7920bb4412b35f9496bae53c1da01ff2641b6ab764be5daed540210dce1bf60d4de7040f85526426efe02ebca103fc2de63ad8e798da48fd3032cd61aaefde0611009b87131489899d2ae908b92e1d54b9c5968dc42b1344fb28afd415d086836b0a15f84926e2351d7ca3f0b6a5260e73cf4de413bc169c1119f914071d063871a5c82c0edc9fc182f16be57b6ab0aceaf5333af89471aec4c15022bedb06cda01ad707dbc643092ed398f8ba06f550629439c272fc57544c61d0f7d1301d8000148f604d50007dcb8d37480018c81e2e60003c7bf2e1fcffdffeffeaffff6ffffeffb7fef1c7fffde74031c36189afd9e1e6fb7d29b5c35a48b129a5974e54a129f4a5bb3d49eedf116b621a3a18c33cd2fd702d877f7a69e43935a69dcb591178cd6313a7a0c62bbba4e45f720091f806624f53c64cf81414b19e732e45dd71f2275c7560f7e14001eba3f216a8605f56239dfedf75450d95a123f98e2870eb3eea281a6f74747f337a69dfc29e44647e26ea97477b5c35593f517e3c30ca903129f0b1a12acae1173485f267502281e7691bb4eecd2b24b4d2405d075e2645fb7e76d482c18b684fb5c2b1938cfd44d0a9a209d9eeb0989f294282239bab91f605d043f19c498a10dd170704bbb15651c82171c00449069930f276748cf2144319678db740701eaf8e385e84350ad862f2f238e80987b7001363ca916001269be45a4843377a67b38ee68d5560669db13a214a9755814a95bba0e0c01a1e7d7f5681097374990d1465cb5992e9009e07ac91d881b92fa0f2eb42339411f88670ba44c12cffb04f14f091d3813e28471521b0da7419457f223a5203e50c70bd33b4b9c760be8dc7c630cfffffffffffffff7b0aa769bdb70ff6a185bee200c6faa429e12e45a742d5b7cf5deef3bb1fdceace64933ec81a67c4b6d60504b60da707c1f2816300161fb9ffaf5e3c38a6c9321f060d9a6c593adfffd7e3f142551eb0044449f8d69253eb1f1536d40c2b2adee2aa3dee9948da301d790131390863f142551ea8044449f8d68d1d88c2b86a1541403fbee26f4560e81d80b58e8c430b5c5d95bce7b364abd4f51439618eee811a1e2ca5bac06d9646c18c0322f72ff1880455bf44dec052e237afe2603654ded0085831a887555ca015a6a541d062d62ab149e085c64aa5759b8091c168262954427036c8e45f2aace628040f603cd96b7586808d2cdb736b9e1b0503070c4916121f10c2fa1c060c06defe61dc933b76a5b4c2e60628ba0863e0016a81a1f46808cb5afb4cbfffffff85f0646244673dc3ec1c5f4999032428f03e9819214781f4cfce03243d4200c87ed58d53fbbbc10b6fefe0c7bc7a7f8fbabd797f981d2c7a967cfd03bc10b6ff000c7bc7a7f90ce96dcb74b3323a5db15f4f740d2977ca695870e3305aba40d36290daca3d001aa7af3ef3278b7b1eb13d569690ee61c10b7faf7dec51256175e5a09fb87f9117bcbb3c5bf25d01e38c7009dd8590b9a1493712c7df8a4b9c42cb2d6ff0c02681438938011c1a734cfe00a1990348980805bffa8f4ec7fde32e889ec55f8082874df6ad824456b7ff5ada819c3460c9ec51ee20063b02df1e23f9664011eee5581b3003ddae111f1fe2c8d208febbc5eb10488b0b8236e8abda948300f27c47ccd72325edafd841081415aff99257491977f31bf140650d42032ba05a019852f20c68ac07d303ce5dba585168fde7c7331cb36fd1e34ee05c02b7b75b065ca0eeee92c0ea594fe7d3a4cb1fd4192e550d6aadb4951e767e51889a132250507543c417cffba3a9c3d44beae85846bcd38bbe8600aee2c0b1e28699d2d6e6f3c3bb991fe06a853adde6c00380293c4b82988cc4f5e01f64cb6d6c073c9307cd0c77e911c128144bdf880d7a69aebdba48622692fd04934b2642995e0332f8c97e96410d7ed2963b039441134484407a5ba6fa07c23babed32c2c054b8c692b34081d120f150427aef353f8cc2b68a5873ec027e7e01e32a80d6a9e50ddb40b9f2d89946408ac067e857c3b6d80ecb95c0af399872f984642cb9ccdc019d43a9ee4200d2a8afd6abc1986e926daf006fcec6960a40392182018c05a1fa6b52bb423bc009711ac4b6f06a0dc00035455e982fc0a86ba66ad54123242616991086d726815b75a5f0be892a129171c012624da5416c3c266f81f32e976852ffac206d75a79b9477260008ded238d1ec4723c5c243b5c775cc049fb20a84e9f1a326c3193d1ca58502c8e4c4bc82ca906199e9cd0c60c6fd531049c9d8b0cc99c85f4c07130982092a0c343dc1dcf1539d09004242659ec344aceb16a19701f2b1f6240c41298d57f57381279824a9b6c00157141d7bc2f39d5f1e4d00e1fd7386bf4004114b5ffac1f13a36d436024968816a034055f33d4b2ec07f490e85900024b0cd3e0c03147d8bf4cb40ea37171c014812cb005ad58573ec1cf991067791d10874c3b8eab5c2ad02c7deaf7848847e31c765cbc12ff3be0bb84046314cbc1a003b7e7e709780679cc096a9c6fe5ae5b7e7c178fcbf1680006c082f1dcfc0c4687d0672c2e0fc4f3d87009054a1b35581238cd4dc5a808e7d8e720984496c37ccb2c2514491f57500ec94d3f1648013fa940c5d0037bcdbd2dcbff7fb3fffffffdbfff33ffdffbff5fbff61dc8c31fb34ddd7e87bab8ada1be13aa3296fce6323fa689ccd6504a47603db90b5f0d9517ce42b27daeb6d6459efce53ae78fbcc69b79cf8d12dcc8f052f07659c04b7789eabf990c46c6e0b7033ab98d14f7bfe1b50eb56a05467144083363ac79c036de2117930419959f60d3867b4dc1401ec05b3c74a37f4337ca1b2109d097ebd5f892da0dbac88e1e859a053912d100f14146c25a0043330e585051577a93e5afc08c598a99dcc00f384d26d48998b4b11fb2d90fae40e5ef0205898e288c43a1b1e24c83c027cf46cd9d039a3e15fbcdd1c273481ef58017c900df2791c13826dce840b89548df4040fff838b97245e92cef244f414961cc1a04400a4f384fd5c1d6a1eb72f7809c16a866e4819c42f4dd9f42a8dfece85f457b52292b74c0840986e0c780b9fc334f0e03b45121f8f011f6fffe4f6a4017c900df2752cb19281b4d80183d493835c0b417ae152c0040cfe2fa1c7fffffffffff7bf80c3aa90fbf310023ea9fbb8585aed4f3d86145b9e0d61c0d4f917b6401aef26984645c7ee3aac5c1e52164458fb09119241261a7be5ce24b99fe247a561e2ffdf0bf3459c89983787f745295023531c30d1fcff65d01b4f3bd0b07e22a0589b12b34dc48deb10b140888efc6540bf070a9bc55509a2199d121c1c9ec8b4137de084927e0a8e20689d240c1983ac1dc2072ccf3fd72864c95ece2564caf0c81c104af2f1980b7d2ad6b3e683760f9de4f924d607cc834ec2451e3be4c0817085f06b933170809398ce2be4dff7a3dcd6822bc6a01f7b1c21150df4e305858e71346a127a79139fe4777802dd7c28e31eb88355e05fdbfdf099e0ab846f438effffdff797d5598b627c7c36d4c4b937555662d89f20528009629003f54d7797b3899598f48a5c2104220d89a3cabb6972b6132b31e914c77eb6e26ff6598b82aa878bcbaa80cd9337c2085001267b25b8582729f213dc9816c71de23f2a0199126c287027e855806210c99daa582c4d936950ce7f03e4fd0ab00c4215de83f7c1c8d9a29f88e1dc001584a0eb90f286d5535f28f20a7e9ba9f5ea8f29245cb08d024d76c9ef50634732759f37d05a52a5a728f0022010fc729c0f52cbb364120721619a955e0044021f8e567f3fef5d8efefb7489640815f2605c6f415cb2059cf8fc01b583db081b949eb199282d03af6998da40d21b2b9a311eb90010eedca13ae086245e2f3ab004348aa12d9b4006803c002fa023290f64ccf785e7a91952c9c0261cb75d74e00bc87407c2c442a729ab7600c8674d33cb2ebc019b327ea7e4202e825879e2a4200eca0de83d0383377045d9d00426208928883115c801f97803f78a9dd630980168ab5e978e0151a2b728dee6384e51568d089524c45c7ce6869e5f9923d1709ede265ab02019aab4d4b305c12457edecab00fb0132b771710f0e3fb8e1eb0086e9e38430940f78270effb5042987bcd7e380003e8d0b9d50928794192152138568124744e8bcf42f5160ae425fd9895864a6d268a99fff30350355fa46eb9ecab3f6712392ddf8a06b9c681b80102a47aa825db1732d5cb96036631bbd5212ddf8ae2d49e02acd305e70180d59b6f067d98ab4aba56930800c348d1dd73a1bc4dca335c4c077c331d7d9e80005c9b66e280b467dfff0b6416fb88e158aa42a42efcd0d60024d681b8705f06246095090be096086bff650026d61852a28b82bd352aa67f601801c416aafa06b7c784b5d901c7af563d41f05b0783485e9f02db7b8bdb2d80177c51d13cb80002e4db3711822431c39e6b10308bddbbbf246a770e8395d5a106234ce46909a6bc72ba1ca61ee0d0677503c5f0c26d337170856fcdf1015389e7ede91f7f10ac3f91914914036c26c9a980425ed02865f738347e5a2c51d205fe8b9fa739e014cfcbecde9138c0e1666b4dc9bebd6a2d6a61bdfb64bc4e0a6177310f8638c619d83d387e4844b5fb6a963c04697d31d520c76bf9f4002e992d9c6210ced08998d38502ee20055aaa0a2ff0840a0fd3f825ca5c0da59db83158c21336142607787ffcf243a05fdb7382d6e0099e6acae2d280383a6465cf90cb67d3fc4814135edd3fa193403f754b3bdbf8000b1d3417a001f8cb9f3d160000003f0d35c098481a4092de1a3c666aa216d1b56396b0889c6cc8bbfe86044ca868ace05c70690c5ff7750800be6a46b928860b78e1922bc0b2e8e6af33b98e8973af15fb505f766f69647800a96e41507f40510e87541e487ba06a1e858a11b01176754ba0491e810ad72400c4f1e09e770550e7a3dee390d4a87d89e908001a07c41c55c01070b1c10ef813e1d135ebc1039e43d99a9ec0551e1c5d02fc01a73eba518e03b611939861b06519193a9d780132477a0f9b0017b7eb1d322009095064acb8001e7b9eeb4d1ffffddfffffffeffffb9fffffffffffffbcff6673534103246204d78be70b346c7dc0886211592f336ba9ab80b166a1b957c13c88e3ba525366402366cd4a4f18810475674ce63c3ed097ec3c09b1fe98612bb661a5a7b19b9f112c444821c6d51d572d1141bcbb16a53232299144c38f5d3959a6dd1b65fa054129edeafcf208eccf117719d44dea3ea775e48f72aaf266a5f2d2df6fae87d054c3f64235bc52a9a4e9b1c37a0d98259af43c20e02d985ec0016fd14432369c1d8f324755f783ade5bab74b601b321bb791160248978e5724c032ac40a85f881e278493cbba00c545e7380d2018e23af52890068b29307a4c8536e313f4c2804d857eed3d4a0e0dfb1785ae01ce350082ee781b23ba266c7104da4277004d60d8287e75bb00009038a79d4b81bfd5c2d21e901bf2f3a858321897ef389552800340f8838b0007bb571decfb013a6bfbf564205c88fee94f4001bc6b22dbd68034e7d74a31701327e422c0480a3f12a7ea9fc13a1b84f18f501f5561da497300bdb1ee0514e0705e5c771b48002f55fd0a22000e8e72b844f001e7b9eeb4be008cef9edd070000007e1a6b5fffffffffffffffd99e45390a1ba315cbc79854eb575fe01ca12d7829e869ecc06aa99fdd9fd1a639a83f08e799c02134defbb114f11144698e6a0fc2026cab301d5c78535e9b482d699fcb7cf276484525d07b142d5187b1cc50b5461ec72feff65d35da3d00f92f4d0218b4359f0a06cf4606826bb47a01f1a2f4683c786f9319aa90633e0e0d40a1d5d324d4d6e019348d2884135a7d03104cff52392316cf403d0b006b1c03cce53e26d47f6d56b66ae086f169a5aa884e02b92d3fb436a35801da72c2513f8f3c58d7c2229d61ba39b36d9f63011d16683461aab5a192dbeec87222fd25107159fa5619075804e12e911d8da1280b953d977c135b89e525c9f8a6aa33ce6b9d2c107bcec3bd8a8fd2d9dde6f9ffffffef30f5a2d4077121eb45a80ee243fd733c3e7fe026e7ec20bb8ebe8d8ff423d877515fb8d83afa363fd08e75f46c7fa11cebe8d8ff4239d7d1b1fe848ffd7e3c12ffcd909abe155157be80ce4d0b74017cc7fb44472c3f8573030c014e70116ba9e90baba90b753061c28e83401a2ca0818ce19bd17414ab7af0259e93606bc0967a4d7893695bd38884238baaf5030397d1142ff24da56f4e220936027eb5c2a3574f1c5d4061c28e8340289850921c26d7fc04109ec49b4ade9c453715953314171f32591284329a173c5d501870a3a0cfe724cfe7be063459410319bb5e04b3d26c35e04b3d26bed7812cf49b0fe7fffbadc3c32e42112bc297d3c7f44c708224b93189e2db98435e96d7a00da04c352162385aa69da282361453a437b17bd7aa13fc002ad4ca9148e85c3ce46053a4527cb7bcfd600243be979334af9cec68522b2a13c353e483a5381c22fe1813486e036a392ac9c3bf562432a54a3a7c096c69ced2e2030cf473938b6f606f3dbfe594308c4af2901867a39c9c39a45a3fa95a2e627ba81782cc668885358499bcd3dc10612b7fd98b18f392a0a9709a826b681743ebc8f695e0021987d1052c71e21aa07390b3280d00bf6a72b1043b154df4aa79cea7721662657dd8cbeea4394bb42c1e51469a10e67603b4df35956b3a1a7ea641ec3309c07751c54c655cdac63194455e7e07d2b3e2509047e084a8a83093e3c379bf0623cdb5f765154653a8d65c6af3200685f63b989a694989902962b464fb6265822743e00bcb5cdf3c1258c4b7bda3c54f9a32a371fd204507d90432c2686e8844766d3522015f2f38075a75d924b1404c7abeb76088184c503c02955dd117e10c8c558278f034199f31f29004b634e7696e030cf473937db7b0379ee0077463116f4ea4d2fd10b34f32836d770ecd40a49e8a6a63444c7aa07e5901867a39c9bd98cd110a6b11c95054b84d35ee2a60aa34a2e4518814e2930c10be17d3196db451e65b135b40ba1f6024e7124595d049ce248b2b987f760ab7d2d1748c5adf6bc46f8795b8fd80498cf31070984ef86aec6d0b6ee74529d063c1be7197c48cb1d0a7ba81105d5a0e3222e2fcec467ec5749c1652ef4413038daa9c8236de8a3b8327b5257ad59eeac6cb2a3cd0207f76eba2ea8854ca581bd4186e721da0c1f49e0d673f862d0c99d37c80b02d14270d31e9d9eb28fa82fb0d830e243fbb055be9705cef47cbe820058973b4256b6481cf79288b60d660d76881371108b8770984b81f54f24aca4fb1015542260af389c8aab313160ba183983a8c2a85c5f9d88cfd8649e217e6210236de8a3b8408bdb7bca2730ffa344ada38f11074542f39fa44a98d11f52a98b49b32226c6c12d5f08de8f9b473ff431c464546091f325e718b3c88bb850a4de05bc0cbece6a0bb54c43a5081d21ef7bc4fc18da8a5d3d3840f439b04ab0ebd58afc6a908cc645ab6ae699a7a368ae01fec967b890912cd9fc3d432114fdd1b0b680c33d1ce4e32fc423bcab8ab4bc42c7aae40619e8e7270bd4798365468a925e5590b7a618217c2fa50c6c33acc8a024e7124595cc49ce248b2ba7ffff77fffffffffffee7ffffffffffffef3fd97d3ef3ea1538c244c06c6bf58741b441a17a90b39333dda7c2fc27c03b740df0b6dcb69c07f437a49424447ea3098f6747f94a0b732d03ff0932ec5f127e046bbc75c5d4c347f23c04d95c95228096018b28f541c5e820c1725490dabf48dc1f05eda4a39858c727fc38f9be8021baf3177e046b1bf866b383940d13138ac411b387ce560b0bfcee4e348b53d177587448ccc3c45dd2c2652fe0fe4a80caf937f182c1f63a79ad7ea81ec218d1fe18a6e17f4179dc4f30a39ad4484de386816bd89a0b3483ef03e9d2d7e0e5494de3e5823a4ac6124fa8eb01310e4ecd6f4c5ad8a350a184732a0eee33413a1f8a0851c45360a52737c1de7722c879c5c460809b5102e8e3cda534c0af4324ad2c87cf3eb4ee0a42ee539c7a428fe86f492848ea5de6b712cc8a8d0824c23a4a31f96c8f1947f437a49424490e6325b7168cef24c25d194385b2e472e20bea26dd5cdb46bc85544bc802743f1410a40a31f96c8f198254a495a572413a1f8a0851c02f0468d0b8402f0468d0b8bffffffffffffffecc3463111640e14523822675689eae2e236d9b937b543a6f9b5ce3f15b602aa543b584c8b34fbbd84072cbefab84e2bcd3eef6101cb34fbbd840730f45a6504b9d7a0023ad8e44c7e156d2103d1699412e793e22a9e0d52971a11c446a206b6ef49d469f77b080e60f45a6504b9cd3eef6101cad3eef6101cc34fbbd84072fdffeb7a89cd101a80631a02e9781f82ec38d319a89338b88d67cc282c376416fc305ce2487f5cf3282c5b17a2a70df22852330813246c3341ec240fbd84a6396eaa5e5f86cacae5da7d010935848fe71a299164b42829c50a4661026446c3341ec2428780c4b71a4be7850099145bd09b8b5455347df7d453d55fd79b897241d60351cb9cd568d70de4464b1fac6d35aec4da2cbc91b0cd07b08c30d2ab72d769abb6f67d0634f461fa7c6a094866b9924d3d187e9f1dfffffffeb7a93ea4cfb2289d3d1fd2c118b2e6750834976e7c21f14c52ead28036bd667cc107f5be6dd1d2c1adf36e8e953522b519e3dcfa78bd256db7c4c8beb435be6dd1d2c6b7cdba3a59adf36e8e95cd6f9b7474b7ffae617c75bdb936ad9b18c5793daf596068a96a735bb9fb10a61b2df98c38660944c9e85848153305c2e113a6ba55e1030c016f3d82951744493d9afea9d788ae52db706013b61fc92018569ed6a87fe03c98a7efe185acfdf85629900c3005d1f9fdb29d823e521995198b87220055e57c481626c213be7cdd9758c75188c2e7171321731edcc138515d5adeb3ba83dc76c3c41b09fe0017c959404ca82823a141f4b116156ff306619051f16b570720c397425554b0618348f123d85a810106d8ce1dd3345e4e682214445305c0ddd9288148ae95818030660052c9500f479807ed506e96c0354256ec1d57eedbf5d5a2a7eea2b16441b80f2f4e52e6e0b350d929eef80b02ced434513909094ef7b0bbdcf1ef76cee310e31bda5e1e60c1138b701d30e20aa2100c92bcb0c3a62193fee32e7e3f165e773c200bce0acb1b4e0acda01fcbf7acaef2c261d1d1714d1ad7ded245c4bab0c6e274a44396d8347880ab91d09565e0addb2639a8b1bc460849b8275df6e83b933ebdd4b7b2275cc792e645a2a411bd10d605eaa00c20e79191e862983bcf35f292a87b2714553bb625d61b8efc9e2b7e37ab98f8b2640943e1082f4ee391f7084d37e78889c09c1f4c7c4eee2f8b5bf9870631967af42f7e49662cd5054041e70ca51e07cd0310c3d072640786004f05cde007de400000613140d495dd901c5595daaba039f517a6d4ed0808cf94b45c53f5aef0d9ace09ee966555d1c609a052c941ecc9d81697c59ab774663fc0841f5eb2e11636e00d3f6809cdbc63710634e4c9832b2fd944acffa50717596c5b298e84da79b0cbfb4aba9e85a6d410573ef94f97c973917e3dac016145780ef1001b5b03b049c19f60e74f4f00d4d096bdea042edff8ad8000000c384cf2ffcfbc2bfe61a5aa428226db95774a39277cc5f5f1c3021c4ee66b6c05df1f1167587fe302eb9e483fbd66f53b2f0a1d680971970cdee297b3b3ab0206772e50d80b6161dec729db976cd20d9ed1bbb625b9712d374928b7ea591a5fde4bb6455216f6dd0a771e0b321aad042d26dfb38db9ed1e7911dbabf7499476be4c7ea8b2bacc786943df07e24220a73f5f4184208140031ce38f800bf84226eaa5722c9fbb8a0292cda6fddc8d2807f59c688f06f17509a9544df9aedcd9e3f9b84b10916a7531acd09de9d373101f5e4e29f385dd37b10d5a872ce0ea4c4794396477b625f65156698d06ff89e98d06ff8a628a3a2ef9cd8729f0425c73103eb770f353631d5740b847fdebf09ff0577cf1fb2ac7ee30e3c05139ebc9e0abc6580cb4724502db14b4d4fa586d26e49f33434900f019ebe61119a7b0eb2ca35aa1b3a42728ce32002dacd1727fa353c21fac2a4c8dbdf68f336cfb0cf7cac67738b8efcfc7536cbbbf1e6951d8ee3c4531c244b347c70912cd20d5873e34d9b692e5a3aa1bbafff7ec1f70f4112eda3f565b5491da9e40f20b96e514f0b6a16c8cfdb0218a2150b44e82537d8d2e02ab70b0bc6ff9289aeb7efbe120af9f53582248713ca9066a98468f9f57888729963298bc573e15a5d03f56837abc0ebef1539418c701b54c694c413a4dffa296652425d03c0110e4e65f81717154ddce25b00ca1e79c8dd858055d4e2b177834a19c4df0b3c864fff630c1161267228472f4e3bb7e3d6c2eced008d07f1c18cf562843cda744e37acb777ad8203ac8e358f67dd94675ac603b78452c2dab1135560a50dc3cd2e610e97911705cdbba8a4195c4402b008eb93684f81a10db3bbc737017b92f82be9bffb2c056aafafb6e21bb360a346ac196728152846312d04ea34e9f7602b020d2a408f957214a11f0a9bd6905e726cdfe836bc03a9a430442486a38308966ee1092b308e5c0a626320a2f0c2a60c26db826913367cf796ca699e58b3131ce748df62815c08622767510c0bf3b19270685cf96c4032fe644558a1f58b66adc21e589f00880ea1ff0f02e553020415aaea6127049e285fd268ddb8fd09c10a183c6bb9100360e630df24be34f80846793db71648cf69c5a2652b89dcc0a1800246e3b4abcfcf35b99898a0801d093d047cbb2cd80b5619c88f52ec5517962e119a42996a76c40c1cbd41018c8acc8bb33e97a664619f64f91e704dd1b1193816552b719400990ab9c0012bd8f5c300d998702a038dc34cc90130a0d3dee7b62d67ff73f9f81f3e017c9fb7a61f7fa50b414c12fa9d3795faa22a6785faa22a6771423f77eec249b2fd477a78d82899f86fca891377b4efe9c48b93a8932680180713ba7c32e4ea1027f962bd7c822a767411f1cd55cd4462912e9251c7693c19c1610674ccc9508c0f5f2e052892ab39464d6269882518e9e5c7c6d8062da5019aca1dfe4231364c7350321f622d7731a909107188084bbcd8c849006177e5b19118c06f053b476359415216b3ee73c3047109a7abc6c009f1b9fb71f43fa185005d4e0df2c23cab2374402860be4672bca452e7f24edf6f0ed59bffff6fe18279028cdbc7b963c66de3dcb1df14f6f05547ee01eb3a4367721b982c8dd17ce2363f0609649d47e0bf23151c06f0538f16400f6745f3e6cdf860566f060e0a837600a2c1ec12b636ad5a176ad1c535548a0c3e5f7683c6dd4beebb43589ffe63d94c43e39f820c25a7c18263fcef453fad088d8e0a0fe6f5c0013da7106163f5a111b1b13e87bc2780dbc62a9152cdb0b6b2defaa21af2b026bf8dc579879dfe91e0eda7b9652204d6bb079d307891ec54fa089a3cad31a073e1d766c454c0d0986687b5ce1ba3a34f9035c329b2b951e944e0b29ff0264362b05858427bf18ffe75f6314da6bede583ed35f6f2c2194f837ab2e59f72e81af95090d64372105623bcbb38174d3f5357ea712f86400caeb53b09918932423d5023783910994fa54271743449c11c649d3612be018caec25d30012f4ecc7ff7ea3351a30bc19a8d185dfd2fe2896ee4bbff818b2869b2f9db396e5f3b672ee3bf803c2451bf803c2452c5125fe9f3b76546a4cf38055f54f218235b86080474e76ee384f01038293f503666fdb1fb8c961c780ae98c42702e0077d3905e9b82265ea3d5a082ef3c8ea64900e29207f13c4c6a789b8e125a6d06fa361aa00c8402fba5021d2b3bd2c1d1d72f5dedc116036eabcc87a5809333a70a5001b8a27e170c6c9028141902b5ff6cc027df38aadacec771e22f99b62055f3c266d88157d0319ccab181686b2372f38d719071953db61ae68ccc738163c3d00c238f245fc5f7f3a37ab74300dbc444271457473206eb7dce60857ec2eadea484d998602245038611989237fc945d24303e77794540d8c51354c268bde4e3ae806eae4ff982891bf1fd7218c25f00bd709382920ca753860124b3bcd202c47819ada17f0c19acdf79bdc040c4a35d4c829ccaf8649102b4208aa14f017b7f9b3b38c722c0ac5c13c404164120bb002899188a5d80b581ee7df726ea4376138e024ef75dc70bb9d13adb7274cf2391bf59be923187e5260c0acaa0e383cdc5592bcd0ab210e62a43736581f532f808d4c33010837e616678e08f33f8440134b5f8d3834f3ac92779523fd44766070734d750a2a9dd6f43fae9ad9136ccd7ec91441a7c8dd7ef84a5945f90fc448bac6f9114c6094cf0ae710c7509ded144c768b9aa84218993b5699a4081f746644a9dc0f20a2a72c60d49752902bdc4fad91f779f00bea574e488016d6e4ca067863eaaa20ec70125a4932854859790bb5da06913ae343690ccd3e35bb75b94bec7d492a10226265660cec07296daad7641a21575316181d65d9c928dcde03d72f9cb1b3370c13cc605c0f362cb4c627f3a9425136513e1766d2a89f6275e435dcf720522a4430b1acfc8c03d9f0dc3ae6e5243594329c6560c4d6787dccba0bb27d3dfb6c5ad2fc8502a87995a022e004a14780f0b3f852701d862f942f8a329000e81c7d253ac10543df0e8d66e44b689b728ac5ffbd9efde6e8ea5bf8e4d01c2c058bee9b5c7c9a0a2fbd206cfbdc1d99043ea60e35bb784c36dfc272701f35575981f80ec21f1215003e95577251f843da5d0e1abc6ff6dbe7c6483881412ff15c56eba2540ccc1dfb140005cbdb16b3ffb9fcfc0f9f00be4fdbd30fbfd285a0c35e0fe4b0b3e8fdb2dccde7e8fdb2dccde805ab636f6576aa921a257207b2694a5b57e99623ac2bc68445ce5f6312e98e9c675067c16c5a4d2640fd433f10ec428921ae9d7007421f61fc8d5fbdf159d83b4753502462a30cd6c06356bb3e2019fab37b4a28c6e61e704b99724a0a3c8f1985293e5a0b658481b7a0db7a40585356ffd90cd49d6dd04904694f1b2c3085522cedf089c0f5daa63a5b004ad2cd4e3a018470002bf00e8224dfa6b0c8d8bd74f5a20089ea568b54c78e792333ec8c8a2776d75c066d6fbc7387c1ce0749415f883228cac7a2093dfa450ff5c23926109637430d0676780641dca66dff43166ffffdbf8609e40c224c8b24c2689322c930971550db3b4b7d35ecc179397e3e22a6e852a2d12dc93727672deeebb3713b1721ece6f3782da52c5cab56043b23f52d280709cd0bc42604dab7a23eaae6340db2226b1eb608cca4b9307d5668427349a2d3ea22441fa7e57e2085c445caedd506b07f482a1b0938e275499fe77a2f9cddb6b3dd832393609321e0f459957974c09cddb6b3dd7ba333fcab9e01847091919aa1fd53de7b4b27d6f4aa89dda1937c93013291f5c490706b0cce7b2edd5ca33bdfe06a216283f96ec9b480bf6ea35234304ad9de3f8a21ecd49ec67bc1693e775344e962fd42f4ff80e656fda59220b9082e65c761be71339bec40e3628cfe3d7ff3afb18c282e3a08911a0b8e82244b2a99e506a8217770f4f16219c2cfae7480cdab32d9ab8ea67b06d86fd5dff6c0248e1428f7884b4d1003cb442e7a21450780998417caef913b1c01ebe15d0d3158765749adc22b84404a950c194f5649bbbf5d34d0dba4cc9a686dd265ea76c207c272818952ef2475d5da9989eb636a6627ad9734570fa0f314715c3e83cc5262eb9c7cc22f1e3bf0b1e3b129a98a93b1b67df04af521a05e5ee6a52abe76174add60584238d87fc510e3c05d2d67d25b40832239711f59ce2b53d40da5e0c43efade74ad1fd21a73742d2286062c909755598da90d65561984176b3dbb76c528c6662b4e9dc1801642184f11030b874439b4b334abe624134d4a5e8a1bde971fe0f38a78a3455eda4bb763b8f117c90e120edbf648709076dfd026f9b89c8416e14abe67324d06f400c5a5747d731be6d19afd63ac9044b97919c30a0089b0424c88abd09dd30ae63554003d520fdbecfb8061f23b27cb80d4e31c18a86ff928b731248ea0bb5348e3cc37d512d115c40d8bb1abfa89b54261dcb1318390510b3e71c2304182148e70344182ee0ac9fdf38584b20b8f234ca02af828aa4261b35d99736eaf05c21380bcd83b4f8330399823c2b640bde6768845011d44a2afe173554194647491852a04eb79003700ee18a340b80b52aee6906ee94289688211192ee1f6e530a0d959fc41a3c509822e45fd8b60660e60d6fb33cbd631bef8f560a3305ff17982f9512da2c29a249156d9f3ef34132bc024cbe7641a5b098be8715bcfefc1eb438b3feeefe62781cfbd464cb04b8106d01b310a0368cc9fb0a61e13ca0811b7b27d4e4b827c1031f27570ce68934cac01ffafbc6aa8b0b32ae28886a0e26ff0e7f1e2131fdd312713754f45614c802feacafbb9930d46c01f7a34b604af3794a1c2927aeec402fbc8ecad1b3651adb36a365021c8fe96da81716c71328f8282b2685ce931aaa3382adaf1a85939f7144058cc985edc401d4ad6e5aaa63462dc848bc0b7fe5f6450805ae56b215313d6725d9d84627db93d4ae2137c3fc15e61a19531fcd76bd3c06f45a406e6dc70a236b773980936c3b2f40edfa8ae6c40e2038bcab0a0be5b3247552051c684723eb1c3d4c21886f0cdc667d4ce904fb3caf15d418a7f5d5586f0ba0ad26b0250d988e3d17e608285f4d024e3174796aa2fa07a01d7c100514858cce10df0864d841d1d00175d3e4f83719a6eee6dcd00e85062f3eb71020b36f475705afb1b1e1cf09b542cd3ea217c79189558033cec8945de90ebf91a20114f6c5acffee7f3f03e7c02f93f6f4c3eff4a16830cc0020df0d964a6eab76678c94dd56ecceea3a0fd7666fda39d9777a00d76922c92739146bb481de79547cd63d48ba255bea9c1162ebfc00771033359fb46b922d924b0eaa747039677415d7c406ef0a1a226df4ea0cfeb09fa4433398b0ec0bb300efc28b63e049e8d6fd7b6ba41086b26bfecb0d851dea6469509865f855f96907e4ced8af847cf85d3031809435f616c824fba6bb076cd3bf9e1ae9e080cbd575d64d00cd7460d3e20f69b15693e116e74751ef82493f47f523f03389004a2f286c66cfa069025ac7668ad04137cdd753fe81923cca447b8d300a870cd64d15d0e0cf3616227b6d5f0966ffffdbf8609e40bee58a7f25d1f5cb14fe4ba3dc5f98e7b77eafad27dc7df75fb95ae6614a45815c4257561549f29a3d582246c8071f8e3782eabaf0c94ccd684424a9b7fd79c7d962999e944f82a91f120aea99c39cd0b14f35b42134ac4b772335f0e02184091a334f91edb89a199d17de92182fd5cfc852a15f40301c1427e77a2fd683c351c1e17260ad5fe0975428f6e55946b41e1a8e0ee40080a200244aed0e41419ac1bf5e60ec374081e6f346585a73d71297e3963c32cc307ffaefbd076c8461b5088efb0fc44da7b3b1d9281accb8dbc8edabf1996e24cecbf067bcf5094e4a6cfadbb5d6613639e624a63d44b260d253626f8744fe6edb7157e7214b30797fcebec62ffc866e511497f219b944526cbb3d8bf2e96910f6ef3302929627e7a628e45febae5175c067880172aa3ebaec24dedc2dbd1ffa622f8d6c200bd19a00820b8822eb38034939e624e715f90f8155821eeb341c2455d9a03aea4370934977a77a3efd7fcbbf0e2c1fcbbf0e2c26a21cbe2eedfae612a88f9cfaf5d4ca39de12ad328e7784add5102143ebc56204287d78b62bb1985b31385527241533c3a2c5b03341620954cc8b01f14f3b138a30387957000aec9459e845b1a49269012927dce5232215c9b8aac2742b69cab00e6ba308f000510609541dd7a8aeb35da708b1f46db2313203b8c77aa0b9ba061466e7b546d4d85b1fd6d8eb090552e95fa089eca2f82dab522cded2afeb028ab8d7e86e60e5a0276e8f00aec9459e5b4f43a4a4990c236b75e432e891e4fd69836afb3d31500735d184759a67391eca5763baf51649685eba550d25a17ae9544007c94e816fe327152f40521971756c8ebc68ea5a050b6c2dde263347cfd9533468254cc3b66fcdc8111ce4aa08107f03e28e758525fcfb326228571b2dda2800ee01bb64f19639b67c31c0b81c477d703ffcb45dc235aa43982193a920aa321ed98b14edca209f81fa60d01a81b98d12e055714e38fb9b0f5a7b9b22454909d7c1c158c74d6edd404d883ebca38ab68bb05e88046e1fde9579154b2b6f5383e38d4edfda0b6d187db23000edad53e3a9142f1eea2923609a9dcab789f2880832024fede8968540ade4e7b600275ac42f1edf0db4a861dd94322079c948188190baf655a90ce6435f7691092a470be45dcea9ba3d592be4a01f6741d7dce7a6f30291e08bf1440032806de75b20d4d8ee9c504a05d287cf9bb65140ad442ddc999f60f0ad142c5f0300165029917fb30ddf8cd2222064052990f1bcadf8e4b341c4fa8b072b9b027ef87dde3c09c775e40001e62437f6004d883ebca80173c6dabb16233ecb0cb9889900cf5e3fa17724515f3f8c4f84580a605f818cc81a4805940a64610071a9fd461983241d2e220c20a9e697601831b70c9df7407e53efa0a000fe43d01b5e00f929d02e209afc99ac892672b5ba3ec70a6ca70f39106e090b65ac2992e365e2fba14aa24c9ecf0c7ba23c216e35e79830f341d231091723a30919f91c33a2c3b9751a8c4846fc9561c025739ac651820e39ed93ca800f26a659bc19b08a54b9990b8fdba84403edcb3529aa117c708a77b0007700ddb2c0dd579839d321f15ad4b77a01a81b98d1383688861b12902da5e1769280ad0af6b6e01c97649cef121ea6245b9018a3ccc1cd0523e81580aaab09a849d28b24627597e82d48392dcee02880d3bed411df2bcdc6b2212e9d3bd4771a40befca4581560079890dfd3807a6ada9f7e0c490ba4e3b834631522a6c1074c6114700395ccc7277c1120831fbd47f66d67ff73fbfa7f7e01fc9fb7b63f7fad0b41768732d09ad5c0621acc26d20310d66136a02c6616cc4c912b16db42c30ccf2175538496470f65ac27d7d424fa791fa1e7ee6a834f2e9c528873ebdd4c9c22399e9b689e203107aec5e85c541020b3c4e5d7008f7d835779337891cb61f33651da8debcfb9048e17d43df5820a8fdf9f0d8348c58f99ece2be3fcab2a6fab99ac7336f22972ef06855272415360a028c537b1a12f7dfbd8b106912e1063a22b0f76d6051548e119333aa900dc8a863983f216496b1434b688621e2f336c9d1dd6774c5db3ed0014418254d8481bec50f9c54627cecca0016c9b29f7b00b64d94fc00edecdd849bca406f1c9712025fa18c28603001f0371d269af8f0a5802267d6b28f4b77ffffffe38cf205bc1b946fd6e383728dfadbe2bdaae3acbe49c14ea6bcebf49e8982ac961a5d190c3bb5f9ea04354b954389a2c3a4ebd2c18fbc15d9a2c9dd09a36326263dfb23336589ed8e42119cc4cfd15ca69b1647c7939338a2214c307c8452acee9f582df5cda63a91ded069d8c82f5391126c388b2928767075633e77a2d84e7c341c600f86e1923e08cf2b99f2d262139f0d0717ba4a355694b4e9b2257a4879352063b5314731049e7be58605615d3c0606d571d65ef8b2c93e4cfccc4870cd3eae90047cbaafa2205d9c8f8783debe52e6aa51b0456b8c7f93b1618014fc10b0a402eb125512a1365cc5cae1cd8c5401bb0f0156c233296147cfe813d698bc60bff7afb18bb1a199a4380e3433348702caebe5051e6cdda43437fdd40a0f472a24badf8a53f7be8ddec366ead7d6506737588482c551167fae46298073914c5d5802bb55c8ae7b6c452dd415074175640155f895ed78bad0a5a65c60e7ee7574657bf5dc013860e877004e183a1baa8b896f0a91e4497abdabbdd657dcb462d3ebee5a316a1d360aa2e09823bfd7a423b6525ab0d014b3429cef14c71d3d86f17fca0b68dade96027c614c6054787ed478f49d0c493d0260ab9486d1874d0d2f7f810c1dd6a8a6e2a09919c24f03f0547eb7a5809f0c13fa82212bb5749f8a2f124f40982ae521b461d3000134a829e364b94040458e2e9cd726ce004a400703f3a2f5e153dfd1f8e430ea008901d5e6e5264014529e4f5cd35659520ef42bd5a69055fd6d45938f2df9c6fbc3ff0c14f814ce9fec5f1e5b7caf166f611e60020c8c455380c93dcb2b2c6bdfd3d26020528cdd2a11c3bd6e4872511c9f881ce66ac75ba0249d25ad1fc9935e15238114372e92ecaced34c5071b2abbde77db7cb2bece0287670ca6a09003f098a73282086727cb4cca4c8a01ce255cddfc0f4f2e990002ad1e068614c0c886a0f52bbc6613e05b163d5248314d93c2efc2378610c3074ea75a59dfe8efef1030443c04063cc3e3508aad045b1cece9e0673165e00744a30556f1c1cc6219c28136939a2ebc02e372526452bbc6613e00bd101a3a30751b3a1b0071b25ca0200703f3a2f5c481ef3be5f1a6acb2a41c458e2e9cd722cb64f1bc0abfada8b272232e34e5fc58d0bac66813e01eb09fc1928141d604648fafc5c1f714e765bf31bcef12280f42bd5a69007814ce9feca1d9c329a8156ceb0427045f6475f4f38705c2ef7d72e1706af01eeeb516d7c1d8838b3284538ae14e3c54d1530b440f2df9c6fbc3e94b0f58f361e66a3e3c13434b83cf17e9df2135c4883f3bf2802666ee871c3a76201503fdd93fbd604e02fbc81fbdf60000abf821eb72a103e77088e8273c2832ba04b3e002d8414ea1b838304e28c4fb6852cab9f35f80fb933963a11a8fb5b240368567943eff89549303ae9be71a33e4f298465f79db71bf20a0134c45a9c607e9e541a9011a8fb5b241db71bf20a06409362ab3908e6811bae670befaf0a027c619302e1625560ffb8bc9099add833f5da1e7badbfd71b92820c98f019f890cafd6c8e4e82b5ea639565ef607604315f3c89042316231dfe6953487b0a113284424d02aa08693de067681668363d40e9b1df842b9559a2e3d6d62bb981b19440756004b33b7c8f80e30c74c511efffffffe988102556539a15d78db73834f59a1b6df34be7a173a534384d12c21b8f4aaffea449b01cb810390e8898a3f7a288a833f08c36c0abe2810d38714c62843aa25744f80d66bc95f936039702001bc146bde706080211c180cd761937308d85ac9b6809dcdbe2ab8e60c5072e664f6aa2b668b400876c21530e065b8fabea84f43c70802700e5a2fa07fd23e52280db8ee1fe1023662a0f151eab9faf9192aec86409735ec2c9e6df155c73013b89f62fc37de3fc02987fe15b4ef9e1cf5fe9a1b999da637fd4de7b464c2fe2dc4c659842a00f0483a7bb8e40b8f289184e0bb6e0a0506f1913bcb7dcf28e102c74ed91311e0126343850637a53cb54dea83b8b5f58dd6c0ff14f4ea529e508eeeb00617ea7163eb547067e585378e1e74ce2a923aad8eec712c4931a5a3be384b541297005323df93e8d05f8544e8b602bde4d43938b5731c5ca445cce6ca27e3959c7c4dc00da6f394f5775aa2b8c2ac060b5a524e369c04362cf9065d41a0727f07613f6ed915eb7ee87fa6c121a4e1a084004d2a0aa5b683f0b44bc36da0680cd01a5ef7f424f0ada057d620f6d9d7ccd60938feeaa1c4183dcf985bb6fbd4d006d00c52dc205a24155cb0146374dee9873171ea4960ffc3057403ab9ed96d96c2f92c6c205f3bc6c1e176390637b40eff18284892af0e62acf28f12ae03fc6201d847d606f583c9d8a82630846e4438c9c4dbf6f127a06dc801129c6e90e98e7528614b55a3a2061a04592988bc538fcd4766a3b559d42ee67916c3785d902343a431ed6d7d072d7ac821afb2732213c64e6a610a644a35659ad069c85c5ca172ffd2019310ba917666450eb263cba08b496fdd571e3af5f3bdb03245e9158663c5c6021d5f3c9d0af3e8f347e688625036a4238b80d7e57ac78c23e38e6df8abaf21bbfba222e5d301d216b7bd4fd740bf1bc658714fc177f9e565ae7e36a1825ca39505bc4376934c65ae69051b49c6f1aa0ca0de0d63c95f7d0094e97789a82441975778047da60a0963a67fc675f4bccb5cb11a2e0ea77ffc3135064503541d37c524bd1413cf4db9b1be84dc566d296d59b474b2aa7233c7345ad39c7e6406d132cec3434460497d08f81e3b1f09042a50e4d228736cc0a2d10309680730c042c68823ac3c59ff9dd102eeb4702fc00610ebfa700d8548eb65c17b9e5f000874ec402a07fbb27f7ac09c05f7903f7bec00015c9bffb8a9abad9621bcb1b00aa8d3020d40bdf64591350eef5c7d23b8018c2b18f740031d84dc42006570283560da329d44a1a267b200bd054095f378ed7239ed5553d03e650d68987071b690c339ce8424bc69222d1c5694fca0db70b887350c2eb8f375c43d7433fee3440d2fcfbf621bd71405ff0802c8fa09cac01f8e4166de1912a163cdc1ce50bd3133057847fefc945b215fcba8e076bd45a1cc09ca658120a0953c858296c1c366ea6f5c299388681630aa9913300b00251630049003f28a3d6ee00b65960bba00cbad167fe002064000b4c481e5012cf227fe98f931802825ad9fca8036cf7b06c23dfffffffd310204b71644552962155c95e8575a2fec4f47638d98d7580bae60889e6100bc09b7a68dfed6dda08aade1622f7a29e55ee99c25f37299f16002559ad031546654e99a28ba78cca8c6b4c07186080de0a6df1575f4de41fed6e80ec59e82d2bf345fe89b132016888ebf632af868c1e8ec93847f174a0dc83f0e717197bb74bd503849a8df7a42fedfc4b9b11ddf44478818005282a58412214e4c45157406566b0adfab97fbe0da15593c4261e625b568417b53fb4df37de3fc02bbefe6e2df1af784eca3f6b769a8b7a6b0ac477f849c093555814ccde7441398289ffecf27e628a477c008c2934fe462dd9384ea23b19b29981bebc47443a9a1aa8db63ed88ba10c28cc471d5ffe28c900321f0abfd8c8186970771581563a78637e6d30198ff38547b2880525e193ec2bd8cc4423e967fb8c5e75ae8900b80692fc5102bcc1d140072267eb2350402f305db91061a60b419c7e11e8fa8a680401eafe42f081dd6a8c20fc76c1ca377752ab25d1127f3d940fff49fcf6503ffd654a39721259ddd1eb6c6c0793a3cd739f00134a82ee75c86c2d9c4fd464327ee6552cd301cdb42b4302742f722257b20ef13e87e66fd4d1812806e253e9e950b1ce7848d5783386e4982b1cdfe58860ac737f9620cf73460488e1ff860ba1303bc481eb6b1cbf4990c993cfb09aebd89c2d357d65a0e40cc8e072e2646f2476054d86b9faf1370d53417d858427a0d2a1c61605e258eb8bdd6e9c131f88ed265bfb1341444b4bdb559ae520256ad489e87940eab94fb5f7c42282f022c0199852ac2bd25a9e9a0d73f2d4cef1095fa5c88a16baa5adfdb8fa0a57facf8dacd51b37f3ad7fa72697c1c53441abcbe1114c198375a0be3828f251cd4f18798538a7cbe96f0e3392b00ec759e340a6c4a9e2e685468391182a171df270f3dcb61e9e742854c65186caacd54250865f51e084c131596a79496d2ef4ef7ea1914b879ffe9880155dd05a9d044bf2e9c97809035c786da6de1a7c1c81b42119f759a9301c6ffa8702c2edb995a87521a57f54b4fe833168834a3526e1c2097bae5227d40b7c900a033b90e688d0673514faa0b6c8c9afb67240513db9ec6b6636ef6d88033168834a353122e6445160584478b8840c5ec55d682c5b5bad29119cb31bbec0a690047e3a920a1318cf647acedd1d915aff26be47316bffdf3e341913f3b0ec2737bb5aa412232785b464f21f031d7114c2969d5de26580cb4499eab2869ca670b22a03ad72dfb8a81d3b100a81feec9fdeb027017de40fdefb00005f646a27003342cfad3fc5ca8781f03bc313023a4eda291e47bf7894607a178f8c71c43c1b338442495026336d0eeb2002122b54af078501c82f32c317bcbb581700a44be2fcda19ea8fc1848e03baf37344a0260429fd146d5027db46bbe145b9d8b39900f906613808c03a8585a81d8554b646c0cd0a5044efbaa8046f1becfb442e4e30cb5428f3754f1b1d92eac8d73e4b8491c5f3aa5dc5185a93d4d391e504f2fef474234b97ff9a634cd79a5ac013fb1e0337b074e5f5cd6a1010196cceb483938127052cc44c5331a45f013a1ee4a0d80374dbab2100090757723248879d3aac8ec91972e0beab402b33e714748025890ec04ea3dfffffffd310204bed682f86e055bc384517bb7c7de6e25cc1c922fe57ef14d18c1d6de8ffd6854d96567794c9c26ecd660f21cb08f21bde8bf54fe9f9aabbfa969bb8ab10f1c59036e002a442997d56c00e1e7156483377158d4b2c06f05d9cc6ed6a45f2f4c104d141306cf6feb1f005efa108b9568d81acc2a66440a959a128f6360ac9185f981a62c5357583b6f6cc92abb51760ec08e784f1adfff398861de27827039b738c491e781cab1b46e711d24df1a0d36a9ba4bd33f638c8af1cc49a32a240f0589d6255a2e128cbdbef1fe017e9b484f1778448cbd160c12b3211afea33347de6e3fd4cb5e7d9edba03d2dfcea50800a2bd09de7975a70a13de005e46630f60013a3ef8187008b4f95e99ab4df3e5322e6a812641b88e38e805510aa0e75c88d0551fe2eaf62f52e37f2cfc8c334b1f9bcdc1b66b126a12fd41fdebf01e269924a254c2c650c57eaaed0e4fbd9095b6023cd15a18b0699df534ba9c3eada26d82ab89b966db325a7cacbf8c8def9feb52107292d43c079dd6a8b64cf6d17718d837986282b0136e5d95f867ede1bd867fcf23ae0494bd9ab5b8ce6e026edf552002695057c80fb2a09490e71bf84d598cc3c20a98533890fe6d41b765e71c29e540478a8473874f63ae029626d0ad463bea85f4ecdd819b54beaa026637cd96ceb63440e818907fe182ca84195d804105dfd08458023be02cba40306ebf4e3d800fff673a8445a598b7b6faf60a6b06d2a4c166a1392aba83fd8fcad020efc93a640740510036c021d22ca648017dd9dba8dc01d3e43eb526d011f66d7e62fb53743380fb22415bc2cfa566b5f9682182709370d36bdbd174498571e9c8b224598d6ff482850f6e06d87c1b50b45eab623352f9a090c471ad378b16347ae34a545119c14290c76dd20e4203ffc73ff0b1880c87146402eda5288e4b77076e5eb19be5467b6057c4da2cab5470db7000b1e763c92097895da56d9e739edcef08d072fcabd200347a75b0d801eb54faf5072335412c90a4f5bfad82319b85ba77b69f3036f2f1c84310e06230c36479fa8f1c0189115c44980036e9747440062329e3a00068f4eb61b2d53cd36ce91f722c645391c239706b03e6b73ad11dcd268aa76ec3400bef57b03107d90c295974314c99ba5693178f7e5fa3b8decdb781e48ab22c6d2cc5056f809e0980ce214be2917030a98f5cc57b788911206bd74bcd2a502f418f091415620f6c8a000077d71615c0012da827401a1e4ef8c170007a5363c343a76201503fdd93fbd604e02fbc81fbdf60000b62ab3a891829c56b4dae50e800166a9c922402b404a5864c000a09db028800463fe9e7b000023e880b6000ac75454a80214b228c74c33c39692e4b459be41547037a300c529fea18a0214e6280f88d1f9204164df47ee441e01f456e1a5ec0261f7a65a409514beea9431f1b8b8da21848526d77a628908dbfa2c328000fee1a8140001b3467e6a0319255bc9a81fc2dd0fc151ddfd1775dd64aba30df1b764be5e99c7a159ec950d036a13750dc04abb25e4ab46d240f101c7a824849363724a3e70e0638bce76405583164ca780e2ee22c8f5400168e12bf2800082bc38680cb9f4205af21979599759180002242048980013fa2a6388f7fffffff4c40812fcfb37533fbd48ac8b0750483f76cd0e3f2eaab8e3a45c214bedf99d4c131610f0960176c5c07f5a61a7961fe00cf7a2e86eaea72dcf281255f76aa1b00a6d614ab43a476071a913836de9b05aed83510478806f05bb35849716e0adae79e10000dc15f560c42c26b4e2b4cd65cf6eddf41f9f2037edf41939c1d2891a00c2b81f2d0eff3b3086033751b921ee1a6715a7770c17d9b5d26c8eea55ea5508011fe07df4c671ec322f1e8d101fb9fe9c667cdd871d082df927bde5001ee1ee861b7de3fc02d9870451c8e8af3a776b90341b3f47ee716c547518c35e0da0cd21647d013ba16fe6c94ae7bcb62823416a00080a55cdcc001f6ad926600139ce72f67b2a297fb51e2a84613f5f085b417f13225b3ac804803ff16c02e7c83dc78fd04686bf74930b05659625f277009c9f5788c080f4a66dd7c4a38332d93b00501e4c10e7ff74cd41b11ec05048ffebde609f5896d2eb0582aa0cfbe6430b149f40500e474635f7402c91ca92fe41182bb1588172659212380961f58c1267e51378b55b36a05062a6ddfc9cb9aa86f9590eb072fc564eb39715592e141383deb61a1b6e73010f191ed491751402bd11a6546493d103173e8e0e26340edd27ffffeef5f8b3f39881a85f16348185659625f279116579148a262efe7200ceb1193d98019cf002e3d28ca11c28e8a882c9933402ebe61ac0cc06049e6ca025eebb4c527497a0e8e6c7b4de2e9f2f240ab44d5945508bddbde2a1f0a261991e27433277307c1a319f14f3afd900f2ac9abd2c8061e1e93e618481f209d9e053b0b912690e412124c2c0001d763b4bc239fcdf7ff7cfea175f7ee0eb54b4403505b00a20d6f419e97bf298700d59bf8f80203dc01b5370044fe5e9154a20bf3daebb98ac5961499f60fe89df7afc04d486512ef6fdee8f13e8a5ee7005ea266553842a836fa30aec8f5fbf240319b71013b5a27152ce87d1ad66a3e39b502abf48a8c09ec66e7db87a83fae98f81fffffbab2d914042db01e142a7e4f801e3e2d9f2ab5717a6c2c1c0023a7568f20908677c86022e0444f66d916106e7e6d48d000177ca98ec993a7f16e947cb348753919265019510e248d700ab3c1195bf07aaa170b29b279c9dc36a0c0e100ad884e206482d03a3ec0177db76a77324a675d951f722b4e139d77c0a62b1b75e7d22fa613aa8e30e566b4ad5ec018a856d820401dea275d74303bd44ebae8801dea275d74321be9a655e6c031cb0613417019f0b44f3c204fb52d70b5c04ba4cc6eab901dea275d74303a9f08035dc03bd44ebae88064f803e8fd403bd44ebae873a3820dc27ef106bbfdce4a8625816fd2e070c4b623ae9e72638a51d9b680d81fae70053047d5d77b63213d186d8a23510aa8bf465e00b2d503e509208345f233e0152a8333838e804128e8ecd99001848a684af0b23cfdecccb07758695ed4b11dbce37d01007f4bcb6330790b5dad2e91717840c0147ec0f15a547784a35938f71b3f02b1483c5a4dc0383001bca8e10e109bc041f068ffd9663e421cbe034e76c0b75b3dcf15a0b5742ed4c640b9da532036f17a5ae0ececf39443ff8faf70761aea04d1a169ae94215cd11f59485aa981046e23e469b4b46608521b60dc13b91a9c31c26599fe0812d8ae44969642d123591274900255c94d1b700a5e05c5f470185d54c1a4c0684434cbdb3027f370051b400028e6da428027f370051b400b654b08a0002e6448734d2055ccc6313e5709dc0a5493879fc92c793ef1b75b53e0ee00dd25daf754501e832f7f31f058ae198864c027f370051b300a707c7fda9027f370051b30217e37d46fe00abb125f44304f24d91d9f202d5aae0a6036d16036d2626231d3273a358049a34f66b0502f505dbb1d201c8b12aec7d3aa898a907e107629da30e6027cf72b2fa5b23b1bca4bc5578f18bf47f7b7920bb7441e013509a23ec373136014fcff01a958cc0c13c0696890a01b003438bd1ce4c01bc5fad35fc005738a59d340a30dfa31d1b02311e118fa1002d3def33ac12fa477d511307f31533258e06512c0ed5ec3af9d07117010ac08bf468193f847d40aa0f2ff761394d44014f69c0b6ef02e99b3edc8c1100cd0b1a974dc92f32e0f60bc03561be8419a9ab3cc5d82776e279aad5054fb2889def1e309d0105370b60d0e9ee7b01a5ae685e9f02dad4b71aa3207cc9fcbd982f73802f513322622c02ca8b14a76fdcc4c32df6fac04b34697a14c17f443359075da0031dad4a18d9570cb6b8e20512283e3ac1209f123ccd461f60000000000013fffffffffffffffffffffbfffffffffffffffff0b84a5940fa9e4c121f1144cd096989593a0b5b89303364e39024d0b873b686a978c61a11a948010ffac558680010854674dda4bd7376275b8e95e053c7a15b25d358144381796a3714839c364ab644771779e987f32478d4a52a0df698d11712b499eb03aa64caac5538ce0e991bcd2cc57b8992c4c766f740030c1d42369d254a52cef1d6a4b1688ef18dd12e62e5e332b22a48ee78f742524746e62db48219e6ae7e7e3b00077d21528390002f6d63db1e012c705cfedaa016ea9f7c90a407b643daf156003c40637229d0163d27694b4c00a962229224805038e788db0004a6b3c0e3d800449ac15bb52060e8ff75dc54053c560163b4033eac043631401aa7a286579011c4573f3482416513e58ecf600af4f4f96c270131d95534ee4125164957838c0c3348f80f4801f9aeb485d8c01b0c098a31280a3c2c33d3464139722d810ad81fd5a0e28c8c01e3e4b264b9e0ffc40e7444fc1c57fb2e8e60015917405f70f0971ad5a3c90c0d71ce853f784023858f5b558020909a65138f010d767e8fcc00342a2814a69c13996ec41f9200bb7b7f60dd9031d60f05978602080124aa493ffffffffffffffffcf0b3b2869525eb4c854ba8380353bccfcd6e017bb960bd8c00000000001fefc8f5f53ed44bce1f864509303332ebdfbb83fa1b819bdd896e6f38d68ccced6842866ea42a1f102ba922aaa557cedbc0715da8d040a50cc172d90b2601021062344090cf374bd58000000000021fffc31d6edc55e5d1a77cc13b9b699a57613f48cc8d1ac73c75c0053bce17c13d0001adcc093728e6f706ffa66b80ace919fa8accef9d86e1d10f07b249edf923bff34c5a1c60e312d9258c0c65a025da8f0500fb716e6100bd848c85ee06a6ea5c5a1b405ed19f0b58c03c74d01f685000000000009bffffe3530138ea40690f2f1262cc3de57f60db5dc2f7af49f95fe429755d79c92926d06f25f070033ac8b11c1f12bf9a8bb052d76ec6b56548953884d37d3b32001013ab68ee83fae34cab5fffa884cbe405f0c28a9453e2ca28322d78e7311b82a878012c62a91a19a1bc36a03f253826caeba6642f5eeddd466aa84f1ed6c50672f0efd3861be19d69a74169f4b47637e3217fe837b5477354713e7b6a80171025fe990123698bfbb132b1712792cc4814b50765ffb153c7389e167034f461fa7e080000000000d7ffffffff0d0fb913c1ad992924d6432e6ea03a4c900e1f000389a7eae9fdfbbe1225f5d85b48f65eb97610e8c07f747591e6250b70e86dd7d07a980321fb56349fef804acc5a41f2fd5440fc31a3a951f4d2dfc1551561e6605f0f85a2021467034391e586b6b2f6b707a6022286e582bd00ba7513ecf5a578a809d06b7cdba3abfffdd38b4ab41e13b0897804a9c2f00000000000dec8a90a0596935de570e82dfa000000000043dd1af4206be3a26ce1d1e1e3c2c660daa9feb8d0c3382e1
def blockCodesOffsets : Nat := 0x44e4389c871390e2721c4e4389c871390e2721c4e4389c871390e2721c4e4389c871390e2721c4e4389c871390e2721c4e4389c871390e2721c4e4389c871390e2721c4e4389c871390e2721c4e4389c871390e2721c4e4389c871390e2721c4e4389c871390e2721c4e4389c871390e2721c4e4389c871390e2721c4e4389c871390e2721c4e4389c871390e2721c4e4389c871390e2721c4e4389c871390e2721c4e4389c871390e2721c4e4389c871390e2721c4e4389c871390e2721c4e4389c871390e2721c4e4389c871390e2721c4e4389c871390e2721c4e4389c871390e2721c4e4389c871390e2721c4e4389c871390e2721c4e4389c871390e2721c4e4389c871390e2721c4e4389c871390e2721c4e4389c871390e2721c4e4389c871390e2721c4e4389c871390e2721c4e4389c871390e2721c4e4389c871390e2721c4e4389c871390e2721c4e4389c871390e2721c4e4389c871390e2721c4e4389c871390e2721c4e4389c871390e2721c4e4389c871390e2721c4e4389c871390e2721c4e4389c871390e2721c4e4389c871390e2721c4e4389c871390e2721c4e4389c871390e2721c4e4389c871390e2721c4e4389c87136362524c462f884950b03a160742c0e8581d0b03a160742c0e8581d0b03a160742c0e8581d0b03a160742c0e8581d0b03a160742c0e8563f09cae10db41d048003100062000c400188003100062000c400188003100062000c400188003100062000c400188003100062000c400187f8c6ff18dfbf3bdee07a692f4d25e9a4bd3497a692f4d25e9a4bd3497a692f4d25e9a4bd3497a692f4d25e9a4bd3497a692f4d25e9a4bcf5679a18f2191d6ab3a1a274344e8689d0d13a1a274344e8689d0d13a1a274344e8689d0d13a1a274344e8689d0d13a1a274344e8689d0d139dc973b92e130dbcd4379a86f350de6a1bcd4379a86f350de6a1bcd4379a86f350de6a1bcd4379a86f350de6a1bcd4379a86f350de6a1ba4c374986b07ad30cda619b4c3369866d30cda619b4c3369866d30cda619b4c3369866d30cda619b4c3369866d30cda619b4c3369866d1b69a36d32a2663c14c78298f0531e0a63c14c78298f0531e0a63c14c78298f0531e0a63c14c78298f0531e0a63c14c78298f0531e0a6327cc64f97df82f0195e032bc065780caf0195e032bc065780caf0195e032bc065780caf0195e032bc065780caf0195e032bbd9d76822e9315c958b29a56534aca6959366b1e416220ac44158882b0e6961cd2c39a58734b0e6961cd2c39a58734b0e6961cd2c39a585caafe7d5ddcab70653756a44ad4895a907e51c74a2c7d43832870650cd4a15e942bd2857a50af4a15e942bd2857a50af4a15e942bd2857a503a49fdf53dea263504ae1895c312b86254c74a664936f526dea4dbd4993c92e0d25c1a4b834970692e0d25c1a4b834970692e0d25c1a4b8348f9091f2117972243a44874890e9121d2219d4384e8709d0e13a1c274350486a090d4121a824350486a090d4121a824350486a090d41215cb42b967e3a4f60b9ec173d82e7b05cf4a69e38c3c71878e30f1c61e1a73c34e7869cf0d39e1a73c34e7869cf0d39e1a73c2ec782dcee021da6c37f266cdf8d9bf1b34b365206bde8d4db1a9b6353086a3fcd38b1a71634dce69adcd35b9a68a34d1469a28d3451a65634b0e69084d12d9979d3260c64c18c96819205321bc63898c71318df031ab663194c63298c30317f662fecc5e398bc73178e62f1cc5b618a3930f0a61548bae796f482de905bbacb6f296be12d06e5a0dcb3ed967062cb1c59638b29d964e62c9cc59260b24c164982c930590f4b17b15fe82ba9252cf8a1bd1437a28636507f09fda13b72276e44ec509d19938852710a4e0a89be5937cb26eee4dddc9bbb9377726e204d6d499519300e23c00459888b31115f9229a844a20872c10e5821be44340885a590b4b215e442a34854690a3121462428c48518909d020f144113c80a88ee031cb4a3969472a20e4071c3a8376386ec70dd2e1b88e36a746d4e8da401b3be3677c6cc28d9851b30a366146cc28d7821ac80350dc63d10c079180f2301e45f940be1f175e02ebc05d358b9c0170ce2e19c5c070b80e16fc02df805bf00b7e016fc02df805ae20b47e164ba295ec4ee909dd213ba4271e04db5098141302825e604b78095a012b40255384aa70952412a48254904a920952412a4824b3848b608f26102421e4983c93079260ef3c1d9c43967872cf0e49c1c62c380a070140df821bf0437ca06f940df281be5037ca06f940dac41b04434f205c760a8f0151e02a3c052f80a3a213960272c04de509a4c12edc25db84b6e096dc12d1c25a384b470968e12d1c252b8467c083e60f84810620135a026b40499007f300c2d00bb0017380284803ec003c20075400a4000b50010c000a0001400000
def blockCodesAt (i : Nat) : Nat :=
 if i<736 then
  let a := (blockCodesOffsets >>> (19*i)) % 524288
  let b := (blockCodesOffsets >>> (19*(i+1))) % 524288
  (blockCodesBase >>> a) % 2^(b-a)
 else 0
def blockCoordsBase : Nat := 0x7f3bf95fc8fe3ff1dfc6fd37e97f49f96fcb3e58f29f947c9fe3bf1d78cfc65e2ff1778b7c57e23f0ff877d58e9d74cba5dd2be91f47fa3bd1ce8df26f92fc93e2df1678b1c53e28f13f877c3ae19f0cb85fc2ee16f0af847c1fe0ef837b1bd85ec2b537a93d4969ef4f5a73d38e9c34d7a6ad2de8ef473a37d15e8ab44fa26d11e87f43bcee64031c18dcc4961cb0e186ec31617b0b985bc1de0e706f82bc15609f04d825c11e07f03b81cb0a57d2bc95dca8c5452a11504a8053f29f14f4a7453929c14dca4d525a929492a4752328f5478a3b51d28e5470a3751b28d5466a32518a8bd45ca2dd15e8ab454a1dd0e6871437a1ad0d285742aa13d09a84b424a11d07e83b41ca0dcfee7f33f79f5cfaa7cf3e69f2cf8e7bf3dd9ee4c6e61730a984cc0e60330097dcbe65f12f7975cbaa5d32e8973cb9a5cb2e3970cb825bf2dd96e4a6e52729293dc9ea4f3277939c9ca4e3270937c9ba4d726a933c99a4cb263931497e4bd25d92e496e47723991bc8ae455227913489644721f90ec8727c22fb17acbc65e22bd156c8023f61f58f9c7cc3981c48e2070a37a1bc0dd86e436b1b50d9c6cc3651b20d8c6c435b1ab8d4c6963431a10cec66e3361998cc861829814809e84ec27413909b84b6253129094449e23b11b88d846623211888bc45c22d115888c44421f10ee21a109083841820b88283d41e80f307683b21d60ea87503a41ce0e6072e1990ca864831c18c0c586282d41680b305682b21560aa85502a414e0a6052e13b06382fc1760a9052828c14209d04d822810408104001f80f807b03501980ca06203081800bc05d02e016c0b4052028813809804b812a049022810c08502080e407003501980ca028012808c04402100c806002e015009804a011804001c00d802000c00580120030016000
def blockCoordsOffsets : Nat := 0xa4dd26a8b13468dfc1e514c54b2a514208bc3660dc06a82ea12604b02200c0038015003c01c000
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
def bE (g s : ℕ) : Lin FinalTerm :=
  let w := blockCodesAt (23*g+s)
  if w=0 then [] else
  let ids := blockCoordsAt s
  let n := ids.log2/13
  blockUnpack (w%64) n ids (w >>> 6) (w >>> (n+6))
def groupE (g : ℕ) : Lin FinalTerm := (List.range 23).flatMap (bE g)
def bStart (g : ℕ) : ℕ := (#[0, 193, 196, 199, 203, 207, 212, 216, 221, 227, 236, 248, 267, 290, 313, 331, 344, 351, 359, 369, 379, 389, 397, 402, 408, 408, 408, 408, 408, 408, 408, 408, 408] : Array ℕ)[g]?.getD 408
def bRows (g : ℕ) : List (ℤ × Row) :=
  (Data.cert.extract (bStart g) (bStart (g+1))).toList
end Sparse128
namespace Sparse128
def rowMaskTab : Nat := 0x7c0000f80001f00003e00007c0000f80001f00003e00007c0000f80001f00001700002e00005c0000b80001700002e00005c0000b80001700002e00002c0000580000b00001600002c0000580000b00001600002c0000580000b00001600002c0000580000b00001600002c0000580000b00001600002c0000580000b00001600002c0000580000b00001600002c0000580000b00001600002c0000580000b00001600002c0000580000b00001600002c0000580000b00007ce400f9c801f39003e72007ce400f9c801f39003e72007ce400f9c801f39003e72007ce400f9c801f39003e72007ce4005ca400b94801729002e52005ca400b94801729002e52005ca400b94801729002e52005ca400b94801729002e52005ca400b94801729002e52005ca400b94801729002e52005ca400b94800b18801631002c620058c400b18801631002c620058c400b18801631002c620058c400b18801631002c620058c400b18801631002c620058c400b18801631002c620058c400b18801631002c620058c400b18801631002c620058c400b18801631002c620058c400b18801631002c620058c400b18801631002c620058c400b18800600002c620058c400b18801631002c620058c400b18801631002c620058c400b18801631002c620058c403f7bb47ef768fdeed1fbdda3f7bb47ef768fdeed1fbdda3f7bb47ef768fdeed1fbdda3f7bb47ef768fdeed1fbdda3f7bb47ef768fdeed1fbdda3f7bb47ef768fdeed1fbdda3f7bb47ef768fdeed1fbdda3f7bb47ef768fdeed1fbdda3f7bb43e77507ceea0f9dd41f3ba83e77507ceea0f9dd41f3ba83e77507ceea0f9dd41f3ba83e77507ceea0f9dd41f3ba83e77507ceea0f9cda9f39b53e736a7ce6d450c420a18841431084ca61050c4213298454b510a96ad4180400300800601000c0200180400300800601000c0200180400601000c0200180400300801a02003404006808014020000081000102000204001c1000018402100008200008400010800041000082000104000208000210000420001040001080004100004200008400010800021000082000408000810001020000840001080008100004200020400010800081000042000084000408000810000440000880001100010200020400040800081000102000408000210001020002040000610000c2000184000308000610000c2000184000308000610000c2000184000308000610000c2000184000308000610000c2000184000308000610000c2000184000308000610000c2000184000308000610000c2000184000a1000142000284000508000a1000142000284000508000a1000142000284000508000a1000142000284000508000a1000142000284000b10001620002c4000588000b10001620002c4000588000b10001620002c4000588001c2000384000708000e10001c200000188000310000620000c4000188000310000620000c400018800031000062000148000290000520000a4000148000290000e40001c80003900007200000120000240000480003a0000740000e80003200000340000680001a000007000003020000040000080000100000200000400000800002000004000008000010000020000
def rowMask (j : ℕ) := pEnt rowMaskTab j 23
end Sparse128
namespace Sparse128
def colorOK (m : ℕ) (c : List (Fin 3)) := m.testBit (shIdx c)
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
 obtain ⟨⟨b,⟨p,zp⟩,⟨q,zq⟩⟩,ht,hm⟩:=hz
 have ⟨hp,hq⟩:=mem_tri fs ht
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
theorem blocks_supported (g : ℕ) (hg : g<32) : admissible rowMask (bStart g) (bRows g) := by
 apply quickAdm_sound
 interval_cases g <;> decide +kernel
lemma rows_filtered (g s : ℕ) (hg : g<32) : inSh s (srcStates (sRows rowMask s (bStart g) (bRows g))) =
  inSh s (srcStates (bRows g)) := inShape_slim rowMask s (bStart g) _ (blocks_supported g hg)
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
    lVal (fun n => Y (off+n)) e =
       (leading e : ℚ)*Y off + lVal (fun n => Y (off+1+n)) (down e) := by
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
    lVal Y (unpack h off (code (2*h) e) n) = lVal (fun j => Y (off+j)) e := by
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
    lVal (fun j => X ⟨c,scatter mp j n⟩) (ghost g k bs) =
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
def rBase : ℤ := 2^radixWidth
def radixHalf : ℤ := 2^63
def shiftProd (a : ℤ) : List ℕ → ℤ
  | [] => a
  | b::t => shiftProd (a - (a <<< (64*(2^b):ℕ))) t
theorem shiftProd_eq (a : ℤ) (bs : List ℕ) :
    shiftProd a bs = a*phi rBase bs := by
  induction bs generalizing a with
  | nil => simp [shiftProd,phi]
  | cons b t ih =>
    rw [shiftProd,ih,Int.shiftLeft_eq,phi]
    have hb : (2:ℤ)^(64*2^b) = rBase^(2^b) := by simp [rBase,radixWidth,pow_mul]
    rw [hb]; ring
inductive Record where
  | zero
  | failed
  | datum (mask : ℕ) (coef : ℤ) (bits : List ℕ)
  deriving Inhabited, Repr
def rGhost : Record → Lin ℕ
  | .zero | .failed => []
  | .datum m k bs => ghost m k bs
def rCode : Record → ℤ
  | .zero | .failed => 0
  | .datum m k bs => shiftProd k bs <<< (64*m)
theorem recordCode_eq (r : Record) : rCode r = code rBase (rGhost r) := by
  cases r with
  | zero | failed => rfl
  | datum m k bs =>
    rw [rCode,rGhost,code_ghost,Int.shiftLeft_eq,shiftProd_eq]
    have hb : (2:ℤ)^(64*m)=rBase^m := by simp [rBase,radixWidth,pow_mul]
    rw [hb]; ring
def rBound : Record → ℤ
  | .zero | .failed => 0
  | .datum _ k bs => |k| * 2^bs.length
theorem recordBound_eq (r : Record) : rBound r = mass (rGhost r) := by
  cases r <;> simp [rBound,rGhost,mass_ghost,mass]
def shCode (s : ℕ) := pEnt shapeTemplates s 74
def nDigits (s : ℕ) := field (shCode s) 9 4
def posn (s i : ℕ) := field (shCode s >>> 26) (4*i) 4
def shPat (s g : ℕ) : Pattern := ⟨colorList (shCode s),scatter (posn s) g (nDigits s)⟩
def good : Record → Bool
  | .failed => false
  | _ => true
def bounded (sid : ℕ) (r : Record) : Prop := match r with
  | .datum m _ bs => clean (nDigits sid) m bs
  | _ => True
def redundant (s : State) := (badAnchor s).any (fun b => badMono s b.1 b.2)
def foldCode (e : List Record) : ℤ := (e.map rCode).sum
def foldBound (e : List Record) : ℤ := (e.map rBound).sum
theorem foldCode_eq (e : List Record) : foldCode e = code rBase (e.flatMap rGhost) := by
  induction e with
  | nil => rfl
  | cons r rs ih => simpa [foldCode,code_append,recordCode_eq] using congrArg (rCode r + ·) ih
theorem foldBound_eq (e : List Record) : foldBound e = mass (e.flatMap rGhost) := by
  induction e with
  | nil => rfl
  | cons r rs ih => simpa [foldBound,mass_append,recordBound_eq] using congrArg (rBound r + ·) ih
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
lemma desc_mem (b n j : ℕ) : j∈descBits b n ↔ j<n ∧ b.testBit j=true := by
 induction n with
 | zero => simp [descBits]
 | succ n ih =>
   cases hh : b.testBit n
   · simp only [descBits,hh,Bool.false_eq_true,reduceIte,ih]
     constructor
     · rintro ⟨hj,hb⟩; exact ⟨by omega,hb⟩
     · rintro ⟨hj,hb⟩; have hne : j≠n := fun e => by subst j; simp [hh] at hb
       exact ⟨by omega,hb⟩
   · simp only [descBits,hh,reduceIte,List.mem_cons,ih]
     constructor
     · rintro (rfl | ⟨hj,hb⟩)
       · exact ⟨by omega,hh⟩
       · exact ⟨by omega,hb⟩
     · rintro ⟨hj,hb⟩; by_cases h : j=n
       · exact Or.inl h
       · exact Or.inr ⟨by omega,hb⟩
lemma desc_nodup (b n : ℕ) : (descBits b n).Nodup := by
 induction n with
 | zero => simp [descBits]
 | succ n ih =>
   cases h:b.testBit n <;> simp [descBits,h,ih,desc_mem]
def absentMask (t : Term) :=
 (t.absent ^^^ (t.required.mask &&& t.absent)) % 2^(t.required.colors.length*(t.required.colors.length-1)/2)
lemma absent_eq (t : Term) (i : ℕ) :
 (absentMask t).testBit i=true ↔ i∈fBits t.required t.absent := by
 simp [absentMask,fBits,allIndices,Nat.testBit_xor]
lemma sourceBits_nodup (t : Term) : (fBits t.required t.absent).Nodup := List.Pairwise.filter _ List.nodup_range
end Sparse128
namespace Sparse128
open Radix
def oldAt (c : List (Fin 3)) : ℕ → ℕ :=
  let z := pEnt colorSkeletons (pEnt colorKeys (cWord c) 12 >>> 3) 104 >>> 41
  fun j => field z (4*j) 4
def oAllow (c : List (Fin 3)) :=
   (2^(c.length*(c.length-1)/2)-1) ^^^ (pEnt wordMono (cWord c) 15)
def goodLayout (c : List (Fin 3)) : Bool :=
 let s:=shIdx c
 let n:=nDigits s
 let t:=qShape c
 decide (t.target=colorList (shCode s) ∧ oAllow c = scatter (oldAt c) (2^n-1) n ∧
  (∀ i : Fin n, look t.fwd (oldAt c i.val) = posn s i.val ∧
     look t.back (posn s i.val)=oldAt c i.val) ∧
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
 (c : List (Fin 3)) (z : ℕ) (hg : goodShape c (qShape c) = true) (hl : goodLayout c = true) :
 X w cl adj ⟨c,scatter (oldAt c) z (nDigits (shIdx c))⟩ =
 X w cl adj (shPat (shIdx c) z) := by
 let t:=qShape c
 let s:=shIdx c
 let k:=nDigits s
 have hg' : goodShape c t=true := hg
 have hs := of_decide_eq_true hl
 obtain ⟨ht,_ha,hpos,_hinj⟩ := hs
 change X w cl adj _ = X w cl adj ⟨colorList (shCode s),scatter (posn s) z k⟩
 rw [←ht]
 unfold goodShape at hg'
 split at hg'
 · rename_i h
   let e := (decodeSwaps _ t.pos).trans (finCongr h)
   let σ := decodeSwaps 3 t.col
   obtain ⟨hlabels,hh⟩ := of_decide_eq_true hg'
   have hf : ∀ i j : Fin c.length, i≠j → look t.fwd (bitIdx i.val j.val) =
      bitIdx (e i).val (e j).val := fun i j h => (hh i j h).1
   have hb : ∀ i j : Fin c.length, i≠j → look t.back (bitIdx (e i).val (e j).val) =
      bitIdx i.val j.val := fun i j h => (hh i j h).2
   have key (j : ℕ) (hj : j<k) : bitAgree e (oldAt c j) (posn s j) := by
     obtain ⟨h1,h2⟩ := hpos ⟨j,hj⟩
     have H1 : look t.fwd (oldAt c j) = posn s j := h1
     have H2 : look t.back (posn s j) = oldAt c j := h2
     rw [← H1]; exact bitAgree_map e _ _ _ (H1 ▸ H2) hf hb
   exact isoIE w cl adj e σ hlabels (scatter_agree e _ _ z k key) (List.Forall₂.nil)
 · contradiction
end Sparse128
namespace Sparse128
open Radix
def tState (t : Term) : State :=
 ⟨t.required.colors,t.required.mask,fBits t.required t.absent⟩
def readyTerm (t : Term) (s : ℕ) : Prop :=
 let c:=t.required.colors; let a:=oAllow c
 c.length≤ 6 ∧ cWord c<1093 ∧ usedWord.testBit (cWord c)=true ∧ s=shIdx c ∧
 (t.required.mask &&& a)=t.required.mask ∧ (absentMask t &&& a)=absentMask t
instance (t : Term) (s : ℕ) : Decidable (readyTerm t s) :=
 inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
def rRec (s : ℕ) (t : Term) (z : ℤ) : Record :=
 let c:=t.required.colors; let k:=nDigits s; let f:=oldAt c
 if z=0 ∨ redundant (tState t)=true then .zero
 else if readyTerm t s then .datum (takeMask f t.required.mask k) z
   (descBits (takeMask f (absentMask t) k) k)
 else .failed
lemma direct_templates {t : Term} {s : ℕ} (H : readyTerm t s) (hv : layoutValid) (hg : geometryValid) :
 goodLayout t.required.colors=true ∧ goodShape t.required.colors (qShape t.required.colors)=true := by
 obtain ⟨hn,hw,hu,_,_,_⟩:=H
 have A:=hv ⟨_,hw⟩
 have B:=hg ⟨_,hw⟩
 simp [goodLayoutWord,goodWord,hu,unWord_ok _ _ hn] at A B
 exact ⟨A,B⟩
lemma raw_data_clean (t : Term) (s : ℕ) :
 let c:=t.required.colors; let n:=nDigits s; let f:=oldAt c
 Radix.clean n (takeMask f t.required.mask n) (descBits (takeMask f (absentMask t) n) n) := by
 dsimp only
 refine ⟨desc_nodup _ _,takeMask_lt _ _ _,?_⟩
 intro j hj
 obtain ⟨h0,h1⟩:= (desc_mem _ _ _).mp hj
 refine ⟨h0,?_⟩
 simp [takeMask,test_buildBits,h0] at h1 ⊢
 have hmem := (absent_eq t _).mp h1
 have hc := (List.mem_filter.mp hmem).2
 simpa using (Bool.and_eq_true_iff.mp hc).2
lemma raw_record_bounded (s : ℕ) (t : Term) (z : ℤ) : bounded s (rRec s t z) := by
 unfold rRec; dsimp only
 split
 · trivial
 · split
   · exact raw_data_clean t s
   · trivial
lemma bits_align (t : Term) (s : ℕ) (H : readyTerm t s) (hc : goodLayout t.required.colors = true) :
 let p:=t.required; let f:=oldAt p.colors; let n:=nDigits s
 ((descBits (takeMask f (absentMask t) n) n).map f).Perm (fBits p t.absent) := by
 dsimp only
 obtain ⟨_,_,_,rfl,_,hf⟩:=H
 obtain ⟨_,ha,_,hinj⟩:=of_decide_eq_true hc
 let c:=t.required.colors
 let f:=oldAt c
 let n:=nDigits (shIdx c)
 let b:=takeMask f (absentMask t) n
 let ds:=descBits b n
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
 (H : good (rRec s t z)=true) :
 lVal (fun j => X w cl adj (shPat s j)) (rGhost (rRec s t z)) =
       (z:ℚ)*stateVal (X w cl adj) (tState t) := by
 unfold rRec at H ⊢
 dsimp only at H ⊢
 split
 · rename_i h; rcases h with hk|hr
   · simp [rGhost,hk]
   · unfold redundant at hr
     cases he : badAnchor (tState t) with
      | none => simp [he] at hr
      | some x =>
       have hm : badMono (tState t) x.1 x.2=true := by simpa [he] using hr
       simp [rGhost,ie_mono_zero w cl adj hp _ _ _ hm]
 · split
   · rename_i ht
     obtain ⟨hl,hg⟩:=direct_templates ht hv allGeo
     have hclean:=raw_data_clean t s
     have hperm:=bits_align t s ht hl
     obtain ⟨_,_,_,rfl,hm,_⟩:=ht
     let c:=t.required.colors
     let f:=oldAt c
     let s:=shIdx c
     let n:=nDigits s
     let m:=takeMask f t.required.mask n
     let bs:=descBits (takeMask f (absentMask t) n) n
     let X':= X w cl adj
     have hfun : (fun j=>X' (shPat s j)) = fun j=>X' ⟨c,scatter f j n⟩ :=
       funext (fun j=>(same_scatter w cl adj c j hg hl).symm)
     have hbase : scatter f m n = t.required.mask := scatter_take f _ _ n (of_decide_eq_true hl).2.1 hm
     change lVal (fun j=>X' (shPat s j)) (ghost m z bs) =
       (z:ℚ)*ieFold X' c t.required.mask (fBits t.required t.absent)
     rw [hfun,ghost_semantic X' c f n m z bs hclean,hbase,ie_permute X' c _ hperm]
   · rename_i h₁ h₂; simp [h₁,h₂,good] at H
def sourceAtoms (C : List (ℤ × Row)) : Lin Term := C.flatMap fun p =>
 (terms p.2).map fun t=>(t,⌈(10*p.1:ℤ)*(t.coeff:ℚ)⌉)
lemma sourceAtoms_eq (C : List (ℤ × Row)) :
    srcStates C = (sourceAtoms C).map (fun p=>(tState p.1,p.2)) := by
 induction C with
 | nil => rfl
 | cons p tail ih =>
   change states _ _ ++ srcStates tail = List.map _ (_ ++ sourceAtoms tail)
   rw [List.map_append,←ih,List.map_map]
   rfl
def sourceFor (C : List (ℤ × Row)) (s : ℕ) :=
 (sourceAtoms C).filter (fun p=>shIdx p.1.required.colors==s)
def rRecs (C : List (ℤ × Row)) (s : ℕ) := (sourceFor C s).map (fun p=>rRec s p.1 p.2)
lemma sourceFor_eq (C : List (ℤ × Row)) (s : ℕ) :
 inSh s (srcStates C) = (sourceFor C s).map (fun p=>(tState p.1,p.2)) := by
 rw [sourceAtoms_eq,inSh,sourceFor,List.filter_map]; rfl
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
theorem harmonic_variance (p q : ℚ) :
    4 * (p * q / (p + q)) = p + q - (p - q)^2 / (p + q) := by
  by_cases h : p + q = 0
  · simp [h]
  · field_simp [h]
    ring
theorem cubic_minorant (d z t : ℚ) (hd : 0 ≤ d)
    (hz : d = 0 → z = 0) :
    z^2 * (2*t - d) ≤ t^2 * (z^2 / d) := by
  by_cases h : d = 0
  · simp [h, hz h]
  · have hd' : 0 < d := lt_of_le_of_ne hd (Ne.symm h)
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hd').2
    nlinarith only [mul_nonneg (sq_nonneg z) (sq_nonneg (d-t))]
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
noncomputable def L (w : V → ℚ) : (V → ℚ) →ₗ[ℚ] ℚ where
  toFun f := ∑ x, w x * f x
  map_add' f g := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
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
    fBits {p with mask := p.mask ||| 2^z} mask = fBits p mask := by
  unfold fBits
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
    (hz : mask.testBit (bitIdx i.val j.val) = false)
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
  have hz : mask.testBit (bitIdx i.val j.val) = false := by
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
    have hz : mask.testBit (bitIdx j.val l.val) = false :=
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
-- Finite fractional rounding and the degree-sum identity use the merged ancestor.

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
structure Context (w : V → ℚ) (color : V → Fin 3) (G : SimpleGraph V) : Prop where
  nonneg : ∀ v, 0≤ w v
  massOne : ∑v,w v=1
  proper : ∀ u v, G.Adj u v → color u≠color v
  triangle : ∀ u v z, G.Adj u v → G.Adj u z → G.Adj v z → False
  heavy : ∀ f : V → ℚ, (∀ v, 0 ≤ f v ∧ f v ≤ 1) → 1 ≤ 2*L w f → 1/25 < Q (K w G.Adj) f f
  masses : ∀ i, 29/100 ≤ colorMass w color i ∧ colorMass w color i ≤ 71/200
  densityRange : 6/25 ≤ density w G.Adj ∧ density w G.Adj ≤ 1/4
def NumericSound (cert : List (ℤ × Row)) : Prop :=
  ∀ (V : Type) [Fintype V] [Inhabited V] (w : V → ℚ) (color : V → Fin 3) (G : SimpleGraph V),
  (∀ u v z, G.Adj u v → G.Adj u z → G.Adj v z → False) → Context w color G →
    intEval (X w color G.Adj) (capped cert)<0
def QuarterDensity : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (col : V → Fin 3),
  0 < Fintype.card V → G.CliqueFree 3 → (∀ u v, G.Adj u v → col u ≠ col v) →
  8 * G.edgeSet.ncard ≤ Fintype.card V ^ 2 → Sparse G
theorem finish_H2 (cert : List (ℤ × Row)) (hv : NumericSound cert)
    (rows : ∀ (V : Type) [Fintype V] [Inhabited V] (w : V → ℚ) (color : V → Fin 3) (G : SimpleGraph V),
      Context w color G → ∀ r∈cert, 0 ≤ (r.1:ℚ)*termsEval (X w color G.Adj) (terms r.2)) :
    QuarterDensity := by
  intro V _ G color hn hcf hproper he
  classical
  by_contra hnsp
  let : Inhabited V := ⟨Classical.choice (Fintype.card_pos_iff.mp hn)⟩
  have htri (u v z) (huv : G.Adj u v) (huz : G.Adj u z) (hvz : G.Adj v z) : False :=
    hcf {u,v,z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨huv,huz,hvz⟩)
  have hw (v : V) : 0 ≤ uniformW v := by unfold uniformW; positivity
  have hw1 := uniform_mass (V:=V)
  have hhi : density uniformW G.Adj ≤ 1/4 := by
    rw [uniform_edge_density]
    have hpos : (0:ℚ)<Fintype.card V := by exact_mod_cast hn
    apply (div_le_iff₀ (sq_pos_of_pos hpos)).mpr
    have hh : 8*(G.edgeSet.ncard : ℚ)≤(Fintype.card V:ℚ)^2 := by exact_mod_cast he
    linarith
  have hh := heavy_of_no_sparse G hnsp
  obtain ⟨hclasses,hlo⟩ := colors_from_graph uniformW hw1 color G hproper hh hhi
  have ctx : Context uniformW color G := ⟨hw,hw1,hproper,htri,hh,hclasses,⟨hlo,hhi⟩⟩
  have neg := hv V uniformW color G htri ctx
  have nn := capped_nonneg (X uniformW color G.Adj) cert (fun t => induced_nonneg _ hw _ _ _ _)
    (rows V uniformW color G ctx)
  exact (not_lt_of_ge nn) neg
end Sparse128
namespace Sparse128
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem merge_row_blocks : (List.range 32).flatMap bRows = Data.cert.toList := by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def allE : Lin FinalTerm := (List.range 32).flatMap groupE
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def totalE : Lin FinalTerm := patPack (fun t => match t with | .indexed n => n | .spill _ => 8000) allE
theorem block_verdict : verdict totalE = true := kernelTrue _
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem blockSum_eq (X : Pattern → ℚ) (gs : List ℕ)
    (h : ∀ g∈gs, lVal (finalVal X) (groupE g) = intEval X (capped (bRows g))) :
    lVal (finalVal X) (gs.flatMap groupE) = intEval X (capped (gs.flatMap bRows)) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.flatMap_cons,linVal_append,List.flatMap_cons]
    have ha (a b : List (ℤ × Row)) : capped (a++b) = capped a ++ capped b := List.flatMap_append
    rw [ha,intEval_append,h g (by simp),ih (fun g hg => h g (by simp [hg]))]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem numeric_of_blocks
    (hb : ∀ (V : Type) [Fintype V] [Inhabited V] (w : V → ℚ) (color : V → Fin 3)
      (G : SimpleGraph V), Context w color G → ∀ g : ℕ, g<32 →
      lVal (finalVal (X w color G.Adj)) (groupE g) =
        intEval (X w color G.Adj) (capped (bRows g))) : NumericSound Data.cert.toList := by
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
    ∀ q∈rGhost r, q.1<2^nDigits sid := by
  cases r with
  | failed | zero => simp [rGhost]
  | datum m k bs => exact ghost_bounded _ _ h
end Sparse128.Radix
namespace Sparse128
open Radix
theorem raw_all_bound (C : List (ℤ × Row)) (s : ℕ) :
 ∀ p∈(rRecs C s).flatMap rGhost, p.1<2^nDigits s := by
 intro p hp
 obtain ⟨r,hr,hp⟩:=List.mem_flatMap.mp hp
 obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hr
 exact record_bounded _ (raw_record_bounded _ _ _) p hp
theorem raw_all_val {V : Type} [Fintype V] (w : V→ℚ) (cl : V→Fin 3) (adj : V→V→Prop)
 (hp : ∀u v, adj u v→cl u≠cl v) (C : List (ℤ × Row)) (s : ℕ)
 (H : (rRecs C s).all good=true) :
 lVal (fun j => X w cl adj (shPat s j)) ((rRecs C s).flatMap rGhost) =
       lVal (stateVal (X w cl adj)) (inSh s (srcStates C)) := by
 rw [sourceFor_eq]
 unfold rRecs at H ⊢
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
def filteredBlock (g s : ℕ) := sRows rowMask s (bStart g) (bRows g)
def vacuousPass (g s : ℕ) :=
  if (filteredBlock g s).isEmpty then (bE g s).isEmpty else true
def vacuousOK := ∀g : Fin 32, ∀s : Fin 23, vacuousPass g s = true
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem allVacuous : vacuousOK := by
 intro g; fin_cases g <;> decide +kernel
theorem filteredInputs (g s : ℕ) (hg : g<32) :
  inSh s (srcStates (filteredBlock g s)) = inSh s (srcStates (bRows g)) :=
 rows_filtered g s hg
theorem emptyEvidence {V : Type} [Fintype V] (w : V→ℚ) (cl : V→Fin 3) (adj : V→V→Prop)
 (g s : ℕ) (hg : g<32) (hs : s<23) (he : (filteredBlock g s).isEmpty=true) :
 lVal (finalVal (X w cl adj)) (bE g s) =
 lVal (stateVal (X w cl adj)) (inSh s (srcStates (bRows g))) := by
  have hc:=allVacuous ⟨g,hg⟩ ⟨s,hs⟩
  have hh : (bE g s).isEmpty=true := by simpa [vacuousPass,he] using hc
  rw [←filteredInputs _ _ hg,List.isEmpty_iff.mp he,List.isEmpty_iff.mp hh]
  rfl
end Sparse128
namespace Sparse128.Radix
open Sparse128
def PieceSound (g s : ℕ) := ∀ {V : Type} [Fintype V] (w : V → ℚ) (c : V → Fin 3)
    (adj : V → V → Prop), (∀ u v, adj u v → c u≠c v) →
    (∀ u v t, adj u v → adj u t → adj v t → False) →
    lVal (finalVal (X w c adj)) (bE g s) =
      lVal (stateVal (X w c adj)) (inSh s (srcStates (bRows g)))
theorem vacuous_piece (g s : ℕ) (hg : g<32) (hs : s<23) (he : (filteredBlock g s).isEmpty=true) :
    PieceSound g s := by intro V _ w c adj _ _; exact emptyEvidence w c adj g s hg hs he
theorem numeric_of_pieces
    (H : ∀ g : ℕ, g<32 → ∀ s : ℕ, s<23 → PieceSound g s) :
    NumericSound Data.cert.toList := by
  apply numeric_of_blocks
  intro V _ _ w color G ctx g hg
  let Y:=X w color G.Adj
  have hh (f : ℕ → Lin FinalTerm) (n : ℕ) :
      lVal (finalVal Y) ((List.range n).flatMap f) =
        (Finset.range n).sum (fun i => lVal (finalVal Y) (f i)) := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ,ih,Finset.sum_range_succ]
  rw [groupE,hh,←Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ s : Fin 23, lVal (stateVal Y) (inSh s.val (srcStates (bRows g))) := by
      apply Finset.sum_congr rfl; intro s _
      exact H g hg s s.isLt w color G.Adj ctx.proper ctx.triangle
    _ = _ := (sum_shapes _ _).trans (source_val _ _)
end Sparse128.Radix
namespace Sparse128
open SparseHalfSample
variable {V : Type} [Fintype V]
def starOK (r : Pattern) (B : Fin 3) (word : List (Fin 3)) (g mask : ℕ) : Prop :=
  let cs := B::word
  let p := append r cs g
  let p0 := append r cs r.mask
  let center := newIndex r.colors cs 0
  let lf (k : Fin word.length) := newIndex r.colors cs k.succ
  fBits p mask = fBits p0 mask ∧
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
def hGuard : Row → Bool
  | .harmonic r B k T => decide (hChecks r B k T)
  | _ => true
theorem hGuards : Data.cert.toList.all (fun s => hGuard s.2) = true := kernelTrue _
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
  | .union2 _ _ _ => false
  | _ => decide (0≤ z)
theorem lightGuards : Data.cert.toList.all lightChecks = true := kernelTrue _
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
  | union2 r i j => simp [lightChecks] at hh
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
def reqN (n mask i j : Nat) : Prop :=
  i<n ∧ j<n ∧ i≠j ∧ mask.testBit (bitIdx i j) = true
instance (n mask i j : Nat) : Decidable (reqN n mask i j) :=
  inferInstanceAs (Decidable (i<n ∧ j<n ∧ i≠j ∧ mask.testBit (bitIdx i j) = true))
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
  ((edgePairs (t+q.colors.length)).filter fun (i,j) => q.mask.testBit (bitIdx i j)).foldl
    (fun z (i,j) => z ||| edgeBit (i+k) (if j<t then j else j+k)) (r.mask ||| p.mask)
def jointFlag (r p q : Pattern) : Pattern := append r (p.colors++q.colors) (jointCode r p q)
def rightPos (t k i : Nat) : Nat := if i<t then i else i+k
def unRight (t k i : Nat) : Nat := if i<t then i else i-k
def rightOK (t k i : Nat) : Prop := i < t ∨ t + k ≤ i
instance (t k i : Nat) : Decidable (rightOK t k i) := inferInstanceAs (Decidable (i < t ∨ t + k ≤ i))
def joinEdges (t k l a b c g : Nat) : Prop :=
  ∀ i j : Fin (t+k+l),
    reqN (t+k+l) g i.val j.val ↔
      reqN t a i.val j.val ∨ reqN (t+k) b i.val j.val ∨
      (rightOK t k i.val ∧ rightOK t k j.val ∧ reqN (t+l) c (unRight t k i.val) (unRight t k j.val))
instance (t k l a b c g : Nat) : Decidable (joinEdges t k l a b c g) :=
  inferInstanceAs (Decidable (∀ i j : Fin (t+k+l), reqN (t+k+l) g i.val j.val ↔ _))
def goodJoint (r p q : Pattern) (mask : Nat) : Bool :=
  decide (joinEdges r.colors.length p.colors.length q.colors.length r.mask p.mask q.mask (jointCode r p q)) &&
    (fBits (jointFlag r p q) mask == fBits r mask)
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
  have hmask : fBits (jointFlag r p q) mask = fBits r mask := by simpa using hm
  let t:=r.colors.length; let k:=p.colors.length; let l:=q.colors.length
  let T:=graft r.colors (p.colors++q.colors) a (graft p.colors q.colors b c)
  have heq : (jointFlag r p q).colors.length=t+k+l := by simp [jointFlag,append,t,k,l, Nat.add_assoc]
  have reqRoot : reqEvent adj t r.mask a ↔ reqNEvent adj t r.mask (extendSample a) :=
    reqN_spec (fun (i : Fin r.colors.length) => by simp [extendSample,i.isLt])
  have reqTot := reqN_spec (adj:=adj) (m:=jointCode r p q) (graft3_splice r p q a b c)
  have hb (z) (hz : z ∈ fBits r mask) : bitEvent adj (jointFlag r p q).colors.length z T ↔
      bitEvent adj t z a :=
    (bit_cast _ _ _ _).trans (bit_prefix adj _ (forb_small _ _ _ _ hz) a _)
  change (_ ∧ reqEvent adj (jointFlag r p q).colors.length (jointCode r p q) T ∧
      ∀ z ∈ fBits (jointFlag r p q) mask, ¬bitEvent adj (jointFlag r p q).colors.length z T)
    ↔ (_ ∧ reqEvent adj t r.mask a ∧ _) ∧ (_ ∧ _) ∧ (_ ∧ _)
  rw [hmask, reqRoot]
  have hreq : reqEvent adj (jointFlag r p q).colors.length (jointCode r p q) T ↔
      reqNEvent adj t r.mask (extendSample a) ∧ _ :=
    reqTot.trans (by rw [heq]; exact join_reqN adj t k l _ _ _ _ hedge _ _ _)
  rw [hreq]
  change (labEvent color (r.colors++(p.colors++q.colors)) σ T ∧ _) ↔ _
  rw [lab_graft, lab_graft]
  have hz0 : (∀ z ∈ fBits r mask, ¬bitEvent adj (jointFlag r p q).colors.length z T) ↔
      ∀ z ∈ fBits r mask, ¬bitEvent adj t z a := forall_congr' fun z =>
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
def triQP (pq : Bool × (Pattern × ℚ) × (Pattern × ℚ)) : Pattern × ℚ :=
  (pq.2.1.1,if pq.1 then 2*pq.2.1.2 else pq.2.1.2)
theorem sqFlat (r : Pattern) (flags : List (Pattern × ℚ)) (o) :
    sqTerms r flags o = (tri flags).flatMap (fun x=>sqPair r (triQP x) x.2.2 o) := by
  apply congrArg (fun f=>(tri flags).flatMap f); funext pq
  rcases pq with ⟨b,⟨p,z⟩,⟨q,w⟩⟩; cases o with
  | none => rfl
  | some ij => rcases ij with ⟨i,j⟩; rfl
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
    (r : Pattern) (flags : List (Pattern × ℚ)) (o : Option (Nat × Nat)) (hnone : o = none) (hf : factorFits r o)
    (hg : ∀ p∈flags, ∀ q∈flags, goodJoint r p.1 q.1 (colorMask r.colors)=true ∧ jointSmall r p.1 q.1) :
    0 ≤ termsEval (X w color adj) (terms (.square r flags o)) := by
  change 0 ≤ termsEval (X w color adj) (sqTerms r flags o)
  rw [sqFlat]
  let R:=X w color adj
  let U:=fun σ a=>χ (obsP color adj r (colorMask r.colors) σ a)*Ufactor w adj r o a
  let F:=fun (p : Pattern×ℚ) σ a=>p.2*flagVal w color adj r p.1 σ a
  let W := fun (x : Bool × (Pattern×ℚ) × (Pattern×ℚ)) σ a =>
    (if x.1 then (2:ℚ) else 1)*F x.2.1 σ a*F x.2.2 σ a
  have hh (x : Bool × (Pattern×ℚ) × (Pattern×ℚ)) (hx : x∈tri flags) :
      termsEval R (sqPair r (triQP x) x.2.2 o) = named w (fun σ a=>U σ a * W x σ a) := by
    rcases x with ⟨b,p,q⟩
    obtain ⟨hp,hq⟩:=mem_tri flags hx
    apply (sqPair_sem w color adj hs r (triQP (b,p,q)) q o hf (hg p hp q hq).1 (hg p hp q hq).2).trans
    congr 1; funext σ a; cases b <;> simp [U,F,W,triQP] <;> ring
  rw [eval_collect R w (tri flags) _ U W hh]
  apply named_nonneg w hw
  intro σ a
  change 0 ≤ U σ a * ((tri flags).map (fun (b,p,q) => (if b then (2:ℚ) else 1)*(F p σ a)*(F q σ a))).sum
  rw [tri_square (fun p=>F p σ a) flags]
  apply mul_nonneg _ (sq_nonneg _)
  apply mul_nonneg (χ_nonneg _)
  subst o; exact zero_le_one

end Sparse128
namespace Sparse128
def guardedSq : Row → Bool
  | .square r f o =>
    let m:=colorMask r.colors
    (match o with | none => true | some _ => false) &&
    f.all (fun p=>f.all (fun q=>goodJoint r p.1 q.1 m &&
      decide ((jointFlag r p.1 q.1).mask < 2 ^ nbits (jointFlag r p.1 q.1).colors.length ∧
        m < 2 ^ nbits (jointFlag r p.1 q.1).colors.length)))
  | _ => true
theorem square_of_guard {V : Type} [Inhabited V] [Fintype V] (w : V → ℚ) (hw : ∀ v, 0≤ w v)
    (color : V → Fin 3) (adj : V → V → Prop) (hs : ∀ a b, adj a b → adj b a)
    (r : Pattern) (flags : List (Pattern × ℚ)) (o : Option (Nat × Nat))
    (h : guardedSq (.square r flags o)=true) :
    0 ≤ termsEval (X w color adj) (terms (.square r flags o)) := by
  obtain ⟨hf,hg⟩:=Bool.and_eq_true_iff.mp h
  have hnone : o = none := by cases o <;> simp_all
  apply square_valid w hw color adj hs r flags o hnone
  · subst o; trivial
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
    let z := bitIdx i.val j.val
    have hz : z∈posBits p := List.mem_filter.mpr ⟨List.mem_range.mpr
      (bitIndex_less i.isLt j.isLt (fun e=>hn (Fin.ext e))),hb⟩
    exact h z hz i j hn rfl
def profPat (r : Pattern) (u v : Probe) : Pattern :=
  let t:=r.colors.length
  append r [u.col,v.col] (r.mask ||| (u.bits * 2^nbits t) ||| (v.bits*2^nbits (t+1)))
def profMask (r : Pattern) (u v : Probe) : Nat :=
  dropBit (colorMask (profPat r u v).colors) (bitIdx (r.colors.length+1) r.colors.length)
def starSrc (r : Pattern) (u : Probe) (positive : Bool) : List Nat :=
  (List.range r.colors.length).filter fun j =>
    if positive then u.bits.testBit j else r.colors[j]! != u.col && !(u.bits.testBit j)
def starList (r : Pattern) (u : Probe) (k : Nat) (positive : Bool) : List Nat :=
  (starSrc r u positive).map (fun i=>nbits k+i)
def profShape (r : Pattern) (u v : Probe) : Bool :=
  let p:=profPat r u v; let m:=profMask r u v; let t:=r.colors.length
  posBits p == posBits r ++ starList r u t true ++ starList r v (t+1) true &&
  fBits p m == fBits r (colorMask r.colors) ++ starList r u t false ++ starList r v (t+1) false &&
  !(m.testBit (bitIdx (t+1) t))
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
  have he : bitIdx v.val u.val = nbits (cl.length+k.val)+i := by rw [hv,hu,bitIndex_order (by omega)]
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
  have pneg := rr (fBits r (colorMask r.colors)) Not (fun z hz => forb_small _ _ _ _ hz)
  dsimp only [id] at preq
  have e0p:=e0 true id; have e1p:=e1 true id
  dsimp only [id] at e0p e1p
  have e0n:=e0 false Not; have e1n:=e1 false Not
  change _ ∧ (((∀ z ∈ posBits r, bitEvent adj n z x) ∧ (∀ z∈starList r u t true,bitEvent adj n z x)) ∧
        (∀ z∈starList r v (t+1) true,bitEvent adj n z x)) ∧
    (((∀ z ∈ fBits r (colorMask r.colors), ¬ bitEvent adj n z x) ∧
        (∀ z∈starList r u t false,¬bitEvent adj n z x)) ∧
        (∀ z∈starList r v (t+1) false,¬bitEvent adj n z x)) ↔ _
  rw [preq,pneg,e0p,e0n,e1p,e1n]
  tauto
end Sparse128
namespace Sparse128
def feasibleCell (r : Pattern) (c : Fin 3) (b : Fin r.colors.length → Bool) : Prop :=
  (∀ i, b i = true → r.colors.get i ≠ c) ∧
  ∀ i j, i ≠ j → r.mask.testBit (bitIdx i.val j.val) = true →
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
  have hz : (profMask r u v).testBit (bitIdx (r.colors.length+1) r.colors.length) = false := by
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
def pGuard : Row → Bool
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
    (h : pGuard (.profile r tab R)=true) :
    0 ≤ termsEval (X w color G.Adj) (terms (.profile r tab R)) := by
  simp only [pGuard,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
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
    (Gp : ∀ i : ℕ, i<408 → pGuard (Data.cert[i]!).2 = true) :
    QuarterDensity := by
  apply finish_H2 Data.cert.toList numeric
  intro V _ _ w color G ctx
  apply all_rows w color G ctx
  · intro z r tab rad hmem
    exact profile_of_guard w ctx.nonneg ctx.massOne color G ctx.proper ctx.triangle ctx.heavy ctx.densityRange.2
      r tab rad (mem_cert_guard pGuard Gp z _ hmem)
  · intro z r f u hmem
    exact square_of_guard w ctx.nonneg color G.Adj (fun _ _ => G.adj_symm)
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
    ∃ i j : Nat, i < r.colors.length+q.colors.length ∧ j < i ∧ q.mask.testBit (bitIdx i j) = true ∧
        bitIdx (rightPos r.colors.length p.colors.length i) (rightPos r.colors.length p.colors.length j) = z := by
  let t:=r.colors.length; let k:=p.colors.length; let l:=q.colors.length
  let es:= (edgePairs (t+l)).filter fun e=>q.mask.testBit (bitIdx e.1 e.2)
  let B:=fun e : Nat×Nat => bitIdx (e.1+k) (rightPos t k e.2)
  change ((es.foldl (fun w e=>w ||| 2^(B e)) (r.mask ||| p.mask)).testBit z=true) ↔ _
  rw [orEdges_bit,Nat.testBit_or,Bool.or_eq_true]
  have hb (i j : Nat) (hi:i < t+l) (hj:j < i) (h:q.mask.testBit (bitIdx i j)=true) :
      rightPos t k i=i+k := by
    have hn : ¬i < t := by
      intro h1; have h2 := hlo ⟨_,bitIndex_less h1 (hj.trans h1) hj.ne'⟩
      change q.mask.testBit (bitIdx i j)=false at h2
      rw [h] at h2; contradiction
    simp [rightPos,hn]
  constructor
  · rintro (ha|⟨⟨i,j⟩,hmem,hbidx⟩)
    · tauto
    · obtain ⟨hp0,he⟩ := List.mem_filter.mp hmem
      obtain ⟨hi,hj⟩ := (ePair_mem ..).mp hp0
      refine Or.inr (Or.inr ⟨i,j,hi,hj,he,?_⟩)
      change bitIdx (rightPos t k i) (rightPos t k j) = z
      rw [hb i j hi hj he]; exact hbidx
  · rintro (ha | hp0 | ⟨i,j,hi,hj,he,hbidx⟩)
    · exact Or.inl (Or.inl ha)
    · exact Or.inl (Or.inr hp0)
    · refine Or.inr ⟨⟨i,j⟩, List.mem_filter.mpr ⟨(ePair_mem ..).mpr ⟨hi,hj⟩,he⟩,?_⟩
      change bitIdx (i+k) (rightPos t k j)=z
      rw [←hb i j hi hj he]; exact hbidx
theorem small_test {t m i j : Nat} (hs : m < 2^nbits t) (h : m.testBit (bitIdx i j)=true) :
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
          change q.mask.testBit (bitIdx i j) = false at hh; rw [hed] at hh; contradiction
        have hge : t ≤ rightPos t k i := by simp [rightPos,hnot]; omega
        have ht := bitIndex_ge_left (j:=rightPos t k j) hge
        change bitIdx (rightPos t k i) (rightPos t k j) = z at eq
        omega
    · exact Or.inl
  have hf : fBits (jointFlag r p q) m = fBits r m := by
    change fBits ⟨r.colors++(p.colors++q.colors),jointCode r p q⟩ m=_
    rw [forb_extend r.colors _ _ m hm]
    unfold fBits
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
    (match o with | none=>true | some _=>false) &&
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
theorem completeSq : (Data.cert.all fun j => linearSq j.2) = true := kernelTrue _
theorem squareGuardAt (i : ℕ) (h : i < Data.cert.size) : guardedSq (Data.cert[i]).2=true := by
  apply linearSq_sound
  exact Array.all_eq_true.mp completeSq i h
end Sparse128
namespace Sparse128
set_option maxRecDepth 10000 in
theorem h2_numeric_profile (numeric : NumericSound Data.cert.toList)
    (Gp : ∀ i : ℕ, i < 408 → pGuard (Data.cert[i]!).2 = true) :
    QuarterDensity := by
  apply h2_from_numeric numeric _ Gp
  intro i hi
  have hh : i < Data.cert.size := (show Data.cert.size = 408 by decide +kernel) ▸ hi
  simpa only [getElem!_pos Data.cert i hh] using squareGuardAt i hh
end Sparse128
namespace Sparse128
set_option maxRecDepth 100000 in
def forgetValue (u : Probe) : Probe := ⟨u.col,u.bits,0⟩
def chart : Row → Pattern × List Probe
  | .profile r t _ => (r,t.map forgetValue)
  | _ => (⟨[],0⟩,[])
def cGood (d : Pattern × List Probe) : Bool :=
  decide (fullTable d.1 d.2) && d.2.all (fun u => d.2.all fun v => profShape d.1 u v)
def valueGood : Row → Bool
  | .profile _ tab rad => decide (0<rad) && tab.all (fun u => decide (0 ≤ u.val ∧ u.val ≤ 1))
  | _ => true
theorem hits_count (r : Pattern) (c : Fin 3) (b : Fin r.colors.length → Bool)
    (t : List Probe) :
  ((t.map forgetValue).filter (hits r c b)).length = (t.filter (hits r c b)).length := by
  induction t with
  | nil => rfl
  | cons u t ih =>
    simp only [List.map_cons, List.filter_cons]
    have hu : hits r c b (forgetValue u) = hits r c b u := rfl
    rw [hu]
    split <;> simp [ih]
theorem guard_from_chart (row : Row) (g : cGood (chart row) = true) (h : valueGood row = true) :
    pGuard row=true := by
  cases row <;> try rfl
  case profile r t rad =>
    simp only [chart,cGood,Bool.and_eq_true] at g
    simp only [valueGood,Bool.and_eq_true] at h
    rcases g with ⟨gf,gs⟩
    have hg : fullTable r t := by
      intro c b hf; rw [← hits_count]; exact (of_decide_eq_true gf : fullTable r (t.map forgetValue)) c b hf
    have hs : t.all (fun u=>t.all (fun v=>profShape r u v)) = true := by
      apply List.all_eq_true.mpr; intro u hu; apply List.all_eq_true.mpr; intro v hv
      have u' := List.all_eq_true.mp gs (forgetValue u) (List.mem_map.mpr ⟨u,hu,rfl⟩)
      exact List.all_eq_true.mp u' (forgetValue v) (List.mem_map.mpr ⟨v,hv,rfl⟩)
    simp only [pGuard,Bool.and_eq_true]
    exact ⟨⟨⟨h.1,decide_eq_true hg⟩,h.2⟩,hs⟩
theorem chartOK (row : Row) (d : Pattern × List Probe) (he : chart row = d)
    (hg : cGood d=true) (hv : valueGood row = true) : pGuard row=true := by
  apply guard_from_chart row _ hv
  rw [he]; exact hg
def literalChart (nc cc rg n vals : Nat) : Pattern × List Probe :=
  (⟨(List.range nc).map (fun i => (Fin.ofNat 3 (pEnt cc i 2))), rg⟩,
   (List.range n).map (fun i => let k := pEnt vals i 7;
     (⟨Fin.ofNat 3 (k%3),k/3,0⟩ : Probe)))
private def gc0 := literalChart 4 164 1 19 0x202825094e1920342015490f182430300
private theorem go0 : cGood gc0 = true := kernelTrue _
private def gc1 := literalChart 4 164 2 18 0x5880a0929c32342015490f182430300
private theorem go1 : cGood gc1 = true := kernelTrue _
private def gc2 := literalChart 4 164 3 17 0x80a0929c32342015490f182430300
private theorem go2 : cGood gc2 = true := kernelTrue _
private def gc3 := literalChart 4 164 6 16 0x16202824a70c8d080521e3030300
private theorem go3 : cGood gc3 = true := kernelTrue _
private def gc4 := literalChart 4 164 10 17 0xb101412532342015490f182430300
private theorem go4 : cGood gc4 = true := kernelTrue _
private def gc5 := literalChart 4 164 11 16 0x101412532342015490f182430300
private theorem go5 : cGood gc5 = true := kernelTrue _
private def gc6 := literalChart 4 164 12 16 0x16202824a6480d080521e3030300
private theorem go6 : cGood gc6 = true := kernelTrue _
private def gc7 := literalChart 4 164 13 15 0x202824a6480d080521e3030300
private theorem go7 : cGood gc7 = true := kernelTrue _
private def gc8 := literalChart 4 164 14 15 0x2c4050494c8d080521e3030300
private theorem go8 : cGood gc8 = true := kernelTrue _
private def gc9 := literalChart 4 164 30 14 0x5880a092991a100a43030300
private theorem go9 : cGood gc9 = true := kernelTrue _
private def gc10 := literalChart 4 165 2 20 0x16202824a64681549109e366090c1218180
private theorem go10 : cGood gc10 = true := kernelTrue _
private def gc11 := literalChart 4 165 6 18 0x5880a092991a052213c6cc0c1218180
private theorem go11 : cGood gc11 = true := kernelTrue _
private def gc12 := literalChart 4 165 14 16 0x16202824a646814878c0c1218180
private theorem go12 : cGood gc12 = true := kernelTrue _
private def gc13 := literalChart 4 165 30 15 0x2c4050494c8d0290c0c1218180
private theorem go13 : cGood gc13 = true := kernelTrue _
private def gc14 := literalChart 4 169 1 22 0x2825694f992634381549d21e366090f1818180
private theorem go14 : cGood gc14 = true := kernelTrue _
private def gc15 := literalChart 4 169 3 20 0xa095a53e6498d0e055243c6cc121818180
private theorem go15 : cGood gc15 = true := kernelTrue _
private def gc16 := literalChart 4 169 11 19 0x1412b4a7cc931a1c0aa4878c121818180
private theorem go16 : cGood gc16 = true := kernelTrue _
set_option maxRecDepth 100000 in
private theorem gp344 : pGuard (Data.cert[344]!).2=true :=
  chartOK _ gc0 (by decide +kernel) go0 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp345 : pGuard (Data.cert[345]!).2=true :=
  chartOK _ gc0 (by decide +kernel) go0 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp346 : pGuard (Data.cert[346]!).2=true :=
  chartOK _ gc0 (by decide +kernel) go0 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp347 : pGuard (Data.cert[347]!).2=true :=
  chartOK _ gc0 (by decide +kernel) go0 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp348 : pGuard (Data.cert[348]!).2=true :=
  chartOK _ gc1 (by decide +kernel) go1 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp349 : pGuard (Data.cert[349]!).2=true :=
  chartOK _ gc1 (by decide +kernel) go1 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp350 : pGuard (Data.cert[350]!).2=true :=
  chartOK _ gc1 (by decide +kernel) go1 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp351 : pGuard (Data.cert[351]!).2=true :=
  chartOK _ gc1 (by decide +kernel) go1 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp352 : pGuard (Data.cert[352]!).2=true :=
  chartOK _ gc1 (by decide +kernel) go1 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp353 : pGuard (Data.cert[353]!).2=true :=
  chartOK _ gc1 (by decide +kernel) go1 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp354 : pGuard (Data.cert[354]!).2=true :=
  chartOK _ gc1 (by decide +kernel) go1 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp355 : pGuard (Data.cert[355]!).2=true :=
  chartOK _ gc2 (by decide +kernel) go2 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp356 : pGuard (Data.cert[356]!).2=true :=
  chartOK _ gc2 (by decide +kernel) go2 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp357 : pGuard (Data.cert[357]!).2=true :=
  chartOK _ gc2 (by decide +kernel) go2 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp358 : pGuard (Data.cert[358]!).2=true :=
  chartOK _ gc2 (by decide +kernel) go2 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp359 : pGuard (Data.cert[359]!).2=true :=
  chartOK _ gc3 (by decide +kernel) go3 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp360 : pGuard (Data.cert[360]!).2=true :=
  chartOK _ gc3 (by decide +kernel) go3 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp361 : pGuard (Data.cert[361]!).2=true :=
  chartOK _ gc3 (by decide +kernel) go3 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp362 : pGuard (Data.cert[362]!).2=true :=
  chartOK _ gc3 (by decide +kernel) go3 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp363 : pGuard (Data.cert[363]!).2=true :=
  chartOK _ gc3 (by decide +kernel) go3 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp364 : pGuard (Data.cert[364]!).2=true :=
  chartOK _ gc4 (by decide +kernel) go4 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp365 : pGuard (Data.cert[365]!).2=true :=
  chartOK _ gc5 (by decide +kernel) go5 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp366 : pGuard (Data.cert[366]!).2=true :=
  chartOK _ gc5 (by decide +kernel) go5 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp367 : pGuard (Data.cert[367]!).2=true :=
  chartOK _ gc5 (by decide +kernel) go5 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp368 : pGuard (Data.cert[368]!).2=true :=
  chartOK _ gc6 (by decide +kernel) go6 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp369 : pGuard (Data.cert[369]!).2=true :=
  chartOK _ gc6 (by decide +kernel) go6 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp370 : pGuard (Data.cert[370]!).2=true :=
  chartOK _ gc6 (by decide +kernel) go6 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp371 : pGuard (Data.cert[371]!).2=true :=
  chartOK _ gc6 (by decide +kernel) go6 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp372 : pGuard (Data.cert[372]!).2=true :=
  chartOK _ gc6 (by decide +kernel) go6 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp373 : pGuard (Data.cert[373]!).2=true :=
  chartOK _ gc6 (by decide +kernel) go6 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp374 : pGuard (Data.cert[374]!).2=true :=
  chartOK _ gc6 (by decide +kernel) go6 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp375 : pGuard (Data.cert[375]!).2=true :=
  chartOK _ gc6 (by decide +kernel) go6 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp376 : pGuard (Data.cert[376]!).2=true :=
  chartOK _ gc6 (by decide +kernel) go6 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp377 : pGuard (Data.cert[377]!).2=true :=
  chartOK _ gc6 (by decide +kernel) go6 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp378 : pGuard (Data.cert[378]!).2=true :=
  chartOK _ gc7 (by decide +kernel) go7 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp379 : pGuard (Data.cert[379]!).2=true :=
  chartOK _ gc8 (by decide +kernel) go8 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp380 : pGuard (Data.cert[380]!).2=true :=
  chartOK _ gc8 (by decide +kernel) go8 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp381 : pGuard (Data.cert[381]!).2=true :=
  chartOK _ gc8 (by decide +kernel) go8 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp382 : pGuard (Data.cert[382]!).2=true :=
  chartOK _ gc8 (by decide +kernel) go8 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp383 : pGuard (Data.cert[383]!).2=true :=
  chartOK _ gc8 (by decide +kernel) go8 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp384 : pGuard (Data.cert[384]!).2=true :=
  chartOK _ gc8 (by decide +kernel) go8 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp385 : pGuard (Data.cert[385]!).2=true :=
  chartOK _ gc9 (by decide +kernel) go9 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp386 : pGuard (Data.cert[386]!).2=true :=
  chartOK _ gc9 (by decide +kernel) go9 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp387 : pGuard (Data.cert[387]!).2=true :=
  chartOK _ gc10 (by decide +kernel) go10 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp388 : pGuard (Data.cert[388]!).2=true :=
  chartOK _ gc10 (by decide +kernel) go10 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp389 : pGuard (Data.cert[389]!).2=true :=
  chartOK _ gc10 (by decide +kernel) go10 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp390 : pGuard (Data.cert[390]!).2=true :=
  chartOK _ gc10 (by decide +kernel) go10 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp391 : pGuard (Data.cert[391]!).2=true :=
  chartOK _ gc11 (by decide +kernel) go11 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp392 : pGuard (Data.cert[392]!).2=true :=
  chartOK _ gc11 (by decide +kernel) go11 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp393 : pGuard (Data.cert[393]!).2=true :=
  chartOK _ gc11 (by decide +kernel) go11 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp394 : pGuard (Data.cert[394]!).2=true :=
  chartOK _ gc12 (by decide +kernel) go12 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp395 : pGuard (Data.cert[395]!).2=true :=
  chartOK _ gc12 (by decide +kernel) go12 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp396 : pGuard (Data.cert[396]!).2=true :=
  chartOK _ gc13 (by decide +kernel) go13 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp397 : pGuard (Data.cert[397]!).2=true :=
  chartOK _ gc14 (by decide +kernel) go14 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp398 : pGuard (Data.cert[398]!).2=true :=
  chartOK _ gc14 (by decide +kernel) go14 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp399 : pGuard (Data.cert[399]!).2=true :=
  chartOK _ gc14 (by decide +kernel) go14 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp400 : pGuard (Data.cert[400]!).2=true :=
  chartOK _ gc14 (by decide +kernel) go14 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp401 : pGuard (Data.cert[401]!).2=true :=
  chartOK _ gc15 (by decide +kernel) go15 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp402 : pGuard (Data.cert[402]!).2=true :=
  chartOK _ gc15 (by decide +kernel) go15 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp403 : pGuard (Data.cert[403]!).2=true :=
  chartOK _ gc15 (by decide +kernel) go15 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp404 : pGuard (Data.cert[404]!).2=true :=
  chartOK _ gc16 (by decide +kernel) go16 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp405 : pGuard (Data.cert[405]!).2=true :=
  chartOK _ gc16 (by decide +kernel) go16 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp406 : pGuard (Data.cert[406]!).2=true :=
  chartOK _ gc16 (by decide +kernel) go16 (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem gp407 : pGuard (Data.cert[407]!).2=true :=
  chartOK _ gc16 (by decide +kernel) go16 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pblock0 : ((List.range 24).all fun j => pGuard (Data.cert[0+j]!).2) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pblock1 : ((List.range 24).all fun j => pGuard (Data.cert[24+j]!).2) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pblock2 : ((List.range 24).all fun j => pGuard (Data.cert[48+j]!).2) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pblock3 : ((List.range 24).all fun j => pGuard (Data.cert[72+j]!).2) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pblock4 : ((List.range 24).all fun j => pGuard (Data.cert[96+j]!).2) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pblock5 : ((List.range 24).all fun j => pGuard (Data.cert[120+j]!).2) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pblock6 : ((List.range 24).all fun j => pGuard (Data.cert[144+j]!).2) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pblock7 : ((List.range 24).all fun j => pGuard (Data.cert[168+j]!).2) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pblock8 : ((List.range 24).all fun j => pGuard (Data.cert[192+j]!).2) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pblock9 : ((List.range 24).all fun j => pGuard (Data.cert[216+j]!).2) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pblock10 : ((List.range 24).all fun j => pGuard (Data.cert[240+j]!).2) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pblock11 : ((List.range 24).all fun j => pGuard (Data.cert[264+j]!).2) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pblock12 : ((List.range 24).all fun j => pGuard (Data.cert[288+j]!).2) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pblock13 : ((List.range 24).all fun j => pGuard (Data.cert[312+j]!).2) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pblock14 : ((List.range 24).all fun j => pGuard (Data.cert[336+j]!).2) = true := by
  apply List.all_eq_true.mpr; intro j h; have hj := List.mem_range.mp h; interval_cases j
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact gp344
  · exact gp345
  · exact gp346
  · exact gp347
  · exact gp348
  · exact gp349
  · exact gp350
  · exact gp351
  · exact gp352
  · exact gp353
  · exact gp354
  · exact gp355
  · exact gp356
  · exact gp357
  · exact gp358
  · exact gp359
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pblock15 : ((List.range 24).all fun j => pGuard (Data.cert[360+j]!).2) = true := by
  apply List.all_eq_true.mpr; intro j h; have hj := List.mem_range.mp h; interval_cases j
  · exact gp360
  · exact gp361
  · exact gp362
  · exact gp363
  · exact gp364
  · exact gp365
  · exact gp366
  · exact gp367
  · exact gp368
  · exact gp369
  · exact gp370
  · exact gp371
  · exact gp372
  · exact gp373
  · exact gp374
  · exact gp375
  · exact gp376
  · exact gp377
  · exact gp378
  · exact gp379
  · exact gp380
  · exact gp381
  · exact gp382
  · exact gp383
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pblock16 : ((List.range 24).all fun j => pGuard (Data.cert[384+j]!).2) = true := by
  apply List.all_eq_true.mpr; intro j h; have hj := List.mem_range.mp h; interval_cases j
  · exact gp384
  · exact gp385
  · exact gp386
  · exact gp387
  · exact gp388
  · exact gp389
  · exact gp390
  · exact gp391
  · exact gp392
  · exact gp393
  · exact gp394
  · exact gp395
  · exact gp396
  · exact gp397
  · exact gp398
  · exact gp399
  · exact gp400
  · exact gp401
  · exact gp402
  · exact gp403
  · exact gp404
  · exact gp405
  · exact gp406
  · exact gp407
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem profData_valid (i : Nat) (hi:i<408) : pGuard (Data.cert[i]!).2=true := by
  have h : ∀ k : Fin 17, ((List.range 24).all fun j => pGuard (Data.cert[24*k.val+j]!).2)=true := by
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
    QuarterDensity := by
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
    lVal (fun j=>Y (off+j)) e = lVal (fun j=>Y (off+j)) (lowPart m e) +
      lVal (fun j=>Y ((off+m)+j)) (highPart m e) := by
 induction e with
 | nil => simp [lowPart,highPart]
 | cons p t ih =>
   rcases p with ⟨i,k⟩
   by_cases h:i < m
   · simp [lowPart,highPart,h] at ih ⊢; rw [ih]; ring
   · have : off+m+(i-m)=off+i := by omega
     simp [lowPart,highPart,h,this] at ih ⊢; rw [ih]; ring
theorem abs_code_bound (e : Lin ℕ) (m : ℕ)
    (h : ∀p∈e, p.1 ≤ m) : |code rBase e| ≤ mass e*rBase^m := by
 induction e with
 | nil => simp [code,mass]
 | cons p t ih =>
   rcases p with ⟨i,k⟩
   have hh:=h (i,k) (by simp)
   have hp : (0:ℤ) ≤ rBase^i := pow_nonneg (by decide) _
   have he : rBase^i ≤ rBase^m := pow_le_pow_right₀ (by decide) hh
   have hh':=ih (fun u hu => h u (by simp [hu]))
   rw [code,mass,add_mul]
   refine (abs_add_le ..).trans (add_le_add ?_ hh')
   rw [abs_mul,abs_of_nonneg hp]
   exact mul_le_mul_of_nonneg_left he (abs_nonneg _)
def highCode (z : ℤ) (m : ℕ) : ℤ := (z+((1:ℤ) <<< (64*m-1))) >>> (64*m)
def lowCode (z : ℤ) (m : ℕ) : ℤ := z - (highCode z m <<< (64*m))
set_option maxHeartbeats 800000 in
theorem calc_codes (e : Lin ℕ) (r : ℕ) (h : mass e < radixHalf) :
    highCode (code rBase e) (r+1) = code rBase (highPart (r+1) e) ∧
    lowCode (code rBase e) (r+1) = code rBase (lowPart (r+1) e) := by
 let m:=r+1
 have hc:=code_cut rBase e m
 have hm:=mass_cut e m
 have hh:=mass_ge_zero (highPart m e)
 have hbound:=abs_code_bound (lowPart m e) r (fun p hp=>Nat.le_of_lt_succ (lowSmall _ _ _ hp))
 have hr : 0 < rBase^r := pow_pos (by decide) _
 have hlim : |code rBase (lowPart m e)| < radixHalf*rBase^r :=
   hbound.trans_lt (mul_lt_mul_of_pos_right (by omega) hr)
 have hpow : (2:ℤ)^(64*m)=rBase^m := by simp [rBase,radixWidth,pow_mul]
 have hpow' : (2:ℤ)^(64*m-1)=radixHalf*rBase^r := by
   have : 64*m-1=63+64*r := by dsimp [m]; omega
   rw [this,pow_add,pow_mul]; rfl
 have hbase : rBase^m = 2*(radixHalf*rBase^r) := by
   change rBase^(r+1) = 2*(radixHalf*rBase^r)
   rw [pow_succ',←mul_assoc]; exact congrArg (· * rBase^r) (by decide : rBase=2*radixHalf)
 have hp : 0 < rBase^m := pow_pos (by decide) _
 have hq : highCode (code rBase e) m = code rBase (highPart m e) := by
   rw [highCode,Int.shiftRight_eq_div_pow,Int.shiftLeft_eq,one_mul]
   change (code rBase e+(2:ℤ)^(64*m-1))/(2:ℤ)^(64*m)=_
   rw [hpow,hpow',hc]
   rw [show code rBase (lowPart m e) + rBase^m * code rBase (highPart m e) +
      radixHalf*rBase^r =
      code rBase (lowPart m e)+radixHalf*rBase^r + rBase^m * code rBase (highPart m e) by ring]
   rw [Int.add_mul_ediv_left _ _ hp.ne',Int.ediv_eq_zero_of_lt,zero_add]
   · have:=neg_le_abs (code rBase (lowPart m e)); omega
   · rw [hbase]; have:=le_abs_self (code rBase (lowPart m e)); omega
 exact ⟨hq,by change code rBase e - (highCode (code rBase e) m <<< (64*m)) = _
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
    (Hb : ∀p∈e, p.1<n) (hz : code rBase e=0) :
    lVal (fun j => Y (off+j)) e = 0 := by
  have hh:=unpack_val radixHalf Y e n off H Hb
  rw [←show rBase=2*radixHalf by decide,hz,unpack0] at hh
  simpa using hh.symm
lemma binEval_val (Y : ℕ→ℤ) (f : ℕ→ℤ→ℤ) (hf : ∀ i k, f i k=k*Y i)
    (e : Lin ℕ) (off n : ℕ) (H : mass e < radixHalf)
    (Hb : ∀p∈e, p.1<2^n) :
     (binEval f off (code rBase e) n:ℚ) = lVal (fun j => (Y (off+j):ℚ)) e := by
 induction n generalizing e off with
 | zero =>
   by_cases hz : code rBase e=0
   · rw [binEval,if_pos hz,Int.cast_zero]; exact (val_of_zero (fun j => (Y j:ℚ)) e 1 off H (by simpa using Hb) hz).symm
   · rw [binEval,if_neg hz,hf,Int.cast_mul]
     have haux : ∀ (ll : Lin ℕ), (∀ p∈ll,p.1<1) →
        (code rBase ll:ℚ) * Y off = lVal (fun j => (Y (off+j):ℚ)) ll := by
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
   by_cases hz : code rBase e=0
   · rw [binEval,if_pos hz,Int.cast_zero]; exact (val_of_zero (fun j => (Y j:ℚ)) e _ off H Hb hz).symm
   · let m:=2^n
     have hm : 0 < m := Nat.two_pow_pos _
     obtain ⟨d,hd⟩:=Nat.exists_eq_succ_of_ne_zero hm.ne'
     have hd' : m=d+1 := hd
     have hc := calc_codes e d H
     rw [←hd'] at hc
     rw [binEval,if_neg hz]
     change ((binEval f off (lowCode (code rBase e) m) n +
        binEval f (off+m) (highCode (code rBase e) m) n:ℤ):ℚ) = _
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
    let mask:=dropBit (colorMask p.colors) (bitIdx (t+1) t)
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
  (tri flags).flatMap fun (b,(p,z),(q,w)) =>
    let z:=if b then 2*z else z
    let extras:=p.colors.length
    let code:=((edgePairs (t+q.colors.length)).filter fun (i,j) => q.mask.testBit (bitIdx i j)).foldl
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
  apply congrArg (fun f=>(tri flags).flatMap f); funext pq; rcases pq with ⟨b,⟨p,z⟩,⟨q,w⟩⟩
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
  ((edgePairs (t+n)).filter (fun (i,j) => g.testBit (bitIdx i j))).foldl
    (fun k (i,j) => k ||| edgeBit (i+a) (if j<t then j else j+a)) 0
def relocVal (t a n b : ℕ) :=
  pEnt relocWords (32*((3*t+a)*3+n)+b) 15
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
    ((edgePairs (t+n)).filter (fun (i,j) => g.testBit (bitIdx i j))).foldl
      (fun z (i,j) => z ||| edgeBit (i+a) (if j<t then j else j+a)) r = r ||| relFast t a n g := by
  rw [relFast_eq,relLong]; exact or_fold _ (fun (i,j) => edgeBit (i+a) (if j<t then j else j+a)) _
end Sparse128.Radix
namespace Sparse128
def maskByWord (c : List (Fin 3)) := (2^(c.length*(c.length-1)/2)-1) ^^^ (pEnt wordMono (cWord c) 15)
def maskOK (v : ℕ) := if usedWord.testBit v then
  maskByWord (unWord 6 v) == colorMask (unWord 6 v) else true
def wordMaskValid := ∀ w : Fin 1093, maskOK w = true
def cachedMask (c : List (Fin 3)) :=
 let w:=cWord c
 if c.length≤ 6 ∧ w<1093 ∧ usedWord.testBit w=true then maskByWord c else colorMask c
lemma cachedMask_eq (h : wordMaskValid) (c : List (Fin 3)) : cachedMask c = colorMask c := by
  unfold cachedMask; dsimp only
  split
  · rename_i hready
    obtain ⟨hn,hw,hu⟩:=hready
    have hh:=h ⟨_,hw⟩
    simpa [maskOK,hu,unWord_ok _ _ hn] using hh
  · rfl
def tileGoodMask (i : ℕ) := (List.range 16).all (fun j => maskOK (16*i+j))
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
    let mask:=dropBit (cachedMask p.colors) (bitIdx (t+1) t)
    [mk p mask (profileRound M u.val v.val R)] ++
      (if u.col=v.col then [] else [mk {p with mask:= k ||| edgeBit (t+1) t} mask
        (productRound M 4 1 u.val v.val)])
def sqEmit2 (mk : Pattern → ℕ → ℤ → α) (M : ℤ) (r : Pattern) (flags : List (Pattern × ℚ))
    (factor : Option (ℕ × ℕ)) : List α :=
  let t:=r.colors.length
  let mask:=cachedMask r.colors
  (tri flags).flatMap fun (b,(p,z),(q,w)) =>
    let z:=if b then 2*z else z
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
    apply congrArg (fun f=>(tri flags).flatMap f); funext pq; rcases pq with ⟨b,⟨p,z⟩,⟨q,w⟩⟩
    cases factor with
    | none => simp only [joint_eq,cachedMask_eq allWordMasks]
    | some ij => rcases ij with ⟨i,j⟩; simp only [joint_eq,cachedMask_eq allWordMasks]
end Sparse128.Radix
namespace Sparse128
def denseShape (i : ℕ) : ℕ := ((List.range 23).reverse.find? fun s =>
    field (pEnt shapeTemplates s 74) 13 13 ≤ i).getD 0
def dAt (_sid i : ℕ) : Option ℕ :=
  let k:=pEnt canonSelectors i 9
  if k=511 then none else some (pEnt directTargets k 13)
def directCanon (i : ℕ) : Option ℕ := dAt 0 i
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
def directStart (s : ℕ) := field (pEnt shapeTemplates s 74) 13 13
def dSlots (s : ℕ) := 2^(field (pEnt shapeTemplates s 74) 9 4)
def directLayout (s : ℕ) : Bool :=
  decide (denseShape (directStart s)=s ∧ directStart s + dSlots s ≤ 7997) &&
  (List.range 23).all (fun k => decide (directStart k ≤ directStart s ∨
    directStart s + dSlots s ≤ directStart k))
theorem layout_checked : (List.range 23).all directLayout = true := kernelTrue _
theorem find_same_pred (l : List α) (f g : α → Bool)
    (h : ∀ i∈l, f i = g i) : l.find? f = l.find? g := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.find?_cons,h i (by simp)]
    rw [ih (fun a ha => h a (by simp [ha]))]
theorem dRange {sid j : ℕ} (hs : sid<23) (hj : j<dSlots sid) :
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
def startId (sid : ℕ) := field (shCode sid) 13 13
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
    decodeDense (startId sid+j) = shPat sid j := by
  change (let s:=denseShape (startId sid+j); let w:=shCode s
          ; ⟨colorList w,spreadMask (startId sid+j-startId s) (field w 9 4) (w >>> 26)⟩ : Pattern) = _
  rw [H]
  simp [shPat,spread_scatter,nDigits]; rfl
end Sparse128.Radix
namespace Sparse128.Radix
open Sparse128
abbrev Tile := ℕ × List ℕ
def factor (t : Tile) : ℤ := shiftProd 1 t.2 <<< (64*t.1)
end Sparse128.Radix
namespace Sparse128
open Radix
def eRec (s : ℕ) (p : Pattern) (a : ℕ) (z : ℤ) : Option Record :=
 if shIdx p.colors=s then some (rRec s ⟨0,p,a⟩ z) else none
def fastRecords (C : List (ℤ × Row)) (s : ℕ) : List Record :=
 (C.flatMap fun p=>fastEmit (eRec s) (10*p.1) p.2).filterMap id
lemma rawRecord_irrel_coef (s : ℕ) (p : Pattern) (a : ℕ) (z : ℤ) (k : ℚ) :
 rRec s ⟨0,p,a⟩ z = rRec s ⟨k,p,a⟩ z := by
   have hs : tState ⟨0,p,a⟩ = tState ⟨k,p,a⟩ := rfl
   have hm : absentMask ⟨0,p,a⟩ = absentMask ⟨k,p,a⟩ := rfl
   by_cases hh : z=0 ∨ redundant (tState ⟨0,p,a⟩)=true
   · have hh' : z=0 ∨ redundant (tState ⟨k,p,a⟩)=true := hs ▸ hh
     simp only [rRec,if_pos hh,if_pos hh']
   · have hh' : ¬(z=0 ∨ redundant (tState ⟨k,p,a⟩)=true) := hs ▸ hh
     by_cases hpos : readyTerm ⟨0,p,a⟩ s
     · have hpos' : readyTerm ⟨k,p,a⟩ s := hpos
       simp only [rRec,if_neg hh,if_neg hh',if_pos hpos,if_pos hpos',hm]
     · have hpos' : ¬readyTerm ⟨k,p,a⟩ s := hpos
       simp only [rRec,if_neg hh,if_neg hh',if_neg hpos,if_neg hpos']
lemma fastRecords_eq (C : List (ℤ × Row)) (s : ℕ) : fastRecords C s = rRecs C s := by
   simp only [fastRecords,rRecs,sourceFor,sourceAtoms,List.filter_flatMap,List.map_flatMap,
     List.filterMap_flatMap,fastEmit_eq,standardEmit]
   apply congrArg (fun f => C.flatMap f)
   funext p
   generalize terms p.2 = ts
   induction ts with
   | nil => rfl
   | cons t ts ih =>
     cases t with
     | mk coeff req a =>
       by_cases h : shIdx req.colors=s
       · simpa only [List.map_cons,List.filter_cons,List.filterMap_cons,eRec,h,reduceIte,
            beq_self_eq_true,id_eq,Option.elim_some,rawRecord_irrel_coef s req a _ coeff] using congrArg (List.cons
                (rRec s ⟨coeff,req,a⟩ ⌈(10*p.1:ℤ)*coeff⌉)) ih
       · simpa [List.filter_cons,eRec,h] using ih
end Sparse128
namespace Sparse128.Radix
open Sparse128
def rec2 (C : List (ℤ × Row)) (s : ℕ) : List Record :=
 (C.flatMap fun p=>fastEmit2 (eRec s) (10*p.1) p.2).filterMap id
theorem rec2_eq (C : List (ℤ × Row)) (s : ℕ) : rec2 C s = rRecs C s := by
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
   lVal Y (routed f e) = lVal (fun j=>(f j).elim 0 Y) e := by
 induction e with
 | nil => rfl
 | cons p t ih =>
   obtain ⟨i,k⟩:=p
   cases he:f i <;> simp [routed,he,ih] at *
theorem code_as_val (e : Lin ℕ) :
    (code rBase e:ℚ) = lVal (fun j=>(rBase^j:ℤ)) e := by
 induction e with
 | nil => rfl
 | cons p t ih =>
    obtain ⟨i,k⟩:=p
    simp [code,ih]
lemma val_eq_of_code_eq (Y : ℕ→ℚ) {e t : Lin ℕ} (he : mass e<radixHalf)
    (ht : mass t<radixHalf) (h : code rBase e=code rBase t) : lVal Y e=lVal Y t := by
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
 rw [←show rBase=2*radixHalf by decide] at h1 h2
 rw [h] at h1
 simpa only [Nat.zero_add] using h1.symm.trans h2
def targetVal (f : ℕ→Option ℕ) (j : ℕ) : ℤ := (f j).elim 0 (fun i => rBase^i)
def putDigit (f : ℕ→Option ℕ) (j : ℕ) (z : ℤ) := match f j with
 | none => (0:ℤ)
 | some i => z <<< (64*i)
theorem putDigit_eq (f : ℕ→Option ℕ) (j : ℕ) (k : ℤ) :
    putDigit f j k=k*targetVal f j := by
 cases h : f j <;> simp [putDigit,targetVal,h,Int.shiftLeft_eq,rBase,radixWidth,pow_mul]
def getIdx (a : FinalTerm) := match a with | .indexed j => some j | .spill _ => none
def outList (e : Lin FinalTerm) := e.filterMap (fun p=>(getIdx p.1).map (fun j=>(j,p.2)))
def allIdx (e : Lin FinalTerm) := e.all (fun p=>(getIdx p.1).isSome)
theorem val_out (X : Pattern→ℚ) (e : Lin FinalTerm) (h : allIdx e = true) :
     lVal (fun j=>X (decodeDense j)) (outList e)=lVal (finalVal X) e := by
 induction e with
 | nil => rfl
 | cons p t ih =>
   obtain ⟨p,k⟩:=p; cases p with
   | indexed i =>
       have ht : allIdx t=true := by simpa only [allIdx,List.all_cons,getIdx,Option.isSome_some,Bool.true_and] using h
       simp only [outList,List.filterMap_cons,getIdx,Option.map_some,linVal_cons,finalVal]
       exact congrArg (((k:ℚ)*X (decodeDense i))+ ·) (ih ht)
   | spill s => simp [allIdx,getIdx] at h
theorem binEval_routed (f : ℕ→Option ℕ) (e : Lin ℕ) (n : ℕ) (he : mass e<radixHalf)
   (hb : ∀ p∈e,p.1<2^n) :
     binEval (putDigit f) 0 (code rBase e) n = code rBase (routed f e) := by
 have hh:=binEval_val (targetVal f) (putDigit f) (putDigit_eq f) e 0 n he hb
 have hq : (binEval (putDigit f) 0 (code rBase e) n:ℚ)=(code rBase (routed f e):ℚ) := by
   rw [code_as_val,val_routed]
   have hy (j : ℕ) : ((targetVal f (0+j)):ℚ) = (f j).elim 0 (fun k => ((rBase^k:ℤ):ℚ)) := by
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
def hopBit (idx k : ℕ) := field (pEnt genWords idx 75 >>> 27) (4*k) 4
def hopNib (idx part digit : ℕ) :=
  field (pEnt hopNibbles idx 576) (12*(16*part+digit)) 12
def hopPermute (idx j : ℕ) :=
  hopNib idx 0 (j%16) ||| hopNib idx 1 ((j>>>4)%16) ||| hopNib idx 2 ((j>>>8)%16)
def hopGoodNib (idx : ℕ) : Bool :=
  (List.range 3).all fun part => (List.range 16).all fun digit =>
    decide (hopNib idx part digit =
      scatter (hopBit idx) (digit <<< (4*part)) (hopWidth idx))
theorem hopNibs_verified : (List.range 65).all hopGoodNib = true := kernelTrue _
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
def hopShapeWord (s : ℕ) := pEnt hopShapes s 21
def ngHop (s : ℕ) := field (hopShapeWord s) 7 3
def ntHop (s : ℕ) := field (hopShapeWord s) 17 4
def hopIdx (s a : ℕ) := field (hopShapeWord s) 0 7+a
def hopGen (s a : ℕ) := pEnt genWords (hopIdx s a) 75
def hopTri (s a : ℕ) := pEnt triWords (field (hopShapeWord s) 10 7+a) 21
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
def hopCode (s j : ℕ) := pEnt hopWords (startId s+j) 8
def hopDepth (s j : ℕ) := hopCode s j >>> 4
def hopCl (s : ℕ) := colorList (shCode s)
def hopEquiv (s a : ℕ) := decodeSwaps (hopCl s).length (field (hopGen s a) 0 18)
def hopSigma (s a : ℕ) := decodeSwaps 3 (field (hopGen s a) 18 9)
def genHopPass (s a : ℕ) : Bool :=
  let e:=hopEquiv s a
  decide ((∀ i, (hopCl s).get i = hopSigma s a ((hopCl s).get (e i))) ∧
    (∀ k : Fin (nDigits s), hopDigit s a k.val < nDigits s) ∧
    (∀ i j : Fin (hopCl s).length, i≠j → ∀ k : Fin (nDigits s),
      posn s k.val = bitIdx i.val j.val ↔
      posn s (hopDigit s a k.val) = bitIdx (e i).val (e j).val))
def triHopPass (s a : ℕ) : Bool :=
  let v:=hopTri s a
  triPass (shPat s (v >>> 9)) (field v 0 3) (field v 3 3) (field v 6 3)
def hopGeo (s : ℕ) :=
  (List.range (ngHop s)).all (genHopPass s) && (List.range (ntHop s)).all (triHopPass s)
def hopCheck (s j : ℕ) : Bool :=
  let tag:=hopCode s j % 16
  let tgt:=dAt s (startId s+j)
  if tag=0 then decide (tgt=some (startId s+j)) else
  if tag<8 then
    let j':=fastNextHop s (tag-1) j
    decide (tag-1<ngHop s ∧ j'<dSlots s ∧ hopDepth s j' < hopDepth s j ∧
        tgt=dAt s (startId s+j')) else
    let a:=tag-8
    let m:=hopTri s a >>> 9
    decide (a<ntHop s ∧ j &&& m = m ∧ tgt=none)
def hopValid := ∀ s<23, hopGeo s=true ∧ ∀ j<dSlots s, hopCheck s j=true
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
    X w cl adj (shPat s j) = X w cl adj (shPat s (nextHop s a j)) := by
  obtain ⟨hc,hd,he⟩ := of_decide_eq_true hg
  have E : ∀ k<nDigits s, bitAgree (hopEquiv s a) (posn s k) (posn s (hopDigit s a k)) := by
    intro k hk i l hne
    exact he i l hne ⟨k,hk⟩
  change X w cl adj ⟨hopCl s,scatter (posn s) j (nDigits s)⟩ =
    X w cl adj ⟨hopCl s,scatter (posn s) (scatter (hopDigit s a) j (nDigits s)) (nDigits s)⟩
  rw [hop_scatter_comp _ _ _ _ (fun i hi=>hd ⟨i,hi⟩)]
  exact isoIE w cl adj (hopEquiv s a) (hopSigma s a) hc (scatter_agree _ _ _ _ _ E) (List.Forall₂.nil)
theorem hop_up_bit (s j m k : ℕ) (h : j &&& m = m)
    (hb : (shPat s m).mask.testBit k=true) :
    (shPat s j).mask.testBit k=true := by
  change (scatter (posn s) j (nDigits s)).testBit k=true
  obtain ⟨a,ha,he,hv⟩:= (test_scatter m (nDigits s) k).mp hb
  apply (test_scatter j (nDigits s) k).mpr
  refine ⟨a,ha,he,?_⟩
  have hh:=congrArg (fun z : ℕ=>z.testBit a) h
  simpa only [Nat.testBit_and,hv,Bool.and_true] using hh
theorem tri_hop_up (s a j : ℕ) (hg : triHopPass s a=true)
    (h : j &&& (hopTri s a >>> 9) = (hopTri s a >>> 9)) :
    triPass (shPat s j) (field (hopTri s a) 0 3) (field (hopTri s a) 3 3)
      (field (hopTri s a) 6 3)=true := by
  obtain ⟨hi,hj,hk,hij,hik,hjk,ha,hb,hc⟩:= of_decide_eq_true hg
  apply decide_eq_true
  exact ⟨hi,hj,hk,hij,hik,hjk,hop_up_bit _ _ _ _ h ha,hop_up_bit _ _ _ _ h hb,
    hop_up_bit _ _ _ _ h hc⟩
theorem X_hop_valid {V : Type} [Fintype V] (w : V→ℚ) (cl : V→Fin 3) (adj : V→V→Prop)
    (ht : ∀ u v z, adj u v→adj u z→adj v z→False)
    (v : hopValid) (s j : ℕ) (hs : s<23) (hj : j<dSlots s) :
    X w cl adj (shPat s j) =
      (dAt s (startId s+j)).elim 0 (fun i=>X w cl adj (decodeDense i)) := by
  obtain ⟨Hgeo,Hchecks⟩:=v s hs
  simp only [hopGeo,Bool.and_eq_true] at Hgeo
  obtain ⟨hgens,htris⟩:=Hgeo
  suffices H : ∀ z j, hopDepth s j=z → j<dSlots s →
      X w cl adj (shPat s j) = (dAt s (startId s+j)).elim 0
        (fun i=>X w cl adj (decodeDense i)) from H _ _ rfl hj
  intro z; induction z using Nat.strong_induction_on with
  | h z ih =>
    intro j hdepth hj
    have hc:=Hchecks j hj
    unfold hopCheck at hc; dsimp only at hc
    split at hc
    · have h0:=of_decide_eq_true hc
      rw [h0]; change _ = X w cl adj (decodeDense (startId s+j))
      rw [decode_at s j (dRange hs hj).2]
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
def hTile (s t : ℕ) := (List.range (min 128 (dSlots s-128*t))).all fun k => hopCheck s (128*t+k)
theorem fromHopTiles {s N : ℕ} (hm:dSlots s≤128*N) (ht:∀t : Fin N, hTile s t.val=true)
    (j : ℕ) (hj:j<dSlots s) : hopCheck s j=true := by
  let t : Fin N := ⟨j/128,by omega⟩
  have H := List.all_eq_true.mp (ht t) (j%128) (List.mem_range.mpr (by dsimp only [t]; omega))
  have E : 128*t.val+j%128=j := by dsimp [t]; omega
  simpa only [E] using H
theorem geoH0 : hopGeo 0 = true := kernelTrue _
theorem tileH0_0 : hTile 0 0 = true := kernelTrue _
theorem allHops0 : hopGeo 0=true ∧ ∀ j<dSlots 0, hopCheck 0 j=true := by
  refine ⟨geoH0,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH0_0
theorem geoH1 : hopGeo 1 = true := kernelTrue _
theorem tileH1_0 : hTile 1 0 = true := kernelTrue _
theorem allHops1 : hopGeo 1=true ∧ ∀ j<dSlots 1, hopCheck 1 j=true := by
  refine ⟨geoH1,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH1_0
theorem geoH2 : hopGeo 2 = true := kernelTrue _
theorem tileH2_0 : hTile 2 0 = true := kernelTrue _
theorem allHops2 : hopGeo 2=true ∧ ∀ j<dSlots 2, hopCheck 2 j=true := by
  refine ⟨geoH2,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH2_0
theorem geoH3 : hopGeo 3 = true := kernelTrue _
theorem tileH3_0 : hTile 3 0 = true := kernelTrue _
theorem allHops3 : hopGeo 3=true ∧ ∀ j<dSlots 3, hopCheck 3 j=true := by
  refine ⟨geoH3,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH3_0
theorem geoH4 : hopGeo 4 = true := kernelTrue _
theorem tileH4_0 : hTile 4 0 = true := kernelTrue _
theorem allHops4 : hopGeo 4=true ∧ ∀ j<dSlots 4, hopCheck 4 j=true := by
  refine ⟨geoH4,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH4_0
theorem geoH5 : hopGeo 5 = true := kernelTrue _
theorem tileH5_0 : hTile 5 0 = true := kernelTrue _
theorem allHops5 : hopGeo 5=true ∧ ∀ j<dSlots 5, hopCheck 5 j=true := by
  refine ⟨geoH5,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH5_0
theorem geoH6 : hopGeo 6 = true := kernelTrue _
theorem tileH6_0 : hTile 6 0 = true := kernelTrue _
theorem allHops6 : hopGeo 6=true ∧ ∀ j<dSlots 6, hopCheck 6 j=true := by
  refine ⟨geoH6,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH6_0
theorem geoH7 : hopGeo 7 = true := kernelTrue _
theorem tileH7_0 : hTile 7 0 = true := kernelTrue _
theorem allHops7 : hopGeo 7=true ∧ ∀ j<dSlots 7, hopCheck 7 j=true := by
  refine ⟨geoH7,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH7_0
theorem geoH8 : hopGeo 8 = true := kernelTrue _
theorem tileH8_0 : hTile 8 0 = true := kernelTrue _
theorem allHops8 : hopGeo 8=true ∧ ∀ j<dSlots 8, hopCheck 8 j=true := by
  refine ⟨geoH8,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH8_0
theorem geoH9 : hopGeo 9 = true := kernelTrue _
theorem tileH9_0 : hTile 9 0 = true := kernelTrue _
theorem allHops9 : hopGeo 9=true ∧ ∀ j<dSlots 9, hopCheck 9 j=true := by
  refine ⟨geoH9,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH9_0
theorem geoH10 : hopGeo 10 = true := kernelTrue _
theorem tileH10_0 : hTile 10 0 = true := kernelTrue _
theorem allHops10 : hopGeo 10=true ∧ ∀ j<dSlots 10, hopCheck 10 j=true := by
  refine ⟨geoH10,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH10_0
theorem geoH11 : hopGeo 11 = true := kernelTrue _
theorem tileH11_0 : hTile 11 0 = true := kernelTrue _
theorem tileH11_1 : hTile 11 1 = true := kernelTrue _
theorem allHops11 : hopGeo 11=true ∧ ∀ j<dSlots 11, hopCheck 11 j=true := by
  refine ⟨geoH11,fromHopTiles (N:=2) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH11_0
  · exact tileH11_1
theorem geoH12 : hopGeo 12 = true := kernelTrue _
theorem tileH12_0 : hTile 12 0 = true := kernelTrue _
theorem allHops12 : hopGeo 12=true ∧ ∀ j<dSlots 12, hopCheck 12 j=true := by
  refine ⟨geoH12,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH12_0
theorem geoH13 : hopGeo 13 = true := kernelTrue _
theorem tileH13_0 : hTile 13 0 = true := kernelTrue _
theorem allHops13 : hopGeo 13=true ∧ ∀ j<dSlots 13, hopCheck 13 j=true := by
  refine ⟨geoH13,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH13_0
theorem geoH14 : hopGeo 14 = true := kernelTrue _
theorem tileH14_0 : hTile 14 0 = true := kernelTrue _
theorem allHops14 : hopGeo 14=true ∧ ∀ j<dSlots 14, hopCheck 14 j=true := by
  refine ⟨geoH14,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH14_0
theorem geoH15 : hopGeo 15 = true := kernelTrue _
theorem tileH15_0 : hTile 15 0 = true := kernelTrue _
theorem allHops15 : hopGeo 15=true ∧ ∀ j<dSlots 15, hopCheck 15 j=true := by
  refine ⟨geoH15,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH15_0
theorem geoH16 : hopGeo 16 = true := kernelTrue _
theorem tileH16_0 : hTile 16 0 = true := kernelTrue _
theorem tileH16_1 : hTile 16 1 = true := kernelTrue _
theorem tileH16_2 : hTile 16 2 = true := kernelTrue _
theorem tileH16_3 : hTile 16 3 = true := kernelTrue _
theorem tileH16_4 : hTile 16 4 = true := kernelTrue _
theorem tileH16_5 : hTile 16 5 = true := kernelTrue _
theorem tileH16_6 : hTile 16 6 = true := kernelTrue _
theorem tileH16_7 : hTile 16 7 = true := kernelTrue _
theorem tileH16_8 : hTile 16 8 = true := kernelTrue _
theorem tileH16_9 : hTile 16 9 = true := kernelTrue _
theorem tileH16_10 : hTile 16 10 = true := kernelTrue _
theorem tileH16_11 : hTile 16 11 = true := kernelTrue _
theorem tileH16_12 : hTile 16 12 = true := kernelTrue _
theorem tileH16_13 : hTile 16 13 = true := kernelTrue _
theorem tileH16_14 : hTile 16 14 = true := kernelTrue _
theorem tileH16_15 : hTile 16 15 = true := kernelTrue _
theorem tileH16_16 : hTile 16 16 = true := kernelTrue _
theorem tileH16_17 : hTile 16 17 = true := kernelTrue _
theorem tileH16_18 : hTile 16 18 = true := kernelTrue _
theorem tileH16_19 : hTile 16 19 = true := kernelTrue _
theorem tileH16_20 : hTile 16 20 = true := kernelTrue _
theorem tileH16_21 : hTile 16 21 = true := kernelTrue _
theorem tileH16_22 : hTile 16 22 = true := kernelTrue _
theorem tileH16_23 : hTile 16 23 = true := kernelTrue _
theorem tileH16_24 : hTile 16 24 = true := kernelTrue _
theorem tileH16_25 : hTile 16 25 = true := kernelTrue _
theorem tileH16_26 : hTile 16 26 = true := kernelTrue _
theorem tileH16_27 : hTile 16 27 = true := kernelTrue _
theorem tileH16_28 : hTile 16 28 = true := kernelTrue _
theorem tileH16_29 : hTile 16 29 = true := kernelTrue _
theorem tileH16_30 : hTile 16 30 = true := kernelTrue _
theorem tileH16_31 : hTile 16 31 = true := kernelTrue _
theorem allHops16 : hopGeo 16=true ∧ ∀ j<dSlots 16, hopCheck 16 j=true := by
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
theorem geoH17 : hopGeo 17 = true := kernelTrue _
theorem tileH17_0 : hTile 17 0 = true := kernelTrue _
theorem tileH17_1 : hTile 17 1 = true := kernelTrue _
theorem tileH17_2 : hTile 17 2 = true := kernelTrue _
theorem tileH17_3 : hTile 17 3 = true := kernelTrue _
theorem tileH17_4 : hTile 17 4 = true := kernelTrue _
theorem tileH17_5 : hTile 17 5 = true := kernelTrue _
theorem tileH17_6 : hTile 17 6 = true := kernelTrue _
theorem tileH17_7 : hTile 17 7 = true := kernelTrue _
theorem tileH17_8 : hTile 17 8 = true := kernelTrue _
theorem tileH17_9 : hTile 17 9 = true := kernelTrue _
theorem tileH17_10 : hTile 17 10 = true := kernelTrue _
theorem tileH17_11 : hTile 17 11 = true := kernelTrue _
theorem tileH17_12 : hTile 17 12 = true := kernelTrue _
theorem tileH17_13 : hTile 17 13 = true := kernelTrue _
theorem tileH17_14 : hTile 17 14 = true := kernelTrue _
theorem tileH17_15 : hTile 17 15 = true := kernelTrue _
theorem allHops17 : hopGeo 17=true ∧ ∀ j<dSlots 17, hopCheck 17 j=true := by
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
theorem geoH18 : hopGeo 18 = true := kernelTrue _
theorem tileH18_0 : hTile 18 0 = true := kernelTrue _
theorem tileH18_1 : hTile 18 1 = true := kernelTrue _
theorem tileH18_2 : hTile 18 2 = true := kernelTrue _
theorem tileH18_3 : hTile 18 3 = true := kernelTrue _
theorem allHops18 : hopGeo 18=true ∧ ∀ j<dSlots 18, hopCheck 18 j=true := by
  refine ⟨geoH18,fromHopTiles (N:=4) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH18_0
  · exact tileH18_1
  · exact tileH18_2
  · exact tileH18_3
theorem geoH19 : hopGeo 19 = true := kernelTrue _
theorem tileH19_0 : hTile 19 0 = true := kernelTrue _
theorem tileH19_1 : hTile 19 1 = true := kernelTrue _
theorem tileH19_2 : hTile 19 2 = true := kernelTrue _
theorem tileH19_3 : hTile 19 3 = true := kernelTrue _
theorem allHops19 : hopGeo 19=true ∧ ∀ j<dSlots 19, hopCheck 19 j=true := by
  refine ⟨geoH19,fromHopTiles (N:=4) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH19_0
  · exact tileH19_1
  · exact tileH19_2
  · exact tileH19_3
theorem geoH20 : hopGeo 20 = true := kernelTrue _
theorem tileH20_0 : hTile 20 0 = true := kernelTrue _
theorem tileH20_1 : hTile 20 1 = true := kernelTrue _
theorem allHops20 : hopGeo 20=true ∧ ∀ j<dSlots 20, hopCheck 20 j=true := by
  refine ⟨geoH20,fromHopTiles (N:=2) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH20_0
  · exact tileH20_1
theorem geoH21 : hopGeo 21 = true := kernelTrue _
theorem tileH21_0 : hTile 21 0 = true := kernelTrue _
theorem allHops21 : hopGeo 21=true ∧ ∀ j<dSlots 21, hopCheck 21 j=true := by
  refine ⟨geoH21,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH21_0
theorem geoH22 : hopGeo 22 = true := kernelTrue _
theorem tileH22_0 : hTile 22 0 = true := kernelTrue _
theorem allHops22 : hopGeo 22=true ∧ ∀ j<dSlots 22, hopCheck 22 j=true := by
  refine ⟨geoH22,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH22_0
theorem verifiedHop : hopValid := by
  have H : ∀ s : Fin 23, hopGeo s.val=true ∧ ∀ j<dSlots s.val, hopCheck s.val j=true := by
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
theorem hopCover (i : Fin 7997) : ∃ s j : ℕ, s<23 ∧ j<dSlots s ∧ i.val=startId s+j := by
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
  have hd : denseShape (startId s+j)=s := (dRange hs hj).2
  have hk : directCanon (startId s+j)=dAt s (startId s+j) := by
    rfl
  rw [he,decode_at s j hd,hk]
  exact X_hop_valid w c adj ht verifiedHop s j hs hj
theorem verifiedDirect : directValid := by
  intro i V _ w c adj hp ht
  exact verifiedHopSemantic w c adj hp ht i
end Sparse128
namespace Sparse128.Radix
open Sparse128
def directFn (s i : ℕ) := dAt s (startId s+i)
theorem directFn_val {V : Type} [Fintype V] (w : V→ℚ) (c : V→Fin 3) (adj : V→V→Prop)
    (hp : ∀u v, adj u v → c u≠c v) (ht : ∀u v t, adj u v→adj u t→adj v t→False)
    (s j : ℕ) (hs : s<23) (hj : j<2^nDigits s) :
    X w c adj (shPat s j) = (directFn s j).elim 0 (fun i=>X w c adj (decodeDense i)) := by
  obtain ⟨hb,hh⟩:=dRange hs (show j<dSlots s from hj)
  have he:=X_directCanon_of_check w c adj hp ht (startId s+j) (verifiedDirect ⟨_,hb⟩)
  change denseShape (startId s+j)=s at hh
  have hf : directCanon (startId s+j)=directFn s j := rfl
  simpa only [hf,decode_at _ _ hh] using he
end Sparse128.Radix
namespace Sparse128.Radix
open Sparse128
def mFn (s j : ℕ) : Option ℕ :=
  let k := pEnt canonSelectors (startId s+j) 9
  if k=511 then none else some k
def mKey (i : ℕ) := pEnt canonSelectors i 9
def mDict (j : ℕ) := pEnt directTargets j 13
def mCheck (e : Lin ℕ) := e.all (fun p=>decide (mDict (mKey p.1)=p.1))
def mOut (e : Lin ℕ) := e.map (fun p=>(mKey p.1,p.2))
def mZ (e : Lin ℕ) : ℤ := (e.map (fun p : ℕ × ℤ => Int.shiftLeft p.2 (64*mKey p.1))).sum
theorem mFact (s j : ℕ) : (mFn s j).map mDict = directFn s j := by
  simp only [mFn,directFn,dAt]
  split <;> rfl
theorem mOut_val (Y : ℕ→ℚ) (e : Lin ℕ) (he : mCheck e=true) :
    lVal (fun i=>Y (mDict i)) (mOut e)=lVal Y e := by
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
theorem mOut_code (e : Lin ℕ) : mZ e=code rBase (mOut e) := by
 induction e with
 | nil => rfl
 | cons p t ih =>
   simp only [mOut,mZ,List.map_cons,List.sum_cons,code] at ih ⊢
   rw [ih]
   apply congrArg (· + _)
   change (p.2 <<< (64*mKey p.1 : ℕ) : ℤ) = _
   rw [Int.shiftLeft_eq,rBase,radixWidth,pow_mul]
def mRouteOk (g s : ℕ) :=
 let rs:=rec2 (filteredBlock g s) s
 let out:=bE g s
 let e:=outList out
 rs.all good && decide (foldBound rs<radixHalf) && allIdx out &&
   decide (mass e<radixHalf) && mCheck e &&
   decide (binEval (putDigit (mFn s)) 0 (foldCode rs) (nDigits s)=mZ e)
theorem mRouteOk_sound (g s : ℕ) (hg : g<32) (hs : s<23) (hok : mRouteOk g s=true) :
    PieceSound g s := by
 intro V _ w c adj hp ht
 simp only [mRouteOk,rec2_eq,Bool.and_eq_true,decide_eq_true_eq] at hok
 obtain ⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,hk⟩,he⟩:=hok
 let rs:=rRecs (filteredBlock g s) s
 let t:=rs.flatMap rGhost
 have hm : mass t < radixHalf := by change mass (rs.flatMap _) < _; simpa only [foldBound_eq] using h1
 have hmo : mass (mOut (outList (bE g s)))<radixHalf := (mOut_mass _).trans_lt h3
 have hc : code rBase (routed (mFn s) t) = code rBase (mOut (outList (bE g s))) := by
   rw [←mOut_code,←he,foldCode_eq,binEval_routed _ _ _ hm (raw_all_bound _ _)]
 let Y := fun j=> X w c adj (decodeDense j)
 have hsem := val_eq_of_code_eq (fun j=>Y (mDict j)) ((mass_routed _ _).trans_lt hm) hmo hc
 rw [←val_out _ _ h2,←mOut_val Y _ hk,←hsem,val_routed,←filteredInputs g s hg,←raw_all_val w c adj hp _ s h0]
 unfold lVal
 apply congrArg List.sum
 apply List.map_congr_left
 intro p hp'
 apply congrArg (((p.2:ℚ)* ·))
 have hd:=directFn_val w c adj hp ht s p.1 hs (raw_all_bound _ _ p hp')
 rw [←mFact] at hd
 cases hh:mFn s p.1 <;> simpa only [hh,Option.map_none,Option.map_some,Option.elim_none,Option.elim_some] using hd.symm
end Sparse128.Radix
namespace Sparse128.Radix
open Sparse128
def rWalk (k : ℤ → ℤ → Bool) : List Record → ℤ → ℤ → Bool
 | [],b,c => k b c
 | .failed::_,_,_ => false
 | .zero::rs,b,c => rWalk k rs b c
 | (.datum m z bs)::rs,b,c => rWalk k rs (b + |z| * 2^bs.length)
      (c+(shiftProd z bs <<< (64*m)))
theorem rWalk_spec (k : ℤ→ℤ→Bool) (rs : List Record) (b c : ℤ) :
    rWalk k rs b c = (rs.all good && k (b+foldBound rs) (c+foldCode rs)) := by
  induction rs generalizing b c with
  | nil => simp [rWalk,foldBound,foldCode]
  | cons r rs ih =>
    cases r with
    | failed => simp [rWalk,good]
    | zero => simp [rWalk,good,ih,foldBound,foldCode,rBound,rCode]
    | datum m z bs => simp only [rWalk,ih,List.all_cons,good,Bool.true_and,
                         foldBound,foldCode,List.map_cons,List.sum_cons,rBound,rCode,add_assoc]
def walkRoute (g s : ℕ) :=
 let rs:=rec2 (filteredBlock g s) s
 let out:=bE g s; let e:=outList out
 rWalk (fun b c => decide (b<radixHalf) && allIdx out && decide (mass e<radixHalf) && mCheck e &&
    decide (binEval (putDigit (mFn s)) 0 c (nDigits s)=mZ e)) rs 0 0
theorem walkRoute_equiv (g s : ℕ) : walkRoute g s = mRouteOk g s := by
 simp only [walkRoute,mRouteOk,rWalk_spec,zero_add,Bool.and_assoc]

def proute (g : Fin 32) (s : Fin 23) (c : walkRoute g s=true := by
    set_option maxRecDepth 100000 in
    set_option maxHeartbeats 0 in decide +kernel) : PacketProof :=
 ⟨(g.val,s.val),mRouteOk_sound _ _ g.isLt s.isLt ((walkRoute_equiv _ _).symm.trans c)⟩
set_option maxRecDepth 100000 in
private theorem h0 : walkRoute 0 0=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h1 : walkRoute 0 1=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h2 : walkRoute 0 2=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h3 : walkRoute 0 3=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h4 : walkRoute 0 4=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h5 : walkRoute 0 5=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h6 : walkRoute 0 6=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h7 : walkRoute 0 7=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h8 : walkRoute 0 8=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h9 : walkRoute 0 9=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h10 : walkRoute 0 10=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h11 : walkRoute 0 11=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h12 : walkRoute 0 12=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h13 : walkRoute 0 13=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h14 : walkRoute 0 14=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h15 : walkRoute 0 16=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h16 : walkRoute 0 17=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h17 : walkRoute 0 18=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h18 : walkRoute 0 19=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h19 : walkRoute 0 20=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h20 : walkRoute 0 21=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h21 : walkRoute 1 3=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h22 : walkRoute 1 5=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h23 : walkRoute 1 7=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h24 : walkRoute 1 8=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h25 : walkRoute 1 9=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h26 : walkRoute 1 11=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h27 : walkRoute 1 12=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h28 : walkRoute 1 13=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h29 : walkRoute 1 16=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h30 : walkRoute 1 17=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h31 : walkRoute 1 18=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h32 : walkRoute 1 19=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h33 : walkRoute 1 20=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h34 : walkRoute 2 3=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h35 : walkRoute 2 5=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h36 : walkRoute 2 7=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h37 : walkRoute 2 8=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h38 : walkRoute 2 9=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h39 : walkRoute 2 11=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h40 : walkRoute 2 12=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h41 : walkRoute 2 13=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h42 : walkRoute 2 16=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h43 : walkRoute 2 17=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h44 : walkRoute 2 18=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h45 : walkRoute 2 19=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h46 : walkRoute 2 20=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h47 : walkRoute 3 3=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h48 : walkRoute 3 5=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h49 : walkRoute 3 7=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h50 : walkRoute 3 8=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h51 : walkRoute 3 9=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h52 : walkRoute 3 11=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h53 : walkRoute 3 12=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h54 : walkRoute 3 13=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h55 : walkRoute 3 16=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h56 : walkRoute 3 17=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h57 : walkRoute 3 18=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h58 : walkRoute 3 19=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h59 : walkRoute 3 20=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h60 : walkRoute 4 3=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h61 : walkRoute 4 5=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h62 : walkRoute 4 7=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h63 : walkRoute 4 8=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h64 : walkRoute 4 9=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h65 : walkRoute 4 11=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h66 : walkRoute 4 12=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h67 : walkRoute 4 13=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h68 : walkRoute 4 16=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h69 : walkRoute 4 17=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h70 : walkRoute 4 18=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h71 : walkRoute 4 19=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h72 : walkRoute 4 20=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h73 : walkRoute 5 2=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h74 : walkRoute 5 3=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h75 : walkRoute 5 4=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h76 : walkRoute 5 5=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h77 : walkRoute 5 7=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h78 : walkRoute 5 8=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h79 : walkRoute 5 9=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h80 : walkRoute 5 11=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h81 : walkRoute 5 12=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h82 : walkRoute 5 13=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h83 : walkRoute 5 14=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h84 : walkRoute 5 16=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h85 : walkRoute 5 17=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h86 : walkRoute 5 18=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h87 : walkRoute 5 19=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h88 : walkRoute 5 20=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h89 : walkRoute 5 21=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h90 : walkRoute 6 2=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h91 : walkRoute 6 4=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h92 : walkRoute 6 5=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h93 : walkRoute 6 7=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h94 : walkRoute 6 8=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h95 : walkRoute 6 9=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h96 : walkRoute 6 11=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h97 : walkRoute 6 12=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h98 : walkRoute 6 13=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h99 : walkRoute 6 14=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h100 : walkRoute 6 16=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h101 : walkRoute 6 17=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h102 : walkRoute 6 18=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h103 : walkRoute 6 19=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h104 : walkRoute 6 20=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h105 : walkRoute 6 21=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h106 : walkRoute 7 2=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h107 : walkRoute 7 4=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h108 : walkRoute 7 5=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h109 : walkRoute 7 7=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h110 : walkRoute 7 8=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h111 : walkRoute 7 9=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h112 : walkRoute 7 11=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h113 : walkRoute 7 12=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h114 : walkRoute 7 13=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h115 : walkRoute 7 14=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h116 : walkRoute 7 16=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h117 : walkRoute 7 17=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h118 : walkRoute 7 18=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h119 : walkRoute 7 19=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h120 : walkRoute 7 20=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h121 : walkRoute 7 21=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h122 : walkRoute 8 2=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h123 : walkRoute 8 4=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h124 : walkRoute 8 5=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h125 : walkRoute 8 7=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h126 : walkRoute 8 8=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h127 : walkRoute 8 9=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h128 : walkRoute 8 11=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h129 : walkRoute 8 12=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h130 : walkRoute 8 13=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h131 : walkRoute 8 14=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h132 : walkRoute 8 16=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h133 : walkRoute 8 17=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h134 : walkRoute 8 18=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h135 : walkRoute 8 19=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h136 : walkRoute 8 20=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h137 : walkRoute 8 21=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h138 : walkRoute 9 2=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h139 : walkRoute 9 4=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h140 : walkRoute 9 5=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h141 : walkRoute 9 7=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h142 : walkRoute 9 8=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h143 : walkRoute 9 9=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h144 : walkRoute 9 11=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h145 : walkRoute 9 12=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h146 : walkRoute 9 13=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h147 : walkRoute 9 14=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h148 : walkRoute 9 16=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h149 : walkRoute 9 17=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h150 : walkRoute 9 18=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h151 : walkRoute 9 19=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h152 : walkRoute 9 20=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h153 : walkRoute 9 21=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h154 : walkRoute 10 2=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h155 : walkRoute 10 4=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h156 : walkRoute 10 5=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h157 : walkRoute 10 7=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h158 : walkRoute 10 8=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h159 : walkRoute 10 9=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h160 : walkRoute 10 11=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h161 : walkRoute 10 12=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h162 : walkRoute 10 13=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h163 : walkRoute 10 14=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h164 : walkRoute 10 16=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h165 : walkRoute 10 17=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h166 : walkRoute 10 18=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h167 : walkRoute 10 19=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h168 : walkRoute 10 20=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h169 : walkRoute 10 21=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h170 : walkRoute 11 7=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h171 : walkRoute 11 11=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h172 : walkRoute 11 12=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h173 : walkRoute 11 16=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h174 : walkRoute 11 17=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h175 : walkRoute 11 19=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h176 : walkRoute 12 7=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h177 : walkRoute 12 11=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h178 : walkRoute 12 12=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h179 : walkRoute 12 16=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h180 : walkRoute 12 17=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h181 : walkRoute 12 19=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h182 : walkRoute 13 7=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h183 : walkRoute 13 8=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h184 : walkRoute 13 11=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h185 : walkRoute 13 12=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h186 : walkRoute 13 13=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h187 : walkRoute 13 16=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h188 : walkRoute 13 17=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h189 : walkRoute 13 18=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h190 : walkRoute 13 19=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h191 : walkRoute 13 20=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h192 : walkRoute 14 8=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h193 : walkRoute 14 9=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h194 : walkRoute 14 11=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h195 : walkRoute 14 12=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h196 : walkRoute 14 13=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h197 : walkRoute 14 14=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h198 : walkRoute 14 16=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h199 : walkRoute 14 17=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h200 : walkRoute 14 18=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h201 : walkRoute 14 19=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h202 : walkRoute 14 20=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h203 : walkRoute 14 21=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h204 : walkRoute 15 9=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h205 : walkRoute 15 12=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h206 : walkRoute 15 13=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h207 : walkRoute 15 14=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h208 : walkRoute 15 17=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h209 : walkRoute 15 18=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h210 : walkRoute 15 19=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h211 : walkRoute 15 20=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h212 : walkRoute 15 21=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h213 : walkRoute 16 16=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h214 : walkRoute 16 17=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h215 : walkRoute 16 19=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h216 : walkRoute 17 16=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h217 : walkRoute 17 17=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h218 : walkRoute 17 19=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h219 : walkRoute 18 16=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h220 : walkRoute 18 17=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h221 : walkRoute 18 19=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h222 : walkRoute 19 16=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h223 : walkRoute 19 17=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h224 : walkRoute 19 19=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h225 : walkRoute 20 16=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h226 : walkRoute 20 17=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h227 : walkRoute 20 18=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h228 : walkRoute 20 19=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h229 : walkRoute 20 20=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h230 : walkRoute 21 16=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h231 : walkRoute 21 17=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h232 : walkRoute 21 18=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h233 : walkRoute 21 20=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h234 : walkRoute 22 17=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h235 : walkRoute 22 18=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h236 : walkRoute 22 19=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h237 : walkRoute 22 20=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h238 : walkRoute 22 21=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h239 : walkRoute 23 17=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h240 : walkRoute 23 18=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h241 : walkRoute 23 19=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h242 : walkRoute 23 20=true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem h243 : walkRoute 23 21=true := by decide +kernel
def pack0:List PacketProof:=[proute 0 0 h0,proute 0 1 h1,proute 0 2 h2,proute 0 3 h3,proute 0 4 h4,proute 0 5 h5,proute 0 6 h6]
def pack1:List PacketProof:=[proute 0 7 h7,proute 0 8 h8,proute 0 9 h9,proute 0 10 h10,proute 0 11 h11,proute 0 12 h12,proute 0 13 h13]
def pack2:List PacketProof:=[proute 0 14 h14,proute 0 16 h15,proute 0 17 h16,proute 0 18 h17,proute 0 19 h18,proute 0 20 h19,proute 0 21 h20]
def pack3:List PacketProof:=[proute 1 3 h21,proute 1 5 h22,proute 1 7 h23,proute 1 8 h24,proute 1 9 h25,proute 1 11 h26,proute 1 12 h27]
def pack4:List PacketProof:=[proute 1 13 h28,proute 1 16 h29,proute 1 17 h30,proute 1 18 h31,proute 1 19 h32,proute 1 20 h33,proute 2 3 h34]
def pack5:List PacketProof:=[proute 2 5 h35,proute 2 7 h36,proute 2 8 h37,proute 2 9 h38,proute 2 11 h39,proute 2 12 h40,proute 2 13 h41]
def pack6:List PacketProof:=[proute 2 16 h42,proute 2 17 h43,proute 2 18 h44,proute 2 19 h45,proute 2 20 h46,proute 3 3 h47,proute 3 5 h48]
def pack7:List PacketProof:=[proute 3 7 h49,proute 3 8 h50,proute 3 9 h51,proute 3 11 h52,proute 3 12 h53,proute 3 13 h54,proute 3 16 h55]
def pack8:List PacketProof:=[proute 3 17 h56,proute 3 18 h57,proute 3 19 h58,proute 3 20 h59,proute 4 3 h60,proute 4 5 h61,proute 4 7 h62]
def pack9:List PacketProof:=[proute 4 8 h63,proute 4 9 h64,proute 4 11 h65,proute 4 12 h66,proute 4 13 h67,proute 4 16 h68,proute 4 17 h69]
def pack10:List PacketProof:=[proute 4 18 h70,proute 4 19 h71,proute 4 20 h72,proute 5 2 h73,proute 5 3 h74,proute 5 4 h75,proute 5 5 h76]
def pack11:List PacketProof:=[proute 5 7 h77,proute 5 8 h78,proute 5 9 h79,proute 5 11 h80,proute 5 12 h81,proute 5 13 h82,proute 5 14 h83]
def pack12:List PacketProof:=[proute 5 16 h84,proute 5 17 h85,proute 5 18 h86,proute 5 19 h87,proute 5 20 h88,proute 5 21 h89,proute 6 2 h90]
def pack13:List PacketProof:=[proute 6 4 h91,proute 6 5 h92,proute 6 7 h93,proute 6 8 h94,proute 6 9 h95,proute 6 11 h96,proute 6 12 h97]
def pack14:List PacketProof:=[proute 6 13 h98,proute 6 14 h99,proute 6 16 h100,proute 6 17 h101,proute 6 18 h102,proute 6 19 h103,proute 6 20 h104]
def pack15:List PacketProof:=[proute 6 21 h105,proute 7 2 h106,proute 7 4 h107,proute 7 5 h108,proute 7 7 h109,proute 7 8 h110,proute 7 9 h111]
def pack16:List PacketProof:=[proute 7 11 h112,proute 7 12 h113,proute 7 13 h114,proute 7 14 h115,proute 7 16 h116,proute 7 17 h117,proute 7 18 h118]
def pack17:List PacketProof:=[proute 7 19 h119,proute 7 20 h120,proute 7 21 h121,proute 8 2 h122,proute 8 4 h123,proute 8 5 h124,proute 8 7 h125]
def pack18:List PacketProof:=[proute 8 8 h126,proute 8 9 h127,proute 8 11 h128,proute 8 12 h129,proute 8 13 h130,proute 8 14 h131,proute 8 16 h132]
def pack19:List PacketProof:=[proute 8 17 h133,proute 8 18 h134,proute 8 19 h135,proute 8 20 h136,proute 8 21 h137,proute 9 2 h138,proute 9 4 h139]
def pack20:List PacketProof:=[proute 9 5 h140,proute 9 7 h141,proute 9 8 h142,proute 9 9 h143,proute 9 11 h144,proute 9 12 h145,proute 9 13 h146]
def pack21:List PacketProof:=[proute 9 14 h147,proute 9 16 h148,proute 9 17 h149,proute 9 18 h150,proute 9 19 h151,proute 9 20 h152,proute 9 21 h153]
def pack22:List PacketProof:=[proute 10 2 h154,proute 10 4 h155,proute 10 5 h156,proute 10 7 h157,proute 10 8 h158,proute 10 9 h159,proute 10 11 h160]
def pack23:List PacketProof:=[proute 10 12 h161,proute 10 13 h162,proute 10 14 h163,proute 10 16 h164,proute 10 17 h165,proute 10 18 h166,proute 10 19 h167]
def pack24:List PacketProof:=[proute 10 20 h168,proute 10 21 h169,proute 11 7 h170,proute 11 11 h171,proute 11 12 h172,proute 11 16 h173,proute 11 17 h174]
def pack25:List PacketProof:=[proute 11 19 h175,proute 12 7 h176,proute 12 11 h177,proute 12 12 h178,proute 12 16 h179,proute 12 17 h180,proute 12 19 h181]
def pack26:List PacketProof:=[proute 13 7 h182,proute 13 8 h183,proute 13 11 h184,proute 13 12 h185,proute 13 13 h186,proute 13 16 h187,proute 13 17 h188]
def pack27:List PacketProof:=[proute 13 18 h189,proute 13 19 h190,proute 13 20 h191,proute 14 8 h192,proute 14 9 h193,proute 14 11 h194,proute 14 12 h195]
def pack28:List PacketProof:=[proute 14 13 h196,proute 14 14 h197,proute 14 16 h198,proute 14 17 h199,proute 14 18 h200,proute 14 19 h201,proute 14 20 h202]
def pack29:List PacketProof:=[proute 14 21 h203,proute 15 9 h204,proute 15 12 h205,proute 15 13 h206,proute 15 14 h207,proute 15 17 h208,proute 15 18 h209]
def pack30:List PacketProof:=[proute 15 19 h210,proute 15 20 h211,proute 15 21 h212,proute 16 16 h213,proute 16 17 h214,proute 16 19 h215,proute 17 16 h216]
def pack31:List PacketProof:=[proute 17 17 h217,proute 17 19 h218,proute 18 16 h219,proute 18 17 h220,proute 18 19 h221,proute 19 16 h222,proute 19 17 h223]
def pack32:List PacketProof:=[proute 19 19 h224,proute 20 16 h225,proute 20 17 h226,proute 20 18 h227,proute 20 19 h228,proute 20 20 h229,proute 21 16 h230]
def pack33:List PacketProof:=[proute 21 17 h231,proute 21 18 h232,proute 21 20 h233,proute 22 17 h234,proute 22 18 h235,proute 22 19 h236,proute 22 20 h237]
def pack34:List PacketProof:=[proute 22 21 h238,proute 23 17 h239,proute 23 18 h240,proute 23 19 h241,proute 23 20 h242,proute 23 21 h243]
def allPieces : List PacketProof := pack0++pack1++pack2++pack3++pack4++pack5++pack6++pack7++pack8++pack9++pack10++pack11++pack12++pack13++pack14++pack15++pack16++pack17++pack18++pack19++pack20++pack21++pack22++pack23++pack24++pack25++pack26++pack27++pack28++pack29++pack30++pack31++pack32++pack33++pack34
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma pieces_cover : Covers allPieces := by
  intro g; fin_cases g <;> decide +kernel
end Sparse128.Radix
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro V _ G col
  dsimp only
  intro htf hp _ hn _ he _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  apply Sparse128.Radix.exact_H2_of_cover _ Sparse128.Radix.pieces_cover V G col (by omega) htf hp
  omega
