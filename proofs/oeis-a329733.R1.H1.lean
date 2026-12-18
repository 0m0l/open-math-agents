import OMAReductions.R_oeis_a329733_R1
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Every strict record of OEIS A329733 is zero or an odd prime.
This proves the forward direction of Peter Kagey's record conjecture. The prime
endpoint construction is due to Jinyuan Wang (2021). The Boolean zero-count
argument is related to work of Chang et al.; see OEIS A329733. The prime
interval proof follows El Bachraoui's central-binomial factor grouping.
The project statement is by max-otc. -/


namespace OMA.Record329733CubeRecord

private theorem nine_ordered {a b c d e f g h i : Nat}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (ef : e < f) (fg : f < g) (gh : g < h) (hi : h < i) :
    [a,b,c,d,e,f,g,h,i].Nodup ∧ ∀ z∈[a,b,c,d,e,f,g,h,i], a ≤ z ∧ z ≤ i := by
  constructor
  · simp [List.Nodup] <;> omega
  · intro z hz
    simp at hz
    rcases hz with e|e|e|e|e|e|e|e|e <;> omega

private theorem ordered_grid (a b u : Nat) (ap : 0 < a) (up : 0 < u)
    (gap : 2*(a+u) < u*b) :
    ∃ xs : List Nat, xs.Nodup ∧ a*b∈xs ∧ (a+2*u)*(b+2)∈xs ∧
      (∀ z∈xs, a*b ≤ z ∧ z ≤ (a+2*u)*(b+2)) ∧ ∃ w, xs.prod=w^3 := by
  let A:=a+u
  let B:=a+2*u
  let z:=b+1
  let t:=b+2
  have gap₁ : a*t < A*b := by
    dsimp only [A,t]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_two,Nat.two_mul] at gap ⊢; omega
  have gap₂ : A*t < B*b := by
    have bu : B=A+u := by dsimp only [B,A]; omega
    calc A*t = A*b+2*A := by dsimp only [t]; grind +ring
         _ < A*b+u*b := Nat.add_lt_add_left gap _
         _ = B*b := by rw [bu]; exact (Nat.add_mul A u b).symm
  have row (w : Nat) (hw : 0 < w) : w*b < w*z ∧ w*z < w*t :=
    ⟨Nat.mul_lt_mul_of_pos_left (by dsimp only [z]; omega) hw,
     Nat.mul_lt_mul_of_pos_left (by dsimp only [z,t]; omega) hw⟩
  have p := row a ap
  have q := row A (by dsimp only [A]; omega)
  have r := row B (by dsimp only [B]; omega)
  have cert := nine_ordered p.1 p.2 gap₁ q.1 q.2 gap₂ r.1 r.2
  refine ⟨[a*b,a*z,a*t,A*b,A*z,A*t,B*b,B*z,B*t],cert.1,by simp,by simp [B,t],cert.2,
    a*A*B*b*z*t,?_⟩
  simp only [List.prod_cons,List.prod_nil,Nat.mul_one,Nat.pow_succ,Nat.pow_zero]
  ac_rfl

/-- Every composite integer has a cube-product set whose largest element is at most twice its minimum plus eight. -/
theorem composite_grid_all {r s : Nat} (hr : 2 ≤ r) (hrs : r ≤ s) :
    ∃ m  ≤  2*(r*s)+8, ∃ xs : List Nat, xs.Nodup ∧ r*s∈xs ∧ m∈xs ∧
      (∀ z∈xs, r*s ≤ z ∧ z ≤ m) ∧ ∃ w, xs.prod=w^3 := by
  by_cases wide : 2*(r+2) < s
  · have h := ordered_grid r s 1 (by omega) (by decide) (by omega)
    have bound : (r+2)*(s+2)  ≤  2*(r*s)+8 := by
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hr
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ s by omega)
      rw [hj,hk]; simp only [Nat.add_mul,Nat.mul_add,Nat.mul_two,Nat.two_mul] <;> omega
    exact ⟨_,bound,by simpa using h⟩
  by_cases r25 : 25 ≤ r
  · have h := ordered_grid s r 10 (by omega) (by decide) (by omega)
    have bound : (s+20)*(r+2)  ≤  2*(r*s)+8 := by
      have q := Nat.mul_le_mul_right s r25
      rw [Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm s r]; omega
    exact ⟨_,bound,by simpa only [Nat.reduceMul,Nat.mul_comm s r] using h⟩
  let box (a b u v : Nat) : List Nat :=
    [a*b,a*(b+v),a*(b+2*v),(a+u)*b,(a+u)*(b+v),(a+u)*(b+2*v),
     (a+2*u)*b,(a+2*u)*(b+v),(a+2*u)*(b+2*v)]
  let good (a b u v : Nat) : Prop := (a+2*u)*(b+2*v) ≤ 2*(a*b)+8 ∧ (box a b u v).Nodup
  have complete (u v : Nat) (h : good r s u v) :
      ∃ m  ≤  2*(r*s)+8, ∃ xs : List Nat, xs.Nodup ∧ r*s∈xs ∧ m∈xs ∧
        (∀ z∈xs, r*s ≤ z ∧ z ≤ m) ∧ ∃ w, xs.prod=w^3 := by
    refine ⟨_,h.1,_,h.2,by simp [box],by simp [box],?_,
      r*(r+u)*(r+2*u)*s*(s+v)*(s+2*v),?_⟩
    · intro z hz
      simp only [box,List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with e|e|e|e|e|e|e|e|e <;> subst z <;>
        constructor <;> apply Nat.mul_le_mul <;> omega
    · simp only [box,List.prod_cons,List.prod_nil,Nat.mul_one,Nat.pow_succ,Nat.pow_zero]
      ac_rfl
  let misses : List Nat := [4,6,8,9,12,16,18,20,24,25,30,32,36,40,49,64]
  have checked : ∀ a : Fin 25, ∀ b : Fin 53, 2 ≤ a.val → a.val ≤ b.val → b.val ≤ 2*(a.val+2) →
      a.val*b.val∈misses ∨ good a b 1 1 ∨ good a b 1 2 ∨ good a b 1 3 ∨ good a b 2 1 := by
    unfold good box misses
    decide +kernel
  have got := checked ⟨r,by omega⟩ ⟨s,by omega⟩ hr hrs (show s ≤ 2*(r+2) by omega)
  change r*s∈misses ∨ good r s 1 1 ∨ good r s 1 2 ∨ good r s 1 3 ∨ good r s 2 1 at got
  rcases got with small|h|h|h|h
  ·
    simp only [misses,List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h]
    · refine ⟨9,by decide,[4, 6, 8, 9],by decide,by decide,by decide,?_, 12,by decide⟩
      intro z hz; simp at hz; omega
    · refine ⟨18,by decide,[6, 8, 16, 18],by decide,by decide,by decide,?_, 24,by decide⟩
      intro z hz; simp at hz; omega
    · refine ⟨8,by decide,[8],by decide,by decide,by decide,?_, 2,by decide⟩
      intro z hz; simp at hz; omega
    · refine ⟨16,by decide,[9, 12, 16],by decide,by decide,by decide,?_, 12,by decide⟩
      intro z hz; simp at hz; omega
    · refine ⟨18,by decide,[12, 18],by decide,by decide,by decide,?_, 6,by decide⟩
      intro z hz; simp at hz; omega
    · refine ⟨25,by decide,[16, 20, 25],by decide,by decide,by decide,?_, 20,by decide⟩
      intro z hz; simp at hz; omega
    · refine ⟨25,by decide,[18, 20, 24, 25],by decide,by decide,by decide,?_, 60,by decide⟩
      intro z hz; simp at hz; omega
    · refine ⟨36,by decide,[20, 24, 25, 27, 32, 36],by decide,by decide,by decide,?_, 720,by decide⟩
      intro z hz; simp at hz; omega
    · refine ⟨42,by decide,[24, 27, 28, 30, 32, 35, 40, 42],by decide,by decide,by decide,?_, 10080,by decide⟩
      intro z hz; simp at hz; omega
    · refine ⟨36,by decide,[25, 27, 30, 36],by decide,by decide,by decide,?_, 90,by decide⟩
      intro z hz; simp at hz; omega
    · refine ⟨45,by decide,[30, 32, 40, 45],by decide,by decide,by decide,?_, 120,by decide⟩
      intro z hz; simp at hz; omega
    · refine ⟨49,by decide,[32, 35, 40, 45, 48, 49],by decide,by decide,by decide,?_, 1680,by decide⟩
      intro z hz; simp at hz; omega
    · refine ⟨48,by decide,[36, 48],by decide,by decide,by decide,?_, 12,by decide⟩
      intro z hz; simp at hz; omega
    · refine ⟨60,by decide,[40, 45, 49, 54, 56, 60],by decide,by decide,by decide,?_, 2520,by decide⟩
      intro z hz; simp at hz; omega
    · refine ⟨56,by decide,[49, 56],by decide,by decide,by decide,?_, 14,by decide⟩
      intro z hz; simp at hz; omega
    · refine ⟨64,by decide,[64],by decide,by decide,by decide,?_, 4,by decide⟩
      intro z hz; simp at hz; omega
  · exact complete 1 1 h
  · exact complete 1 2 h
  · exact complete 1 3 h
  · exact complete 2 1 h

end OMA.Record329733CubeRecord
namespace OMA.Record329733CubeRecord
open OMA.S_oeis_a329733

private theorem grid_prod_toFinset (xs : List Nat) (nodup : xs.Nodup) : (∏ z ∈ xs.toFinset, z) = xs.prod := by
  induction xs with
  | nil => simp
  | cons z zs ih =>
    have h := List.nodup_cons.mp nodup
    have fresh : z ∉ zs.toFinset := by simpa using h.1
    simp only [List.toFinset_cons,Finset.prod_insert fresh,List.prod_cons,ih h.2]

/-- A composite integer has a cube-product chain ending by twice the integer plus eight. -/
theorem composite_endpoint_all (n : Nat) (big : 2 ≤ n) (comp : ¬n.Prime) : a732 n  ≤  2*n+8 := by
  obtain ⟨r,rd,rp,rlt⟩ := Nat.exists_dvd_of_not_prime2 (by omega) comp
  obtain ⟨s,rs⟩ := rd
  have sp : 2 ≤ s := by
    by_contra! h
    interval_cases s <;> simp_all
  have pass (i j : Nat) (ip : 2 ≤ i) (ij : i ≤ j) (prod : n=i*j) : a732 n  ≤  2*n+8 := by
    obtain ⟨m,cap,xs,du,hx,hm,inside,w,cube⟩ := composite_grid_all ip ij
    have v : validSet n m xs.toFinset := by
      refine ⟨?_,by simpa using hm,?_,⟨w,?_⟩⟩
      · exact List.mem_toFinset.mpr (by simpa only [prod] using hx)
      · intro z hz
        have t := inside z (List.mem_toFinset.mp hz)
        exact ⟨by simpa only [prod] using t.1,t.2⟩
      · rw [grid_prod_toFinset xs du,cube]
    have ub : a732 n  ≤  m := Nat.sInf_le (show m ∈ {z : Nat | ∃ S : Finset Nat, validSet n z S} from ⟨xs.toFinset,v⟩)
    exact ub.trans (by simpa only [prod] using cap)
  by_cases order : r ≤ s
  · exact pass r s (by omega) order rs
  · exact pass s r sp (by omega) (rs.trans (Nat.mul_comm ..))

theorem composite_endpoint (n : Nat) (big : 10000 ≤ n) (comp : ¬n.Prime) : a732 n  ≤  2*n+8 :=
  composite_endpoint_all n (by omega) comp

/-- Both endpoints are compulsory. A valid set is determined by its intersection
with the open interval, including when the endpoints coincide. -/
theorem count_le_open_endpoint (n : Nat) : a n  ≤  2^(a732 n - n - 1) := by
  classical
  let m := a732 n
  let U := (Finset.Ioo n m).powerset
  let F := U.image (fun T => insert n (insert m T))
  have incl : {S : Finset Nat | validSet n (a732 n) S} ⊆ (F : Set (Finset Nat)) := by
    intro S ok
    have hn : n ∈ S := ok.1
    have hm : m ∈ S := ok.2.1
    apply Finset.mem_image.mpr
    refine ⟨(S.erase n).erase m, Finset.mem_powerset.mpr ?_, ?_⟩
    · intro z hz
      simp only [Finset.mem_erase] at hz
      have h : n ≤ z ∧ z ≤ m := ok.2.2.1 z hz.2.2
      exact Finset.mem_Ioo.mpr ⟨by omega,by omega⟩
    · ext z
      by_cases x : z=n
      · subst z; simp [hn]
      by_cases y : z=m
      · subst z; simp [hm]
      · simp [x,y]
  calc a n  ≤  (F : Set (Finset Nat)).ncard := Set.ncard_le_ncard incl (Finset.finite_toSet F)
       _ = F.card := Set.ncard_coe_finset F
       _  ≤  U.card := Finset.card_image_le
       _ = 2^((Finset.Ioo n m).card) := Finset.card_powerset _
       _ = 2^(a732 n - n - 1) := by congr 1 <;> simp only [Nat.card_Ioo,m] <;> omega

/-- Uniform count bound for every composite, including the finite initial range. -/
theorem composite_count_all (n : Nat) (big : 2 ≤ n) (comp : ¬n.Prime) : a n  ≤  2^(n+7) := by
  have e := composite_endpoint_all n big comp
  apply (count_le_open_endpoint n).trans
  apply Nat.pow_le_pow_right (by decide)
  omega

/-- Upper bound for the number of minimal cube-product chains starting at a large composite. -/
theorem composite_count (n : Nat) (big : 10000 ≤ n) (comp : ¬n.Prime) : a n  ≤  2^(n+9) :=
  (composite_count_all n (by omega) comp).trans (Nat.pow_le_pow_right (by decide) (by omega))

end OMA.Record329733CubeRecord

namespace OMA.A329733RecordSplit
open OMA.S_oeis_a329733

/-- The finite comparison, including the two non-record initial positions. -/
def H1 : Prop := ∀ n : Nat, 0 < n → n < 10000 → (¬ n.Prime ∨ n = 2) →
    ∃ k < n, a n  ≤  a k

/-- A quantitative lower bound for the number of optimal cube-product sets at a prime. -/
def H2 : Prop := ∀ p : Nat, p.Prime → 972  ≤  p →
    2^(2*p - 1 - 2*Nat.primeCounting (3*p))  ≤  a p

/-- A prime in a short interval with an explicit bound on the prime-counting function. -/
def H3 : Prop := ∀ n : Nat, 10000  ≤  n → ∃ p < n,
    p.Prime ∧ 972  ≤  p ∧ n+9  ≤  2*p - 1 - 2*Nat.primeCounting (3*p)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a329733_R1.H1 := by
  intro small lower earlier n record
  by_cases zero : n = 0
  · exact Or.inl zero
  by_cases oddPrime : n.Prime ∧ n ≠ 2
  · exact Or.inr oddPrime
  exfalso
  by_cases cut : n < 10000
  · have exceptional : ¬ n.Prime ∨ n = 2 := by
      by_cases hp : n.Prime
      · exact Or.inr (by by_contra hn; exact oddPrime ⟨hp,hn⟩)
      · exact Or.inl hp
    obtain ⟨k,lt,count⟩ := small n (by omega) cut exceptional
    exact (Nat.not_lt_of_ge count) (record k lt)
  · have comp : ¬ n.Prime := fun hp => oddPrime ⟨hp,by omega⟩
    obtain ⟨p,lt,hp,p0,expo⟩ := earlier n (by omega)
    have bounds := (OMA.Record329733CubeRecord.composite_count n (by omega) comp).trans
      ((Nat.pow_le_pow_right (by decide : 0 < 2) expo).trans (lower p hp p0))
    exact (Nat.not_lt_of_ge bounds) (record p lt)
end OMA.A329733RecordSplit



/-!
# Boolean support over the field of three elements

This file proves the Boolean-grid specialization of the Alon–Füredi
support bound by induction on the number of coordinates. Multiplication
by each affine factor raises the multilinear degree by at most one.
Two such factors select one prescribed residue modulo three.

N. Alon and Z. Füredi, *Covering the Cube by Affine Hyperplanes* (1993).
The affine-system count also follows from the finite abelian group
subsequence theorem of Chang, Chen, Qu, Wang and Zhang, arXiv:1101.4492.
-/

namespace OMA.Record329733BooleanSupport

abbrev Mask (n : Nat) := Fin n → Bool
abbrev K := Fin 3

def prepend {n : Nat} (b : Bool) (x : Mask n) : Mask (n+1) := Fin.cases b x

@[simp] theorem prepend_zero {n} (b) (x : Mask n) : prepend b x 0 = b := rfl
@[simp] theorem prepend_succ {n} (b) (x : Mask n) (i : Fin n) :
    prepend b x i.succ = x i := Fin.cases_succ ..

theorem prepend_tail {n} (x : Mask (n+1)) : prepend (x 0) (fun i => x i.succ) = x :=
  funext (Fin.cases rfl (fun _ => by simp))

def allMasks : (n : Nat) → List (Mask n)
  | 0 => [fun i => Fin.elim0 i]
  | n+1 => (allMasks n).map (prepend false) ++ (allMasks n).map (prepend true)

theorem mem_allMasks {n} (x : Mask n) : x ∈ allMasks n := by
  induction n with
  | zero =>
    exact List.mem_singleton.mpr (funext (fun i => Fin.elim0 i))
  | succ n ih =>
    obtain h := prepend_tail x
    cases b : x 0 <;> rw [b] at h <;> rw [← h]
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,ih _,rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih _,rfl⟩)

theorem allMasks_nodup (n) : (allMasks n).Nodup := by
  induction n with
  | zero => simp [allMasks]
  | succ n ih =>
    have inj (b : Bool) : Function.Injective (@prepend n b) := by
      intro a c e
      exact funext (fun i => by simpa using congrFun e i.succ)
    apply List.nodup_append.mpr
    refine ⟨List.Pairwise.map (prepend false) (fun _ _ h e => h (inj false e)) ih,
      List.Pairwise.map (prepend true) (fun _ _ h e => h (inj true e)) ih,?_⟩
    intro x l y r eq
    subst y
    obtain ⟨v,_,e⟩ := List.mem_map.mp l
    obtain ⟨w,_,f⟩ := List.mem_map.mp r
    have bad := congrFun (e.trans f.symm) 0
    simp at bad

noncomputable def cubeCount (n : Nat) (P : Mask n → Prop) : Nat := by
  classical exact ((allMasks n).filter (fun x => decide (P x))).length

theorem count_filter (n) (P : Mask n → Prop) [DecidablePred P] :
    cubeCount n P = ((allMasks n).filter (fun x => decide (P x))).length := by
  unfold cubeCount; congr 2; funext x; by_cases h : P x <;> simp [h]

private theorem count_split (n : Nat) (P : Mask (n+1) → Prop) :
    cubeCount (n+1) P = cubeCount n (fun x => P (prepend false x)) +
      cubeCount n (fun x => P (prepend true x)) := by
  classical
  simp [cubeCount,allMasks,List.filter_map,Function.comp_def]

private theorem count_monotone_or {n} (P Q R : Mask n → Prop)
    (h : ∀ x, R x → P x ∨ Q x) : cubeCount n R ≤ cubeCount n P + cubeCount n Q := by
  classical
  unfold cubeCount
  induction allMasks n with
  | nil => simp
  | cons x xs ih =>
    have imp := h x
    by_cases p : P x <;> by_cases q : Q x <;> by_cases r : R x <;>
      simp [p,q,r] at imp ⊢ <;> omega

private theorem positive_count {n} (P : Mask n → Prop) (x : Mask n) (hx : P x) :
    0 < cubeCount n P := by
  classical
  have mem : x ∈ (allMasks n).filter (fun y => decide (P y)) :=
    List.mem_filter.mpr ⟨mem_allMasks x,by simp [hx]⟩
  exact List.length_pos_of_mem mem

def linear : (n : Nat) → (Fin n → K) → Mask n → K
  | 0,_,_ => 0
  | n+1,a,x => (if x 0 then a 0 else 0) + linear n (fun i => a i.succ) (fun i => x i.succ)

private def lo {n} (f : Mask (n+1) → K) (x : Mask n) := f (prepend false x)
private def hi {n} (f : Mask (n+1) → K) (x : Mask n) := f (prepend true x)
private def df {n} (f : Mask (n+1) → K) (x : Mask n) := hi f x - lo f x

/-- Multilinear degree at most d, in the recursive expansion f(x,b)=f(x,0)+b Df(x). -/
def degreeAtMost : (n d : Nat) → (Mask n → K) → Prop
  | 0,_,_ => True
  | n+1,0,f => degreeAtMost n 0 (lo f) ∧ ∀ x, hi f x = lo f x
  | n+1,d+1,f => degreeAtMost n (d+1) (lo f) ∧ degreeAtMost n d (df f)

private theorem sub_add (a b c d : K) : (a+b)-(c+d)=(a-c)+(b-d) := by decide +revert
private theorem sub_scale (c a b : K) : c*a-c*b=c*(a-b) := by decide +revert
private theorem mul_add (a b c : K) : a*(b+c)=a*b+a*c := by decide +revert
private theorem mul_zero (a : K) : a*0=0 := by decide +revert

private theorem degree_add {n d} (f g : Mask n → K) (hf : degreeAtMost n d f)
    (hg : degreeAtMost n d g) : degreeAtMost n d (fun x => f x + g x) := by
  induction n generalizing d with
  | zero => trivial
  | succ n ih =>
    cases d with
    | zero => exact ⟨ih _ _ hf.1 hg.1,fun x => by change hi f x + hi g x = lo f x + lo g x; rw [hf.2 x,hg.2 x]⟩
    | succ d =>
      refine ⟨ih _ _ hf.1 hg.1,?_⟩
      exact (show df (fun x => f x+g x) = fun x => df f x+df g x from
        funext (fun _ => sub_add ..)) ▸ ih _ _ hf.2 hg.2

private theorem degree_scale {n d} (a : K) (f : Mask n → K) (hf : degreeAtMost n d f) :
    degreeAtMost n d (fun x => a * f x) := by
  induction n generalizing d with
  | zero => trivial
  | succ n ih =>
    cases d with
    | zero => exact ⟨ih _ hf.1,fun x => congrArg (a*·) (hf.2 x)⟩
    | succ d =>
      refine ⟨ih _ hf.1,?_⟩
      exact (show df (fun x => a*f x) = fun x => a*df f x from
        funext (fun _ => sub_scale ..)) ▸ ih _ hf.2

private theorem linear_lo {n} (a : Fin (n+1) → K) (x : Mask n) :
    linear (n+1) a (prepend false x) = linear n (fun i => a i.succ) x := by
  simp [linear]

private theorem linear_hi {n} (a : Fin (n+1) → K) (x : Mask n) :
    linear (n+1) a (prepend true x) = a 0 + linear n (fun i => a i.succ) x := by
  simp [linear]

private theorem scaled_linear (n : Nat) (a : Fin n → K) (s : K) (x : Mask n) :
    linear n (fun i => s*a i) x = s*linear n a x := by
  induction n with
  | zero => exact (mul_zero s).symm
  | succ n ih =>
    simp only [linear,ih,mul_add]
    cases x 0 <;> simp [mul_zero]

private theorem product_step (A B c t u : K) :
    A*(c+(t+u))-B*(c+u)=(A-B)*((c+t)+u)+t*B := by decide +revert

private theorem product_step_zero (B c t u : K) :
    B*(c+(t+u))-B*(c+u)=t*B := by decide +revert

private theorem degree_times_affine {n d} (f : Mask n → K) (hf : degreeAtMost n d f)
    (a : Fin n → K) (c : K) :
    degreeAtMost n (d+1) (fun x => f x * (c + linear n a x)) := by
  induction n generalizing d c with
  | zero => trivial
  | succ n ih =>
    let t := a 0
    let h := fun i : Fin n => a i.succ
    have hz : lo (fun x => f x*(c+linear (n+1) a x)) = fun x => lo f x*(c+linear n h x) :=
      funext (fun x => congrArg (fun u => lo f x*(c+u)) (linear_lo a x))
    cases d with
    | zero =>
      refine ⟨?_,?_⟩
      · rw [hz]; exact ih (lo f) hf.1 h c
      · have der : df (fun x => f x*(c+linear (n+1) a x)) = fun x => t*lo f x := by
          funext x
          change hi f x*(c+linear (n+1) a (prepend true x))-lo f x*(c+linear (n+1) a (prepend false x))=_
          rw [linear_hi,linear_lo,hf.2 x]
          exact product_step_zero ..
        rw [der]
        exact degree_scale t (lo f) hf.1
    | succ d =>
      refine ⟨?_,?_⟩
      · rw [hz]; exact ih (lo f) hf.1 h c
      · have der : df (fun x => f x*(c+linear (n+1) a x)) =
            fun x => (df f x)*((c+t)+linear n h x) + t*lo f x := by
          funext x
          change hi f x*(c+linear (n+1) a (prepend true x))-lo f x*(c+linear (n+1) a (prepend false x))=_
          rw [linear_hi,linear_lo]
          exact product_step ..
        rw [der]
        exact degree_add _ _ (ih (df f) hf.2 h (c+t)) (degree_scale t (lo f) hf.1)

private theorem constant_degree (n : Nat) (v : K) : degreeAtMost n 0 (fun _ => v) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih,fun _ => rfl⟩

private theorem equal_of_sub_zero {a b : K} (h : a-b=0) : a=b := by
  revert h; decide +revert

/-- A nonzero polynomial of Boolean multilinear degree at most d has at
least 2^(n-d) nonzero values on n Boolean coordinates. -/
theorem support_lower_bound {n d} (f : Mask n → K) (degree : degreeAtMost n d f)
    (nz : ∃ x, f x ≠ 0) : 2^(n-d) ≤ cubeCount n (fun x => f x ≠ 0) := by
  induction n generalizing d with
  | zero =>
    obtain ⟨x,hx⟩ := nz
    rw [Nat.zero_sub,Nat.pow_zero]
    have h := positive_count (fun v => f v ≠ 0) x hx
    omega
  | succ n ih =>
    by_cases full : n+1 ≤ d
    · obtain ⟨x,hx⟩ := nz
      rw [Nat.sub_eq_zero_of_le full,Nat.pow_zero]
      exact positive_count (fun v => f v ≠ 0) x hx
    have base : degreeAtMost n d (lo f) := by cases d <;> exact degree.1
    rw [count_split]
    by_cases same : ∀ x, hi f x = lo f x
    · have ground : ∃ x, lo f x ≠ 0 := by
        obtain ⟨v,hv⟩ := nz
        let x := fun i : Fin n => v i.succ
        have eq := congrArg f (prepend_tail v)
        cases b : v 0 <;> rw [b] at eq
        · exact ⟨x,fun h => hv (eq.symm.trans h)⟩
        · exact ⟨x,fun h => hv (eq.symm.trans ((same x).trans h))⟩
      have eq : hi f = lo f := funext same
      change _ ≤ cubeCount n (fun x => lo f x ≠ 0) + cubeCount n (fun x => hi f x ≠ 0)
      rw [eq,show n+1-d=(n-d)+1 by omega,Nat.pow_succ]
      have en := ih (lo f) base ground
      omega
    · cases d with
      | zero => exact (same degree.2).elim
      | succ d =>
        have neq : ∃ x, df f x ≠ 0 := by
          apply Classical.byContradiction
          intro contra
          apply same
          intro x
          exact equal_of_sub_zero (Classical.byContradiction (fun ne => contra ⟨x,ne⟩))
        have bound := ih (df f) degree.2 neq
        have comp := count_monotone_or (fun x => lo f x≠0) (fun x => hi f x≠0)
          (fun x => df f x≠0) (by
            intro x h
            by_cases z : lo f x=0
            · right; intro h₁; apply h; simp [df,z,h₁]
            · exact Or.inl z)
        exact Nat.le_trans (by simpa using bound) comp

private theorem gate (a b : K) :
    ((1-b)+a)*((1-2*b)+2*a) = if a=b then 1 else 0 := by decide +revert

private theorem mul_assoc (a b c : K) : a*b*c=a*(b*c) := by decide +revert

private noncomputable def indicator (m r : Nat) (a : Fin r → Fin m → K) (b : Fin r → K)
    (x : Mask m) : K := by classical exact if ∀ j, linear m (a j) x = b j then 1 else 0

private theorem indicator_degree (m r : Nat) (a : Fin r → Fin m → K) (b : Fin r → K) :
    degreeAtMost m (2*r) (indicator m r a b) := by
  classical
  induction r with
  | zero =>
    have f : indicator m 0 a b = fun _ => 1 := by
      funext x; simp [indicator]
    rw [f,Nat.mul_zero]
    exact constant_degree m 1
  | succ r ih =>
    let f := indicator m r (fun j => a j.succ) (fun j => b j.succ)
    have one := degree_times_affine f (ih _ _) (a 0) (1-b 0)
    have two := degree_times_affine _ one (fun i => 2 * a 0 i) (1-2*b 0)
    have eq : indicator m (r+1) a b =
        fun x => f x*((1-b 0)+linear m (a 0) x)*((1-2*b 0)+linear m (fun i => 2*a 0 i) x) := by
      funext x
      rw [scaled_linear,mul_assoc,gate]
      by_cases tail : ∀ j : Fin r, linear m (a j.succ) x = b j.succ
      · by_cases head : linear m (a 0) x = b 0
        · have all : ∀ j : Fin (r+1), linear m (a j) x = b j := Fin.cases head tail
          simp [f,indicator,all]
        · have notAll : ¬ ∀ j : Fin (r+1), linear m (a j) x = b j := fun h => head (h 0)
          simp [f,indicator,notAll,tail,head]
      · have notAll : ¬ ∀ j : Fin (r+1), linear m (a j) x = b j := fun h => tail (fun j => h j.succ)
        by_cases head : linear m (a 0) x = b 0 <;> simp [f,indicator,notAll,tail,head]
    rw [eq,show 2*(r+1)=2*r+1+1 by omega]
    exact two

/-- A consistent system of r affine linear equations modulo 3 has at least
2^(m-2r) Boolean solutions on m coordinates. -/
theorem affine_system_lower_bound (m r : Nat) (a : Fin r → Fin m → K) (b : Fin r → K)
    (sat : ∃ x : Mask m, ∀ j, linear m (a j) x = b j) :
    2^(m-2*r) ≤ cubeCount m (fun x => ∀ j, linear m (a j) x = b j) := by
  classical
  obtain ⟨x,hx⟩ := sat
  have e : (fun v => indicator m r a b v ≠ 0) = fun v => ∀ j, linear m (a j) v = b j := by
    funext v
    by_cases h : ∀ j, linear m (a j) v = b j <;> simp [indicator,h]
  have h := support_lower_bound _ (indicator_degree m r a b)
    ⟨x,by simp [indicator,hx]⟩
  rwa [e] at h

theorem linear_zero (m : Nat) (a : Fin m → K) : linear m a (fun _ => false)=0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [linear,ih]

/-- The zero mask solves every homogeneous system. -/
theorem zero_system_lower_bound (m r : Nat) (a : Fin r → Fin m → K) :
    2^(m-2*r) ≤ cubeCount m (fun x => ∀ j, linear m (a j) x = 0) :=
  affine_system_lower_bound m r a (fun _ => 0) ⟨fun _ => false,fun j => linear_zero m (a j)⟩

/-- The accepted masks can be transported into a list of distinct integers
without introducing a choice of enumeration. -/
theorem solution_masks (m r : Nat) (a : Fin r → Fin m → K) :
    ∃ xs : List (Mask m), xs.Nodup ∧ 2^(m-2*r) ≤ xs.length ∧
      ∀ x, x ∈ xs ↔ ∀ j, linear m (a j) x = 0 := by
  classical
  let P := fun x => ∀ j, linear m (a j) x=0
  let xs := (allMasks m).filter (fun x => decide (P x))
  refine ⟨xs,(allMasks_nodup m).filter _,?_,?_⟩
  · have h : 2^(m-2*r) ≤ cubeCount m P := zero_system_lower_bound m r a
    rw [count_filter] at h; exact h
  · intro x
    simp [xs,P,mem_allMasks]

end OMA.Record329733BooleanSupport

/-! Cube-product endpoints for OEIS A329732/A329733. The original Finset statement
was formalized by @max-otc. Here a repetition-free list represents its underlying
finite set, leaving the entire arithmetic argument checkable in Lean core. -/
namespace OMA.Record329733CubePrime

def Atomic (p : Nat) : Prop := 1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

private theorem coprime_of_not_dvd {p n : Nat} (hp : Atomic p) (hn : ¬p ∣ n) :
    p.Coprime n := by
  rcases hp.2 (p.gcd n) (Nat.gcd_dvd_left ..) with h|h
  · exact h
  · exact False.elim (hn (h ▸ Nat.gcd_dvd_right p n))

theorem atomic_dvd_mul {p a b : Nat} (hp : Atomic p) (h : p ∣ a*b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · exact Or.inr ((coprime_of_not_dvd hp ha).dvd_of_dvd_mul_left h)

private theorem atomic_dvd_cube {p a : Nat} (hp : Atomic p) (h : p ∣ a^3) : p ∣ a := by
  simp [Nat.pow_succ] at h
  rcases atomic_dvd_mul hp h with h|h
  · exact (atomic_dvd_mul hp h).elim id id
  · exact h

/-- There is a multiple of 36 that is 36 times a cube in the open interval. -/
theorem cube_seed_exists (p : Nat) (hp : 972 ≤ p) :
    ∃ u : Nat, 3 ≤ u ∧ p < 36*u^3 ∧ 36*u^3 < 3*p := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hp
  induction k with
  | zero => exact ⟨4, by decide, by decide, by decide⟩
  | succ k ih =>
    obtain ⟨u,hu,hlo,hhi⟩ := ih (by omega)
    by_cases h : 972+(k+1) < 36*u^3
    · exact ⟨u,hu,h,by omega⟩
    · have he : 972+(k+1) = 36*u^3 := by omega
      refine ⟨u+1,by omega,?_,?_⟩
      all_goals
        rw [he]
        obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hu
        simp [Nat.pow_succ,Nat.add_mul,Nat.mul_add]
        omega

theorem only_multiples {p x : Nat} (hp : 0 < p) (lo : p ≤ x) (hi : x < 3*p)
    (hd : p ∣ x) : x = p ∨ x = 2*p := by
  obtain ⟨k,rfl⟩ := hd
  have hk : k < 3 := by
    apply Nat.lt_of_mul_lt_mul_left (a := p)
    simpa [Nat.mul_comm] using hi
  have hn : k ≠ 0 := by intro e; simp [e] at lo; omega
  rcases (show k=1 ∨ k=2 by omega) with e|e <;> simp [e,Nat.mul_comm]

private theorem not_dvd_prod {p : Nat} (hp : Atomic p) {S : List Nat}
    (h : ∀ x ∈ S, ¬p ∣ x) : ¬ p ∣ S.prod := by
  induction S with
  | nil => intro e; have := Nat.dvd_one.mp e; have := hp.1; omega
  | cons x xs ih =>
    intro e
    rcases atomic_dvd_mul hp e with hx|hr
    · exact h x (by simp) hx
    · exact ih (fun y hy => h y (by simp [hy])) hr

private theorem prod_erase (S : List Nat) (x : Nat) (hx : x ∈ S) :
    S.prod = x*(S.erase x).prod := by
  induction S with
  | nil => simp at hx
  | cons y ys ih =>
    by_cases e : y=x
    · simp [e]
    · simp [List.erase_cons_tail, e,
        ih (by simpa [Ne.symm e] using hx), Nat.mul_left_comm]

def Valid (p m : Nat) (S : List Nat) : Prop :=
  S.Nodup ∧ p ∈ S ∧ m ∈ S ∧ (∀ x ∈ S, p ≤ x ∧ x ≤ m) ∧ ∃ c : Nat, S.prod = c^3

theorem prime_endpoint_lower {p m : Nat} (hp : Atomic p) (p5 : 5 ≤ p)
    {S : List Nat} (h : Valid p m S) : 3*p ≤ m := by
  obtain ⟨hn,hpS,_,hi,c,hc⟩ := h
  apply Classical.byContradiction
  intro hm
  have hlt : m < 3*p := by omega
  let T := S.erase p
  have ht : ∀ x ∈ T, x ∈ S ∧ x ≠ p := by
    intro x hx
    exact ⟨List.mem_of_mem_erase hx, fun e => (hn.not_mem_erase (a := p)) (by simpa only [e] using hx : p ∈ T)⟩
  have he : c^3 = p*T.prod := hc.symm.trans (prod_erase S p hpS)
  have hpc : p ∣ c := atomic_dvd_cube hp (he ▸ Nat.dvd_mul_right p _)
  obtain ⟨d,rfl⟩ := hpc
  have htprod : T.prod = p*(p*d^3) := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < p)
    rw [←he]
    grind +ring
  by_cases h2 : 2*p ∈ T
  · let U := T.erase (2*p)
    have hu : ∀ x ∈ U, ¬p ∣ x := by
      intro x hx hd
      have hxt := List.mem_of_mem_erase hx
      have hxs := (ht x hxt).1
      rcases only_multiples (by omega) (hi x hxs).1 (by have := (hi x hxs).2;omega) hd with e|e
      · exact (ht x hxt).2 e
      · exact ((hn.erase p).not_mem_erase (a := 2*p)) (by simpa only [e] using hx : 2*p ∈ U)
    have hU : 2*U.prod = p*d^3 := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < p)
      calc
        p*(2*U.prod) = (2*p)*U.prod := by grind +ring
        _ = T.prod := (prod_erase T (2*p) h2).symm
        _ = _ := htprod
    rcases atomic_dvd_mul hp (hU ▸ Nat.dvd_mul_right p _) with h|h
    · have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
    · exact not_dvd_prod hp hu h
  · have htfree : ∀ x ∈ T, ¬p ∣ x := by
      intro x hx hd
      have hxs := (ht x hx).1
      rcases only_multiples (by omega) (hi x hxs).1 (by have := (hi x hxs).2;omega) hd with e|e
      · exact (ht x hx).2 e
      · exact h2 (e ▸ hx)
    exact not_dvd_prod hp htfree (htprod ▸ Nat.dvd_mul_right p _)

theorem prime_seed {p : Nat} (hp : Atomic p) (p0 : 972 ≤ p) :
    ∃ u : Nat, p < 36*u^3 ∧ 36*u^3 < 3*p ∧ 36*u^3 ≠ 2*p ∧
      Valid p (3*p) [p, 2*p, 3*p, 36*u^3] := by
  obtain ⟨u,_,lo,hi⟩ := cube_seed_exists p p0
  have hne : 36*u^3 ≠ 2*p := by
    intro e
    have h : p=18*u^3 := by omega
    rcases hp.2 3 (show 3 ∣ p from ⟨6*u^3,by omega⟩) with hh|hh <;> omega
  refine ⟨u,lo,hi,hne,?_,by simp,by simp,?_,6*p*u,?_⟩
  · simp; omega
  · intro x hx
    simp at hx
    rcases hx with rfl|rfl|rfl|rfl <;> omega
  · simp; grind +ring

theorem prime_endpoint_exact {p : Nat} (hp : Atomic p) (p0 : 972 ≤ p) :
    (∃ S, Valid p (3*p) S) ∧ ∀ m S, Valid p m S → 3*p ≤ m := by
  obtain ⟨u,_,_,_,h⟩ := prime_seed hp p0
  exact ⟨⟨_,h⟩, fun _ _ h => prime_endpoint_lower hp (by omega) h⟩

end OMA.Record329733CubePrime

namespace OMA.Record329733CubePrime

private theorem atomic_factor (n : Nat) (h : 1 < n) : ∃ p, Atomic p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : Atomic n
    · exact ⟨n,hp,Nat.dvd_refl n⟩
    · have hd : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        apply Classical.byContradiction
        intro hn
        apply hp
        refine ⟨h,fun d hd => ?_⟩
        by_cases e : d=1
        · exact Or.inl e
        · exact Or.inr (Classical.byContradiction (fun f => hn ⟨d,hd,e,f⟩))
      obtain ⟨d,hd,d1,dn⟩ := hd
      have le := Nat.le_of_dvd (by omega : 0 < n) hd
      have dz : d ≠ 0 := by intro e; simp [e] at hd; omega
      obtain ⟨p,hp,hpd⟩ := ih d (by omega) (by omega)
      exact ⟨p,hp,Nat.dvd_trans hpd hd⟩

private theorem factor_exists (n : Nat) (hn : 0 < n) :
    ∃ l : List Nat, l.prod=n ∧ ∀ q ∈ l, Atomic q := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n=1
    · exact ⟨[],by simp [h],by simp⟩
    · obtain ⟨q,hq,k,hk⟩ := atomic_factor n (by omega)
      have hpos : 0 < k := by by_cases e : k=0 <;> simp_all <;> omega
      have hlt : k < n := by
        rw [hk]
        have he := Nat.mul_lt_mul_of_pos_right hq.1 hpos
        simpa using he
      obtain ⟨l,hl,h⟩ := ih k hlt hpos
      exact ⟨q::l,by simp [hl,hk],by simpa using And.intro hq h⟩

noncomputable def factors (n : Nat) : List Nat :=
  if h : 0 < n then Classical.choose (factor_exists n h) else []

theorem factors_prod {n : Nat} (h : 0 < n) : (factors n).prod = n := by
  simpa [factors,h] using (Classical.choose_spec (factor_exists n h)).1

theorem factors_prime {n q : Nat} (h : 0 < n) (hq : q ∈ factors n) : Atomic q := by
  have hq' : q ∈ Classical.choose (factor_exists n h) := by simpa [factors,h] using hq
  exact (Classical.choose_spec (factor_exists n h)).2 q hq'

theorem dvd_prod_of_mem {q : Nat} {l : List Nat} (h : q ∈ l) : q ∣ l.prod := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih h) (Nat.dvd_mul_left _ _)

theorem factors_dvd {n q : Nat} (h : 0 < n) (hq : q ∈ factors n) : q ∣ n :=
  factors_prod h ▸ dvd_prod_of_mem hq

private theorem erase_factor_prod (q : Nat) (l : List Nat) :
    l.prod = q^(l.count q)*(l.filter (· != q)).prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases e : x=q
    · simp [e, Nat.pow_succ, ih, Nat.mul_comm, Nat.mul_assoc]
    · simp [e, ih, Nat.mul_left_comm]

/-- The prime-count rows suffice for cubeness. The proof groups repeated entries
of any list, so it also applies to a concatenation of column factorizations. -/
theorem cube_of_triple_counts (l : List Nat) (h : ∀ q ∈ l, 3 ∣ l.count q) :
    ∃ c : Nat, l.prod=c^3 := by
  match l with
  | [] => exact ⟨1,by decide⟩
  | q::s =>
    let t := (q::s).filter (· != q)
    have len : t.length < (q::s).length := by
      simp [t]; have := List.length_filter_le (fun n => n != q) s; omega
    have hcounts : ∀ v ∈ t, 3 ∣ t.count v := by
      intro v hv
      obtain ⟨hs, hne⟩ := List.mem_filter.mp hv
      have he := h v hs
      have hneq : v ≠ q := by simpa using hne
      simpa [t, List.count_filter, hne, hneq, Ne.symm hneq] using he
    obtain ⟨d,hd⟩ := cube_of_triple_counts t hcounts
    obtain ⟨k,hk⟩ := h q (by simp)
    refine ⟨q^k*d,?_⟩
    rw [erase_factor_prod q, hk, show 3*k=k*3 by omega, Nat.pow_mul, show ((q::s).filter (· != q)).prod=d^3 from hd]
    grind +ring
termination_by l.length
decreasing_by exact len

theorem cube_of_factor_counts (s : List Nat) (pos : ∀ n ∈ s, 0 < n)
    (h : ∀ q ∈ s.flatMap factors, 3 ∣ (s.flatMap factors).count q) : ∃ c : Nat, s.prod=c^3 := by
  have pr : (s.flatMap factors).prod=s.prod := by
    clear h
    induction s with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.prod_append, List.prod_cons]
      rw [factors_prod (pos x (by simp)), ih (fun y hy => pos y (by simp [hy]))]
  simpa [pr] using cube_of_triple_counts _ h

end OMA.Record329733CubePrime

namespace OMA.Record329733CubePrime

def interior (p : Nat) := List.range' (p+1) (2*p-1)

def columns (p z : Nat) := ((interior p).erase (2*p)).erase z

noncomputable def primes (n : Nat) : List Nat := by
  classical exact (List.range (n+1)).filter (fun q => decide (Atomic q))

noncomputable def piN (n : Nat) := (primes n).length

noncomputable def rows (p : Nat) := (primes (3*p)).erase p

private theorem interior_mem {p x : Nat} (hp : 0 < p) : x ∈ interior p ↔ p < x ∧ x < 3*p := by
  simp only [interior, List.mem_range', Nat.one_mul]
  constructor
  · rintro ⟨i,hi,rfl⟩; omega
  · intro h; exact ⟨x-(p+1),by omega,by omega⟩

theorem columns_nodup (p z : Nat) : (columns p z).Nodup :=
  ((List.nodup_range' (s := p+1) (n := 2*p-1)).erase (2*p)).erase z

theorem columns_mem {p z x : Nat} (hp : 0 < p) :
    x ∈ columns p z ↔ p < x ∧ x < 3*p ∧ x≠2*p ∧ x≠z := by
  have hi : (interior p).Nodup := List.nodup_range'
  constructor
  · intro h
    have hx := List.mem_of_mem_erase h
    have ht := (interior_mem hp).mp (List.mem_of_mem_erase hx)
    exact ⟨ht.1,ht.2,fun e => hi.not_mem_erase (by simpa only [e] using hx : 2*p ∈ (interior p).erase (2*p)),
      fun e => (hi.erase (2*p)).not_mem_erase (by simpa only [e] using h : z ∈ columns p z)⟩
  · rintro ⟨lo,hi,h2,hz⟩
    exact (List.mem_erase_of_ne hz).mpr ((List.mem_erase_of_ne h2).mpr ((interior_mem hp).mpr ⟨lo,hi⟩))

theorem columns_length {p z : Nat} (lo : p < z) (hi : z < 3*p) (hne : z≠2*p) :
    (columns p z).length=2*p-3 := by
  have hp : 0 < p := by omega
  have h2 := (interior_mem (x := 2*p) hp).mpr ⟨by omega,by omega⟩
  have hz := (List.mem_erase_of_ne hne).mpr ((interior_mem hp).mpr ⟨lo,hi⟩)
  unfold columns
  rw [List.length_erase_of_mem hz,List.length_erase_of_mem h2]
  simp only [interior,List.length_range']
  omega

theorem primes_mem {n q : Nat} : q ∈ primes n ↔ Atomic q ∧ q ≤ n := by
  classical simp only [primes,List.mem_filter,List.mem_range,decide_eq_true_eq]; grind

theorem rows_length {p : Nat} (hp : Atomic p) : (rows p).length+1=piN (3*p) := by
  have h := (primes_mem (n := 3*p) (q := p)).mpr ⟨hp,by omega⟩
  have pos := List.length_pos_of_mem h
  simp [rows,List.length_erase_of_mem h,piN]; omega

theorem rows_cover_factors {p z x q : Nat} (hp : 0 < p)
    (hx : x ∈ columns p z) (hq : q ∈ factors x) : q ∈ rows p := by
  obtain ⟨lo,hi,h2,_⟩ := (columns_mem hp).mp hx
  have pos : 0 < x := by omega
  have hd := factors_dvd pos hq
  have hl := Nat.le_of_dvd pos hd
  have hne : q≠p := by
    intro e; subst q
    rcases only_multiples hp (by omega) hi hd with he|he <;> omega
  exact (List.mem_erase_of_ne hne).mpr (primes_mem.mpr ⟨factors_prime pos hq,by omega⟩)

end OMA.Record329733CubePrime

namespace OMA.Record329733CubePrime

open OMA.Record329733BooleanSupport

def select : (v : List Nat) → Mask v.length → List Nat
  | [], _ => []
  | a::v, x =>
    let t := select v (fun i => x i.succ)
    if x 0 then a::t else t

theorem select_sublist (v : List Nat) (x : Mask v.length) : (select v x).Sublist v := by
  induction v with
  | nil => exact .slnil
  | cons a v ih =>
    simp only [select]
    split
    · exact (ih _).cons_cons a
    · exact (ih _).cons a

theorem selected_at (v : List Nat) (h : v.Nodup) (x : Mask v.length) (i : Fin v.length) :
    v[i] ∈ select v x ↔ x i = true := by
  induction v with
  | nil => exact Fin.elim0 i
  | cons a v ih =>
    obtain ⟨ha,hv⟩ := List.nodup_cons.mp h
    refine Fin.cases ?_ (fun j => ?_) i
    · have notMem : a ∉ select v (fun j => x j.succ) := fun e => ha ((select_sublist ..).subset e)
      cases e : x 0 <;> simp [select,e,notMem]
    · have ne : v[j] ≠ a := fun e => ha (e ▸ List.getElem_mem (l := v) j.isLt)
      have hrec := ih hv (fun i => x i.succ) j
      change v[j] ∈ (if x 0 then a::select v (fun i => x i.succ) else select v (fun i => x i.succ)) ↔ _
      cases e : x 0
      · exact hrec
      · change v[j] ∈ a::select v (fun i => x i.succ) ↔ _
        rw [List.mem_cons]
        exact ⟨fun h => hrec.mp (h.resolve_left ne), fun h => Or.inr (hrec.mpr h)⟩

noncomputable def coefficient (v : List Nat) (q : Nat) (i : Fin v.length) : Fin 3 :=
  Fin.ofNat 3 ((factors v[i]).count q)

theorem linear_counts (v : List Nat) (q : Nat) (x : Mask v.length) :
    linear v.length (coefficient v q) x =
      Fin.ofNat 3 (((select v x).flatMap factors).count q) := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    change (if x 0 then coefficient (a::v) q 0 else 0) +
      linear v.length (coefficient v q) (fun i => x i.succ) = _
    rw [ih]
    cases e : x 0
    · simp [e,select,Fin.add_def,Fin.ofNat]
    · simp only [e, if_true,select,List.flatMap_cons,List.count_append]
      apply Fin.ext
      simp [Fin.add_def,coefficient,Fin.ofNat,Nat.add_mod]

noncomputable def matrix (r v : List Nat) (j : Fin r.length) : Fin v.length → Fin 3 :=
  coefficient v r[j]

theorem solution_gives_cube {r v : List Nat} (hpos : ∀ n ∈ v, 0 < n)
    (hcover : ∀ n ∈ v, ∀ q ∈ factors n, q ∈ r) {x : Mask v.length}
    (h : ∀ j, linear v.length (matrix r v j) x = 0) : ∃ c : Nat, (select v x).prod=c^3 := by
  apply cube_of_factor_counts _ (fun n hn => hpos n ((select_sublist ..).subset hn))
  intro q hq
  obtain ⟨n,hn,hqn⟩ := List.mem_flatMap.mp hq
  obtain ⟨j,hj,he⟩ := List.getElem_of_mem (hcover n ((select_sublist ..).subset hn) q hqn)
  have hz := h ⟨j,hj⟩
  change linear v.length (coefficient v r[j]) x=0 at hz
  rw [he,linear_counts] at hz
  exact Nat.dvd_of_mod_eq_zero (congrArg Fin.val hz)

theorem seed_extend {p m : Nat} {base v : List Nat} (hv : v.Nodup)
    (hdis : ∀ a ∈ base, ∀ b ∈ v, a≠b) (hrange : ∀ b ∈ v, p ≤ b ∧ b ≤ m)
    (hbase : Valid p m base) (x : Mask v.length) (hc : ∃ c : Nat, (select v x).prod=c^3) :
    Valid p m (base ++ select v x) := by
  obtain ⟨hn,hl,hu,hr,b,hb⟩ := hbase
  obtain ⟨c,hc⟩ := hc
  have ss := select_sublist v x
  refine ⟨List.nodup_append.mpr ⟨hn,hv.sublist ss,fun a ha b hb => hdis a ha b (ss.subset hb)⟩,
    List.mem_append_left _ hl,List.mem_append_left _ hu,?_,b*c,?_⟩
  · intro t ht
    rcases List.mem_append.mp ht with ha|ha
    · exact hr t ha
    · exact hrange t (ss.subset ha)
  · rw [List.prod_append,hb,hc]; grind +ring

/-- Equal underlying sets force the identical choice of optional coordinates. -/
theorem selected_inj {v base : List Nat} (hv : v.Nodup) (hd : ∀ a ∈ base, ∀ b ∈ v, a≠b)
    {x y : Mask v.length} (h : ∀ z, z ∈ base++select v x ↔ z ∈ base++select v y) : x=y := by
  funext i
  have hn : v[i] ∉ base := fun e => hd _ e _ (List.getElem_mem i.isLt) rfl
  have hi := h v[i]
  simp only [List.mem_append, hn, false_or, selected_at v hv] at hi
  cases ex : x i <;> cases ey : y i <;> simp_all

end OMA.Record329733CubePrime

/-! A lower bound on A329733 at primes. Every member of the constructed family
is an actual cube-product list at the least admissible endpoint, and any two
different positions in the family define different finite sets. The prime
count piN includes all primes at most its argument.

The finite mod-3 support bound is supplied by OMA.Record329733BooleanSupport. -/
namespace OMA.Record329733CubePrime

open OMA.Record329733BooleanSupport

theorem prime_family {p : Nat} (hp : Atomic p) (p0 : 972 ≤ p) :
    ∃ family : List (List Nat),
      2^(2*p-1-2*piN (3*p)) ≤ family.length ∧
      (∀ S ∈ family, Valid p (3*p) S) ∧
      family.Pairwise (fun S T => ¬∀ n, n ∈ S ↔ n ∈ T) := by
  obtain ⟨u,lo,hi,ne,hseed⟩ := prime_seed hp p0
  let z := 36*u^3
  let v := columns p z
  let r := rows p
  let seed := [p,2*p,3*p,z]
  have vnd : v.Nodup := columns_nodup p z
  have pos : 0 < p := by omega
  have bounds : ∀ b ∈ v, p ≤ b ∧ b ≤ 3*p := by
    intro b hb
    obtain ⟨lo,hi,_⟩ := (columns_mem pos).mp hb
    omega
  have dj : ∀ a ∈ seed, ∀ b ∈ v, a ≠ b := by
    intro a ha b hb
    obtain ⟨hl,hu,hb2,hbz⟩ := (columns_mem pos).mp hb
    simp [seed] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> omega
  have hcover : ∀ n ∈ v, ∀ q ∈ factors n, q ∈ r := fun _ hn _ hq => rows_cover_factors pos hn hq
  obtain ⟨xs,nd,count,solve⟩ := solution_masks _ _ (matrix r v)
  let make (x : Mask v.length) := seed++select v x
  refine ⟨xs.map make,?_,?_,?_⟩
  · have hv : v.length=2*p-3 := columns_length lo hi ne
    have hr : r.length+1=piN (3*p) := rows_length hp
    have exponent : v.length-2*r.length=2*p-1-2*piN (3*p) := by omega
    simpa [exponent] using count
  · intro S hS
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hS
    exact seed_extend vnd dj bounds hseed x (solution_gives_cube
      (fun n hn => by have := (bounds n hn).1;omega) hcover ((solve x).mp hx))
  · exact List.Pairwise.map make (fun _ _ hne equiv => hne (selected_inj vnd dj equiv)) nd

end OMA.Record329733CubePrime



/- For the finite record comparisons a factorization may use any list of row
labels whose product is the column; the labels need not be distinct or prime. -/
namespace OMA.Record329733CubePrime
open OMA.Record329733BooleanSupport

private def lookupCoeff (fac : Nat → List Nat) (v : List Nat) (q : Nat)
    (i : Fin v.length) : Fin 3 := Fin.ofNat 3 ((fac v[i]).count q)

private theorem count_lookup (fac : Nat → List Nat) (v : List Nat) (q : Nat) (x : Mask v.length) :
    linear v.length (lookupCoeff fac v q) x =
      Fin.ofNat 3 (((select v x).flatMap fac).count q) := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    change (if x 0 then lookupCoeff fac (a::v) q 0 else 0) +
      linear v.length (lookupCoeff fac v q) (fun i => x i.succ) = _
    rw [ih]
    cases e : x 0
    · simp [e,select,Fin.add_def,Fin.ofNat]
    · simp only [e,if_true,select,List.flatMap_cons,List.count_append]
      apply Fin.ext
      simp [Fin.add_def,lookupCoeff,Fin.ofNat,Nat.add_mod]

private theorem factor_product (fac : Nat → List Nat) (xs : List Nat)
    (cert : ∀ x ∈ xs, (fac x).prod = x) : (xs.flatMap fac).prod = xs.prod := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.prod_append,List.prod_cons]
    rw [cert x (by simp),ih (fun y hy => cert y (by simp [hy]))]

/-- Each selected coordinate has a certified factorization over a row list.
Kernel certification of the numerical data need not involve prime counting. -/
theorem family_from_factorizations {p m : Nat} (base cols rows : List Nat)
    (fac : Nat → List Nat) (vbase : Valid p m base) (distinct : cols.Nodup)
    (disjoint : ∀ a ∈ base, ∀ b ∈ cols, a ≠ b)
    (range : ∀ b ∈ cols, p ≤ b ∧ b ≤ m)
    (product : ∀ x ∈ cols, (fac x).prod = x)
    (labels : ∀ x ∈ cols, ∀ q ∈ fac x, q ∈ rows) :
    ∃ family : List (List Nat), 2^(cols.length - 2*rows.length) ≤ family.length ∧
      (∀ S ∈ family, Valid p m S) ∧
      family.Pairwise (fun S T => ¬∀ n, n ∈ S ↔ n ∈ T) := by
  let table (j : Fin rows.length) := lookupCoeff fac cols rows[j]
  obtain ⟨xs,nd,ct,solve⟩ := solution_masks _ _ table
  let make (x : Mask cols.length) := base ++ select cols x
  refine ⟨xs.map make,by simpa using ct,?_,?_⟩
  · intro S hS
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hS
    apply seed_extend distinct disjoint range vbase
    have sub := (select_sublist cols x).subset
    have all : ∀ q ∈ (select cols x).flatMap fac, 3 ∣ ((select cols x).flatMap fac).count q := by
      intro q hq
      obtain ⟨n,hn,inside⟩ := List.mem_flatMap.mp hq
      obtain ⟨j,hj,eq⟩ := List.getElem_of_mem (labels _ (sub hn) _ inside)
      have hz := (solve x).mp hx ⟨j,hj⟩
      change linear cols.length (lookupCoeff fac cols rows[j]) x = 0 at hz
      rw [eq,count_lookup] at hz
      exact Nat.dvd_of_mod_eq_zero (congrArg Fin.val hz)
    simpa only [factor_product fac _ (fun n hn => product n (sub hn))]
      using cube_of_triple_counts ((select cols x).flatMap fac) all
  · exact List.Pairwise.map make (fun _ _ ne equiv => ne (selected_inj distinct disjoint equiv)) nd

end OMA.Record329733CubePrime

namespace OMA.Record329733CubePrime
/-- Interpret a compressed list of factor labels; every decoded label belongs
to the declared alphabet, including the chosen fallback. -/
theorem decode_factor_mem (rows : Array Nat) (fallback : Nat) (hf : fallback ∈ rows.toList)
    (indices : List Nat) (q : Nat) (hq : q ∈ indices.map (fun i => rows.getD i fallback)) :
    q ∈ rows.toList := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
  unfold Array.getD
  split
  next h => exact Array.mem_toList_iff.mpr (Array.getElem_mem h)
  next => exact hf
end OMA.Record329733CubePrime

namespace OMA.Record329733CubePrime
def increasingFrom (lo : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => decide (lo < x) && increasingFrom x xs

theorem increasing_spec (xs : List Nat) (lo : Nat) (h : increasingFrom lo xs = true) :
    xs.Nodup ∧ ∀ x ∈ xs, lo < x := by
  induction xs generalizing lo with
  | nil => simp
  | cons x xs ih =>
    have hh : lo < x ∧ increasingFrom x xs = true := by simpa [increasingFrom] using h
    have sorted := ih x hh.2
    refine ⟨List.nodup_cons.mpr ⟨fun mem => (Nat.lt_irrefl x) (sorted.2 x mem), sorted.1⟩, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hh.1
    · exact Nat.lt_trans hh.1 (sorted.2 y hy)

/-- The certificate supplies factorizations in increasing product order.
Reading each row once avoids random lookups indexed by the numerical column. -/
theorem family_from_products {p m : Nat} (base : List Nat) (rows : Array Nat)
    (raw : List (List Nat)) (fallback : Nat) (hf : fallback ∈ rows.toList)
    (decode := fun is : List Nat => is.map (fun j => rows.getD j fallback))
    (cols := raw.map (fun is => (decode is).prod))
    (hdecode : ∀ is, decode is = is.map (fun j => rows.getD j fallback))
    (hcols : cols = raw.map (fun is => (decode is).prod))
    (vbase : Valid p m base) (sorted : increasingFrom p cols = true)
    (upper : ∀ x ∈ cols, x ≤ m) (dj : ∀ a ∈ base, ∀ b ∈ cols, a ≠ b) :
    ∃ family : List (List Nat), 2^(cols.length - 2*rows.size) ≤ family.length ∧
      (∀ S ∈ family, Valid p m S) ∧
      family.Pairwise (fun S T => ¬∀ n, n ∈ S ↔ n ∈ T) := by
  classical
  have has (x : Nat) (hx : x ∈ cols) :
      ∃ f : List Nat, f.prod = x ∧ ∀ q ∈ f, q ∈ rows.toList := by
    rw [hcols] at hx
    obtain ⟨is, _, prod⟩ := List.mem_map.mp hx
    exact ⟨decode is, prod, fun q hq => decode_factor_mem rows fallback hf is q (hdecode is ▸ hq)⟩
  let fac (x : Nat) : List Nat := if h : x ∈ cols then (has x h).choose else []
  have cert (x : Nat) (hx : x ∈ cols) : (fac x).prod = x ∧ ∀ q ∈ fac x, q ∈ rows.toList := by
    simpa only [fac,dif_pos hx] using (has x hx).choose_spec
  have order := increasing_spec cols p sorted
  simpa using family_from_factorizations base cols rows.toList fac vbase order.1 dj
    (fun x hx => ⟨Nat.le_of_lt (order.2 x hx),upper x hx⟩)
    (fun x hx => (cert x hx).1) (fun x hx => (cert x hx).2)
end OMA.Record329733CubePrime

namespace OMA.Record329733CubePrime
theorem atomic_of_small_divisors {p : Nat} (pos : 1 < p)
    (test : ∀ i : Fin p, i.val ∣ p → i.val = 1) : Atomic p := by
  refine ⟨pos,fun d hd => ?_⟩
  by_cases lt : d < p
  · exact Or.inl (test ⟨d,lt⟩ hd)
  · exact Or.inr (Nat.le_antisymm (Nat.le_of_dvd (by omega) hd) (by omega))
end OMA.Record329733CubePrime

namespace OMA.Record329733CubePrime
inductive FactorTree where
  | leaf (factor : Nat)
  | branch (even odd : FactorTree)
  deriving Inhabited

def FactorTree.read : FactorTree → Nat → Nat
  | .leaf x, _ => x
  | .branch l r, n => if n%2=0 then l.read (n/2) else r.read (n/2)

end OMA.Record329733CubePrime

namespace OMA.Record329733CubePrime.Numerical

/-- The increasing prime labels through 22587, in 15-bit fields. Each leaf holds 32 labels. -/
def primeData : FactorTree := (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 0x10601fc038806d00d6019c032806100b2014c0278049008e010c01e803b006a00bc0158029004a007c00e801700260044006800b000e00140018002) (.leaf 0x8dbf1b56369c6cf8d931b1e358c6a98d3b1a36345c6818cff19ee33cc65d8c8b190e31ec6398c67189e312c6138c13180e300c5f78beb17be2f1c5d9)) (.leaf 0x41f683bd076a0e741c68315061a0b9416282ad050a08940fa81dd034a06540c6817d028a04d408e80cd016a029404e807500da0113ffe7fccff59fe7)) (.branch (.leaf 0x1ea63d3c7a68f471e863cc47948f251e2e3c347858f071df23bbc7768edb1daa3b447618eb91d6e3ac474d8e951d1e3a1c73e8e751ce239ac72e8e59) (.leaf 0x66f2cdcd9b5b36766becd6d9a3b341666accbd995b325660ecbe5979b2ed65d2cb45967b2cb6592cadd959b2ad654eca7d94cb28d64f6c9dd93ab26f))) (.branch (.branch (.branch (.leaf 0xeaa1d443a7874b0e8a1cdc393871f0e261c2437e86fb0dee1bc436f86d90da61b3436286bb0d721ab435186a10d3a1a14341867f0cf2199432d8655) (.leaf 0xa217441e87dd0efa1db438e86ad0c9a16f428684fd093a10741de838d053a08f411681fd035a053407680dd0039fff3ff67edcfd99f9f3eee7dbcfaf)) (.leaf 0x5426a8054f9a9ed53d2a78d4eba9d55386a6fd4d5a9a75342a66d4c7a9875306a5d54b7a96952caa5754a3a93f5246a485488a9055206a3dd476a8df)) (.branch (.leaf 0x2fea5fccbf497e12faa5f2cbe497bf2f725eccbd2979f2f365e54bc6977b2eee5d8cbae97412e665c9cb91970f2e125be4b7b96ed2dd65b94b7096db) (.leaf 0x7a36f465e86bd0379eef3c5e6fbcdd79a2f31de5fbcb5794ef25de44bc8578e2f1ade32bc5b78a6f13de21bc357852f07de0bbc11781af005dffbbf5)))) (.branch (.branch (.branch (.branch (.leaf 0x75a0ea41d08397071e0e2c1bb837306e20db41af835b06b20d541a3833d06760cdc19a832b06520c74189830506020be417a82ef05ce0b8c16e82d7) (.leaf 0x981b301e600cbf797e32fa65f2cbe397bf2f765eccbcb977f2eee5dacbb3975b2e165bbcb6d96cb2d665a4cb4396772cc6592cb1f96272c36585cb07)) (.leaf 0x4ae6953d2a5a5434a7a94c5293a5194a26941d280a4fb49ee93d526fa4dd49b2935d266a4cb498a92ed25aa4af4942926d242a47f48fa91e5235a467)) (.branch (.leaf 0x27264e449c5938727024dec9b6936926ce4d749ab934f26924d149a19337265a4c9c98c930d260e4bf496f92d1259a4b0495f92b9256a4acc9579297) (.leaf 0x70fae1c5c37b86570bee15dc29b84b708ee105c1ab8337042e02dc02b7f76fe6dfc5befb7d56f92deadbd4b7a36f1addfdbbab7616ebadd3dba4b745))) (.branch (.branch (.branch (.leaf 0x165a2ca45918b1b162a2c445818af315e22bb45738ae515b22b3c5608abd156a2aac5548a9f15322a5c5498a8b150a2a0453f8a7b14ea29bc5338a63) (.leaf 0xabdb579eaecd5c9ab6f56c6ad4d597ab0b55e6ab7d567aac7556eaa8d54faa7b54e6a95d527aa375436a83d4fda9ef53aea74d4dfa9a35316a59d4a9)) (.leaf 0x5dd6bb9d769aecd5d86bb0575baeb15d4aba8d74eae975d26ba1573fae795cdeb96d72bae3f5c72b8dd719ae2d5c4ab87d70cae0d5c0eb80d700addf)) (.branch (.leaf 0x38aa713ce259c45387a70cce169c2b384e7064e099c0937ee6fbcdec9bd737a26f14ddf9ba7373a6e44dc19b7f36e66dacdb29b5936aa6d3cda39b41) (.leaf 0x843f0866103c20583f307ce0f7c1e7839706fe0dec1b78357064e0bdc17782d705960acc13f827704d6099c121822b0446085c10981f303de075c0df))))) (.branch (.branch (.branch (.branch (.branch (.leaf 0x3ee07cc0f581e703be074c0e781cd039207040dd81b7036206bc0d281a3033206440c6818502fe05ec0ba816f02ce05840ae815b02a2052c09e8139) (.leaf 0x92d3258e4aac945927b24de495c91f92332436481c8f791df2396466c8b99143226e44bc87990db21ae42dc85990ab211e41ec831903b2066409c80b)) (.leaf 0x46668cbd194a32746168c25181a2f745da8b95170a2db457a8add151a29f453a8a45143a28544fe89d5139a26744c6893d125a239446288ad112a221)) (.branch (.leaf 0x230245bc8b4916322be45648a39145227244b489391152216441487e90f321e2439c86490c1217642c485790a5214642748499091210e421483d9079) (.leaf 0x6bced775aeab5c36b7ed6f5adbb5a16b36d665ac7b58d6b02d5f5abdb5776ae2d5bdab2b5516a82d4eda99b52d6a3ad45da84b4ff69e2d385a69b4c9))) (.branch (.branch (.branch (.leaf 0x1292250c49a892f12562494491891d120e241447c88f511de23a447088dd11b6232c46188bf117a22b4452889f1136220c438886910be217442c8853) (.leaf 0xa70f4e0e9c0d363a6bb4d2e9a3d345a6834c8e98ed315a5ff4bae972d2dba5934b1e961d2bba5634aae952d29da52f4a4e940d273a4db4986925d245)) (.leaf 0x590eb20563bac6958b2b15d620ac39586ab0bd611ac17581eb0255feabf957e6afad5f3abcd577aaea55d2aba35732ae5d5c6ab7b56deadb55b4ab55)) (.branch (.leaf 0x345a688cd109a1734226814d0199fd33da676cce799c7336a66c4cd599a933466664ccb9993330265e4cad995132926514c99993132366454c7e98f5) (.leaf 0x7ef2fd9dfb2bf5f7eb2fd05f9ebf3b7e6efc35f85beff7ddefb9df70bedb7daefb25f62bec37d7efaf5f5cbea17d0efa05f3bbe657cc6f95df20be33)))) (.branch (.branch (.branch (.branch (.leaf 0xb1e16042bb85650aba155c2a8852f0a52149c28d85170a2a144428585090a0613fc27e84eb09c2135426784cd098e130425e84b10952128c24e8493) (.leaf 0x9d0b39e6733ce5f9ca7393e71ece379c6b38ae70ece199c2f382e702cdfb9bf337b66f0cdd79b9f37266d9cdb19b3736566c6cd839b0335ae6b2cd59)) (.leaf 0x4f669ebd3d3a79d4f369e553bfa7774ee69db53b5a75f4eaa9d4d3a6a7374e6a9c6538ba6f54dde9b7536aa6cb4d929b0d359a6ad4d3e9a6d347a683)) (.branch (.leaf 0x2b8a5704add95b52b36565cac8958f2b0655fcabe956b2ace5594aaf95492a865504a9e95372a5654a4a92951f2a2e5444a85950529ce538ca6a94cb) (.leaf 0x75c2eb55d66bab77552ea95d43ba7974dae99dd31ba5b74a2e92dd18ba2b744ee87dd0aba137406e7edcf7b9eb73cae775ce6b9bf7376e6cdcd7b9a7))) (.branch (.branch (.branch (.leaf 0x1aaa353c69f8d3d1a5a34ac6908d1f1a26343c6818d0119f633dc6788ceb19ca338c6638cbb197232d46598c9d192a32446448c8318ee31cc6368c61) (.leaf 0xb05b60aec13d815b01f6036c01d7efafcb5f4ebe8d7c5af6b5ebebd4d7a1af135df6bbbd76daec35d7eba6d747ae475c7eb89d70b)) (.leaf 0x625ac49d890b1196212c40d87eb0fb61dec39586fb0d761a2c32d863b0bf6172c2a5851b0956122c21583eb07960e2c19d82db05960aac0ed81bb029)) (.branch (.leaf 0x3d5a7a84f4a9e8f3d1279c4f369e4f3c9a7924f1e9e2f3c567894f0b9e133c16781cf009df93bea7784eed9dd73b8a76dced99da73b4a767cecc9d95) (.leaf 0x88df119622cc45388a3112e222c43f887710a6211c417881710261fcc3f187db0fae1f3c3e1879f0f1e1dec3b5875f0ea61d2c393871b0e2e1b4c357)))))) (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 0x26e04cc092811b02320454087810d020e040407d80f101de03a407280e301be034c06380c5018202fc05a80b3015a029c051809d012e02540458089) (.leaf 0x900f20063fdc7ed8fc31f763e5c7c38f7f1ec63d2c7998f131e1e3c1c77d8ee31dbe3aec7518e9b1d2e39cc7358e5f1ca6391c7178e1f1c1637cc6e5)) (.leaf 0x4436883d104a20343f687d50f8a1e943ca87750eba1c7438286d50d9a1af4342865d0caa18542fa85cd0afa15b42b2853d0a4a141426a844d086a0ff)) (.branch (.leaf 0x20e641a4828903f207a40e481590252042407c80790031ffa3fec7f78fe91fb23f4c7e88fbb1f6a3ecc7d68fa71f463e847ca8f7f1ed63d9c7ad8f59) (.leaf 0x6976d2bda52b49d692ed245a45b48168dad1a5a31b45768aad115a1bb41b6832d04da07b40167facfc59f5b3d36796cf059dcb3ad6746ce859c1b37f))) (.branch (.branch (.branch (.leaf 0x10a2210441f88331052209c4118821102a203c40287f70fda1fac3f087db0fa61f3c3e687c90f861eec3da879f0f3a1e343c587790ee61db43b08757) (.leaf 0xa487489e90fd21ba4334856909d209a3ef47d68f1d1dfa3a7472e8e0d1b9a34f468e8d0d197a31f46268bcd171a293451e89ad125a247445e888d10d)) (.leaf 0x569ead2d59fab3d5666acc5593ab1355f6abc5575aae355baab35562aabb5572aa7554baa8b5512aa0d539aa6d54d6a99552faa55549ea8bd512aa1d)) (.branch (.leaf 0x31d66394c6f98d931ae6344c6398c1317262ccc5698a7313a626cc47988530fe61f4c3b987130ce6154c269849308660ecc1b9835303a604cc0397ff) (.leaf 0x7c5ef8a5f11be1d7c22f83df04be057be6f73dee4bdc17b76f6d5ed7bdab7b3af65dec8bd857af6f5e5ebabd737adef50de9fbd377a66f4b5e90bd1f)))) (.branch (.branch (.branch (.branch (.leaf 0x916120423f846908c6117422a844f08921114221843f085a109c212841b0832103c204840707fa0fec1fa83f107ca0f7c1eb83d107960f1c1dc83b3) (.leaf 0x9aa33506699cd2f9a53349e68dcd0f9a0b33f6679ccf199cf3386666cc999927323663fcc7998e7319e630cc5798ab312e619cc2d9843306e60acc0f)) (.leaf 0x4d0299ed337a6694cca9965329a64b4c7e98ed31aa6294c4e9855307a60b4c0a97e52fba5e14bb2973d2e6a5bd4b6296ad2cfa59d4b2e964d2c6a581)) (.branch (.leaf 0x297a52dca5894a1293e5264a46947528e251bca359459289a5114a1d9433285e5084a0d93ff27f24fcc9f693eb27be4f649ea93c327764ebc9cf939d) (.leaf 0x7342e66dccab9917316e60dcbeb97972d6e56dca6b941727ae4bdc94b9257246e475c80b8ff71c6e385c6eb8d771aae33dc64b8c5716ee29dc4cb88f))) (.branch (.branch (.branch (.leaf 0x18be316c6208c31185e30946088c0b180e2fec5fa8be917c22f745e78bcb17862ee45db8b9b17322e4c5c68b8916f62dbc5b28b5d16ae2d445a38b3f) (.leaf 0xae0f5c16b80d6ffade75b9eb6ad6b1ad5b5a6eb47d68dad135a0eb3ad671acd7597eb2ed64dac9758feb1cd633ac5f588eb0bd615ac1f582eafed5f3)) (.leaf 0x6046c035800aff95feabfb57f3afdd5fb6bf457e7afc35f66bead7d2af835f02bdf57baaf6f5eaebd457a6af4b5e8abd05794af275e22bc2d784af05)) (.branch (.leaf 0x3b12761cebe9d7b3aea75c4eb49d633aba754cea59d413a7e74e4e9a9d233a42746ce849cf939e67384e649cb7396a7294e519c99391a722ce409c73) (.leaf 0x869f0ce619bc333864f0c9618fc30f860f0bc6171c2dd85a70b2e162c2b5853b0a5e148c289850b0a0e13ec27384c3096e12ac253848708be114c223))))) (.branch (.branch (.branch (.branch (.branch (.leaf 0x59e0b1415e82b305560a94150829505260a341438283050209dc135826904ca097c12c825704a2092c120823b047208cc1168223043a082c10481fd) (.leaf 0x95df2bb656dcad5958b2b0e558ca8f95132a1e540ca7d94d7297652bca45948328e6511ca1d941f280e4f3c9e593c3277e4e9c9b59357265e4b9c96d)) (.leaf 0x48be9135221a441487a90a520ca417481690151fca3f347de8f8d1eea3d547928f151dfa3b1475a8e9d1caa38f47068dad1b1a35946a68d451a2a335)) (.branch (.leaf 0x251e49f493c927324e2497c9299247248248dc918922b2452488c90f921d241a47ec8fa91ef23ce475c8e891c5238646ac8d391a52342466c8c69183) (.leaf 0x6e7edc6db83b7036e02dbddb74b6e36da2db35b5db6b96d5edab5b47b68b6cdad9adb30b6596ca6d93db26b63b6c6ed8d5b18b6236c22d81db02b5ef))) (.branch (.branch (.branch (.leaf 0x14c2295c5248a3d147228c45108a1f142627f44fb89f513de27ac4f189d9138e26b44d489a31336263c4c4898512ee25c44b5895f12b225544a7894d) (.leaf 0xa93b5246a47d471a8db51aea30d45fa8ab514ea24d441a87750dea1ad419a8275046a06d3ffa7f74fd69f9d3efa7d34f6e9dcd3aba73f4e669cad38f)) (.leaf 0x5ba6b71d6e2adb55b66b6a56d0ad9d5b12b5c56b2ad615a9ab5256a1ad3b5a3eb475683acff59deb3a5671ace159b6b33d665acb75966b2b564fac93)) (.branch (.leaf 0x36766cdcd989b2f364a6c8cd829aff35f66bccd719ad735aa6b3cd649ab935626ab4d559aa735266a24d439a7d34f669acd349a51349a68fcd1a9a2f) (.leaf 0x81b702f605bc0b18153028e048c08780db019e030c05d808b010e01fc03180570096010c01b7ffaffc5ff5bfe97fbaff4dfe6bfbf7f5afe45fc5bf7d)))) (.branch (.branch (.branch (.branch (.leaf 0xca6193432486470c8218f4317862b0c46187c30b86110c1a181c2fd85f30bce176c2ea85d10b9e172c2e485bf0b6616b42d585a70b3e16642ca8593) (.leaf 0x9f533e967c8cf879f0b3e067bdcf759edb3d9e7b1cf499e7f3cb6792cf199e133c1e77dcee99daf3b46766cec19d6b3ace757cea19d373a56748ce8b)) (.leaf 0x51b6a36546aa8c1517aa2ed44fa8975102a1d5433a86150baa16d428a849507ea0f5418a821503ea06d409a80d500ea00d3f7a7e34fa29f153e0a7b9)) (.branch (.leaf 0x2db25b4cb6796c32d7a5ad4b5796a92d3e5a5cb4996752cde59b4b3496552c9e5914b1e96392c665894b0d96192c2a584cb0796092c0e57dcaeb95cd) (.leaf 0x77c6ef85debbbd17796ef0dddcbbb7775aee9ddd2bb9f7736ee25dc0bb7b76e2ed7ddacbb53768aece5d96bb237642ec6dd88bb0375faebcdd75bae5))) (.branch (.branch (.leaf 0x1cae392c71d8e351c5e389c7108e1d1c2e38246ff8dfd1be6379c6f28ddb1baa374c6e68dc91b8e36f46db8dab1b4636346c58d871b0a36046bc8d69) (.leaf 0x64d6c98d92eb259646ac8a590eb217642ac8258ffb1f763dac76d8eab1c76386c6c58d4b19f6332c6458bfb17362dac59d8b0b15d6296c5158a1b139)) (.branch (.leaf 0x3fc27f4cfdd9fb53f5e7e94fce9f993f2e7e44fc29f7b3eea7d9cfa89f4b3e927ce4f8d9f0f3e1a7c04f7e9ef73dde7b8cf6e9ecb3d8e7b14f609ebb) (.leaf 0x8b8f16ee2d7c5ad8b47163e2bfc57d8aef15862aac5538a931506298c52b8a271446282c4fb89f3136e26bc4c9897f12f6256c4ab894b1286247c483)))))))

/-- Entry n indexes its least prime factor into primeData. The entries for zero and one are unused. -/
def spfData : FactorTree := (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 0xa000009000001000002000008000001000007000006000001000005000004000001000003000002000001000000000) (.leaf 0x200000100076c00001100000100000200000e00000100000800000700000100000500000b000001000003000002000)) (.leaf 0x100040600040500000100000200000d000001000404000009000001000005000010000001000003000002000001000)) (.branch (.branch (.leaf 0x236000001000003000005000001000008000002000001000235000003000001000002000004000001000234000006000) (.leaf 0x100090a00090900000100000300000500000100001a00000200000100000a000003000001000002000908000001000)) (.leaf 0x1800001c00000100000300000500000100000a0000020000010005be0000030000010000020000070000010005bd000))) (.branch (.branch (.branch (.leaf 0x100000a000002000001000007000137000001000002000136000001000009000004000001000135000003000001000) (.leaf 0xb00084300000100084200000200000100084100000700000100000200084000000100083f00001a00000100083e000)) (.leaf 0x4eb0000010004ea00000200000100000a0004e90000010000020004e800000100000b0004e70000010004e6000003000)) (.branch (.branch (.leaf 0x200032300000100000a00000300000100032200001100000100000e000002000001000321000004000001000002000) (.leaf 0x60000010000020000070000010009d80000030000010009d70009d600000100000a0000020000010009d5000005000)) (.leaf 0x100000200000f00000100001600000300000100000a00001d000001000692000002000001000691000005000001000)))) (.branch (.branch (.branch (.branch (.leaf 0x20000010000b00000af0000010000020000030000010000ae0000060000010000ad0000ac000001000005000002000) (.leaf 0x10000030000020000010007d40000090000010000020000030000010007d30007d2000001000004000008000001000)) (.leaf 0x3000002000001000479000478000001000002000003000001000004000477000001000008000476000001000005000)) (.branch (.branch (.leaf 0x10000070002ad00000100000b00000f00000100000400000200000100000300000800000100000200000e000001000) (.leaf 0x200001100000100097000000400000100096f00096e00000100096d000002000001000003000020000001000002000)) (.leaf 0x400000100063000062f00000100001200062e00000100062d00000200000100000300000700000100000200062c000))) (.branch (.branch (.branch (.leaf 0x90000030000010000070000020000010000040001b90000010000020001b80000010001b7000006000001000003000) (.leaf 0x50000010008a20000030000010008a10000020000010008a000089f00000100000200089e00000100000400089d000)) (.leaf 0x1000008000003000001000554000002000001000009000553000001000002000552000001000010000007000001000)) (.branch (.leaf 0x800000100000200039600000100000300039500000100000400000d000001000394000002000001000013000012000) (.leaf 0x706000004000001000002000705000001000003000704000001000703000007000001000004000002000001000702000))))) (.branch (.branch (.branch (.branch (.branch (.leaf 0x1000063000003000001000002000005000001000008000006000001000062000061000001000004000002000001000) (.leaf 0x79f00000200000100079e00000300000100000200000500000100000b00000400000100079d00079c000001000011000)) (.leaf 0x200000100043f00000300000100000200000400000100043e00000800000100043d00000a00000100043c000002000)) (.branch (.branch (.leaf 0x27100027000000100000c00000400000100000300000200000100026f00000a000001000002000003000001000004000) (.leaf 0x93d00000100093c00093b00000100093a000939000001000003000002000001000938000004000001000002000003000)) (.leaf 0x10005f90000190000010005f80005f70000010000030000020000010000080005f6000001000002000003000001000))) (.branch (.branch (.branch (.leaf 0x17800000100000500000200000100000900017700000100000200000a000001000003000006000001000004000005000) (.leaf 0x100086c00001100000100000500000200000100001200086b00000100000200000400000100000300086a000001000)) (.leaf 0xc00052000000100000500000200000100051f00000400000100000200000e00000100000300000a00000100051e000)) (.branch (.leaf 0x100000200000c00000100035c00000400000100035b00000300000100001000000200000100035a000359000001000) (.leaf 0x6ce00000100000200001b0000010006cd0006cc0000010000170000030000010000160000020000010006cb00000a000)))) (.branch (.branch (.branch (.branch (.leaf 0xf60000020000010000030000f50000010000020000f40000010000f30000030000010000f2000008000001000009000) (.leaf 0x900000100001f000002000001000003000808000001000002000015000001000807000003000001000806000805000)) (.leaf 0x10000040000020000010000030004b20000010000020004b10000010004b00000030000010004af00000b000001000)) (.branch (.branch (.leaf 0x30000010002e90002e80000010002e70002e60000010002e50000020000010002e40002e300000100000200000d000) (.leaf 0x10000020000030000010009a50009a40000010000040009a30000010009a2000002000001000007000018000001000)) (.leaf 0x200000300000100000400001100000100001c000663000001000019000002000001000662000661000001000002000))) (.branch (.branch (.branch (.leaf 0x10001f80000080000010001f70000020000010000050000100000010000020001f600000100000b000006000001000) (.leaf 0x30008d50000010008d40008d30000010000040000020000010000050008d20000010000020008d1000001000007000)) (.leaf 0x58600000100000400058500000100000e000002000001000005000584000001000002000583000001000582000581000)) (.branch (.leaf 0x40000050000010000020003d10000010003d000000d0000010000030003cf0000010003ce0000020000010003cd000) (.leaf 0x100073c00000500000100000200000800000100073b00073a000001000003000739000001000738000002000001000)))))) (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 0x300000100003c00003b00000100003a000002000001000039000038000001000002000037000001000003000036000) (.leaf 0x1000015000003000001000007000787000001000786000002000001000785000784000001000002000004000001000)) (.leaf 0x1100000300000100000b00000d000001000422000002000001000421000004000001000002000015000001000003000)) (.branch (.branch (.leaf 0x1000005000009000001000002000254000001000006000004000001000253000003000001000252000002000001000) (.leaf 0x700000200000100000500092200000100000200092100000100092000091f00000100091e000003000001000017000)) (.leaf 0x20000010000050005dc0000010000020000060000010000070000090000010005db0000030000010005da000002000))) (.branch (.branch (.branch (.leaf 0x2000158000001000006000005000001000008000004000001000003000002000001000157000156000001000002000) (.leaf 0x85800000100000200085700000100000f000005000001000010000856000001000003000002000001000855000004000)) (.leaf 0x1000002000006000001000012000005000001000505000008000001000003000002000001000504000503000001000)) (.branch (.leaf 0x1000000100034300000200000100034200000300000100000200000400000100000500000d00000100000700000b000) (.leaf 0x30006ae00000100000e0000020000010000070000030000010000020000060000010000050000040000010006ad000)))) (.branch (.branch (.branch (.branch (.leaf 0x10000030000d50000010000d40000d30000010000d20000020000010000d10000d00000010000020000cf000001000) (.leaf 0x20000050000010000030000080000010007ef0007ee00000100000400000200000100000c0007ed000001000002000)) (.leaf 0x500000100000300049800000100000400049700000100000f000002000001000007000496000001000002000495000)) (.branch (.branch (.leaf 0x2c80000020000010000040002c70000010000020002c60000010000060002c50000010000030002c4000001000007000) (.leaf 0x300000100098b00000200000100000800000900000100000200098a00000100000400098900000100000300000e000)) (.leaf 0x100064700000200000100064600001b00000100000200000600000100000b00064500000100000300000c000001000))) (.branch (.branch (.branch (.leaf 0x1d80000010000020000030000010000060001d70000010001d600000500000100000e0000020000010001d50001d4000) (.leaf 0x10000070008b900000100000200000300000100001c0008b80000010000040000050000010008b7000002000001000)) (.leaf 0x56f00056e00000100000200000300000100000400001600000100000700000500000100056d00000200000100000c000)) (.branch (.leaf 0x10000090003ae00000100000400000200000100000300000d0000010000020003ad000001000006000003000001000) (.leaf 0x72000000100071f00071e00000100000700000200000100000300071d00000100000200000600000100071c000003000))))) (.branch (.branch (.branch (.branch (.branch (.leaf 0x600008a000001000005000003000001000089000002000001000004000007000001000002000088000001000087000) (.leaf 0x7b900000100000c0000170000010000050000030000010007b800000200000100001f0007b7000001000002000006000)) (.leaf 0x100001700000400000100000500000300000100000e00000200000100045b00045a000001000002000459000001000)) (.branch (.branch (.leaf 0x200000100001200028d00000100000200000700000100000300028c00000100000400028b00000100000a000002000) (.leaf 0x100095500000200000100001700095400000100000200000400000100000300000900000100000f000015000001000)) (.leaf 0x800000200000100001a00000400000100000200000600000100000300001400000100061300000b000001000004000))) (.branch (.branch (.branch (.leaf 0x100000200019c00000100000600019b00000100019a000007000001000004000002000001000003000199000001000) (.leaf 0x88400000300000100000200000e000001000883000004000001000882000881000001000880000002000001000003000)) (.leaf 0x300000100000200000400000100000c00053800000100001400001a000001000008000002000001000003000019000)) (.branch (.leaf 0xf00000400000100000300000200000100000900000500000100000200000300000100000400037900000100000a000) (.leaf 0x100000b0006e60000010000030000020000010006e50000050000010000020000030000010000090006e4000001000)))) (.branch (.branch (.branch (.branch (.leaf 0x118000001000006000008000001000003000117000001000005000002000001000116000003000001000002000004000) (.leaf 0x100000200001c00000100082400000a000001000003000823000001000005000002000001000822000003000001000)) (.leaf 0x20000060000010004ce0004cd000001000003000014000001000005000002000001000018000003000001000002000)) (.branch (.branch (.leaf 0x100001100000200000100000800000700000100000200030800000100000600030700000100001300000d000001000) (.leaf 0x9c20000090000010000040000020000010009c100000a0000010000020009c00000010009bf0009be0000010009bd000)) (.leaf 0x1a00000100067e00000200000100001000000800000100000200000600000100001400067d00000100067c00067b000))) (.branch (.branch (.branch (.leaf 0x300000f000001000002000217000001000006000003000001000216000215000001000214000002000001000008000) (.leaf 0x20000010000030008f000000100000200000a00000100000b0000030000010008ef0008ee00000100001d000002000)) (.leaf 0x100000300000a0000010000020000060000010005a30000030000010005a20005a10000010005a0000002000001000)) (.branch (.leaf 0xa0000010003ed0000070000010000140000020000010003ec0003eb0000010000020000050000010000060003ea000) (.leaf 0x400001b00000100000900000a00000100001200000200000100075600075500000100000200000500000100001e000))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 0x100002400000200000100002300002200000100000200000400000100002100002000000100000300001f000001000) (.leaf 0x13000003000001000008000002000001000011000779000001000002000005000001000778000016000001000003000)) (.leaf 0x300000100000600000200000100000700000a00000100000200000500000100041400000400000100000300000f000)) (.branch (.branch (.leaf 0x200024600000100000300000a000001000245000244000001000007000002000001000243000242000001000002000) (.leaf 0x91500000100000200000e00000100000300091400000100000c00000600000100000f00000200000100091300000b000)) (.leaf 0x10000020000080000010000030005cc0000010005cb00000a0000010000060000020000010005ca000004000001000))) (.branch (.branch (.branch (.leaf 0x14800000100014700000a00000100000500000200000100000300000400000100000200000b000001000146000003000) (.leaf 0x100000900084e00000100084d00000600000100000500000200000100000300000a000001000002000007000001000)) (.leaf 0x4f900000b0000010000070004f80000010000050000020000010000030000180000010000020000040000010004f7000)) (.branch (.leaf 0x1000333000332000001000002000003000001000007000331000001000011000004000001000330000002000001000) (.leaf 0x200000100000d0006a10000010000020000030000010006a000000a00000100000c000009000001000006000002000)))) (.branch (.branch (.branch (.branch (.leaf 0x30000c10000010000040000020000010000c00000030000010000020000bf0000010000070000050000010000be000) (.leaf 0x40000010000030000060000010000180000020000010007e100000300000100000200000f0000010007e0000005000)) (.leaf 0x100000300048600000100000600000200000100000400000300000100000200000e000001000485000005000001000)) (.branch (.branch (.leaf 0x2bb0000010000020002ba0000010000040000080000010000070002b9000001000003000002000001000010000009000) (.leaf 0x100097f00000400000100000200001000000100097e00097d000001000008000006000001000003000002000001000)) (.leaf 0x700063c00000100000200063b00000100000d00063a000001000004000639000001000003000002000001000638000))) (.branch (.branch (.branch (.leaf 0x10001c80000030000010000040001c70000010001c60000020000010000050001c50000010000020001c4000001000) (.leaf 0x20000040000010008b00000030000010008af0000060000010008ae000002000001000004000007000001000002000)) (.leaf 0x56100000100000700000300000100001900056000000100000400000200000100000500055f00000100000200055e000)) (.branch (.leaf 0x60000020000010003a40000050000010000020000130000010003a30003a20000010000120000030000010003a1000) (.leaf 0x100001000000200000100071200000500000100000200000b000001000004000711000001000710000003000001000))))) (.branch (.branch (.branch (.branch (.branch (.leaf 0x4000001000008000002000001000078000077000001000002000076000001000004000075000001000074000073000) (.leaf 0x10007af0000060000010007ae0000020000010007ad0000040000010000020007ac0000010007ab0007aa000001000)) (.leaf 0x45000044f00000100000600000200000100000f00044e00000100000200000b00000100044d00044c000001000004000)) (.branch (.branch (.leaf 0x100000200000400000100028000001200000100000300027f00000100000e000002000001000004000003000001000) (.leaf 0x500094800000100000200094700000100094600000800000100000300000400000100000b000002000001000945000)) (.leaf 0x606000001000002000605000001000008000004000001000003000604000001000006000002000001000012000003000))) (.branch (.branch (.branch (.leaf 0x18c00000400000100018b00018a00000100018900000200000100000b000188000001000002000187000001000186000) (.leaf 0x3000001000013000005000001000011000006000001000878000002000001000877000876000001000002000875000)) (.leaf 0x100052e00000500000100052d00000400000100000600000200000100052c00052b00000100000200052a000001000)) (.branch (.leaf 0x200000100000300000400000100000200036b00000100000500000300000100036a000369000001000004000002000) (.leaf 0xd00000200000100000300000f0000010000020000040000010000050000030000010006d9000013000001000006000)))) (.branch (.branch (.branch (.branch (.leaf 0x100010700000700000100000300000200000100000c000008000001000002000003000001000106000105000001000) (.leaf 0x19000817000001000004000006000001000003000002000001000816000815000001000002000003000001000814000)) (.leaf 0x4c30000010004c200000c0000010000030000020000010004c10000130000010000020000030000010004c00004bf000)) (.branch (.branch (.leaf 0x2f70000030000010000020002f60000010002f500000f000001000008000009000001000014000002000001000003000) (.leaf 0x20000010009b600000300000100000200000b0000010009b50009b40000010009b30000060000010009b2000002000)) (.leaf 0x1000004000003000001000002000017000001000011000671000001000670000008000001000006000002000001000))) (.branch (.branch (.branch (.leaf 0x700000100020900000b00000100020800000300000100020700000200000100001100020600000100000200000e000) (.leaf 0x10000020008e30000010000040008e20000010008e10000030000010008e00000020000010008df000019000001000)) (.leaf 0x200059500000100001500059400000100059300000300000100000600000200000100000d000592000001000002000)) (.branch (.leaf 0x100000600000200000100000c0003dd0000010000020003dc0000010000030003db000001000005000014000001000) (.leaf 0x600000100000400000200000100000b000016000001000002000012000001000003000747000001000005000746000)))))) (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 0x200000300000100004f00000400000100000500004e00000100004d00000200000100000600004c000001000002000) (.leaf 0x1b00000100000200000300000100001a00079200000100000500001800000100000700000200000100000a00000c000)) (.leaf 0x100000200000300000100042e00042d00000100000500000400000100000a00000200000100042c000008000001000)) (.branch (.branch (.leaf 0x500000100026200000200000100000300000400000100000200026100000100001200000300000100026000025f000) (.leaf 0x100000600000500000100092c00000200000100000300092b00000100000200092a00000100000c000003000001000)) (.leaf 0x5ec0000050000010005eb0000020000010000030005ea00000100000200000400000100000a000003000001000007000))) (.branch (.branch (.branch (.leaf 0x100000800016b00000100000200000400000100000a00016a000001000003000169000001000168000002000001000) (.leaf 0xe00000200000100001600086200000100000200000b00000100000700001200000100000300000400000100000a000)) (.leaf 0x200000100051200000800000100000200000900000100051100000400000100000300051000000100050f000002000)) (.branch (.leaf 0x300001500000100034e00034d00000100034c00000200000100000a00000500000100000200000e00000100034b000) (.leaf 0x10000030006be0000010000080006bd0000010006bc0000020000010006bb0000040000010000020006ba000001000)))) (.branch (.branch (.branch (.branch (.leaf 0xe30000010000020000e20000010000e10000e00000010000df0000030000010000050000020000010000060000de000) (.leaf 0x100001300001a00000100000200000e0000010000040007fa000001000007000003000001000005000002000001000)) (.leaf 0x4a50004a40000010000020004a30000010004a20000100000010004a10000030000010000050000020000010004a0000)) (.branch (.branch (.leaf 0x10000040002db0000010002da0000020000010002d90002d800000100000200000b0000010000030002d7000001000) (.leaf 0x8000003000001000006000998000001000007000002000001000004000011000001000002000997000001000003000)) (.leaf 0x3000001000657000656000001000004000002000001000655000654000001000002000013000001000003000653000))) (.branch (.branch (.branch (.leaf 0x40000020000010000100000030000010000020000080000010001e60001e50000010001e40001e30000010001e2000) (.leaf 0xa0000010008c70000020000010008c60000030000010000020008c50000010000080000170000010008c40008c3000)) (.leaf 0x100057800000200000100000400000300000100000200001b00000100001700057700000100000d000011000001000)) (.branch (.leaf 0x3c20000010000040003c10000010003c00000120000010000030000020000010003bf0003be000001000002000003000) (.leaf 0x200072f00000100000500072e00000100000400072d00000100000300000200000100000700072c000001000002000))))) (.branch (.branch (.branch (.branch (.branch (.leaf 0x100000200000500000100009c00000300000100000400009b00000100009a000002000001000006000009000001000) (.leaf 0x30000070000010000020000040000010007c40000030000010007c30007c2000001000010000002000001000004000)) (.leaf 0x4000001000002000005000001000469000003000001000468000007000001000004000002000001000467000011000)) (.branch (.branch (.leaf 0x2a10002a000000100000900000200000100029f00029e00000100000200029d00000100029c00000700000100029b000) (.leaf 0x96300000100000600096200000100096100000200000100096000001400000100000200095f00000100095e00095d000)) (.leaf 0x100001400000400000100000e00000200000100000d000012000001000002000015000001000004000621000001000))) (.branch (.branch (.branch (.leaf 0x20000010001ac0001ab0000010000020001aa0000010000040001a90000010001a8000005000001000003000002000) (.leaf 0x100000500000200000100000b00000400000100000200000800000100001600001100000100088e000005000001000)) (.leaf 0x5000002000001000547000546000001000002000007000001000545000013000001000004000005000001000003000)) (.branch (.leaf 0x100038b00000b00000100000300000800000100038a000002000001000004000003000001000002000389000001000) (.leaf 0x6f40000010006f30000040000010000030000190000010000150000020000010006f20000030000010000020006f1000)))) (.branch (.branch (.branch (.branch (.leaf 0x12800012700000100000200000900000100000300000500000100012600012500000100000c000002000001000006000) (.leaf 0x2000001000008000834000001000002000014000001000003000005000001000833000832000001000831000002000)) (.leaf 0x10004dc0004db0000010000020004da00000100000300000500000100000f000009000001000012000002000001000)) (.branch (.branch (.leaf 0x31400000100031300000300000100031200000200000100000b000311000001000002000007000001000005000004000) (.leaf 0x100000400000c0000010000060000030000010000090000020000010000140009cb00000100000200000d000001000)) (.leaf 0x900000800000100000d00000300000100000c000002000001000687000010000001000002000011000001000005000))) (.branch (.branch (.branch (.leaf 0x100000300000200000100000500022500000100000200000300000100000800000c000001000009000004000001000) (.leaf 0x40000170000010000030000020000010000050008fd0000010000020000030000010008fc0008fb0000010008fa000)) (.leaf 0x1400000100000300000200000100000500000700000100000200000300000100000d0000080000010005b00005af000)) (.branch (.leaf 0x20003f90000010003f80003f70000010000100003f600000100000c0000020000010000030003f5000001000002000) (.leaf 0x100000200000700000100001400000c00000100076200000f000001000761000002000001000003000013000001000)))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 0x2000001000003000017000001000002000016000001000015000003000001000014000013000001000012000002000) (.leaf 0x100077400000200000100000300000d00000100000200001900000100001c000003000001000773000772000001000)) (.leaf 0x40e00000200000100000300000600000100000200040d00000100040c00000300000100040b000004000001000008000)) (.branch (.branch (.leaf 0x100001000000f00000100000e00000b00000100023d00000200000100000d000004000001000002000008000001000) (.leaf 0x200000300000100001200001f00000100091000000900000100001100000200000100090f00090e000001000002000)) (.leaf 0x30000010005c50005c40000010005c300001700000100001600000200000100000e000006000001000002000004000))) (.branch (.branch (.branch (.leaf 0x14300014200000100014100000200000100014000013f00000100000200000400000100000500000900000100013e000) (.leaf 0x1800000100084900084800000100084700000200000100001b00001600000100000200084600000100000500000f000)) (.leaf 0x10004f30004f20000010000080000020000010004f10000060000010000020004f0000001000005000004000001000)) (.branch (.leaf 0x600000100000200000800000100032a000005000001000003000329000001000328000002000001000327000003000) (.leaf 0x69b00000e00000100000200069a000001000699000005000001000003000698000001000697000002000001000696000)))) (.branch (.branch (.branch (.branch (.leaf 0x10000ba0000020000010000040000b90000010000020000b80000010000030000b70000010000b60000b5000001000) (.leaf 0x80000040000010007dd0000020000010007dc0007db0000010000020007da0000010000030007d9000001000019000)) (.leaf 0x47f00000100000c00000200000100001300000600000100000200047e00000100000300000b00000100047d00047c000)) (.branch (.branch (.leaf 0x20000050000010002b400000c0000010000040000030000010002b30000020000010000090002b2000001000002000) (.leaf 0x97800000100000200000400000100097700097600000100001d000003000001000975000002000001000004000974000)) (.leaf 0x1000002000005000001000634000633000001000010000003000001000004000002000001000632000006000001000))) (.branch (.branch (.branch (.leaf 0x1bf0000010001be00000900000100000300000200000100000800000e00000100000200000300000100000d0001bd000) (.leaf 0x100001d0000040000010008a80008a70000010000030000020000010008a6000010000001000002000003000001000)) (.leaf 0xb00000c00000100055b00055a000001000003000002000001000004000006000001000002000003000001000559000)) (.branch (.leaf 0x100000f00000300000100000200039f00000100000400039e00000100039d00000500000100039c000002000001000) (.leaf 0x200000100070c00000300000100000200070b00000100070a00000d000001000004000005000001000709000002000))))) (.branch (.branch (.branch (.branch (.branch (.leaf 0x6e00000200000100006d00006c00000100000200006b00000100000700006a000001000004000003000001000069000) (.leaf 0x50000010007a60000020000010007a50007a40000010000020000040000010000130000070000010007a3000003000)) (.leaf 0x100000700000200000100001000000400000100000200044600000100044500001200000100000a000003000001000)) (.branch (.branch (.leaf 0x27a00000100000b00000300000100000500027900000100000d00000200000100000a000278000001000002000277000) (.leaf 0x100000200000900000100001b00000300000100000500000700000100094100000200000100094000093f000001000)) (.leaf 0x20005fd0000010005fc000003000001000005000004000001000015000002000001000011000006000001000002000))) (.branch (.branch (.branch (.leaf 0x100000300000400000100017e00000200000100000700000300000100000200017d00000100000400000b000001000) (.leaf 0x1500087200000100000300087100000100000f00000200000100000800000300000100000200087000000100086f000)) (.leaf 0x52500000100000300000b00000100052400000200000100052300000300000100000200001500000100000a000009000)) (.branch (.leaf 0xd00000600000100000200000400000100000800036400000100036300000f000001000003000002000001000004000) (.leaf 0x10000120006d400000100000200001c0000010006d30000040000010006d200000d000001000003000002000001000)))) (.branch (.branch (.branch (.branch (.leaf 0x30000010001010000020000010001000000ff0000010000020000fe0000010000fd0000fc0000010000030000fb000) (.leaf 0x100081000000300000100000400000200000100000e00000c00000100000200000700000100080f00080e000001000)) (.leaf 0x40000030000010004ba0000020000010004b90000060000010000020004b800000100000c000018000001000003000)) (.branch (.branch (.leaf 0x10000020000100000010000030002f00000010000090002ef0000010000050000020000010002ee00000c000001000) (.leaf 0x9ae0009ad0000010000020000080000010000030000070000010009ac0009ab000001000005000002000001000013000)) (.leaf 0xa00000100000200066c00000100000300066b00000100066a000669000001000005000002000001000009000006000))) (.branch (.branch (.branch (.leaf 0x50002010000010002000001ff0000010000070000020000010000030001fe00000100000200000500000100000c000) (.leaf 0x8dc00000100000500000a0000010000040008db0000010008da000002000001000003000009000001000002000005000)) (.leaf 0x100000400058e00000100058d000009000001000013000002000001000003000006000001000002000005000001000)) (.branch (.leaf 0x20000010000070000060000010000020000030000010003d80003d70000010003d6000008000001000011000002000) (.leaf 0x300000200000100000400074200000100000200000300000100000c00000b00000100001b000007000001000741000)))))) (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 0x1000045000044000001000003000004000001000043000002000001000042000003000001000002000006000001000) (.leaf 0x200000900000100078d00000d000001000003000008000001000014000002000001000006000003000001000002000)) (.leaf 0x429000001000428000427000001000003000007000001000426000002000001000425000003000001000002000424000)) (.branch (.branch (.leaf 0x25b00000200000100025a00000800000100000200000400000100000d000007000001000259000258000001000003000) (.leaf 0xb00000100001000000200000100000e00001c000001000002000005000001000927000926000001000013000004000)) (.leaf 0x10005e40000020000010000060000140000010000020000050000010005e30000040000010005e20005e1000001000))) (.branch (.branch (.branch (.leaf 0x16400000100000200016300000100016200000300000100016100016000000100015f00000200000100015e000008000) (.leaf 0x100000300001700000100000200085d00000100002000000300000100000900001400000100085c000002000001000)) (.leaf 0x300050a000001000002000007000001000013000003000001000018000004000001000509000002000001000010000)) (.branch (.leaf 0x100000d000349000001000005000002000001000348000004000001000002000347000001000346000009000001000) (.leaf 0x70000010006b600000f0000010000050000020000010000060006b500000100000200000400000100001b0006b4000)))) (.branch (.branch (.branch (.branch (.leaf 0x20000db00000100000b0000da0000010000090000d9000001000008000002000001000003000007000001000002000) (.leaf 0x300000100000200000c0000010007f50007f400000100000400001d0000010007f30000020000010000030007f2000)) (.leaf 0x100000200001400000100000400000700000100000c00049e00000100049d00000200000100000300049c000001000)) (.branch (.branch (.leaf 0x2d100000100000300000200000100000d00000f0000010000020000030000010002d00000050000010002cf0002ce000) (.leaf 0x1000005000992000001000003000002000001000991000990000001000002000003000001000016000005000001000)) (.leaf 0x500000700000100000300000200000100000400064c00000100000200000300000100000800000500000100064b000))) (.branch (.branch (.branch (.leaf 0x10000040000050000010000020001df0000010000030001de00000100000c00000700000100000d000002000001000) (.leaf 0x90000020000010008c00000050000010000020008bf00000100000300000e00000100001400001f0000010008be000)) (.leaf 0x200000100000600000500000100000200000c000001000003000573000001000572000012000001000571000002000)) (.branch (.leaf 0x140003b70000010000040000030000010003b60000020000010000050003b50000010000020000100000010003b4000) (.leaf 0x100000800001d00000100000c000003000001000004000002000001000005000009000001000002000726000001000))))) (.branch (.branch (.branch (.branch (.branch (.leaf 0x95000001000094000093000001000092000008000001000003000002000001000009000091000001000002000003000) (.leaf 0x100000200000d0000010007c00000040000010000070007bf000001000003000002000001000006000012000001000)) (.leaf 0x2000004000001000464000016000001000463000462000001000003000002000001000004000461000001000002000)) (.branch (.branch (.leaf 0x1000296000002000001000295000003000001000002000294000001000004000293000001000292000291000001000) (.leaf 0x300095b00000100000700000200000100001600000300000100000200095a000001000959000958000001000957000)) (.leaf 0x61b00000100061a000002000001000006000003000001000002000008000001000007000619000001000004000618000))) (.branch (.branch (.branch (.leaf 0xc0001a40000010000020001a30000010000050001a20000010000040000030000010001a100000200000100000d000) (.leaf 0x200000100001900088a00000100000200000400000100000500000b000001000889000003000001000888000002000)) (.leaf 0x100000600000400000100000200054000000100000500053f00000100053e000003000001000004000002000001000)) (.branch (.leaf 0x300000100000e000384000001000383000002000001000382000009000001000002000381000001000003000380000) (.leaf 0x6ee0000030000010006ed0000040000010006ec00000200000100000600000d0000010000020006eb000001000003000)))) (.branch (.branch (.branch (.branch (.leaf 0x100000200000300000100012000011f00000100011e00011d00000100011c00000200000100011b000004000001000) (.leaf 0x400082d00000100000200000300000100000700082c00000100082b00082a000001000013000002000001000006000)) (.leaf 0x4d40000010000020000030000010004d30004d20000010000090004d1000001000017000002000001000007000005000)) (.branch (.branch (.leaf 0xa00030d00000100000d00000200000100000300000e00000100000200001200000100001000000300000100030c000) (.leaf 0x9c60000010000040000100000010000150000020000010000030009c50000010000020009c4000001000017000003000)) (.leaf 0x100068300000b00000100000a000002000001000003000682000001000002000681000001000680000003000001000))) (.branch (.branch (.branch (.leaf 0x200000100022100022000000100000200021f00000100021e00021d00000100000300021c00000100021b000002000) (.leaf 0x100000400000200000100000700000800000100000200001500000100000f0008f400000100000300001a000001000)) (.leaf 0x120000020000010000060005ab0000010000020005aa0000010005a90005a80000010000030005a70000010005a6000)) (.branch (.leaf 0x10000030000080000010000130000050000010003f10000020000010003f00003ef00000100000200000f000001000) (.leaf 0x75c00000100000300075b00000100000a00000500000100000700000200000100000600001800000100000200075a000))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 0x2f00000500000100000300000200000100002e00000400000100000200000300000100002d00002c00000100002b000) (.leaf 0x78000000100077f00000500000100000300000200000100000e00000f000001000002000003000001000010000004000)) (.leaf 0x100000e00000500000100000300000200000100000a00000b00000100000200000300000100041a000419000001000)) (.branch (.branch (.leaf 0x300000100000200000700000100000a00001000000100000500000400000100024d00000200000100000300024c000) (.leaf 0x100001e000003000001000002000919000001000006000020000001000005000918000001000008000002000001000)) (.leaf 0x5d50000030000010000020005d40000010000090005d30000010000050005d20000010005d1000002000001000003000))) (.branch (.branch (.branch (.leaf 0x100015000014f00000100000a00000300000100000b00000200000100014e00000500000100000200014d000001000) (.leaf 0x200000800000100000600000900000100001a00000300000100085100000200000100000a000005000001000002000)) (.leaf 0x5000000010004ff0004fe0000010004fd00000300000100000a00000200000100000f0000040000010000020004fc000)) (.branch (.leaf 0x33d00000200000100033c00033b00000100000200033a000001000003000004000001000339000006000001000338000) (.leaf 0x10006a90000020000010006a80006a70000010000020006a60000010000030006a50000010006a4000004000001000)))) (.branch (.branch (.branch (.branch (.leaf 0x90000010000040000060000010000ca0000020000010000c90000c80000010000020000c70000010000080000c6000) (.leaf 0x10000060007ea0000010007e90000120000010000150000020000010000040007e8000001000002000009000001000)) (.leaf 0x49100049000000100048f00048e00000100000400000200000100048d00048c00000100000200048b000001000018000)) (.branch (.branch (.leaf 0x10000030000070000010000020002c10000010000140000030000010002c0000006000001000005000002000001000) (.leaf 0x98400000200000100000300000b000001000002000983000001000006000003000001000004000982000001000005000)) (.leaf 0x2000001000003000016000001000002000641000001000004000003000001000640000010000001000005000002000))) (.branch (.branch (.branch (.leaf 0x200000b0000010000040000070000010000030000060000010000090000020000010001cd000003000001000002000) (.leaf 0x400000100000200001a0000010000050000130000010000030008b100000100000400000200000100000d000003000)) (.leaf 0x1000002000567000001000005000008000001000003000566000001000565000002000001000014000003000001000)) (.branch (.leaf 0x700000100001600000200000100000400000e0000010000020000140000010003a900000f00000100000b000006000) (.leaf 0x71900071800000100000b00000200000100000800071700000100000200001500000100071600000e00000100001a000))))) (.branch (.branch (.branch (.branch (.branch (.leaf 0x100008100000600000100008000000200000100000300007f00000100000200000800000100007e000003000001000) (.leaf 0x60007b400000100001c0000130000010007b30000020000010000030007b20000010000020007b1000001000008000)) (.leaf 0x1500000100045400000400000100000b000002000001000003000010000001000002000009000001000004000003000)) (.branch (.branch (.leaf 0x289000004000001000002000003000001000011000288000001000287000006000001000004000002000001000286000) (.leaf 0x200000100095000001e00000100000200000300000100000600000400000100094f00094e00000100094d000002000)) (.leaf 0x100000900000e00000100000200000300000100060e00060d00000100060c00060b00000100000c000002000001000))) (.branch (.branch (.branch (.leaf 0x400000100000300019300000100000e00000600000100019200000200000100000400000a000001000002000191000) (.leaf 0x100000200087d00000100000300087c00000100001b00000400000100000c00000200000100087b00087a000001000)) (.leaf 0x200053300000100000300000400000100000700001800000100053200000200000100000e000531000001000002000)) (.branch (.leaf 0x1000005000002000001000374000373000001000002000372000001000007000371000001000003000005000001000) (.leaf 0x30000010000050000020000010006de0000040000010000020006dd00000100001900000c000001000003000005000)))) (.branch (.branch (.branch (.branch (.leaf 0x11100000300000100011000000600000100010f00000200000100010e00000b00000100000200010d000001000003000) (.leaf 0x81f00000100000400000300000100081e00081d00000100081c00000200000100081b00081a000001000002000010000)) (.leaf 0x10004ca0000030000010000110004c90000010000070000020000010004c80004c70000010000020004c6000001000)) (.branch (.branch (.leaf 0x20000010003000002ff0000010000020002fe0000010002fd0000050000010000070000030000010002fc000002000) (.leaf 0x100000b0000020000010000040009b9000001000002000013000001000006000005000001000018000003000001000)) (.leaf 0x400000200000100000700001900000100000200067700000100067600000500000100000b00000300000100001b000))) (.branch (.branch (.branch (.leaf 0x100000200021000000100000900020f00000100020e00000600000100000300000200000100000700020d000001000) (.leaf 0x110000050000010000020008eb0000010000060008ea0000010008e90000080000010000030000020000010008e8000)) (.leaf 0x500000100000200001200000100000700059d00000100000800059c00000100000300000200000100059b00059a000)) (.branch (.leaf 0x30003e500000100000f0000020000010000050000030000010000020003e40000010003e30003e20000010003e1000) (.leaf 0x100000300075000000100074f00000200000100000500000300000100000200074e00000100074d00074c000001000)))))) (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 0x5b00000100000200000400000100000300005a000001000059000058000001000057000002000001000004000056000) (.leaf 0x100000500000800000100000200000700000100000300000600000100079700000400000100001d000002000001000)) (.leaf 0x500043600000100000200043500000100000300000400000100000600000c000001000434000002000001000433000)) (.branch (.branch (.leaf 0x100000600000300000100026a00000200000100026900000e000001000002000009000001000268000267000001000) (.leaf 0x93400000700000100000800000300000100093300000200000100000d000932000001000002000004000001000931000)) (.leaf 0x60000010005f20000030000010005f100000200000100000c0000040000010000020005f00000010005ef00000e000))) (.branch (.branch (.branch (.leaf 0x300000200000100017000000400000100000200000300000100000500000800000100016f00000c000001000004000) (.leaf 0x86600000100000300000200000100000c000865000001000002000003000001000005000004000001000008000015000)) (.leaf 0x1000003000002000001000519000518000001000002000003000001000005000007000001000006000517000001000)) (.branch (.leaf 0xb000001000356000005000001000006000004000001000355000002000001000003000354000001000002000007000) (.leaf 0x20006c600000100001000000500000100001d0000070000010006c5000002000001000003000008000001000002000)))) (.branch (.branch (.branch (.branch (.leaf 0x10000070000ee0000010000020000ed0000010000ec0000eb0000010000ea0000e9000001000003000002000001000) (.leaf 0xa00000200000100080000000700000100000200001100000100001b0000060000010007ff00000f000001000003000)) (.leaf 0x20000010000040004ab0000010000020000080000010004aa0004a9000001000006000007000001000003000002000)) (.branch (.branch (.leaf 0x40000090000010000030002e100000100000b0000020000010002e00000030000010000020002df0000010002de000) (.leaf 0x500000100000a00099d00000100000300001e00000100000400000200000100099c000003000001000002000009000)) (.leaf 0x100065e00000600000100000300065d00000100000800000200000100000e00000300000100000200065c000001000))) (.branch (.branch (.branch (.leaf 0xf0000010001f00000020000010001ef0001ee0000010000020001ed0000010001ec0001eb000001000005000003000) (.leaf 0x100000a0000070000010008cc0000020000010000040008cb0000010000020008ca00000100000d000006000001000)) (.leaf 0x58000001000000100000400000200000100057f00000b00000100000200000700000100057e00057d000001000005000)) (.branch (.leaf 0x10000020003c90000010003c80000030000010000060000050000010000090000020000010003c7000007000001000) (.leaf 0xe000001000002000013000001000004000003000001000736000005000001000735000002000001000018000734000))))) (.branch (.branch (.branch (.branch (.branch (.leaf 0xa60000080000010000020000a50000010000040000a40000010000030000a30000010000a200000200000100000a000) (.leaf 0x20000010000090000040000010000020000180000010007cb0000060000010000030007ca000001000004000002000)) (.leaf 0x100047100001200000100000200047000000100000f00001700000100000300046f00000100046e000002000001000)) (.branch (.branch (.leaf 0x2a70000010000050002a60000010002a500000200000100000400000b0000010000020000110000010002a4000005000) (.leaf 0x100000300096600000100000500000400000100000d00000200000100000700001700000100000200000c000001000)) (.leaf 0x3000004000001000005000008000001000628000002000001000017000627000001000002000009000001000626000))) (.branch (.branch (.branch (.leaf 0x10001b20000020000010000030000050000010000020001b10000010001b00000030000010000080001af000001000) (.leaf 0x897000896000001000895000002000001000003000005000001000002000894000001000007000003000001000004000)) (.leaf 0x400000100001a00000200000100000300000500000100000200054c000001000004000003000001000006000008000)) (.branch (.leaf 0x200000300000100039100039000000100000600038f00000100000400000200000100000500038e000001000002000) (.leaf 0x10000020000030000010006fd0000060000010006fc0000110000010006fb0000020000010000040006fa000001000)))) (.branch (.branch (.branch (.branch (.leaf 0x200000100013000000300000100000200012f00000100012e00012d00000100012c00000400000100012b000002000) (.leaf 0x100083a00000200000100000f00000300000100000200000a000001000839000006000001000007000838000001000)) (.leaf 0x100000020000010000190000030000010000020004e30000010000080000110000010000060004e20000010004e1000)) (.branch (.branch (.leaf 0x100000c00000a00000100000600031b00000100000300000200000100031a000319000001000002000003000001000) (.leaf 0x200001600000100000d00001d0000010009d20009d10000010000030000020000010000080009d0000001000002000)) (.leaf 0x68d00000100001500000600000100068c00000a00000100000300000200000100068b00001c000001000002000003000))) (.branch (.branch (.branch (.leaf 0x600000a00000100022f00000200000100022e00022d00000100000200000500000100000300000400000100000b000) (.leaf 0x300000100090500090400000100001b00000200000100090300000a000001000002000005000001000003000006000)) (.leaf 0x10005b80005b700000100000b0000020000010005b60005b50000010000020000050000010000030005b4000001000)) (.branch (.leaf 0xc00000100000200000a0000010000090003fe00000100000600000300000100001500000200000100000e000004000) (.leaf 0x16000767000001000002000010000001000766000006000001000765000003000001000009000002000001000007000))))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 0x100001100001000000100000200000f00000100000300000e00000100000d00000c00000100000b000002000001000) (.leaf 0x77100000200000100000c00000600000100000200077000000100000300076f00000100000400076e00000100076d000)) (.leaf 0x200000100000b00001400000100000200040a000001000003000409000001000408000407000001000007000002000)) (.branch (.branch (.leaf 0x23c00023b00000100023a00000300000100000400000200000100000c000239000001000002000238000001000237000) (.leaf 0x90d00000100000700000400000100090c00000300000100000500000200000100090b000006000001000002000014000)) (.leaf 0x100000f0005c20000010005c10000030000010000050000020000010000040005c00000010000020005bf000001000))) (.branch (.branch (.branch (.leaf 0x13d00000100000300000200000100000400013c00000100000200000300000100013b00013a000001000139000138000) (.leaf 0x1000845000004000001000003000002000001000844000006000001000002000003000001000004000010000001000)) (.leaf 0x4ef0004ee00000100000300000200000100000c0004ed00000100000200000300000100000700000d0000010004ec000)) (.branch (.branch (.leaf 0x100000200032600000100032500032400000100000400000c00000100000800000200000100000300000b000001000) (.leaf 0x100000200000400000100001200001b0000010009db0009da0000010009d9000002000001000003000)) (.leaf 0x300000100000200000b000001000695000694000001000007000014000001000004000002000001000003000693000)))) (.branch (.branch (.branch (.branch (.leaf 0xb40000020000010000080000050000010000020000090000010000b30000040000010000b20000b1000001000003000) (.leaf 0x7d80000010007d700000200000100000700000500000100000200000a0000010007d60000140000010007d500001b000)) (.leaf 0x100047b00000200000100001400000500000100000200001000000100000e00047a000001000007000004000001000)) (.branch (.branch (.leaf 0x130000010002b100000a0000010000030002b00000010002af0000020000010000050000030000010000020002ae000) (.leaf 0x1000002000973000001000972000971000001000003000008000001000009000002000001000005000003000001000)) (.leaf 0x200000d00000100000900063100000100000300000a000001000007000002000001000005000003000001000002000))) (.branch (.branch (.branch (.leaf 0x100000500000a00000100000f0000020000010001bc0001bb0000010000020000040000010001ba000005000001000) (.leaf 0x1f00000900000100000500001c0000010008a50000020000010008a40000060000010000020000190000010008a3000)) (.leaf 0xe00000100000500055800000100055700000200000100055600000d000001000002000017000001000555000004000)) (.branch (.leaf 0x300039b00000100000200000a00000100039a000003000001000399000398000001000397000002000001000007000) (.leaf 0x1000003000006000001000002000708000001000007000003000001000014000707000001000017000002000001000))))) (.branch (.branch (.branch (.branch (.branch (.leaf 0x2000001000068000067000001000002000066000001000005000065000001000003000007000001000064000002000) (.leaf 0x100000a0000020000010000040000060000010000020007a20000010000050007a10000010000030007a0000001000)) (.leaf 0x4000002000001000444000007000001000002000443000001000005000442000001000003000441000001000440000)) (.branch (.branch (.leaf 0x1000003000005000001000276000010000001000275000002000001000274000273000001000002000272000001000) (.leaf 0x200000b00000100000300000500000100000400000f00000100001c00000200000100093e000006000001000002000)) (.leaf 0x70000010000030000050000010005fb0000130000010000090000020000010005fa00000b00000100000200000c000))) (.branch (.branch (.branch (.leaf 0xd00017c00000100017b00000200000100000300017a000001000002000007000001000008000003000001000179000) (.leaf 0x1600000100000a00086e00000100000400000200000100000300000600000100000200000c00000100086d000003000)) (.leaf 0x100000400000700000100001900000200000100000300052200000100000200000d000001000521000003000001000)) (.branch (.leaf 0x36200000100000200000300000100036100000700000100036000035f00000100000b00000200000100035e00035d000) (.leaf 0x500000600000100000200000300000100000e0006d100000100000f0006d00000010006cf000002000001000008000)))) (.branch (.branch (.branch (.branch (.leaf 0x10000fa00000200000100000b0000030000010000020000f90000010000f80000070000010000040000f7000001000) (.leaf 0x300080d00000100080c00000200000100080b00000300000100000200000400000100080a000809000001000005000)) (.leaf 0x4b70000010004b60000020000010004b50000030000010000020000090000010004b40004b300000100000500000d000)) (.branch (.branch (.leaf 0x20002ed0000010002ec0000040000010002eb00000500000100000300000200000100000f0002ea000001000002000) (.leaf 0x9aa0000010000020009a90000010000090009a80000010009a70000050000010000030000020000010009a6000006000)) (.leaf 0x1000002000668000001000667000666000001000665000004000001000003000002000001000016000664000001000))) (.branch (.branch (.branch (.leaf 0x30000010001fd0000040000010001fc0000020000010001fb0000070000010000020001fa0000010000030001f9000) (.leaf 0x10008d90000030000010008d80008d700000100000b0000020000010008d6000004000001000002000016000001000)) (.leaf 0x58c00000300000100058b00058a00000100058900000200000100058800000f000001000002000587000001000003000)) (.branch (.leaf 0x10003d50000130000010000020000040000010000100003d40000010003d30000030000010003d2000002000001000) (.leaf 0x200000100001700000600000100000200074000000100073f00000400000100073e00000300000100073d000002000)))))) (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 0x400004100000100004000003f00000100003e00000200000100000300000500000100000200003d000001000006000) (.leaf 0x78c00000100078b00001000000100078a000789000001000004000002000001000003000005000001000002000788000)) (.leaf 0x100001200000e000001000004000423000001000009000002000001000003000005000001000002000006000001000)) (.branch (.branch (.leaf 0x200000100000400025700000100000200000300000100000f00025600000100000800025500000100000c000002000) (.leaf 0x1000003000002000001000006000925000001000002000003000001000004000015000001000924000923000001000)) (.leaf 0x30000020000010005e000000d0000010000020000030000010005df00000c0000010005de0000080000010005dd000))) (.branch (.branch (.branch (.leaf 0x100000200000600000100000300015d00000100000500015c00000100015b00000200000100015a000159000001000) (.leaf 0x600085b00000100000200085a00000100000300000c000001000004000859000001000011000002000001000018000)) (.leaf 0x50800000100000200001100000100000300000f00000100000500001600000100000c000002000001000507000506000)) (.branch (.leaf 0x800000300000100000400000200000100034500034400000100000200000600000100000e00000c000001000003000) (.leaf 0x10006b30000030000010000180000020000010000040006b20000010000020006b10000010006b00006af000001000)))) (.branch (.branch (.branch (.branch (.leaf 0x600000100000500000300000100000a0000040000010000d80000020000010000d70000d6000001000002000005000) (.leaf 0x100000200000b0000010000050000030000010007f10000170000010007f000000200000100000a000004000001000)) (.leaf 0x200049b00000100000500000300000100001700049a00000100000a00000200000100049900000b000001000002000)) (.branch (.branch (.leaf 0x10002cd0000020000010002cc0000110000010000020000040000010002cb0002ca0000010002c9000003000001000) (.leaf 0x2100098f00000100098e00000200000100000600001d00000100000200098d00000100098c000013000001000007000)) (.leaf 0xd00000100064a00000200000100000f00064900000100000200064800000100000a000004000001000011000003000))) (.branch (.branch (.branch (.leaf 0x1dd0001dc00000100000200000600000100000a0000040000010001db0001da0000010000030000020000010001d9000) (.leaf 0x200000100000600000f0000010000020008bd0000010008bc0000080000010008bb0008ba000001000003000002000)) (.leaf 0x100000b00057000000100000200001300000100000800000d00000100000a000004000001000003000002000001000)) (.branch (.leaf 0x3b30000010000030003b20000010003b100000200000100000a0000030000010000020000060000010003b00003af000) (.leaf 0x725000011000001000003000724000001000723000002000001000722000003000001000002000004000001000721000))))) (.branch (.branch (.branch (.branch (.branch (.leaf 0x100009000008f00000100008e00008d00000100000700000200000100008c00008b000001000002000004000001000) (.leaf 0x20000030000010007be0007bd0000010007bc00001a0000010000090000020000010007bb0007ba000001000002000)) (.leaf 0x300000100000900001300000100046000045f00000100045e00000200000100045d00045c000001000002000006000)) (.branch (.branch (.leaf 0x500000200000100000300029000000100000200000600000100028f00000300000100028e000005000001000010000) (.leaf 0x1900000100000400000200000100000300000700000100000200001b000001000011000003000001000956000005000)) (.leaf 0x1000005000002000001000003000617000001000002000616000001000615000003000001000614000005000001000))) (.branch (.branch (.branch (.leaf 0x1a000000100000200000500000100000700000e00000100000300019f00000100019e00000200000100019d000003000) (.leaf 0x1000004000887000001000002000005000001000886000007000001000003000013000001000885000002000001000)) (.leaf 0x53d00053c00000100000200000500000100053b00053a00000100000300000d000001000539000002000001000011000)) (.branch (.leaf 0x100000700037f00000100037e00000200000100037d00037c00000100000200000600000100037b00037a000001000) (.leaf 0x90000010000100006ea00000100000800000200000100001c0006e90000010000020000070000010006e80006e7000)))) (.branch (.branch (.branch (.branch (.leaf 0x200000600000100000d00011a00000100000700000300000100000400000200000100011900000a000001000002000) (.leaf 0x500000100000200082900000100082800000400000100082700000300000100082600000200000100082500001f000)) (.leaf 0x10000020000040000010004d00004cf00000100001500000300000100000b00000200000100000400000d000001000)) (.branch (.branch (.leaf 0x400000100000700000200000100000500030b00000100000200000600000100000300030a00000100030900000a000) (.leaf 0x100000800002000000100001600000200000100000500000400000100000200000f0000010000030009c3000001000)) (.leaf 0x67f000015000001000012000002000001000005000013000001000002000009000001000003000007000001000004000))) (.branch (.branch (.branch (.leaf 0x100000e00000300000100000200000600000100021a000005000001000004000219000001000218000002000001000) (.leaf 0x8f30000020000010000060000030000010000020000040000010008f20000050000010000080008f100000100000e000)) (.leaf 0x200000100001b00000300000100000200000d00000100000e0000050000010005a50005a4000001000004000002000)) (.branch (.leaf 0x70000040000010003ee000011000001000003000002000001000008000015000001000002000003000001000005000) (.leaf 0x100075900075800000100075700000400000100000300000200000100001a000007000001000002000003000001000))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 0x2a000001000004000002000001000029000028000001000002000027000001000005000026000001000025000003000) (.leaf 0x100077e00001400000100077d00000200000100077c00000900000100000200077b00000100000500077a000001000)) (.leaf 0x16000006000001000418000002000001000004000417000001000002000416000001000005000011000001000415000)) (.branch (.branch (.leaf 0x100000200024b00000100000400000300000100024a000249000001000006000002000001000248000247000001000) (.leaf 0x300000400000100000200091700000100001400000300000100000700001b000001000004000002000001000916000)) (.leaf 0x5d00000010000020005cf00000100000b0000030000010000040000060000010005ce0000020000010005cd000010000))) (.branch (.branch (.branch (.leaf 0x14c00014b00000100000300000800000100000600000200000100014a00000300000100000200014900000100000e000) (.leaf 0x400000100000d00085000000100000300000b00000100000800000200000100000400000300000100000200084f000)) (.leaf 0x10004fb0004fa000001000003000006000001000004000002000001000009000003000001000002000019000001000)) (.branch (.leaf 0x2000001000005000337000001000002000336000001000013000335000001000010000334000001000003000002000) (.leaf 0x140000020000010000050006a30000010000020000080000010000040000170000010006a2000006000001000003000)))) (.branch (.branch (.branch (.branch (.leaf 0x10000c50000030000010000060000020000010000c40000040000010000020000c30000010000090000c2000001000) (.leaf 0x7e70007e600000100001400000300000100000d0000020000010007e50007e40000010000020007e30000010007e2000)) (.leaf 0x800000100048a00000300000100048900000200000100048800000c000001000002000004000001000016000487000)) (.branch (.branch (.leaf 0xe0002bf0000010000020002be0000010000030002bd0000010000120000040000010000060000020000010002bc000) (.leaf 0x200000100001c00000800000100000200098100000100000300000f00000100098000000500000100000e000002000)) (.leaf 0x100000800063f00000100000200001a00000100000300063e00000100001800000500000100063d000002000001000))) (.branch (.branch (.branch (.leaf 0x50000010001cc0001cb0000010001ca0001c900000100000600000200000100000300000c00000100000200000f000) (.leaf 0x100000200000500000100000c000014000001000009000012000001000007000002000001000003000008000001000)) (.leaf 0x200000500000100001b000564000001000563000006000001000562000002000001000003000004000001000002000)) (.branch (.leaf 0x10000030000020000010003a80003a700000100000200000300000100000c0000040000010003a60003a5000001000) (.leaf 0x71500000100000300000200000100071400000c00000100000200000300000100000f000713000001000007000004000))))) (.branch (.branch (.branch (.branch (.branch (.leaf 0x700007d00000100000600000200000100007c00000500000100000200007b00000100000300007a000001000079000) (.leaf 0x30000010000040000070000010007b000000200000100000d00000500000100000200001d00000100000300000b000)) (.leaf 0x1000453000006000001000452000002000001000016000005000001000002000007000001000003000451000001000)) (.branch (.branch (.leaf 0x285000001000002000284000001000283000282000001000281000003000001000006000002000001000005000007000) (.leaf 0x100001000094c00000100000200000a00000100094b00001100000100094a000003000001000949000002000001000)) (.leaf 0x400000a00000100000200060a000001000609000007000001000608000003000001000607000002000001000005000))) (.branch (.branch (.branch (.leaf 0x100019000000c00000100000500018f00000100000300000200000100018e00018d000001000002000003000001000) (.leaf 0x200000700000100000400000a000001000005000879000001000003000002000001000009000018000001000002000)) (.leaf 0xa00000100053000052f000001000005000006000001000003000002000001000012000011000001000002000003000)) (.branch (.leaf 0xc00000200000100037000000300000100000200036f00000100036e00036d00000100036c000007000001000006000) (.leaf 0x10000040000020000010006dc0000030000010000020000160000010000080006db0000010006da000006000001000)))) (.branch (.branch (.branch (.branch (.leaf 0x400000100010c00010b00000100000600000200000100000900010a000001000002000005000001000109000108000) (.leaf 0x100000300000700000100000d000008000001000819000002000001000015000818000001000002000005000001000)) (.leaf 0x300000e0000010000080000040000010004c50000020000010004c4000007000001000002000005000001000004000)) (.branch (.branch (.leaf 0x10002fb0000040000010000020002fa00000100000b0002f90000010000030002f8000001000004000002000001000) (.leaf 0xf0000020000010000220000150000010000020009b80000010009b700000400000100000300000c000001000012000)) (.leaf 0x2000001000675000674000001000002000004000001000673000672000001000003000006000001000013000002000))) (.branch (.branch (.branch (.leaf 0x200000300000100020c00020b00000100000f00020a000001000005000002000001000004000008000001000002000) (.leaf 0x70000010000020000030000010008e70008e60000010008e500000400000100000500000200000100000c0008e4000)) (.leaf 0x1000002000003000001000599000004000001000598000006000001000005000002000001000597000596000001000)) (.branch (.leaf 0x60000010003e00000020000010000030000090000010000020003df00000100000e0000030000010000040003de000) (.leaf 0x74b00074a00000100074900000200000100000300000400000100000200001100000100000d000003000001000748000)))))) (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 0x1000002000055000001000054000007000001000053000052000001000003000002000001000051000050000001000) (.leaf 0x79600079500000100000200079400000100000400001200000100000600079300000100000300000200000100000f000)) (.leaf 0xf00000100000200001700000100043200043100000100043000000b00000100000300000200000100001500042f000)) (.branch (.branch (.leaf 0x3000007000001000005000002000001000008000003000001000002000266000001000265000264000001000263000) (.leaf 0x600000100000300093000000100000500000200000100000400000300000100000200092f00000100092e00092d000)) (.leaf 0x10000030000090000010000040000020000010005ee0000030000010000020005ed000001000013000018000001000))) (.branch (.branch (.branch (.leaf 0x200000100000e00000700000100000200000500000100000b00016e00000100016d00000300000100016c000002000) (.leaf 0x100000d00000200000100001d00086400000100000200000500000100086300001c000001000006000003000001000)) (.leaf 0x51600000200000100000400001000000100000200000500000100000e000515000001000514000003000001000513000)) (.branch (.leaf 0x100000400000300000100000900035300000100035200000200000100035100035000000100000200034f000001000) (.leaf 0x6c40000010006c30000030000010000040006c20000010006c10000020000010000090006c00000010000020006bf000)))) (.branch (.branch (.branch (.branch (.leaf 0xe80000050000010000020000030000010000e700000a0000010000e60000e50000010000e4000002000001000004000) (.leaf 0x20000010007fe0000050000010000020000030000010007fd0007fc0000010000060000040000010007fb000002000)) (.leaf 0x10004a80000050000010000020000030000010004a70000040000010004a600000a000001000008000002000001000)) (.branch (.branch (.leaf 0x70000010002dd0000120000010002dc00000200000100000300000a000001000002000008000001000009000003000) (.leaf 0x100000e00000600000100099b00000b00000100099a000002000001000003000999000001000002000004000001000)) (.leaf 0x65b00065a00000100000600065900000100001000000200000100000300000400000100000200000a000001000658000))) (.branch (.branch (.branch (.leaf 0x10001ea0000020000010001e900000400000100000200000a0000010001e80000050000010000030001e7000001000) (.leaf 0x50000030000010000190000020000010008c90008c800000100000200001000000100001a000004000001000003000)) (.leaf 0x300000100000800000200000100057c00057b00000100000200000400000100057a000005000001000003000579000)) (.branch (.leaf 0x20000080000010000030003c60000010003c50000040000010000130000020000010003c40003c3000001000002000) (.leaf 0x100000200073300000100000300073200000100000600073100000100073000000200000100000d00000a000001000))))) (.branch (.branch (.branch (.branch (.branch (.leaf 0x30000010000020000a10000010000050000a000000100000800009f00000100009e00000200000100000300009d000) (.leaf 0x10007c90000030000010000020007c80000010000050007c70000010000060007c60000010007c5000002000001000)) (.leaf 0x46d00000300000100000200000c00000100000500046c00000100046b00000800000100046a000002000001000003000)) (.branch (.branch (.leaf 0x100000a0002a30000010000030000020000010000130002a200000100000200000300000100000e000004000001000) (.leaf 0x400000500000100096500000900000100000300000200000100000a000964000001000002000003000001000015000)) (.leaf 0x5000001000006000625000001000003000002000001000019000624000001000002000003000001000623000622000))) (.branch (.branch (.branch (.leaf 0xa0000020000010001ae0001ad00000100000200000c000001000003000009000001000007000004000001000005000) (.leaf 0x89300000100089200000200000100089100089000000100000200088f00000100000300001b000001000006000007000)) (.leaf 0x100054b00000200000100000700001200000100000200000f00000100000300054a000001000549000548000001000)) (.branch (.leaf 0x38d00000100000a00000e00000100000c00000300000100000700000200000100001400038c000001000002000004000) (.leaf 0x200000c0000010006f90006f80000010000060000030000010006f70000020000010006f60006f5000001000002000)))) (.branch (.branch (.branch (.branch (.leaf 0x100000300012a00000100000200012900000100000400000300000100000500000b000001000007000002000001000) (.leaf 0x837000002000001000003000004000001000002000836000001000010000003000001000005000835000001000004000)) (.leaf 0x20000010000030004e00000010000020004df0000010004de0000030000010000040004dd000001000014000002000)) (.branch (.branch (.leaf 0x318000010000001000317000005000001000316000002000001000004000014000001000002000315000001000008000) (.leaf 0x300000100000b0000060000010009cf0000040000010009ce0000020000010009cd0000070000010000020009cc000)) (.leaf 0x100000700000400000100000600000500000100000f00000200000100068a000689000001000002000688000001000))) (.branch (.branch (.branch (.leaf 0x900000100022c00000200000100022b00022a000001000002000229000001000007000228000001000227000226000) (.leaf 0x10000200009020000010009010000020000010000080009000000010000020008ff0000010008fe000007000001000)) (.leaf 0x60000040000010000070000020000010005b30000090000010000020005b20000010000040005b1000001000017000)) (.branch (.leaf 0x10000020003fd0000010000080003fc0000010000030003fb0000010000040000020000010003fa000003000001000) (.leaf 0x76400000100000200000400000100000e00000800000100000300076300000100000d000002000001000004000003000)))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 0x1e00000200000100000400000300000100000200001d00000100001c00001b00000100001a000019000001000018000) (.leaf 0x400000100000600000200000100000900000300000100000200077700000100000400077600000100000f000775000)) (.leaf 0x100041300000200000100041200000300000100000200000700000100000d00041100000100041000040f000001000)) (.branch (.branch (.leaf 0xc00000100024100024000000100000400023f00000100000300000200000100023e000005000001000002000003000) (.leaf 0x100000200000400000100091200000d000001000911000010000001000003000002000001000004000005000001000)) (.leaf 0x20005c90000010005c80000070000010000150005c70000010000030000020000010005c6000005000001000002000))) (.branch (.branch (.branch (.leaf 0x100000c000005000001000004000002000001000145000006000001000002000144000001000003000007000001000) (.leaf 0x1200000300000100084c00000500000100000600000200000100084b00084a00000100000200000d000001000003000)) (.leaf 0x300000100000d0000050000010004f60000020000010000040000150000010000020004f50000010000030004f4000)) (.branch (.leaf 0x32f00032e00000100000200032d00000100000400032c00000100000500000300000100032b000002000001000015000) (.leaf 0x100069f00000700000100000200001800000100069e00069d00000100000400000300000100069c000002000001000)))) (.branch (.branch (.branch (.branch (.leaf 0xbd00000100000a0000020000010000030000060000010000020000040000010000bc0000030000010000bb000007000) (.leaf 0x100001700000e0000010000060000020000010000030007df0000010000020000160000010007de000003000001000)) (.leaf 0x484000483000001000482000002000001000003000007000001000002000481000001000480000003000001000012000)) (.branch (.branch (.leaf 0x10000020000030000010000050002b80000010002b70002b60000010002b5000002000001000008000006000001000) (.leaf 0x1800000d00000100000200000300000100000500097c00000100097b00097a000001000006000002000001000979000)) (.leaf 0x1700000100000200000300000100000500000900000100000a000637000001000636000002000001000635000004000))) (.branch (.branch (.branch (.leaf 0x300000800000100000a0001c30000010001c20000020000010001c10000040000010000020000070000010001c0000) (.leaf 0x8ad0000010000030008ac0000010000080008ab00000100000600000200000100000a0008aa0000010000020008a9000)) (.leaf 0x100000300001000000100055d00000700000100000a00000200000100001600055c000001000002000004000001000)) (.branch (.leaf 0x200000100000800000b0000010000020003a0000001000009000007000001000003000004000001000005000002000) (.leaf 0x600000200000100001d00000800000100000200070f00000100000a00070e00000100000300070d000001000005000))))) (.branch (.branch (.branch (.branch (.branch (.leaf 0x100000300000200000100007200000600000100000200000300000100007100007000000100006f000005000001000) (.leaf 0x90007a90000010000030000020000010007a80000140000010000020000030000010000170000080000010007a7000)) (.leaf 0x44b00000100000300000200000100044a000449000001000002000003000001000008000448000001000447000005000)) (.branch (.branch (.leaf 0x200027e00000100027d00000900000100027c00027b00000100000f000002000001000003000006000001000002000) (.leaf 0x300000100000200000d00000100000400094400000100000e000943000001000006000002000001000003000942000)) (.leaf 0x100000200060300000100060200060100000100000b0006000000010005ff0000020000010000030005fe000001000))) (.branch (.branch (.branch (.leaf 0x18500000100018400000300000100018300000200000100018200000600000100000200018100000100018000017f000) (.leaf 0x100087400000800000100000400000300000100000600000200000100087300000d000001000002000020000001000)) (.leaf 0x4000014000001000016000003000001000529000002000001000528000527000001000002000526000001000007000)) (.branch (.leaf 0x1000368000367000001000002000005000001000003000012000001000366000365000001000009000002000001000) (.leaf 0x20000010000040006d80000010000020000050000010000030006d70000010000070006d60000010006d5000002000)))) (.branch (.branch (.branch (.branch (.leaf 0x10400000400000100010300000200000100000500000600000100000200000a000001000004000102000001000008000) (.leaf 0x81300000100081200081100000100000600000200000100000500000400000100000200001200000100000b00000d000)) (.leaf 0x10000100004be00000100000d0000020000010000050004bd0000010000020004bc0000010004bb00000a000001000)) (.branch (.branch (.leaf 0x50000010000020000040000010002f40000030000010002f30002f20000010002f1000002000001000004000006000) (.leaf 0x10000030000050000010000020009b10000010009b00000030000010009af000004000001000006000002000001000)) (.leaf 0x300000500000100000200001400000100000f00000300000100066f00066e00000100000700000200000100066d000))) (.branch (.branch (.branch (.leaf 0x1000205000004000001000003000204000001000203000002000001000202000003000001000002000009000001000) (.leaf 0x20000130000010008de00000f00000100000300000d0000010000060000020000010008dd000003000001000002000)) (.leaf 0x59100000100001400059000000100000300000400000100058f00000200000100001c00000300000100000200000a000)) (.branch (.leaf 0xb0000020000010000090000040000010000020003da0000010003d900000500000100000d00000a000001000003000) (.leaf 0x1000006000002000001000745000010000001000002000004000001000007000005000001000744000743000001000)))))) (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 0x4b00000100004a000005000001000049000003000001000048000002000001000007000047000001000002000046000) (.leaf 0x100000200079100000100079000000500000100000400000300000100078f00000200000100078e000007000001000)) (.leaf 0x200042b00000100000400000500000100042a00000300000100000d000002000001000006000016000001000002000)) (.branch (.branch (.leaf 0x100000400000200000100000600000c00000100000200025e00000100000300025d00000100001100025c000001000) (.leaf 0xa000008000001000929000002000001000009000928000001000002000007000001000003000012000001000016000)) (.leaf 0x5e900000100000f0000020000010000040005e80000010000020005e70000010000030005e600000100000e0005e5000))) (.branch (.branch (.branch (.leaf 0x400000300000100000200016700000100000c000166000001000007000165000001000009000002000001000003000) (.leaf 0x200000100000500000300000100000200086100000100000400086000000100085f00000700000100085e000002000)) (.leaf 0x100000500000300000100000200050e00000100001a00050d00000100000800050c00000100050b000002000001000)) (.branch (.leaf 0x1100000100000400034a000001000003000002000001000006000008000001000002000003000001000012000014000) (.leaf 0xc0006b90000010006b800000e0000010000030000020000010000110006b700000100000200000300000100000b000)))) (.branch (.branch (.branch (.branch (.leaf 0x10000020000080000010000dd0000040000010000030000050000010000070000020000010000dc000003000001000) (.leaf 0x7f90007f80000010000020007f700000100000800000900000100000300000500000100001c0000020000010007f6000)) (.leaf 0x900000100000200000f00000100000d00049f000001000003000004000001000011000002000001000006000003000)) (.branch (.branch (.leaf 0x2d60002d50000010000080000020000010000060000040000010000020002d40000010002d30002d2000001000005000) (.leaf 0xd00000100001500099600000100001f000002000001000995000007000001000002000994000001000993000004000)) (.leaf 0x100065200065100000100065000000200000100064f00064e00000100000200000400000100064d000015000001000))) (.branch (.branch (.branch (.leaf 0x20000010000030001e10000010000020000040000010000070000030000010001e000000e000001000008000002000) (.leaf 0x100001600000200000100000300001500000100000200000d0000010008c20000030000010008c1000004000001000)) (.leaf 0x700000200000100000300001a000001000002000576000001000009000003000001000010000575000001000574000)) (.branch (.leaf 0x10003bd0003bc0000010000070003bb0000010003ba0000020000010000060003b90000010000020003b8000001000) (.leaf 0x300000100072b00072a000001000729000728000001000727000002000001000015000004000001000002000007000))))) (.branch (.branch (.branch (.branch (.branch (.leaf 0x2000007000001000003000099000001000098000097000001000096000002000001000005000004000001000002000) (.leaf 0xb00000100000200000800000100000300000a00000100001100000c0000010007c100000200000100000500000e000)) (.leaf 0x100000200000a00000100000300000900000100000d00000e000001000466000002000001000005000465000001000)) (.branch (.branch (.leaf 0x300000100029a000002000001000006000005000001000002000299000001000298000297000001000003000004000) (.leaf 0x100000400000300000100000800000200000100000c00000500000100000200001f00000100000b00095c000001000)) (.leaf 0x62000000300000100061f00000200000100061e00000500000100000200061d00000100061c000010000001000003000))) (.branch (.branch (.branch (.leaf 0x10000060001a70000010000020000030000010000090001a600000100000b0000080000010001a5000002000001000) (.leaf 0x300000200000100002100088d00000100000200000300000100088c00000d00000100001800088b000001000008000)) (.leaf 0x200000100054400000a00000100000200000300000100054300054200000100054100000c000001000009000002000)) (.branch (.leaf 0x38800000a00000100000500001500000100038700000200000100000300038600000100000200038500000100000d000) (.leaf 0x10000180006f000000100000500000a0000010006ef000002000001000003000012000001000002000008000001000)))) (.branch (.branch (.branch (.branch (.leaf 0x700000100000200012400000100000800012300000100000400012200000100000300000200000100000a000121000) (.leaf 0x100083000000900000100000200000400000100082f00082e00000100000e000019000001000003000002000001000)) (.leaf 0x4d90000040000010000020004d80000010004d70000080000010004d60004d5000001000003000002000001000006000)) (.branch (.branch (.leaf 0x100000300031000000100030f00000200000100000600000300000100000200000500000100000f00030e000001000) (.leaf 0x50009ca0000010000030009c90000010000110000020000010009c80000030000010000020000050000010009c7000)) (.leaf 0x686000001000003000004000001000685000002000001000008000003000001000002000005000001000004000684000))) (.branch (.branch (.branch (.leaf 0x22400000200000100000600000b00000100000200001000000100000400022300000100022200000300000100000a000) (.leaf 0xe0000010008f90000020000010008f80000040000010000020008f70000010000090008f60000010008f5000003000)) (.leaf 0x10005ae0000020000010000090005ad0000010000020005ac00000100001100000f000001000004000003000001000)) (.branch (.leaf 0x40000010003f40000030000010003f30000160000010000050000020000010000040003f2000001000002000009000) (.leaf 0x200076000000100075f00000300000100000b00001c00000100000500000200000100075e00075d000001000002000))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 0x1000004000035000001000005000002000001000034000033000001000002000032000001000031000030000001000) (.leaf 0x300001e00000100078300078200000100000500000200000100000400078100000100000200000b000001000006000)) (.leaf 0x42000000100041f00000800000100000400000200000100041e00041d00000100000200041c00000100041b000007000)) (.branch (.branch (.leaf 0x700025100000100000200000d00000100025000024f00000100000300001100000100024e000002000001000009000) (.leaf 0x200000100091d00000700000100000200000600000100091c00091b00000100000300002100000100091a000002000)) (.leaf 0x10005d90005d80000010000020000160000010000040005d70000010000030000070000010005d6000002000001000))) (.branch (.branch (.branch (.leaf 0x300000100000400015500000100015400000900000100015300000200000100015200000d000001000002000151000) (.leaf 0x100000200000300000100085400000700000100001300085300000100000400000200000100085200000e000001000)) (.leaf 0x200000300000100000600050200000100000400000e00000100050100000200000100000b000007000001000002000)) (.branch (.leaf 0x100034100000200000100000300034000000100000200000500000100033f00000300000100033e000008000001000) (.leaf 0x6ac0000010000090000020000010000030000110000010000020000050000010000060000030000010006ab0006aa000)))) (.branch (.branch (.branch (.branch (.leaf 0xce0000cd00000100000700000a0000010000030000020000010000050000cc0000010000020000030000010000cb000) (.leaf 0x60000010007ec0007eb00000100001e00000700000100000300000200000100000500000a000001000002000003000)) (.leaf 0x1000006000494000001000493000492000001000003000002000001000005000004000001000002000003000001000)) (.branch (.branch (.leaf 0x200000100000c00000300000100000200000a00000100000800000400000100000f0002c30000010002c2000002000) (.leaf 0x100098800000200000100098700000300000100000200000600000100098600098500000100001a00000a000001000)) (.leaf 0x644000002000001000013000003000001000002000643000001000006000007000001000009000004000001000642000))) (.branch (.branch (.branch (.leaf 0x10000020001d30000010001d200000a0000010001d10000030000010001d00000020000010001cf0001ce000001000) (.leaf 0x80008b60000010000020000060000010008b50008b400000100000e0000030000010008b30000020000010008b2000)) (.leaf 0x56c00000100000200000900000100000600000b00000100056b00000300000100056a000002000001000569000568000)) (.branch (.leaf 0x500000c0000010003ac0000020000010003ab00000a0000010000020000040000010000030000050000010003aa000) (.leaf 0x100000500001200000100071b00000200000100071a00000700000100000200000a000001000003000004000001000))))) (.branch (.branch (.branch (.branch (.branch (.leaf 0x5000001000003000086000001000085000002000001000084000003000001000002000083000001000082000004000) (.leaf 0x10000040000050000010000030000110000010007b600000200000100000b0000030000010000020007b5000001000)) (.leaf 0x6000005000001000003000458000001000008000002000001000457000003000001000002000456000001000455000)) (.branch (.branch (.leaf 0x100028a00000d00000100000200000800000100000500000b00000100000900000e000001000003000002000001000) (.leaf 0x953000002000001000004000012000001000002000006000001000005000952000001000007000951000001000003000)) (.leaf 0x200000100000a00061200000100000200061100000100000500061000000100060f000016000001000003000002000))) (.branch (.branch (.branch (.leaf 0x200000900000100000f000003000001000198000197000001000196000002000001000195000194000001000002000) (.leaf 0x1400000100000200000600000100000a00000300000100087f00087e00000100001e000002000001000007000009000)) (.leaf 0x1000002000537000001000006000003000001000536000009000001000535000002000001000015000534000001000)) (.branch (.leaf 0x378000001000377000002000001000012000376000001000002000011000001000016000013000001000375000003000) (.leaf 0x40006e300000100000a0000020000010006e20000150000010000020006e10000010000060006e00000010006df000)))) (.branch (.branch (.branch (.branch (.leaf 0x100011500011400000100011300000500000100011200000200000100000300000900000100000200000c000001000) (.leaf 0x200000600000100082100000b00000100000c000004000001000012000002000001000003000820000001000002000)) (.leaf 0x120000010000060000040000010004cc0000050000010004cb00000200000100000300000800000100000200000b000)) (.branch (.branch (.leaf 0x3000002000001000306000305000001000002000003000001000304000303000001000004000302000001000301000) (.leaf 0x9bc00000100000300000200000100001d0009bb0000010000020000030000010000070009ba000001000005000008000)) (.leaf 0x100000300000200000100067a000004000001000002000003000001000006000679000001000005000678000001000))) (.branch (.branch (.branch (.leaf 0x400000100000200021300000100000300000d00000100021200021100000100000400000200000100000b000005000) (.leaf 0x10000140008ed0000010000020000060000010000030000040000010000170008ec000001000007000002000001000)) (.leaf 0xf00000800000100000200000400000100000300001100000100000c00059f00000100059e000002000001000004000)) (.branch (.leaf 0x10003e90000030000010003e80000020000010000170003e700000100000200000c0000010000040003e6000001000) (.leaf 0x754000001000008000003000001000013000002000001000753000017000001000002000752000001000006000751000)))))) (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 0x300006000000100000200005f00000100005e00000300000100000600005d00000100005c000002000001000005000) (.leaf 0x200000100000300079b00000100000200079a00000100079900000300000100000e000798000001000019000002000)) (.leaf 0x100000300043b00000100000200043a000001000439000003000001000007000438000001000437000002000001000)) (.branch (.branch (.leaf 0x600000100026e00000d00000100026d00000200000100026c00000500000100000200026b000001000007000008000) (.leaf 0x100002100000a000001000937000936000001000004000002000001000012000005000001000002000935000001000)) (.leaf 0x5f50000120000010000040005f40000010000070000020000010005f300000500000100000200000f00000100001d000))) (.branch (.branch (.branch (.leaf 0x100017600000200000100017500017400000100000200017300000100017200000d000001000006000171000001000) (.leaf 0x700000500000100000900000200000100000400000800000100000200001e000001000869000868000001000867000)) (.leaf 0x500000100000400000200000100000800051d00000100000200051c00000100051b00000600000100051a000013000)) (.branch (.leaf 0x2000358000001000011000006000001000003000009000001000357000002000001000007000003000001000002000) (.leaf 0x10000020006ca00000100000400000b0000010000030006c90000010006c80000020000010006c7000003000001000)))) (.branch (.branch (.branch (.branch (.leaf 0x20000010000f10000040000010000020000f000000100000300000b0000010000060000ef000001000004000002000) (.leaf 0x1000007000002000001000804000803000001000002000802000001000003000004000001000009000801000001000)) (.leaf 0x130000020000010004ae0004ad00000100000200000400000100000300000600000100000a0000170000010004ac000)) (.branch (.branch (.leaf 0x10000050000060000010002e200000300000100000c00000200000100000a000013000001000002000005000001000) (.leaf 0x20009a10000010000050000100000010009a000000300000100099f00000200000100099e000004000001000002000)) (.leaf 0x800000100000500000c00000100000700000300000100066000000200000100000b00065f000001000002000005000))) (.branch (.branch (.branch (.leaf 0x1f50001f40000010000030000020000010001f300000d0000010000020000030000010001f20001f1000001000004000) (.leaf 0xc0000010008d00008cf0000010000030000020000010000130008ce00000100000200000300000100001e0008cd000)) (.leaf 0x100001100001500000100000300000200000100000700000400000100000200000300000100000a000006000001000)) (.branch (.leaf 0x30000010000020003cc0000010003cb00000400000100001500000e0000010000050000020000010000030003ca000) (.leaf 0x10000003000001000002000009000001000737000019000001000016000004000001000005000002000001000003000))))) (.branch (.branch (.branch (.branch (.branch (.leaf 0x10000ab0000aa0000010000020000a90000010000a80000070000010000060000030000010000a7000002000001000) (.leaf 0x50000020000010007d100001e0000010000020007d00000010007cf0007ce0000010007cd0000030000010007cc000)) (.leaf 0x2000001000011000475000001000002000474000001000473000006000001000009000003000001000472000002000)) (.branch (.branch (.leaf 0x2ac0000030000010002ab0000070000010002aa0000020000010002a90002a8000001000002000004000001000003000) (.leaf 0x96c00000100096b00000300000100096a00096900000100096800000200000100096700000e00000100000200001c000)) (.leaf 0x100062b00000300000100000f00000e00000100062a00000200000100062900001800000100000200000b000001000))) (.branch (.branch (.branch (.leaf 0xb0000010001b60000020000010001b500000300000100000200000d0000010001b40000040000010000060001b3000) (.leaf 0x100000300000f00000100089c00000200000100089b00000300000100000200089a000001000899000898000001000)) (.leaf 0x300055100000100055000000200000100054f00000300000100000200054e00000100054d00000600000100000e000)) (.branch (.leaf 0x100000200000500000100039300000600000100000800039200000100000300000200000100000b000004000001000) (.leaf 0x70100000100000200000500000100070000001a0000010000120000080000010000030000020000010006ff0006fe000)))) (.branch (.branch (.branch (.branch (.leaf 0x800000200000100000500013400000100000200000700000100013300013200000100000300000d000001000131000) (.leaf 0x300000100083d00000200000100000500001d00000100000200083c00000100000c00001500000100000300083b000)) (.leaf 0x100000900000200000100000500000f0000010000020004e50000010000040000060000010000030004e4000001000)) (.branch (.branch (.leaf 0x32000000100000300000600000100031f00031e00000100000400000200000100031d00000900000100000200031c000) (.leaf 0x100000200001900000100000300000400000100000e0009d40000010000130000020000010009d3000022000001000)) (.leaf 0x200000400000100000300069000000100068f00068e00000100001a00000200000100000400000c000001000002000))) (.branch (.branch (.branch (.leaf 0x1000233000232000001000011000002000001000003000231000001000002000230000001000005000003000001000) (.leaf 0x90700090600000100001000000400000100001800000200000100000300000c00000100000200001d000001000004000)) (.leaf 0x40000010000130005bc0000010005bb0000020000010000030005ba0000010000020005b9000001000005000003000)) (.branch (.leaf 0x4030000070000010000020000030000010004020000050000010000040004010000010004000000020000010003ff000) (.leaf 0x100076b00000400000100000200000300000100076a000005000001000769000768000001000004000002000001000))))))))))

/-- Navigate by the low-order bits of the block number, then extract the requested field. -/
def entryAt (tree : FactorTree) (width i : Nat) : Nat :=
  (tree.read (i/32) >>> (width*(i%32))) % 2^width

def primeLabel (i : Nat) : Nat := entryAt primeData 15 i

/-- Read one proposed prime index, then continue with the remaining quotient. The shortcut
starts at index 35. The product and every returned row membership are checked separately. -/
def indexFactors : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, n =>
    if n < 2 then [] else
    let i := entryAt spfData 12 n
    if 35 ≤ i then [i] else i :: indexFactors fuel (n/primeLabel i)

/-- Bit k selects the number first + k from the interval. -/
def selectedCols (first size mask : Nat) : List Nat :=
  ((List.range size).filter fun k => mask.testBit k).map (fun k => first+k)

/-- The input bits select column values. A single numeric check for each selected column
certifies its factorization and its membership among the available rows. -/
theorem packedFamily {p m : Nat} (base cols : List Nat) (R skip : Nat)
    (vbase : Valid p m base) (sorted : increasingFrom p cols=true)
    (upper : ∀ x∈cols, x ≤ m) (dj : ∀ a∈base, ∀ b∈cols, a≠b)
    (check : cols.all (fun x => let f:=indexFactors 16 x
      (f.map primeLabel).prod==x && f.all (fun j => decide (j < R ∧ j≠skip)))=true) :
    ∃ family : List (List Nat),
      2^(cols.length - 2*(((List.range R).filter (fun j => decide (j≠skip))).length)) ≤ family.length ∧
      (∀ S∈family, Valid p m S) ∧ family.Pairwise (fun S T => ¬∀ n, n∈S ↔ n∈T) := by
  let L := (List.range R).filter (fun j => decide (j≠skip))
  let rows := L.map primeLabel
  let fac (x : Nat) := (indexFactors 16 x).map primeLabel
  have ok (x : Nat) (hx : x∈cols) := List.all_eq_true.mp check x hx
  have order := increasing_spec cols p sorted
  have ans := family_from_factorizations base cols rows fac vbase order.1 dj
    (fun x hx => ⟨Nat.le_of_lt (order.2 x hx),upper x hx⟩)
    (fun x hx => by
      have h := ok x hx
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact h.1)
    (fun x hx q hq => by
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      have h := ok x hx
      simp only [Bool.and_eq_true] at h
      have hrow := List.all_eq_true.mp h.2 j hj
      have bound : j < R ∧ j≠skip := of_decide_eq_true hrow
      exact List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr bound.1,decide_eq_true bound.2⟩,rfl⟩)
  simpa only [rows,List.length_map,L] using ans

end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem productFamily149 : ∃ family : List (List Nat),
    2^163 ≤ family.length ∧ (∀ S ∈ family, Valid 149 447 S) ∧
    family.Pairwise (fun S T => ¬∀ n, n ∈ S ↔ n ∈ T) := by
  let base : List Nat := [149, 288, 298, 447]
  let cols := selectedCols 150 297 0x1ddf5ff5ff7f77f7ddf7dfdf75ff7dfff75dfef7bd77d7df7dff5f75fffffffffffffffffff
  have v : Valid 149 447 base :=
    ⟨by decide,by decide,by decide,by decide, 1788, by decide⟩
  have data := packedFamily base cols 48 34 v (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have count : cols.length - 2*(((List.range 48).filter (fun j => decide (j ≠ 34))).length) = 163 := by decide +kernel
  rwa [count] at data
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem optimal149 : ∀ (m : Nat) (s : List Nat), Valid 149 m s → 447 ≤ m :=
  fun _ _ h => prime_endpoint_lower (atomic_of_small_divisors (by decide) (by decide +kernel)) (by decide) h
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem productFamily151 : ∃ family : List (List Nat),
    2^166 ≤ family.length ∧ (∀ S ∈ family, Valid 151 453 S) ∧
    family.Pairwise (fun S T => ¬∀ n, n ∈ S ↔ n ∈ T) := by
  let base : List Nat := [151, 288, 302, 453]
  let cols := selectedCols 152 301 0x1df77d7fd7fdfddfdf77df7f7dd7fdf7ffdd77bfdef5df5f7df7fd7dd7ffffffffffffffffff
  have v : Valid 151 453 base :=
    ⟨by decide,by decide,by decide,by decide, 1812, by decide⟩
  have data := packedFamily base cols 48 35 v (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have count : cols.length - 2*(((List.range 48).filter (fun j => decide (j ≠ 35))).length) = 166 := by decide +kernel
  rwa [count] at data
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem optimal151 : ∀ (m : Nat) (s : List Nat), Valid 151 m s → 453 ≤ m :=
  fun _ _ h => prime_endpoint_lower (atomic_of_small_divisors (by decide) (by decide +kernel)) (by decide) h
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem productFamily157 : ∃ family : List (List Nat),
    2^171 ≤ family.length ∧ (∀ S ∈ family, Valid 157 471 S) ∧
    family.Pairwise (fun S T => ¬∀ n, n ∈ S ↔ n ∈ T) := by
  let base : List Nat := [157, 288, 314, 471]
  let cols := selectedCols 158 313 0x1dd77f7ddf5ff5ff7f77f7ddf7dfdf75ff7dfff65dfff7bd77d7df7dff5ffffffffffffffffffff
  have v : Valid 157 471 base :=
    ⟨by decide,by decide,by decide,by decide, 1884, by decide⟩
  have data := packedFamily base cols 51 36 v (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have count : cols.length - 2*(((List.range 51).filter (fun j => decide (j ≠ 36))).length) = 171 := by decide +kernel
  rwa [count] at data
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem optimal157 : ∀ (m : Nat) (s : List Nat), Valid 157 m s → 471 ≤ m :=
  fun _ _ h => prime_endpoint_lower (atomic_of_small_divisors (by decide) (by decide +kernel)) (by decide) h
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem productFamily163 : ∃ family : List (List Nat),
    2^179 ≤ family.length ∧ (∀ S ∈ family, Valid 163 489 S) ∧
    family.Pairwise (fun S T => ¬∀ n, n ∈ S ↔ n ∈ T) := by
  let base : List Nat := [163, 288, 326, 489]
  let cols := selectedCols 164 325 0x17f7ff75dfdf77d7fd7fdfddfdf77df7f7dd7fdf7bfdd77ffdef5df5f7df7fffffffffffffffffffff
  have v : Valid 163 489 base :=
    ⟨by decide,by decide,by decide,by decide, 1956, by decide⟩
  have data := packedFamily base cols 53 37 v (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have count : cols.length - 2*(((List.range 53).filter (fun j => decide (j ≠ 37))).length) = 179 := by decide +kernel
  rwa [count] at data
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem optimal163 : ∀ (m : Nat) (s : List Nat), Valid 163 m s → 489 ≤ m :=
  fun _ _ h => prime_endpoint_lower (atomic_of_small_divisors (by decide) (by decide +kernel)) (by decide) h
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem productFamily167 : ∃ family : List (List Nat),
    2^185 ≤ family.length ∧ (∀ S ∈ family, Valid 167 501 S) ∧
    family.Pairwise (fun S T => ¬∀ n, n ∈ S ↔ n ∈ T) := by
  let base : List Nat := [167, 288, 334, 501]
  let cols := selectedCols 168 333 0x17f77f7ff75dfdf77d7fd7fdfddfdf77df7f7dd7fdb7ffdd77ffdef5df5f7df7ffffffffffffffffffff
  have v : Valid 167 501 base :=
    ⟨by decide,by decide,by decide,by decide, 2004, by decide⟩
  have data := packedFamily base cols 53 38 v (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have count : cols.length - 2*(((List.range 53).filter (fun j => decide (j ≠ 38))).length) = 185 := by decide +kernel
  rwa [count] at data
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem optimal167 : ∀ (m : Nat) (s : List Nat), Valid 167 m s → 501 ≤ m :=
  fun _ _ h => prime_endpoint_lower (atomic_of_small_divisors (by decide) (by decide +kernel)) (by decide) h
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem productFamily173 : ∃ family : List (List Nat),
    2^193 ≤ family.length ∧ (∀ S ∈ family, Valid 173 519 S) ∧
    family.Pairwise (fun S T => ¬∀ n, n ∈ S ↔ n ∈ T) := by
  let base : List Nat := [173, 288, 346, 519]
  let cols := selectedCols 174 345 0x1ff7ddfddfdffdd77f7ddf5ff5ff7f77f7ddf7dfdf74ff7dfff75dfff7bd77d7dffffffffffffffffffffff
  have v : Valid 173 519 base :=
    ⟨by decide,by decide,by decide,by decide, 2076, by decide⟩
  have data := packedFamily base cols 55 39 v (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have count : cols.length - 2*(((List.range 55).filter (fun j => decide (j ≠ 39))).length) = 193 := by decide +kernel
  rwa [count] at data
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem optimal173 : ∀ (m : Nat) (s : List Nat), Valid 173 m s → 519 ≤ m :=
  fun _ _ h => prime_endpoint_lower (atomic_of_small_divisors (by decide) (by decide +kernel)) (by decide) h
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem productFamily179 : ∃ family : List (List Nat),
    2^202 ≤ family.length ∧ (∀ S ∈ family, Valid 179 537 S) ∧
    family.Pairwise (fun S T => ¬∀ n, n ∈ S ↔ n ∈ T) := by
  let base : List Nat := [179, 288, 358, 537]
  let cols := selectedCols 180 357 0x1fff5ffdf77f77f7ff75dfdf77d7fd7fdfddfdf77df7f3dd7fdf7ffdd77ffdef5df5ffffffffffffffffffffff
  have v : Valid 179 537 base :=
    ⟨by decide,by decide,by decide,by decide, 2148, by decide⟩
  have data := packedFamily base cols 56 40 v (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have count : cols.length - 2*(((List.range 56).filter (fun j => decide (j ≠ 40))).length) = 202 := by decide +kernel
  rwa [count] at data
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem optimal179 : ∀ (m : Nat) (s : List Nat), Valid 179 m s → 537 ≤ m :=
  fun _ _ h => prime_endpoint_lower (atomic_of_small_divisors (by decide) (by decide +kernel)) (by decide) h
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem productFamily193 : ∃ family : List (List Nat),
    2^218 ≤ family.length ∧ (∀ S ∈ family, Valid 193 579 S) ∧
    family.Pairwise (fun S T => ¬∀ n, n ∈ S ↔ n ∈ T) := by
  let base : List Nat := [193, 288, 386, 579]
  let cols := selectedCols 194 385 0x17d7df7fdf7fffd7ff7ddfddfdffdd77f7ddf5ff5ff7f77f6ddf7dfdf75ff7dfff75dfff7bfffffffffffffffffffffff
  have v : Valid 193 579 base :=
    ⟨by decide,by decide,by decide,by decide, 2316, by decide⟩
  have data := packedFamily base cols 61 43 v (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have count : cols.length - 2*(((List.range 61).filter (fun j => decide (j ≠ 43))).length) = 218 := by decide +kernel
  rwa [count] at data
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem optimal193 : ∀ (m : Nat) (s : List Nat), Valid 193 m s → 579 ≤ m :=
  fun _ _ h => prime_endpoint_lower (atomic_of_small_divisors (by decide) (by decide +kernel)) (by decide) h
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem productFamily211 : ∃ family : List (List Nat),
    2^241 ≤ family.length ∧ (∀ S ∈ family, Valid 211 633 S) ∧
    family.Pairwise (fun S T => ¬∀ n, n ∈ S ↔ n ∈ T) := by
  let base : List Nat := [211, 288, 422, 633]
  let cols := selectedCols 212 421 0x17ff5df7d7df7fdf5f7dff7dffff5ffdf77f77f7ff75dfdf77d7f97fdfddfdf77df7f7dd7fdf7ffdffffffefffffffffffffffffff
  have v : Valid 211 633 base :=
    ⟨by decide,by decide,by decide,by decide, 2532, by decide⟩
  have data := packedFamily base cols 65 46 v (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have count : cols.length - 2*(((List.range 65).filter (fun j => decide (j ≠ 46))).length) = 241 := by decide +kernel
  rwa [count] at data
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem optimal211 : ∀ (m : Nat) (s : List Nat), Valid 211 m s → 633 ≤ m :=
  fun _ _ h => prime_endpoint_lower (atomic_of_small_divisors (by decide) (by decide +kernel)) (by decide) h
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem productFamily223 : ∃ family : List (List Nat),
    2^257 ≤ family.length ∧ (∀ S ∈ family, Valid 223 669 S) ∧
    family.Pairwise (fun S T => ¬∀ n, n ∈ S ↔ n ∈ T) := by
  let base : List Nat := [223, 288, 446, 669]
  let cols := selectedCols 224 445 0x1fd7df75ff7ff5df7d7df7fdf5f7dff7dffff5ffdf77f77f7ff75dfdb77d7fd7fdfddfdf77df7f7dd7fdfffffffffffeffffffffffffffff
  have v : Valid 223 669 base :=
    ⟨by decide,by decide,by decide,by decide, 2676, by decide⟩
  have data := packedFamily base cols 67 47 v (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have count : cols.length - 2*(((List.range 67).filter (fun j => decide (j ≠ 47))).length) = 257 := by decide +kernel
  rwa [count] at data
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem optimal223 : ∀ (m : Nat) (s : List Nat), Valid 223 m s → 669 ≤ m :=
  fun _ _ h => prime_endpoint_lower (atomic_of_small_divisors (by decide) (by decide +kernel)) (by decide) h
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem productFamily239 : ∃ family : List (List Nat),
    2^279 ≤ family.length ∧ (∀ S ∈ family, Valid 239 717 S) ∧
    family.Pairwise (fun S T => ¬∀ n, n ∈ S ↔ n ∈ T) := by
  let base : List Nat := [239, 288, 478, 717]
  let cols := selectedCols 240 477 0x1fdfdff7f7ddffd7df75ff7ff5df7d7df7fdf5f7dff7dffff5ffdf77f77f3ff75dfdf77d7fd7fdfddfdf77df7f7ffffffffffffffffeffffffffffff
  have v : Valid 239 717 base :=
    ⟨by decide,by decide,by decide,by decide, 2868, by decide⟩
  have data := packedFamily base cols 71 51 v (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have count : cols.length - 2*(((List.range 71).filter (fun j => decide (j ≠ 51))).length) = 279 := by decide +kernel
  rwa [count] at data
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem optimal239 : ∀ (m : Nat) (s : List Nat), Valid 239 m s → 717 ≤ m :=
  fun _ _ h => prime_endpoint_lower (atomic_of_small_divisors (by decide) (by decide +kernel)) (by decide) h
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem productFamily269 : ∃ family : List (List Nat),
    2^319 ≤ family.length ∧ (∀ S ∈ family, Valid 269 807 S) ∧
    family.Pairwise (fun S T => ¬∀ n, n ∈ S ↔ n ∈ T) := by
  let base : List Nat := [269, 288, 538, 807]
  let cols := selectedCols 270 537 0x1ff7fdfff77f77dfddf7dfdff7f7fdfdf77ff5f7dd7fdffd77df5f7dff7d7df7fdf6fffd7ff7ddfddfdffdd77f7ddf5ff5ff7fffffffffffffffffffffffffffffbffff
  have v : Valid 269 807 base :=
    ⟨by decide,by decide,by decide,by decide, 3228, by decide⟩
  have data := packedFamily base cols 79 56 v (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have count : cols.length - 2*(((List.range 79).filter (fun j => decide (j ≠ 56))).length) = 319 := by decide +kernel
  rwa [count] at data
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem optimal269 : ∀ (m : Nat) (s : List Nat), Valid 269 m s → 807 ≤ m :=
  fun _ _ h => prime_endpoint_lower (atomic_of_small_divisors (by decide) (by decide +kernel)) (by decide) h
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem productFamily307 : ∃ family : List (List Nat),
    2^367 ≤ family.length ∧ (∀ S ∈ family, Valid 307 921 S) ∧
    family.Pairwise (fun S T => ¬∀ n, n ∈ S ↔ n ∈ T) := by
  let base : List Nat := [307, 320, 614, 900, 921]
  let cols := selectedCols 308 613 0x17f77efff75dfff75dfff7fd75ff5ffdff7ffddfddf7f77df7f7fdfdff7f7ddffd7df75ff7ff59f7d7df7fdf5f7dff7dffff5ffdf77f77f7ff75ffffffffffffffffffffffffffffffffffefff
  have v : Valid 307 921 base :=
    ⟨by decide,by decide,by decide,by decide, 36840, by decide⟩
  have data := packedFamily base cols 88 62 v (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have count : cols.length - 2*(((List.range 88).filter (fun j => decide (j ≠ 62))).length) = 367 := by decide +kernel
  rwa [count] at data
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem optimal307 : ∀ (m : Nat) (s : List Nat), Valid 307 m s → 921 ≤ m :=
  fun _ _ h => prime_endpoint_lower (atomic_of_small_divisors (by decide) (by decide +kernel)) (by decide) h
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem productFamily359 : ∃ family : List (List Nat),
    2^438 ≤ family.length ∧ (∀ S ∈ family, Valid 359 1077 S) ∧
    family.Pairwise (fun S T => ¬∀ n, n ∈ S ↔ n ∈ T) := by
  let base : List Nat := [359, 718, 972, 1077]
  let cols := selectedCols 360 717 0x1fdf5ff5ff7d7fd7ddffdf7f7de77ffdf7ddfdff7f77ffff75dfff75dfff7fd75ff5ffdff7ffddfddf7f77df7f3fdfdff7f7ddffd7df75ff7ff5df7d7df7fdf5f7dff7dfffffffffffffffffffffffffffffffffffffffffffff
  have v : Valid 359 1077 base :=
    ⟨by decide,by decide,by decide,by decide, 6462, by decide⟩
  have data := packedFamily base cols 99 71 v (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have count : cols.length - 2*(((List.range 99).filter (fun j => decide (j ≠ 71))).length) = 438 := by decide +kernel
  rwa [count] at data
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem optimal359 : ∀ (m : Nat) (s : List Nat), Valid 359 m s → 1077 ≤ m :=
  fun _ _ h => prime_endpoint_lower (atomic_of_small_divisors (by decide) (by decide +kernel)) (by decide) h
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem productFamily431 : ∃ family : List (List Nat),
    2^534 ≤ family.length ∧ (∀ S ∈ family, Valid 431 1293 S) ∧
    family.Pairwise (fun S T => ¬∀ n, n ∈ S ↔ n ∈ T) := by
  let base : List Nat := [431, 862, 972, 1293]
  let cols := selectedCols 432 861 0x15f75ffff7fdffdf5f7ddffdfdf7dff7f7fd7ffffdf7dfdf7dd77fffdf5ff5ff7d7fd7ddffdf7f7de77ffdf7ddfdff7f77ffff75dfff35dfff7fd75ff5ffdff7ffddfddf7f77df7f7fdfdff7f7ddffd7df7fffffffffffffffffffffffffffffffffffffffffffffffffffff
  have v : Valid 431 1293 base :=
    ⟨by decide,by decide,by decide,by decide, 7758, by decide⟩
  have data := packedFamily base cols 117 82 v (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have count : cols.length - 2*(((List.range 117).filter (fun j => decide (j ≠ 82))).length) = 534 := by decide +kernel
  rwa [count] at data
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem optimal431 : ∀ (m : Nat) (s : List Nat), Valid 431 m s → 1293 ≤ m :=
  fun _ _ h => prime_endpoint_lower (atomic_of_small_divisors (by decide) (by decide +kernel)) (by decide) h
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem productFamily521 : ∃ family : List (List Nat),
    2^658 ≤ family.length ∧ (∀ S ∈ family, Valid 521 1563 S) ∧
    family.Pairwise (fun S T => ¬∀ n, n ∈ S ↔ n ∈ T) := by
  let base : List Nat := [521, 972, 1042, 1563]
  let cols := selectedCols 522 1041 0x1df77dffdfdffdffdf75d7fdffdf5dfdf75dfff7fdffff7f7df7fffffffdf5ffdd77d7dd7fffdff7ff7d7df77ff7f7df7fdfdff5fffff7df7f7df75dffff7d7fd7edf5ff5f77ff7dfdf79dfff7df77f7fdfddffffdd77ffdd77ffdff5d7fd7ff7fdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  have v : Valid 521 1563 base :=
    ⟨by decide,by decide,by decide,by decide, 9378, by decide⟩
  have data := packedFamily base cols 137 97 v (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have count : cols.length - 2*(((List.range 137).filter (fun j => decide (j ≠ 97))).length) = 658 := by decide +kernel
  rwa [count] at data
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem optimal521 : ∀ (m : Nat) (s : List Nat), Valid 521 m s → 1563 ≤ m :=
  fun _ _ h => prime_endpoint_lower (atomic_of_small_divisors (by decide) (by decide +kernel)) (by decide) h
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem productFamily641 : ∃ family : List (List Nat),
    2^826 ≤ family.length ∧ (∀ S ∈ family, Valid 641 1923 S) ∧
    family.Pairwise (fun S T => ¬∀ n, n ∈ S ↔ n ∈ T) := by
  let base : List Nat := [641, 972, 1282, 1923]
  let cols := selectedCols 642 1281 0x1ff7df7ff7fd75df7ffdfffdfdffdff7ff5df7fffdf7df7f7fd7ff7fd77fffff5df7ffff7fdf5f75f77ffddfddfdf77dffdfdffdffdf75d7fdffdf5dfdf75dfff7fdffff7f7df7fffffffdf5ffdd77d7cd7fffdff7ff7d7df77ff7f7df7fdfdff5fffff7df7f7df75dffff7d7fd7fdf5ff5f77ff7dfdf79dfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  have v : Valid 641 1923 base :=
    ⟨by decide,by decide,by decide,by decide, 11538, by decide⟩
  have data := packedFamily base cols 162 115 v (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have count : cols.length - 2*(((List.range 162).filter (fun j => decide (j ≠ 115))).length) = 826 := by decide +kernel
  rwa [count] at data
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem optimal641 : ∀ (m : Nat) (s : List Nat), Valid 641 m s → 1923 ≤ m :=
  fun _ _ h => prime_endpoint_lower (atomic_of_small_divisors (by decide) (by decide +kernel)) (by decide) h
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem productFamily809 : ∃ family : List (List Nat),
    2^1059 ≤ family.length ∧ (∀ S ∈ family, Valid 809 2427 S) ∧
    family.Pairwise (fun S T => ¬∀ n, n ∈ S ↔ n ∈ T) := by
  let base : List Nat := [809, 972, 1618, 2427]
  let cols := selectedCols 810 1617 0x1df7dffdf77d77dfff7ddf5f7ffffd7ff77df7f75fffdfdd7fff7f7ddfffffdffff7f7fd77d7fff5ffdff5d7ff7dff7ffdff5ff7dfdd77dfdf7ffffd7fff5ffff7df7ff7fd75df7ffdfffdfdffdff7ff5df7fffdf7df7f7fd7ff7fd77fffff5df7ffff7fdf4f75f77ffddfddfdf77dffdfdffdffdf75d7fdffdf5dfdf75dfff7fdffff7f7df7fffffffdf5ffdd77d7dd7fffdff7ff7d7df7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffff
  have v : Valid 809 2427 base :=
    ⟨by decide,by decide,by decide,by decide, 14562, by decide⟩
  have data := packedFamily base cols 198 139 v (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have count : cols.length - 2*(((List.range 198).filter (fun j => decide (j ≠ 139))).length) = 1059 := by decide +kernel
  rwa [count] at data
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem optimal809 : ∀ (m : Nat) (s : List Nat), Valid 809 m s → 2427 ≤ m :=
  fun _ _ h => prime_endpoint_lower (atomic_of_small_divisors (by decide) (by decide +kernel)) (by decide) h
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem productFamily1051 : ∃ family : List (List Nat),
    2^1407 ≤ family.length ∧ (∀ S ∈ family, Valid 1051 3153 S) ∧
    family.Pairwise (fun S T => ¬∀ n, n ∈ S ↔ n ∈ T) := by
  let base : List Nat := [1051, 2102, 2304, 3153]
  let cols := selectedCols 1052 2101 0x1fffdfffd7fdffffdf77ff7dffdfddfff77f7fd7ffffff5f7ddfff7ff7fdfdf7dff7f7fffddf7f7ddfff7fff5df5ffdff7ffddfdff5ff7d77f7dd77df7f75ff7ffdffddfdfffd7ff7ffffdf5f77f7fdffff7fffffddf7f7ff7ddfff7df7ff7ddf5df7ffdf77d7dfffff5efddf7dfdd7fff7f75fffdfdf77fffff7fffdfdff5df5fffd7fb7fd75ffdf7fdfff7fd7fdf7f75df7f7dfffff5fffd7fffdf7dffdff5d77dfff7fff7f7ff7fdffd77dffff7df7dfdff5ffdff5dfffffd77dffffdff7d7dd7ddfff77fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  have v : Valid 1051 3153 base :=
    ⟨by decide,by decide,by decide,by decide, 25224, by decide⟩
  have data := packedFamily base cols 248 176 v (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have count : cols.length - 2*(((List.range 248).filter (fun j => decide (j ≠ 176))).length) = 1407 := by decide +kernel
  rwa [count] at data
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem optimal1051 : ∀ (m : Nat) (s : List Nat), Valid 1051 m s → 3153 ≤ m :=
  fun _ _ h => prime_endpoint_lower (atomic_of_small_divisors (by decide) (by decide +kernel)) (by decide) h
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem productFamily1399 : ∃ family : List (List Nat),
    2^1649 ≤ family.length ∧ (∀ S ∈ family, Valid 1399 4197 S) ∧
    family.Pairwise (fun S T => ¬∀ n, n ∈ S ↔ n ∈ T) := by
  let base : List Nat := [1399, 2304, 2798, 4197]
  let cols := selectedCols 1400 2797 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  have v : Valid 1399 4197 base :=
    ⟨by decide,by decide,by decide,by decide, 33576, by decide⟩
  have data := packedFamily base cols 574 221 v (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have count : cols.length - 2*(((List.range 574).filter (fun j => decide (j ≠ 221))).length) = 1649 := by decide +kernel
  rwa [count] at data
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem optimal1399 : ∀ (m : Nat) (s : List Nat), Valid 1399 m s → 4197 ≤ m :=
  fun _ _ h => prime_endpoint_lower (atomic_of_small_divisors (by decide) (by decide +kernel)) (by decide) h
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem productFamily1621 : ∃ family : List (List Nat),
    2^1939 ≤ family.length ∧ (∀ S ∈ family, Valid 1621 4863 S) ∧
    family.Pairwise (fun S T => ¬∀ n, n ∈ S ↔ n ∈ T) := by
  let base : List Nat := [1621, 2304, 3242, 4863]
  let cols := selectedCols 1622 3241 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  have v : Valid 1621 4863 base :=
    ⟨by decide,by decide,by decide,by decide, 38904, by decide⟩
  have data := packedFamily base cols 651 256 v (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have count : cols.length - 2*(((List.range 651).filter (fun j => decide (j ≠ 256))).length) = 1939 := by decide +kernel
  rwa [count] at data
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem optimal1621 : ∀ (m : Nat) (s : List Nat), Valid 1621 m s → 4863 ≤ m :=
  fun _ _ h => prime_endpoint_lower (atomic_of_small_divisors (by decide) (by decide +kernel)) (by decide) h
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem productFamily1931 : ∃ family : List (List Nat),
    2^2341 ≤ family.length ∧ (∀ S ∈ family, Valid 1931 5793 S) ∧
    family.Pairwise (fun S T => ¬∀ n, n ∈ S ↔ n ∈ T) := by
  let base : List Nat := [1931, 2304, 3862, 5793]
  let cols := selectedCols 1932 3861 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  have v : Valid 1931 5793 base :=
    ⟨by decide,by decide,by decide,by decide, 46344, by decide⟩
  have data := packedFamily base cols 760 293 v (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have count : cols.length - 2*(((List.range 760).filter (fun j => decide (j ≠ 293))).length) = 2341 := by decide +kernel
  rwa [count] at data
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem optimal1931 : ∀ (m : Nat) (s : List Nat), Valid 1931 m s → 5793 ≤ m :=
  fun _ _ h => prime_endpoint_lower (atomic_of_small_divisors (by decide) (by decide +kernel)) (by decide) h
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem productFamily2333 : ∃ family : List (List Nat),
    2^2865 ≤ family.length ∧ (∀ S ∈ family, Valid 2333 6999 S) ∧
    family.Pairwise (fun S T => ¬∀ n, n ∈ S ↔ n ∈ T) := by
  let base : List Nat := [2333, 4500, 4666, 6999]
  let cols := selectedCols 2334 4665 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  have v : Valid 2333 6999 base :=
    ⟨by decide,by decide,by decide,by decide, 69990, by decide⟩
  have data := packedFamily base cols 900 344 v (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have count : cols.length - 2*(((List.range 900).filter (fun j => decide (j ≠ 344))).length) = 2865 := by decide +kernel
  rwa [count] at data
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem optimal2333 : ∀ (m : Nat) (s : List Nat), Valid 2333 m s → 6999 ≤ m :=
  fun _ _ h => prime_endpoint_lower (atomic_of_small_divisors (by decide) (by decide +kernel)) (by decide) h
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem productFamily2851 : ∃ family : List (List Nat),
    2^3569 ≤ family.length ∧ (∀ S ∈ family, Valid 2851 8553 S) ∧
    family.Pairwise (fun S T => ¬∀ n, n ∈ S ↔ n ∈ T) := by
  let base : List Nat := [2851, 4500, 5702, 8553]
  let cols := selectedCols 2852 5701 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  have v : Valid 2851 8553 base :=
    ⟨by decide,by decide,by decide,by decide, 85530, by decide⟩
  have data := packedFamily base cols 1066 413 v (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have count : cols.length - 2*(((List.range 1066).filter (fun j => decide (j ≠ 413))).length) = 3569 := by decide +kernel
  rwa [count] at data
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem optimal2851 : ∀ (m : Nat) (s : List Nat), Valid 2851 m s → 8553 ≤ m :=
  fun _ _ h => prime_endpoint_lower (atomic_of_small_divisors (by decide) (by decide +kernel)) (by decide) h
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem productFamily3557 : ∃ family : List (List Nat),
    2^4509 ≤ family.length ∧ (∀ S ∈ family, Valid 3557 10671 S) ∧
    family.Pairwise (fun S T => ¬∀ n, n ∈ S ↔ n ∈ T) := by
  let base : List Nat := [3557, 4500, 7114, 10671]
  let cols := selectedCols 3558 7113 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  have v : Valid 3557 10671 base :=
    ⟨by decide,by decide,by decide,by decide, 106710, by decide⟩
  have data := packedFamily base cols 1302 497 v (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have count : cols.length - 2*(((List.range 1302).filter (fun j => decide (j ≠ 497))).length) = 4509 := by decide +kernel
  rwa [count] at data
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem optimal3557 : ∀ (m : Nat) (s : List Nat), Valid 3557 m s → 10671 ≤ m :=
  fun _ _ h => prime_endpoint_lower (atomic_of_small_divisors (by decide) (by decide +kernel)) (by decide) h
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem productFamily4493 : ∃ family : List (List Nat),
    2^5789 ≤ family.length ∧ (∀ S ∈ family, Valid 4493 13479 S) ∧
    family.Pairwise (fun S T => ¬∀ n, n ∈ S ↔ n ∈ T) := by
  let base : List Nat := [4493, 4500, 8986, 13479]
  let cols := selectedCols 4494 8985 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbf
  have v : Valid 4493 13479 base :=
    ⟨by decide,by decide,by decide,by decide, 134790, by decide⟩
  have data := packedFamily base cols 1598 609 v (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have count : cols.length - 2*(((List.range 1598).filter (fun j => decide (j ≠ 609))).length) = 5789 := by decide +kernel
  rwa [count] at data
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem optimal4493 : ∀ (m : Nat) (s : List Nat), Valid 4493 m s → 13479 ≤ m :=
  fun _ _ h => prime_endpoint_lower (atomic_of_small_divisors (by decide) (by decide +kernel)) (by decide) h
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem productFamily5779 : ∃ family : List (List Nat),
    2^7571 ≤ family.length ∧ (∀ S ∈ family, Valid 5779 17337 S) ∧
    family.Pairwise (fun S T => ¬∀ n, n ∈ S ↔ n ∈ T) := by
  let base : List Nat := [5779, 7776, 11558, 17337]
  let cols := selectedCols 5780 11557 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  have v : Valid 5779 17337 base :=
    ⟨by decide,by decide,by decide,by decide, 208044, by decide⟩
  have data := packedFamily base cols 1993 757 v (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have count : cols.length - 2*(((List.range 1993).filter (fun j => decide (j ≠ 757))).length) = 7571 := by decide +kernel
  rwa [count] at data
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem optimal5779 : ∀ (m : Nat) (s : List Nat), Valid 5779 m s → 17337 ≤ m :=
  fun _ _ h => prime_endpoint_lower (atomic_of_small_divisors (by decide) (by decide +kernel)) (by decide) h
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem productFamily7529 : ∃ family : List (List Nat),
    2^10009 ≤ family.length ∧ (∀ S ∈ family, Valid 7529 22587 S) ∧
    family.Pairwise (fun S T => ¬∀ n, n ∈ S ↔ n ∈ T) := by
  let base : List Nat := [7529, 7776, 15058, 22587]
  let cols := selectedCols 7530 15057 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  have v : Valid 7529 22587 base :=
    ⟨by decide,by decide,by decide,by decide, 271044, by decide⟩
  have data := packedFamily base cols 2524 953 v (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have count : cols.length - 2*(((List.range 2524).filter (fun j => decide (j ≠ 953))).length) = 10009 := by decide +kernel
  rwa [count] at data
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem optimal7529 : ∀ (m : Nat) (s : List Nat), Valid 7529 m s → 22587 ≤ m :=
  fun _ _ h => prime_endpoint_lower (atomic_of_small_divisors (by decide) (by decide +kernel)) (by decide) h
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
private theorem use_family {p n e : Nat} (prior : p < n) (bound : n+7 ≤ e) (prime : Atomic p)
    (minimal : ∀ m s, Valid p m s → 3*p ≤ m)
    (many : ∃ fam : List (List Nat), 2^e ≤ fam.length ∧
      (∀ s ∈ fam, Valid p (3*p) s) ∧ fam.Pairwise (fun s t => ¬∀ x, x ∈ s ↔ x ∈ t)) :
    ∃ q < n, Atomic q ∧ (∀ m s, Valid q m s → 3*q ≤ m) ∧
      ∃ fam : List (List Nat), 2^(n+7) ≤ fam.length ∧
        (∀ s ∈ fam, Valid q (3*q) s) ∧ fam.Pairwise (fun s t => ¬∀ x, x ∈ s ↔ x ∈ t) := by
  obtain ⟨fam,size,h⟩ := many
  exact ⟨p,prior,prime,minimal,fam,Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) bound) size,h⟩

/- Between 150 and 9999 an earlier prime has at least 2^(n+7) distinct cube
sets at its optimal endpoint. The individual finite factorizations are data,
and their products, lengths, disjointness and optimality are kernel checked. -/
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem finite_prime_comparison (n : Nat) (lo : 150 ≤ n) (hi : n < 10000) :
    ∃ q < n, Atomic q ∧ (∀ m s, Valid q m s → 3*q ≤ m) ∧
      ∃ fam : List (List Nat), 2^(n+7) ≤ fam.length ∧
        (∀ s ∈ fam, Valid q (3*q) s) ∧ fam.Pairwise (fun s t => ¬∀ x, x ∈ s ↔ x ∈ t) := by
  by_cases stop149 : n ≤ 156
  · exact use_family (p := 149) (e := 163) (by omega) (by omega)
      (atomic_of_small_divisors (by decide) (by decide +kernel)) optimal149 productFamily149
  by_cases stop151 : n ≤ 159
  · exact use_family (p := 151) (e := 166) (by omega) (by omega)
      (atomic_of_small_divisors (by decide) (by decide +kernel)) optimal151 productFamily151
  by_cases stop157 : n ≤ 164
  · exact use_family (p := 157) (e := 171) (by omega) (by omega)
      (atomic_of_small_divisors (by decide) (by decide +kernel)) optimal157 productFamily157
  by_cases stop163 : n ≤ 172
  · exact use_family (p := 163) (e := 179) (by omega) (by omega)
      (atomic_of_small_divisors (by decide) (by decide +kernel)) optimal163 productFamily163
  by_cases stop167 : n ≤ 178
  · exact use_family (p := 167) (e := 185) (by omega) (by omega)
      (atomic_of_small_divisors (by decide) (by decide +kernel)) optimal167 productFamily167
  by_cases stop173 : n ≤ 186
  · exact use_family (p := 173) (e := 193) (by omega) (by omega)
      (atomic_of_small_divisors (by decide) (by decide +kernel)) optimal173 productFamily173
  by_cases stop179 : n ≤ 195
  · exact use_family (p := 179) (e := 202) (by omega) (by omega)
      (atomic_of_small_divisors (by decide) (by decide +kernel)) optimal179 productFamily179
  by_cases stop193 : n ≤ 211
  · exact use_family (p := 193) (e := 218) (by omega) (by omega)
      (atomic_of_small_divisors (by decide) (by decide +kernel)) optimal193 productFamily193
  by_cases stop211 : n ≤ 234
  · exact use_family (p := 211) (e := 241) (by omega) (by omega)
      (atomic_of_small_divisors (by decide) (by decide +kernel)) optimal211 productFamily211
  by_cases stop223 : n ≤ 250
  · exact use_family (p := 223) (e := 257) (by omega) (by omega)
      (atomic_of_small_divisors (by decide) (by decide +kernel)) optimal223 productFamily223
  by_cases stop239 : n ≤ 272
  · exact use_family (p := 239) (e := 279) (by omega) (by omega)
      (atomic_of_small_divisors (by decide) (by decide +kernel)) optimal239 productFamily239
  by_cases stop269 : n ≤ 312
  · exact use_family (p := 269) (e := 319) (by omega) (by omega)
      (atomic_of_small_divisors (by decide) (by decide +kernel)) optimal269 productFamily269
  by_cases stop307 : n ≤ 360
  · exact use_family (p := 307) (e := 367) (by omega) (by omega)
      (atomic_of_small_divisors (by decide) (by decide +kernel)) optimal307 productFamily307
  by_cases stop359 : n ≤ 431
  · exact use_family (p := 359) (e := 438) (by omega) (by omega)
      (atomic_of_small_divisors (by decide) (by decide +kernel)) optimal359 productFamily359
  by_cases stop431 : n ≤ 527
  · exact use_family (p := 431) (e := 534) (by omega) (by omega)
      (atomic_of_small_divisors (by decide) (by decide +kernel)) optimal431 productFamily431
  by_cases stop521 : n ≤ 651
  · exact use_family (p := 521) (e := 658) (by omega) (by omega)
      (atomic_of_small_divisors (by decide) (by decide +kernel)) optimal521 productFamily521
  by_cases stop641 : n ≤ 819
  · exact use_family (p := 641) (e := 826) (by omega) (by omega)
      (atomic_of_small_divisors (by decide) (by decide +kernel)) optimal641 productFamily641
  by_cases stop809 : n ≤ 1052
  · exact use_family (p := 809) (e := 1059) (by omega) (by omega)
      (atomic_of_small_divisors (by decide) (by decide +kernel)) optimal809 productFamily809
  by_cases stop1051 : n ≤ 1400
  · exact use_family (p := 1051) (e := 1407) (by omega) (by omega)
      (atomic_of_small_divisors (by decide) (by decide +kernel)) optimal1051 productFamily1051
  by_cases stop1399 : n ≤ 1642
  · exact use_family (p := 1399) (e := 1649) (by omega) (by omega)
      (atomic_of_small_divisors (by decide) (by decide +kernel)) optimal1399 productFamily1399
  by_cases stop1621 : n ≤ 1932
  · exact use_family (p := 1621) (e := 1939) (by omega) (by omega)
      (atomic_of_small_divisors (by decide) (by decide +kernel)) optimal1621 productFamily1621
  by_cases stop1931 : n ≤ 2334
  · exact use_family (p := 1931) (e := 2341) (by omega) (by omega)
      (atomic_of_small_divisors (by decide) (by decide +kernel)) optimal1931 productFamily1931
  by_cases stop2333 : n ≤ 2858
  · exact use_family (p := 2333) (e := 2865) (by omega) (by omega)
      (atomic_of_small_divisors (by decide) (by decide +kernel)) optimal2333 productFamily2333
  by_cases stop2851 : n ≤ 3562
  · exact use_family (p := 2851) (e := 3569) (by omega) (by omega)
      (atomic_of_small_divisors (by decide) (by decide +kernel)) optimal2851 productFamily2851
  by_cases stop3557 : n ≤ 4502
  · exact use_family (p := 3557) (e := 4509) (by omega) (by omega)
      (atomic_of_small_divisors (by decide) (by decide +kernel)) optimal3557 productFamily3557
  by_cases stop4493 : n ≤ 5782
  · exact use_family (p := 4493) (e := 5789) (by omega) (by omega)
      (atomic_of_small_divisors (by decide) (by decide +kernel)) optimal4493 productFamily4493
  by_cases stop5779 : n ≤ 7564
  · exact use_family (p := 5779) (e := 7571) (by omega) (by omega)
      (atomic_of_small_divisors (by decide) (by decide +kernel)) optimal5779 productFamily5779
  exact use_family (p := 7529) (e := 10009) (by omega) (by omega)
      (atomic_of_small_divisors (by decide) (by decide +kernel)) optimal7529 productFamily7529
end OMA.Record329733CubePrime.Numerical


namespace OMA.Record329733CubeSmall

/-- A compact necessary condition for an integer to be a cube. Each mask
contains every cubic residue for its modulus. -/

def plausible (x : Nat) : Bool :=
  Nat.testBit 7185620863255 (x % 43) &&
  Nat.testBit 7928380016931740865137656718749585307208898980914647821067 (x % 193) &&
  Nat.testBit 1764029319470984956670695749072164738161757812107140629749053731 (x % 211) &&
  Nat.testBit 71613566275 (x % 37) &&
  Nat.testBit 1800793591454480341970779146165214289059119883 (x % 151) &&
  Nat.testBit 144390480366845522447407333004847678775 (x % 127) &&
  Nat.testBit 79886915695334382210901610755 (x % 97)


private theorem test_cube (p b : Nat) (hp : 0 < p)
    (h : ∀ i : Fin p, b.testBit (i.val^3 % p)=true) (c : Nat) :
    b.testBit (c^3 % p)=true := by
  rw [Nat.pow_mod]
  exact h ⟨c%p,Nat.mod_lt _ hp⟩

theorem plausible_cube (c : Nat) : plausible (c^3)=true := by

  have h43 := test_cube 43 7185620863255 (by decide) (by decide +kernel) c

  have h193 := test_cube 193 7928380016931740865137656718749585307208898980914647821067 (by decide) (by decide +kernel) c

  have h211 := test_cube 211 1764029319470984956670695749072164738161757812107140629749053731 (by decide) (by decide +kernel) c

  have h37 := test_cube 37 71613566275 (by decide) (by decide +kernel) c

  have h151 := test_cube 151 1800793591454480341970779146165214289059119883 (by decide) (by decide +kernel) c

  have h127 := test_cube 127 144390480366845522447407333004847678775 (by decide) (by decide +kernel) c

  have h97 := test_cube 97 79886915695334382210901610755 (by decide) (by decide +kernel) c

  simp [plausible,h43,h193,h211,h37,h151,h127,h97]


/-- Enumerate only rows that pass the modular certificate. The current
product includes all previously selected entries. -/
def candidates (cur : Nat) : List Nat → List (List Nat)
  | [] => if plausible cur then [[]] else []
  | x::xs => candidates cur xs ++ (candidates (cur*x) xs).map (x::·)

private theorem selected_mem (select : Nat → Bool) (cur : Nat) (xs : List Nat)
    (h : ∃ c, cur*(xs.filter select).prod = c^3) :
    xs.filter select ∈ candidates cur xs := by
  induction xs generalizing cur with
  | nil =>
    obtain ⟨c,hc⟩ := h
    simp only [List.filter_nil,List.prod_nil,Nat.mul_one] at hc
    simp [candidates,hc,plausible_cube]
  | cons x xs ih =>
    by_cases e : select x=true
    · simp only [List.filter_cons,e,if_true,List.prod_cons] at h ⊢
      apply List.mem_append_right
      apply List.mem_map.mpr
      exact ⟨_,ih (cur*x) (by simpa only [Nat.mul_assoc] using h),rfl⟩
    · simp only [List.filter_cons,if_neg e] at h ⊢
      exact List.mem_append_left _ (ih cur h)

/-- Rows use the increasing order of the source interval, with n compulsory. -/
def table (n m : Nat) : List (List Nat) :=
  (candidates n (List.range' (n+1) (m-n))).map (n::·)

def Valid (n m : Nat) (s : List Nat) : Prop :=
  s.Nodup ∧ n∈s ∧ m∈s ∧ (∀ x∈s,n ≤ x ∧ x ≤ m) ∧ ∃ c : Nat, s.prod=c^3

private theorem in_tail {n m x : Nat} : x∈List.range' (n+1) (m-n) ↔ n < x ∧ x ≤ m := by
  rw [List.mem_range']
  constructor
  · rintro ⟨i,hi,hx⟩
    simp only [Nat.one_mul] at hx
    omega
  · intro h
    exact ⟨x-(n+1),by omega,by simp only [Nat.one_mul];omega⟩

/-- Every admissible set at or before m occurs in the sieve, up to reordering. -/
theorem table_complete {n e m : Nat} (hem : e ≤ m) {s : List Nat} (hv : Valid n e s) :
    ∃ t∈table n m, s.Perm t := by
  let xs := List.range' (n+1) (m-n)
  let f := fun x => decide (x∈s)
  let t := xs.filter f
  have nd : (n::t).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,List.filter_sublist.nodup (List.nodup_range' ..)⟩
    intro hit
    exact (Nat.lt_irrefl n) (in_tail.mp (List.mem_filter.mp hit).1).1
  have perm : s.Perm (n::t) := by
    apply (List.perm_ext_iff_of_nodup hv.1 nd).mpr
    intro x
    constructor
    · intro hx
      by_cases h : x=n
      · exact List.mem_cons.mpr (Or.inl h)
      · have b := hv.2.2.2.1 x hx
        exact List.mem_cons.mpr (Or.inr (List.mem_filter.mpr
          ⟨in_tail.mpr (by omega),by simp [f,hx]⟩))
    · intro hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact hv.2.1
      · exact of_decide_eq_true (List.mem_filter.mp hx).2
  have cube : ∃ c : Nat, n*t.prod=c^3 := by
    obtain ⟨c,hc⟩ := hv.2.2.2.2
    exact ⟨c,(List.prod_cons.trans perm.prod_nat.symm).trans hc⟩
  exact ⟨n::t,List.mem_map.mpr ⟨t,selected_mem f n xs cube,rfl⟩,perm⟩


def endpoint : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 4
  | 3 => 9
  | 4 => 9
  | 5 => 18
  | 6 => 18
  | 7 => 21
  | 8 => 8
  | 9 => 16
  | 10 => 24
  | _ => 0

def solutions : Nat → List (List Nat × Nat)
  | 0 => [([0], 0)]
  | 1 => [([1], 1)]
  | 2 => [([2, 4], 2)]
  | 3 => [([3, 9], 3), ([3, 8, 9], 6)]
  | 4 => [([4, 6, 9], 6), ([4, 6, 8, 9], 12)]
  | 5 => [([5, 10, 15, 16, 18], 60), ([5, 8, 10, 15, 16, 18], 120), ([5, 6, 9, 10, 15, 18], 90), ([5, 6, 8, 9, 10, 15, 18], 180)]
  | 6 => [([6, 16, 18], 12), ([6, 8, 16, 18], 24)]
  | 7 => [([7, 14, 16, 18, 21], 84), ([7, 10, 12, 14, 15, 20, 21], 420), ([7, 9, 10, 14, 15, 16, 18, 20, 21], 2520), ([7, 8, 14, 16, 18, 21], 168), ([7, 8, 10, 12, 14, 15, 20, 21], 840), ([7, 8, 9, 10, 14, 15, 16, 18, 20, 21], 5040)]
  | 8 => [([8], 2)]
  | 9 => [([9, 12, 16], 12)]
  | 10 => [([10, 12, 15, 16, 20, 24], 240)]
  | _ => []

def rows (n : Nat) := (solutions n).map Prod.fst


set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem table_0 : table 0 0 = rows 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem table_1 : table 1 1 = rows 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem table_2 : table 2 4 = rows 2 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem table_3 : table 3 9 = rows 3 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem table_4 : table 4 9 = rows 4 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem table_5 : table 5 18 = rows 5 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem table_6 : table 6 18 = rows 6 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem table_7 : table 7 21 = rows 7 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem table_8 : table 8 8 = rows 8 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem table_9 : table 9 16 = rows 9 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem table_10 : table 10 24 = rows 10 := by decide +kernel

end OMA.Record329733CubeSmall


namespace OMA.Record329733CubeSmall

def value : Nat → Nat
  | 3 | 4 | 6 => 2
  | 5 => 4
  | 7 => 6
  | _ => 1

private def verified (n m : Nat) (z : List Nat × Nat) : Bool :=
  decide (z.1.Nodup ∧ n∈z.1 ∧ m∈z.1 ∧ z.1.prod=z.2^3) &&
  z.1.all (fun x => decide (n ≤ x ∧ x ≤ m))

private theorem metadata : ∀ n : Fin 11,
    (solutions n).all (verified n (endpoint n))=true ∧
    (rows n).length=value n ∧ rows n≠[] ∧
    ((rows n).map List.prod).Nodup := by decide +kernel

theorem complete_table {n : Nat} (h : n ≤ 10) : table n (endpoint n)=rows n := by
  rcases (show n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact table_0 | exact table_1 | exact table_2 | exact table_3 |
    exact table_4 | exact table_5 | exact table_6 | exact table_7 |
    exact table_8 | exact table_9 | exact table_10

theorem rows_valid {n : Nat} (h : n ≤ 10) {s : List Nat} (hs : s∈rows n) :
    Valid n (endpoint n) s := by
  obtain ⟨⟨t,c⟩,hm,eq⟩ := List.mem_map.mp hs
  change t=s at eq
  subst s
  have chk := List.all_eq_true.mp (metadata ⟨n,by omega⟩).1 (t,c) hm
  simp only [verified,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at chk
  exact ⟨chk.1.1,chk.1.2.1,chk.1.2.2.1,chk.2,⟨c,chk.1.2.2.2⟩⟩

/-- An exhaustive list of distinct sets modulo reordering, including minimality
of the endpoint, with exact values for every start from zero through ten. -/
theorem exact_small {n : Nat} (h : n ≤ 10) :
    (rows n).length=value n ∧ rows n≠[] ∧ ((rows n).map List.prod).Nodup ∧
    (∀ s∈rows n, Valid n (endpoint n) s) ∧
    (∀ e s, Valid n e s → endpoint n ≤ e) ∧
    (∀ s, Valid n (endpoint n) s → ∃ t∈rows n, s.Perm t) := by
  have data := (metadata ⟨n,by omega⟩).2
  refine ⟨data.1,data.2.1,data.2.2,fun _ => rows_valid h,?_,?_⟩
  · intro e s hs
    apply Classical.byContradiction
    intro no
    obtain ⟨t,ht,perm⟩ := table_complete (by omega : e ≤ endpoint n) hs
    rw [complete_table h] at ht
    have hm := (rows_valid h ht).2.2.1
    have := (hs.2.2.2.1 _ (perm.mem_iff.mpr hm)).2
    omega
  · intro s hs
    simpa only [complete_table h] using table_complete (Nat.le_refl _) hs

/-- Distinct products in the list certify distinct images whenever the
product can be read back from the image. -/
theorem distinct_images {α : Type} {L : List (List Nat)} (f : List Nat → α) (g : α → Nat)
    (readback : ∀ s∈L, g (f s)=s.prod) (nd : (L.map List.prod).Nodup) :
    (L.map f).Nodup := by
  have hh : ((L.map f).map g).Nodup := by
    rw [List.map_map,List.map_congr_left (f := g ∘ f) (g := List.prod) readback]
    exact nd
  exact List.Pairwise.of_map g (fun _ _ hn e => hn (congrArg g e)) hh

end OMA.Record329733CubeSmall


namespace OMA.Record329733CubeSmall

open OMA.S_oeis_a329733

private theorem finset_prod {s : List Nat} (h : s.Nodup) :
    (∏ x ∈ s.toFinset, x) = s.prod := by
  induction s with
  | nil => simp
  | cons x s ih =>
    have h' := List.nodup_cons.mp h
    have hx : x∉s.toFinset := by simpa using h'.1
    simp only [List.toFinset_cons,Finset.prod_insert hx,List.prod_cons,ih h'.2]

private theorem toFinset_valid {n e : Nat} {s : List Nat} (h : s.Nodup) :
    Valid n e s ↔ validSet n e s.toFinset := by
  simp only [Valid,validSet,h,true_and,List.mem_toFinset,finset_prod h]

theorem small_endpoint {n : Nat} (hn : n ≤ 10) : a732 n=endpoint n := by
  obtain ⟨_,hne,_,valid,lower,_⟩ := exact_small hn
  obtain ⟨s,hs⟩ := List.exists_mem_of_ne_nil _ hne
  let E := {e : Nat | ∃ S : Finset Nat, validSet n e S}
  have wit : endpoint n ∈ E := ⟨s.toFinset,(toFinset_valid (valid s hs).1).mp (valid s hs)⟩
  apply Nat.le_antisymm (Nat.sInf_le wit)
  obtain ⟨S,hS⟩ := Nat.sInf_mem (s := E) ⟨_,wit⟩
  exact lower _ S.toList ((toFinset_valid S.nodup_toList).mpr
    (by simpa only [Finset.toList_toFinset] using hS))

theorem small_value {n : Nat} (hn : n ≤ 10) : a n=value n := by
  classical
  obtain ⟨card,_,nd,valid,_,complete⟩ := exact_small hn
  let L := (rows n).map List.toFinset
  let F := L.toFinset
  have dis : L.Nodup := distinct_images List.toFinset
    (fun S : Finset Nat => ∏ x ∈ S, x) (fun _ h => finset_prod (valid _ h).1) nd
  have sets : {S : Finset Nat | validSet n (endpoint n) S} = (F : Set (Finset Nat)) := by
    ext S
    change validSet n (endpoint n) S ↔ S∈L.toFinset
    constructor
    · intro hS
      have hv : Valid n (endpoint n) S.toList := (toFinset_valid S.nodup_toList).mpr
        (by simpa only [Finset.toList_toFinset] using hS)
      obtain ⟨t,ht,perm⟩ := complete _ hv
      apply List.mem_toFinset.mpr
      apply List.mem_map.mpr
      refine ⟨t,ht,?_⟩
      ext x
      simpa only [List.mem_toFinset,Finset.mem_toList] using (perm.mem_iff (a := x)).symm
    · intro hS
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hS : S∈L)
      exact (toFinset_valid (valid s hs).1).mp (valid s hs)
  unfold a
  rw [small_endpoint hn,sets,Set.ncard_coe_finset]
  change L.toFinset.card=value n
  rw [List.toFinset_card_of_nodup dis]
  simpa [L] using card

/-- The exact record classification in the initial range, including zero. -/
theorem small_records {n : Nat} (hn : n ≤ 10) :
    (∀ k < n, a k < a n) ↔ n=0 ∨ (n.Prime ∧ n≠2) := by
  have finite : ∀ j : Fin 11,
      (∀ i : Fin 11, i.val < j.val → value i < value j) ↔
        j.val=0 ∨ (j.val.Prime ∧ j.val≠2) := by decide +kernel
  rw [← finite ⟨n,by omega⟩]
  constructor
  · intro h i hi
    simpa only [← small_value (n := i.val) (by omega),← small_value hn] using h i.val hi
  · intro h k hk
    rw [small_value (n := k) (by omega),small_value hn]
    exact h ⟨k,by omega⟩ hk

end OMA.Record329733CubeSmall


namespace OMA.Record329733CubePrime.Mid

def span (n M : Nat) := List.range' n (M+1-n)

def optional (n M : Nat) (bad : List Nat) :=
  (span n M).filter (fun x => x != n && bad.all (fun q => x%q != 0))

def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | a::l => subsets l ++ (subsets l).map (a::·)

theorem subset_count (s : List Nat) : (subsets s).length=2^s.length := by
  induction s with
  | nil => rfl
  | cons a l ih => simp [subsets,ih,Nat.pow_succ];omega

def cubeMod (m x : Nat) := (List.range m).any (fun a => a^3%m == x%m)

def okMods (mods : List Nat) (s : List Nat) := mods.all (fun m => cubeMod m s.prod)

def candidates (n : Nat) (cols mods : List Nat) :=
  ((subsets cols).map (n::·)).filter (fun s => okMods mods s)

theorem no_mods (n : Nat) (cols : List Nat) :
    (candidates n cols []).length=2^cols.length := by
  have h (l : List (List Nat)) : l.filter (fun _ => true)=l := by induction l <;> simp_all
  simp [candidates,okMods,h,subset_count]

private theorem prod_erase (s : List Nat) (x : Nat) (mem : x∈s) :
    s.prod=x*(s.erase x).prod := by
  induction s with
  | nil => simp at mem
  | cons a s ih =>
    by_cases e : a=x
    · simp [e]
    · simp [List.erase_cons_tail,e,ih (by simpa [Ne.symm e] using mem),Nat.mul_left_comm]

theorem prod_dvd_of_subset (s t : List Nat) (hd : s.Nodup) (sub : ∀ x∈s,x∈t) : s.prod ∣ t.prod := by
  induction s generalizing t with
  | nil => simp
  | cons a s ih =>
    have ⟨notin,nd⟩ := List.nodup_cons.mp hd
    have ha := sub a (by simp)
    rw [prod_erase t a ha]
    apply Nat.mul_dvd_mul_left
    apply ih _ nd
    intro x hx
    have neq : x≠a := fun e => notin (e ▸ hx)
    exact (List.mem_erase_of_ne neq).mpr (sub x (by simp [hx]))

private theorem range_mem {n M x : Nat} (h : n ≤ x ∧ x ≤ M) : x∈span n M := by
  apply List.mem_range'.mpr
  exact ⟨x-n,by omega,by simp;omega⟩

private theorem occurs {p m : Nat} {s : List Nat} (valid : Valid p m s) (M : Nat) (hM : m ≤ M)
    (bad : List Nat) (cert : ∀ q∈bad, Atomic q ∧ ¬q^3 ∣ (span p M).prod)
    {x : Nat} (hx : x∈s) (hne : x≠p) : x∈optional p M bad := by
  rcases valid with ⟨nd,_,_,ranges,c,cube⟩
  have inc (a) (ha : a∈s) := range_mem (And.intro (ranges a ha).1 (Nat.le_trans (ranges a ha).2 hM))
  apply List.mem_filter.mpr
  refine ⟨inc _ hx,?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne,List.all_eq_true]
  refine ⟨hne,fun q hq z => ?_⟩
  have hd : q ∣ x := Nat.dvd_of_mod_eq_zero z
  have hqcub : q ∣ c^3 := cube ▸ Nat.dvd_trans hd (dvd_prod_of_mem hx)
  have qp := (cert q hq).1
  have hqc : q ∣ c := by
    simp [Nat.pow_succ] at hqcub
    rcases atomic_dvd_mul qp hqcub with ha|ha
    · exact (atomic_dvd_mul qp ha).elim id id
    · exact ha
  have hq3 : q^3 ∣ c^3 := by
    obtain ⟨z,hz⟩ := hqc
    exact ⟨z^3,by rw [hz,Nat.mul_pow]⟩
  apply (cert q hq).2
  exact Nat.dvd_trans hq3 (cube ▸ prod_dvd_of_subset s _ nd inc)

private theorem filtered_subset (cols s : List Nat) :
    cols.filter (fun x => decide (x∈s)) ∈ subsets cols := by
  induction cols with
  | nil => simp [subsets]
  | cons a cols ih =>
    by_cases ha : a∈s
    · simp only [List.filter_cons,decide_eq_true ha,if_true,subsets,List.mem_append,List.mem_map]
      exact Or.inr ⟨_,ih,rfl⟩
    · simp [ha,subsets,ih]

private theorem cube_mods_of_cube (mods : List Nat) (pos : ∀ m∈mods,0 < m)
    (s : List Nat) (c : Nat) (hc : s.prod=c^3) : okMods mods s=true := by
  apply List.all_eq_true.mpr
  intro m hm
  apply List.any_eq_true.mpr
  refine ⟨c%m, List.mem_range.mpr (Nat.mod_lt _ (pos m hm)),?_⟩
  simp only [beq_iff_eq, hc]
  simp [Nat.pow_mod]

/-- A prime whose cube does not divide the product of the entire interval
cannot divide any member of a cube-product subset of that interval. -/
theorem covered {n m M : Nat} (bad mods : List Nat)
    (cert : ∀ q∈bad, Atomic q ∧ ¬q^3 ∣ (span n M).prod)
    (pos : ∀ k∈mods,0 < k) (hm : m ≤ M) {s : List Nat} (vs : Valid n m s) :
    ∃ t∈candidates n (optional n M bad) mods, ∀ x, x∈s ↔ x∈t := by
  let cols := optional n M bad
  let T := cols.filter (fun x => decide (x∈s))
  have sub : ∀ x, x∈s ↔ x∈n::T := by
    intro x
    simp only [List.mem_cons,T,List.mem_filter,decide_eq_true_eq]
    constructor
    · intro hx
      by_cases eq : x=n
      · exact Or.inl eq
      · exact Or.inr ⟨occurs vs M hm bad cert hx eq,hx⟩
    · rintro (rfl|h)
      · exact vs.2.1
      · exact h.2
  have ndcols : cols.Nodup := (List.nodup_range' (s := n) (n := M+1-n)).filter _
  have nd : (n::T).Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_,ndcols.filter _⟩
    intro hn
    have e := (List.mem_filter.mp ((List.mem_filter.mp hn).1)).2
    simp at e
  have pe := Nat.dvd_antisymm (prod_dvd_of_subset s (n::T) vs.1 (fun x hx => (sub x).mp hx))
    (prod_dvd_of_subset (n::T) s nd (fun x hx => (sub x).mpr hx))
  obtain ⟨c,hc⟩ := vs.2.2.2.2
  refine ⟨n::T,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨T,filtered_subset _ _,rfl⟩,
    cube_mods_of_cube _ pos _ c (pe.symm.trans hc)⟩, sub⟩

end OMA.Record329733CubePrime.Mid


namespace OMA.Record329733CubePrime.Mid

def Lower (p e : Nat) : Prop :=
  ∃ m : Nat, (∀ m' s, Valid p m' s → m ≤ m') ∧
    ∃ family : List (List Nat), 2^e ≤ family.length ∧
      (∀ s∈family, Valid p m s) ∧ family.Pairwise (fun s t => ¬∀ z,z∈s ↔ z∈t)

def Upper (n e : Nat) : Prop :=
  ∃ M : Nat, (∃ w, Valid n M w) ∧ ∃ family : List (List Nat),
    family.length ≤ 2^e ∧
    ∀ {m : Nat} {s : List Nat}, m ≤ M → Valid n m s → ∃ t∈family, ∀ z,z∈s ↔ z∈t

def primeTest (p : Nat) := decide (1 < p) &&
  (List.range p).all (fun d => decide (¬d∣p ∨ d=1))

theorem primeTest_sound {p : Nat} (hp : primeTest p=true) : Atomic p := by
  simp only [primeTest,Bool.and_eq_true] at hp
  obtain ⟨pos,all⟩ := hp
  apply atomic_of_small_divisors (of_decide_eq_true pos)
  intro i hd
  exact (of_decide_eq_true (List.all_eq_true.mp all _ (List.mem_range.mpr i.isLt))).resolve_left (fun z => z hd)

structure Row where
  n : Nat
  p : Nat
  e : Nat
  M : Nat
  w : List Nat
  root : Nat
  bad : List Nat
  mods : List Nat

def rowCheck (r : Row) : Bool :=
  decide (r.p < r.n ∧ r.w.Nodup ∧ r.n∈r.w ∧ r.M∈r.w ∧ r.w.prod=r.root^3) &&
  r.w.all (fun x => decide (r.n ≤ x ∧ x ≤ r.M)) &&
  r.bad.all (fun q => decide (¬q^3∣(span r.n r.M).prod)) &&
  r.mods.all (fun k => decide (0 < k)) &&
  (if r.mods.isEmpty then decide ((optional r.n r.M r.bad).length ≤ r.e)
   else decide ((candidates r.n (optional r.n r.M r.bad) r.mods).length ≤ 2^r.e))

theorem row_sound {r : Row} (good : rowCheck r=true) (badp : ∀ q∈r.bad,Atomic q) :
    r.p < r.n ∧ Upper r.n r.e := by
  simp only [rowCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at good
  obtain ⟨⟨⟨⟨⟨lt,du,lo,hi,prod⟩,bounds⟩,dvs⟩,positive⟩,cap⟩ := good
  refine ⟨lt,r.M,⟨r.w,du,lo,hi,bounds,r.root,prod⟩,
    candidates r.n (optional r.n r.M r.bad) r.mods,?_,?_⟩
  · cases h : r.mods with
    | nil =>
      simp only [h,List.isEmpty_nil,if_true,decide_eq_true_eq] at cap
      rw [no_mods]
      exact Nat.pow_le_pow_right (by decide) cap
    | cons a b => simpa [h] using cap
  · exact fun hm hs => covered r.bad r.mods (fun q hq => ⟨badp q hq,dvs q hq⟩) positive hm hs

end OMA.Record329733CubePrime.Mid

namespace OMA.Record329733CubePrime.Mid
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem low11 : Lower 11 3 := by
  let rows : Array Nat := #[2,3,5,7,13]
  let base : List Nat := [11,12,22,24,33]
  let data : List (List Nat) := [[4],[0,3],[1,2],[0,0,0,0],[0,1,1],[0,0,2],[1,3],[2,2],[0,4],[1,1,1],[0,0,3],[0,1,2],[0,0,0,0,0]]
  let decode (is : List Nat) := is.map (fun (j : Nat) => rows.getD j 2)
  let cols := data.map (fun is => (decode is).prod)
  have vb : Valid 11 33 base := ⟨by decide,by decide,by decide,by decide,132,by decide⟩
  have families := family_from_products base rows data 2 (by decide) decode cols
    (fun _ => rfl) rfl vb (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have exponent : cols.length-2*rows.size=3 := by simp only [cols,List.length_map];decide +kernel
  rw [exponent] at families
  refine ⟨33,?_,families⟩
  exact fun _ _ h => prime_endpoint_lower (primeTest_sound (by decide +kernel)) (by decide) h
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem low13 : Lower 13 5 := by
  let rows : Array Nat := #[2,3,5,7,11,17,19]
  let base : List Nat := [13,26,36,39]
  let data : List (List Nat) := [[0,3],[1,2],[0,0,0,0],[5],[0,1,1],[6],[0,0,2],[1,3],[0,4],[0,0,0,1],[2,2],[1,1,1],[0,0,3],[0,1,2],[0,0,0,0,0],[1,4],[0,5],[2,3],[0,6]]
  let decode (is : List Nat) := is.map (fun (j : Nat) => rows.getD j 2)
  let cols := data.map (fun is => (decode is).prod)
  have vb : Valid 13 39 base := ⟨by decide,by decide,by decide,by decide,78,by decide⟩
  have families := family_from_products base rows data 2 (by decide) decode cols
    (fun _ => rfl) rfl vb (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have exponent : cols.length-2*rows.size=5 := by simp only [cols,List.length_map];decide +kernel
  rw [exponent] at families
  refine ⟨39,?_,families⟩
  exact fun _ _ h => prime_endpoint_lower (primeTest_sound (by decide +kernel)) (by decide) h
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem low19 : Lower 19 12 := by
  let rows : Array Nat := #[2,3,5,7,11,13,17,23]
  let base : List Nat := [19,36,38,57]
  let data : List (List Nat) := [[0,0,2],[1,3],[0,4],[7],[0,0,0,1],[2,2],[0,5],[1,1,1],[0,0,3],[0,1,2],[0,0,0,0,0],[1,4],[0,6],[2,3],[1,5],[0,0,0,2],[0,1,3],[0,0,4],[1,1,2],[0,7],[0,0,0,0,1],[3,3],[0,2,2],[1,6],[0,0,5],[0,1,1,1],[2,4],[0,0,0,3]]
  let decode (is : List Nat) := is.map (fun (j : Nat) => rows.getD j 2)
  let cols := data.map (fun is => (decode is).prod)
  have vb : Valid 19 57 base := ⟨by decide,by decide,by decide,by decide,114,by decide⟩
  have families := family_from_products base rows data 2 (by decide) decode cols
    (fun _ => rfl) rfl vb (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have exponent : cols.length-2*rows.size=12 := by simp only [cols,List.length_map];decide +kernel
  rw [exponent] at families
  refine ⟨57,?_,families⟩
  exact fun _ _ h => prime_endpoint_lower (primeTest_sound (by decide +kernel)) (by decide) h
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem low23 : Lower 23 15 := by
  let rows : Array Nat := #[2,3,5,7,11,13,17,19,29,31]
  let base : List Nat := [23,36,46,69]
  let data : List (List Nat) := [[0,0,0,1],[2,2],[0,5],[1,1,1],[0,0,3],[8],[0,1,2],[9],[0,0,0,0,0],[1,4],[0,6],[2,3],[0,7],[1,5],[0,0,0,2],[0,1,3],[0,0,4],[1,1,2],[0,0,0,0,1],[3,3],[0,2,2],[1,6],[0,0,5],[0,1,1,1],[2,4],[0,0,0,3],[1,7],[0,8],[0,0,1,2],[0,9],[1,1,3],[0,0,0,0,0,0],[2,5],[0,1,4],[0,0,6]]
  let decode (is : List Nat) := is.map (fun (j : Nat) => rows.getD j 2)
  let cols := data.map (fun is => (decode is).prod)
  have vb : Valid 23 69 base := ⟨by decide,by decide,by decide,by decide,138,by decide⟩
  have families := family_from_products base rows data 2 (by decide) decode cols
    (fun _ => rfl) rfl vb (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have exponent : cols.length-2*rows.size=15 := by simp only [cols,List.length_map];decide +kernel
  rw [exponent] at families
  refine ⟨69,?_,families⟩
  exact fun _ _ h => prime_endpoint_lower (primeTest_sound (by decide +kernel)) (by decide) h
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem low31 : Lower 31 23 := by
  let rows : Array Nat := #[2,3,5,7,11,13,17,19,23,29,37,41,43]
  let base : List Nat := [31,36,62,93]
  let data : List (List Nat) := [[0,0,0,0,0],[1,4],[0,6],[2,3],[10],[0,7],[1,5],[0,0,0,2],[11],[0,1,3],[12],[0,0,4],[1,1,2],[0,8],[0,0,0,0,1],[3,3],[0,2,2],[1,6],[0,0,5],[0,1,1,1],[2,4],[0,0,0,3],[1,7],[0,9],[0,0,1,2],[1,1,3],[0,0,0,0,0,0],[2,5],[0,1,4],[0,0,6],[1,8],[0,2,3],[0,0,0,1,1],[0,10],[1,2,2],[0,0,7],[3,4],[0,1,5],[0,0,0,0,2],[1,1,1,1],[0,11],[0,0,1,3],[2,6],[0,12],[1,9],[0,0,0,4],[0,1,1,2],[3,5],[0,0,8]]
  let decode (is : List Nat) := is.map (fun (j : Nat) => rows.getD j 2)
  let cols := data.map (fun is => (decode is).prod)
  have vb : Valid 31 93 base := ⟨by decide,by decide,by decide,by decide,186,by decide⟩
  have families := family_from_products base rows data 2 (by decide) decode cols
    (fun _ => rfl) rfl vb (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have exponent : cols.length-2*rows.size=23 := by simp only [cols,List.length_map];decide +kernel
  rw [exponent] at families
  refine ⟨93,?_,families⟩
  exact fun _ _ h => prime_endpoint_lower (primeTest_sound (by decide +kernel)) (by decide) h
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem low37 : Lower 37 27 := by
  let rows : Array Nat := #[2,3,5,7,11,13,17,19,23,29,31,41,43,47,53]
  let base : List Nat := [37,45,74,100,111]
  let data : List (List Nat) := [[0,7],[1,5],[0,0,0,2],[11],[0,1,3],[12],[0,0,4],[0,8],[13],[0,0,0,0,1],[3,3],[0,2,2],[1,6],[0,0,5],[14],[0,1,1,1],[2,4],[0,0,0,3],[1,7],[0,9],[0,0,1,2],[0,10],[1,1,3],[0,0,0,0,0,0],[2,5],[0,1,4],[0,0,6],[1,8],[0,2,3],[0,0,0,1,1],[1,2,2],[0,0,7],[3,4],[0,1,5],[0,0,0,0,2],[1,1,1,1],[0,11],[0,0,1,3],[2,6],[0,12],[1,9],[0,0,0,4],[0,1,1,2],[3,5],[0,0,8],[1,10],[0,13],[2,7],[0,0,0,0,0,1],[0,3,3],[1,1,4],[0,1,6],[0,0,0,5],[1,2,3],[0,14],[0,0,1,1,1],[0,2,4]]
  let decode (is : List Nat) := is.map (fun (j : Nat) => rows.getD j 2)
  let cols := data.map (fun is => (decode is).prod)
  have vb : Valid 37 111 base := ⟨by decide,by decide,by decide,by decide,1110,by decide⟩
  have families := family_from_products base rows data 2 (by decide) decode cols
    (fun _ => rfl) rfl vb (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have exponent : cols.length-2*rows.size=27 := by simp only [cols,List.length_map];decide +kernel
  rw [exponent] at families
  refine ⟨111,?_,families⟩
  exact fun _ _ h => prime_endpoint_lower (primeTest_sound (by decide +kernel)) (by decide) h
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem low43 : Lower 43 35 := by
  let rows : Array Nat := #[2,3,5,7,11,13,17,19,23,29,31,37,41,47,53,59,61]
  let base : List Nat := [43,45,86,100,129]
  let data : List (List Nat) := [[0,0,4],[0,8],[13],[0,0,0,0,1],[3,3],[0,2,2],[1,6],[0,0,5],[14],[0,1,1,1],[2,4],[0,0,0,3],[1,7],[0,9],[15],[0,0,1,2],[16],[0,10],[1,1,3],[0,0,0,0,0,0],[2,5],[0,1,4],[0,0,6],[1,8],[0,2,3],[0,0,0,1,1],[0,11],[1,2,2],[0,0,7],[3,4],[0,1,5],[0,0,0,0,2],[1,1,1,1],[0,12],[0,0,1,3],[2,6],[1,9],[0,0,0,4],[0,1,1,2],[3,5],[0,0,8],[1,10],[0,13],[2,7],[0,0,0,0,0,1],[0,3,3],[1,1,4],[0,1,6],[0,0,0,5],[1,2,3],[0,14],[0,0,1,1,1],[0,2,4],[1,11],[0,0,0,0,3],[0,1,7],[2,8],[0,0,9],[1,1,5],[0,15],[3,6],[0,0,0,1,2],[4,4],[0,16],[1,12],[0,0,10],[2,2,2],[0,1,1,3],[0,0,0,0,0,0,0]]
  let decode (is : List Nat) := is.map (fun (j : Nat) => rows.getD j 2)
  let cols := data.map (fun is => (decode is).prod)
  have vb : Valid 43 129 base := ⟨by decide,by decide,by decide,by decide,1290,by decide⟩
  have families := family_from_products base rows data 2 (by decide) decode cols
    (fun _ => rfl) rfl vb (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have exponent : cols.length-2*rows.size=35 := by simp only [cols,List.length_map];decide +kernel
  rw [exponent] at families
  refine ⟨129,?_,families⟩
  exact fun _ _ h => prime_endpoint_lower (primeTest_sound (by decide +kernel)) (by decide) h
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem low53 : Lower 53 45 := by
  let rows : Array Nat := #[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,59,61,67,71,73,79]
  let base : List Nat := [53,54,106,144,159]
  let data : List (List Nat) := [[2,4],[0,0,0,3],[1,7],[0,9],[15],[0,0,1,2],[16],[0,10],[1,1,3],[0,0,0,0,0,0],[2,5],[0,1,4],[17],[0,0,6],[1,8],[0,2,3],[18],[0,0,0,1,1],[19],[0,11],[1,2,2],[0,0,7],[3,4],[0,1,5],[20],[0,0,0,0,2],[1,1,1,1],[0,12],[0,0,1,3],[2,6],[0,13],[1,9],[0,0,0,4],[0,1,1,2],[3,5],[0,0,8],[1,10],[0,14],[2,7],[0,0,0,0,0,1],[0,3,3],[1,1,4],[0,0,2,2],[0,1,6],[0,0,0,5],[1,2,3],[0,0,1,1,1],[0,2,4],[1,11],[0,0,0,0,3],[0,1,7],[2,8],[0,0,9],[1,1,5],[0,15],[3,6],[0,0,0,1,2],[4,4],[0,16],[1,12],[0,0,10],[2,2,2],[0,1,1,3],[0,0,0,0,0,0,0],[1,13],[0,2,5],[0,0,1,4],[3,7],[0,17],[1,1,1,2],[0,0,0,6],[0,1,8],[0,0,2,3],[1,14],[0,18],[4,5],[2,9],[0,19],[1,3,3],[0,0,11],[0,1,2,2],[0,0,0,7],[1,1,6],[0,3,4],[2,10],[0,0,1,5],[0,20]]
  let decode (is : List Nat) := is.map (fun (j : Nat) => rows.getD j 2)
  let cols := data.map (fun is => (decode is).prod)
  have vb : Valid 53 159 base := ⟨by decide,by decide,by decide,by decide,1908,by decide⟩
  have families := family_from_products base rows data 2 (by decide) decode cols
    (fun _ => rfl) rfl vb (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have exponent : cols.length-2*rows.size=45 := by simp only [cols,List.length_map];decide +kernel
  rw [exponent] at families
  refine ⟨159,?_,families⟩
  exact fun _ _ h => prime_endpoint_lower (primeTest_sound (by decide +kernel)) (by decide) h
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem low73 : Lower 73 68 := by
  let rows : Array Nat := #[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,79,83,89,97,101,103,107,109]
  let base : List Nat := [73,81,96,146,219]
  let data : List (List Nat) := [[0,11],[1,2,2],[0,0,7],[3,4],[0,1,5],[20],[0,0,0,0,2],[0,12],[21],[0,0,1,3],[2,6],[0,13],[1,9],[0,0,0,4],[22],[0,1,1,2],[3,5],[0,0,8],[1,10],[0,14],[2,7],[23],[0,3,3],[1,1,4],[0,0,2,2],[24],[0,1,6],[25],[0,0,0,5],[1,2,3],[0,15],[26],[0,0,1,1,1],[27],[0,2,4],[1,11],[0,0,0,0,3],[0,1,7],[2,8],[0,0,9],[1,1,5],[0,16],[3,6],[0,0,0,1,2],[4,4],[0,17],[1,12],[0,0,10],[2,2,2],[0,1,1,3],[0,0,0,0,0,0,0],[1,13],[0,2,5],[0,0,1,4],[3,7],[0,18],[1,1,1,2],[0,0,0,6],[0,1,8],[0,0,2,3],[1,14],[0,19],[4,5],[0,0,0,0,1,1],[2,9],[1,3,3],[0,0,11],[0,1,2,2],[0,0,0,7],[1,1,6],[0,3,4],[2,10],[0,0,1,5],[0,20],[1,15],[0,0,0,0,0,2],[3,8],[0,1,1,1,1],[0,0,12],[1,2,4],[0,21],[0,0,0,1,3],[5,5],[0,2,6],[1,1,7],[0,0,13],[0,1,9],[2,2,3],[0,0,0,0,4],[1,16],[0,22],[0,0,1,1,2],[0,3,5],[1,17],[0,0,0,8],[2,11],[0,1,10],[4,6],[0,0,14],[1,1,1,3],[0,2,7],[0,0,0,0,0,0,1],[0,23],[1,2,5],[0,0,3,3],[0,1,1,4],[0,0,0,2,2],[1,18],[0,24],[3,9],[0,0,1,6],[2,12],[0,25],[1,1,8],[0,0,0,0,5],[4,7],[0,1,2,3],[0,0,15],[1,19],[0,26],[2,13],[0,0,0,1,1,1],[3,10],[0,27]]
  let decode (is : List Nat) := is.map (fun (j : Nat) => rows.getD j 2)
  let cols := data.map (fun is => (decode is).prod)
  have vb : Valid 73 219 base := ⟨by decide,by decide,by decide,by decide,2628,by decide⟩
  have families := family_from_products base rows data 2 (by decide) decode cols
    (fun _ => rfl) rfl vb (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have exponent : cols.length-2*rows.size=68 := by simp only [cols,List.length_map];decide +kernel
  rw [exponent] at families
  refine ⟨219,?_,families⟩
  exact fun _ _ h => prime_endpoint_lower (primeTest_sound (by decide +kernel)) (by decide) h
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem low103 : Lower 103 106 := by
  let rows : Array Nat := #[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,107,109,113,127,131,137,139,149,151]
  let base : List Nat := [103,206,288,309]
  let data : List (List Nat) := [[0,0,0,5],[1,2,3],[0,15],[26],[0,0,1,1,1],[27],[0,2,4],[1,11],[0,0,0,0,3],[28],[0,1,7],[2,8],[0,0,9],[1,1,5],[0,16],[3,6],[0,0,0,1,2],[4,4],[0,17],[1,12],[0,0,10],[2,2,2],[0,1,1,3],[29],[0,0,0,0,0,0,0],[1,13],[0,2,5],[30],[0,0,1,4],[3,7],[0,18],[1,1,1,2],[0,0,0,6],[31],[0,1,8],[32],[0,0,2,3],[1,14],[0,19],[4,5],[0,0,0,0,1,1],[2,9],[0,20],[1,3,3],[0,0,11],[33],[0,1,2,2],[34],[0,0,0,7],[1,1,6],[0,3,4],[2,10],[0,0,1,5],[0,21],[1,15],[0,0,0,0,0,2],[3,8],[0,1,1,1,1],[0,0,12],[1,2,4],[0,22],[0,0,0,1,3],[5,5],[0,2,6],[1,1,7],[0,0,13],[0,1,9],[2,2,3],[0,0,0,0,4],[1,16],[0,23],[0,0,1,1,2],[0,3,5],[1,17],[0,0,0,8],[2,11],[0,1,10],[4,6],[0,0,14],[1,1,1,3],[0,2,7],[0,0,0,0,0,0,1],[0,24],[1,2,5],[0,0,3,3],[0,1,1,4],[0,0,0,2,2],[1,18],[0,25],[3,9],[0,0,1,6],[2,12],[1,1,8],[0,0,0,0,5],[4,7],[0,1,2,3],[0,0,15],[1,19],[0,26],[2,13],[0,0,0,1,1,1],[3,10],[0,27],[1,20],[0,0,2,4],[5,6],[0,1,11],[0,0,0,0,0,3],[1,1,2,2],[0,28],[0,0,1,7],[0,2,8],[1,3,4],[0,0,0,9],[0,1,1,5],[2,14],[0,0,16],[1,21],[0,3,6],[0,0,0,0,1,2],[0,4,4],[1,1,1,1,1],[0,0,17],[2,3,3],[0,1,12],[5,7],[0,0,0,10],[1,22],[0,2,2,2],[0,0,1,1,3],[4,8],[0,29],[1,2,6],[0,0,0,0,0,0,0,0],[0,1,13],[3,11],[0,0,2,5],[1,1,9],[0,30],[0,0,0,1,4],[2,15],[0,3,7],[1,23],[0,0,18],[0,1,1,1,2],[0,0,0,0,6],[1,3,5],[0,31],[2,2,4],[0,0,1,8],[0,32],[1,1,10],[0,0,0,2,3],[0,1,14],[0,0,19],[1,2,7],[0,4,5],[3,12],[6,6],[0,2,9],[1,24],[0,0,20],[0,1,3,3],[2,16],[0,0,0,11],[1,1,1,4],[0,33],[5,8],[0,0,1,2,2],[3,13],[0,34],[1,25],[0,0,0,0,7],[2,17],[0,1,1,6],[0,0,3,4]]
  let decode (is : List Nat) := is.map (fun (j : Nat) => rows.getD j 2)
  let cols := data.map (fun is => (decode is).prod)
  have vb : Valid 103 309 base := ⟨by decide,by decide,by decide,by decide,1236,by decide⟩
  have families := family_from_products base rows data 2 (by decide) decode cols
    (fun _ => rfl) rfl vb (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have exponent : cols.length-2*rows.size=106 := by simp only [cols,List.length_map];decide +kernel
  rw [exponent] at families
  refine ⟨309,?_,families⟩
  exact fun _ _ h => prime_endpoint_lower (primeTest_sound (by decide +kernel)) (by decide) h
private def primeData : List (Nat × Nat) := [(11,3),(13,5),(19,12),(23,15),(31,23),(37,27),(43,35),(53,45),(73,68),(103,106)]
private theorem certifiedLower (p e : Nat) (h : (p,e)∈primeData) : Lower p e := by
  simp only [primeData,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h11|h13|h19|h23|h31|h37|h43|h53|h73|h103
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h11;exact low11
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h13;exact low13
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h19;exact low19
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h23;exact low23
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h31;exact low31
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h37;exact low37
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h43;exact low43
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h53;exact low53
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h73;exact low73
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h103;exact low103
private def catalog : List Nat := [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293]
private theorem catalogPrime : ∀ q∈catalog, Atomic q := by
  have h : catalog.all primeTest=true := by decide +kernel
  exact fun q hq => primeTest_sound (List.all_eq_true.mp h q hq)
private def good (r : Row) := rowCheck r && r.bad.all (fun q => catalog.contains q) && primeData.contains (r.p,r.e)
private def block0 : List Row := [
  ⟨12,11,3,18,[12,18],6,[5,7,13,17],[]⟩,
  ⟨14,13,5,28,[14,18,20,21,25,28],420,[11,13,17,19,23],[13,19,31]⟩,
  ⟨15,13,5,30,[15,20,24,30],60,[7,11,13,17,19,23,29],[13,19,31]⟩,
  ⟨16,13,5,25,[16,20,25],20,[7,11,17,19,23],[]⟩,
  ⟨18,11,3,25,[18,20,24,25],60,[7,11,19,23],[]⟩,
  ⟨20,19,12,36,[20,24,25,32,36],240,[11,13,17,23,29,31],[]⟩,
  ⟨21,19,12,36,[21,25,28,32,35,36],840,[11,13,17,23,29,31],[]⟩,
  ⟨22,19,12,44,[22,24,25,30,32,33,44],2640,[13,17,19,23,29,31,37,41,43],[]⟩,
  ⟨24,19,12,48,[24,28,30,32,35,36,40,42,48],40320,[11,13,17,19,23,29,31,37,41,43,47],[]⟩,
  ⟨25,13,5,40,[25,40],10,[7,11,13,17,19,29,31,37],[]⟩,
  ⟨26,23,15,52,[26,28,30,32,35,39,40,42,52],43680,[11,17,19,23,29,31,37,41,43,47],[]⟩,
  ⟨27,11,3,27,[27],3,[],[]⟩]
set_option maxRecDepth 35000 in
set_option maxHeartbeats 2000000 in
private theorem blockOk0 : block0.all good=true := by decide +kernel
private def block1 : List Row := [
  ⟨28,19,12,54,[28,32,35,36,40,42,45,48,54],60480,[11,13,17,19,23,29,31,37,41,43,47,53],[]⟩,
  ⟨30,23,15,60,[30,33,36,40,44,48,50,55,60],79200,[13,17,19,23,29,31,37,41,43,47,53,59],[]⟩,
  ⟨32,19,12,54,[32,54],12,[11,13,17,19,23,37,41,43,47,53],[]⟩,
  ⟨33,31,23,65,[33,36,39,44,48,52,55,60,65],102960,[17,19,23,29,31,37,41,43,47,53,59,61],[]⟩,
  ⟨34,31,23,68,[34,35,40,45,49,51,68],7140,[19,23,29,31,37,41,43,47,53,59,61,67],[]⟩,
  ⟨35,19,12,63,[35,40,42,45,48,49,54,56,63],105840,[11,13,17,19,23,29,31,37,41,43,47,53,59,61],[]⟩,
  ⟨36,11,3,48,[36,48],12,[5,7,11,13,19,23,37,41,43,47],[]⟩,
  ⟨38,37,27,84,[38,40,42,57,60,63,76,80,84],191520,[17,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83],[]⟩,
  ⟨39,31,23,75,[39,42,45,52,56,60,65,70,75],163800,[17,19,23,29,31,37,41,43,47,53,59,61,67,71,73],[]⟩,
  ⟨40,23,15,70,[40,45,48,50,54,56,60,63,70],151200,[13,17,19,23,29,31,41,43,47,53,59,61,67],[]⟩,
  ⟨42,31,23,80,[42,45,48,56,60,64,70,75,80],201600,[17,19,23,29,31,37,43,47,53,59,61,67,71,73,79],[]⟩,
  ⟨44,31,23,78,[44,48,52,55,60,65,66,72,78],205920,[17,19,23,29,31,37,47,53,59,61,67,71,73],[]⟩]
set_option maxRecDepth 35000 in
set_option maxHeartbeats 2000000 in
private theorem blockOk1 : block1.all good=true := by decide +kernel
private def block2 : List Row := [
  ⟨45,19,12,75,[45,75],15,[11,13,17,19,23,29,31,37,47,53,59,61,67,71,73],[]⟩,
  ⟨46,43,35,100,[46,48,50,69,72,75,92,96,100],331200,[29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97],[]⟩,
  ⟨48,31,23,80,[48,54,56,60,63,64,70,72,80],241920,[17,19,23,29,31,37,53,59,61,67,71,73,79],[]⟩,
  ⟨49,11,3,56,[49,56],14,[11,13,17,53],[]⟩,
  ⟨50,43,35,108,[50,52,54,75,78,81,100,104,108],421200,[23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107],[]⟩,
  ⟨51,37,27,95,[51,54,57,68,72,76,85,90,95],348840,[23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89],[]⟩,
  ⟨52,31,23,90,[52,56,60,65,70,75,78,84,90],327600,[17,19,23,29,31,37,41,43,53,59,61,67,71,73,79,83,89],[]⟩,
  ⟨54,23,15,88,[54,60,63,66,70,72,77,80,88],332640,[13,17,19,23,29,31,37,41,43,59,61,67,71,73,79,83],[]⟩,
  ⟨55,31,23,91,[55,60,65,66,72,77,78,84,91],360360,[17,19,23,29,31,37,41,43,59,61,67,71,73,79,83,89],[]⟩,
  ⟨56,31,23,96,[56,60,64,70,75,80,84,90,96],403200,[17,23,29,31,37,41,43,47,59,61,67,71,73,79,83,89],[]⟩,
  ⟨57,37,27,105,[57,60,63,76,80,84,95,100,105],478800,[23,29,31,37,41,43,47,59,61,67,71,73,79,83,89,97,101,103],[]⟩,
  ⟨58,53,45,124,[58,60,62,87,90,93,116,120,124],647280,[37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113],[]⟩]
set_option maxRecDepth 35000 in
set_option maxHeartbeats 2000000 in
private theorem blockOk2 : block2.all good=true := by decide +kernel
private def block3 : List Row := [
  ⟨60,31,23,96,[60,66,70,72,77,80,84,88,96],443520,[17,19,23,29,31,37,41,43,47,61,67,71,73,79,83,89],[]⟩,
  ⟨62,53,45,132,[62,64,66,93,96,99,124,128,132],785664,[29,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131],[]⟩,
  ⟨63,31,23,99,[63,70,72,77,80,81,88,90,99],498960,[17,19,23,29,31,37,41,43,47,67,71,73,79,83,89,97],[]⟩,
  ⟨64,11,3,64,[64],4,[],[]⟩,
  ⟨65,31,23,105,[65,70,75,78,84,90,91,98,105],573300,[19,23,29,31,37,41,43,47,67,71,73,79,83,89,97,101,103],[]⟩,
  ⟨66,31,23,104,[66,72,77,78,84,88,91,96,104],576576,[19,23,29,31,37,41,43,47,67,71,73,79,83,89,97,101,103],[]⟩,
  ⟨68,37,27,114,[68,72,76,85,90,95,102,108,114],697680,[23,29,31,37,41,43,47,53,71,73,79,83,89,97,101,103,107,109,113],[]⟩,
  ⟨69,43,35,125,[69,72,75,92,96,100,115,120,125],828000,[29,31,37,41,43,47,53,59,61,71,73,79,83,89,97,101,103,107,109,113],[]⟩,
  ⟨70,31,23,108,[70,77,80,84,88,90,96,99,108],665280,[17,19,23,29,31,37,41,43,47,53,71,73,79,83,89,97,101,103,107],[]⟩,
  ⟨72,11,3,81,[72,81],18,[7,11,13,19,37,73,79],[]⟩,
  ⟨74,73,68,156,[74,76,78,111,114,117,148,152,156],1316016,[41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151],[]⟩,
  ⟨75,37,27,119,[75,80,85,90,96,102,105,112,119],856800,[23,29,31,37,41,43,47,53,59,79,83,89,97,101,103,107,109,113],[]⟩]
set_option maxRecDepth 35000 in
set_option maxHeartbeats 2000000 in
private theorem blockOk3 : block3.all good=true := by decide +kernel
private def block4 : List Row := [
  ⟨76,37,27,126,[76,80,84,95,100,105,114,120,126],957600,[23,29,31,37,41,43,47,53,59,61,79,83,89,97,101,103,107,109,113],[]⟩,
  ⟨77,31,23,117,[77,84,88,91,96,99,104,108,117],864864,[17,19,23,29,31,37,41,43,47,53,79,83,89,97,101,103,107,109,113],[]⟩,
  ⟨78,31,23,120,[78,84,90,91,98,104,105,112,120],917280,[19,23,29,31,37,41,43,47,53,59,79,83,89,97,101,103,107,109,113],[]⟩,
  ⟨80,19,12,100,[80,100],20,[11,13,17,19,23,29,31,41,43,47,83,89,97],[]⟩,
  ⟨81,53,45,145,[81,84,87,108,112,116,135,140,145],1315440,[31,37,41,43,47,53,59,61,67,71,83,89,97,101,103,107,109,113,127,131,137,139],[]⟩,
  ⟨82,73,68,172,[82,84,86,123,126,129,164,168,172],1777104,[37,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167],[]⟩,
  ⟨84,31,23,126,[84,91,96,98,104,108,112,117,126],1100736,[19,23,29,31,37,41,43,47,53,59,61,89,97,101,103,107,109,113],[]⟩,
  ⟨85,37,27,133,[85,90,95,102,108,114,119,126,133],1220940,[23,29,31,37,41,43,47,53,59,61,89,97,101,103,107,109,113,127,131],[]⟩,
  ⟨86,73,68,180,[86,88,90,129,132,135,172,176,180],2043360,[37,41,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179],[]⟩,
  ⟨87,53,45,155,[87,90,93,116,120,124,145,150,155],1618200,[37,41,43,47,53,59,61,67,71,73,89,97,101,103,107,109,113,127,131,137,139,149,151],[]⟩,
  ⟨88,23,15,121,[88,121],22,[17,19,23,29,31,37,47,53,59,89,97,101,103,107,109,113],[]⟩,
  ⟨90,37,27,136,[90,96,102,105,112,119,120,128,136],1370880,[23,29,31,37,41,43,47,53,59,61,67,97,101,103,107,109,113,127,131],[]⟩]
set_option maxRecDepth 35000 in
set_option maxHeartbeats 2000000 in
private theorem blockOk4 : block4.all good=true := by decide +kernel
private def block5 : List Row := [
  ⟨91,31,23,135,[91,98,104,105,112,117,120,126,135],1375920,[17,23,29,31,37,41,43,47,53,59,61,67,97,101,103,107,109,113,127,131],[]⟩,
  ⟨92,43,35,150,[92,96,100,115,120,125,138,144,150],1656000,[29,31,37,41,43,47,53,59,61,67,71,73,97,101,103,107,109,113,127,131,137,139,149],[]⟩,
  ⟨93,53,45,165,[93,96,99,124,128,132,155,160,165],1964160,[29,37,41,43,47,53,59,61,67,71,73,79,97,101,103,107,109,113,127,131,137,139,149,151,157,163],[]⟩,
  ⟨94,73,68,196,[94,96,98,141,144,147,188,192,196],2653056,[41,43,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193],[]⟩,
  ⟨95,37,27,147,[95,100,105,114,120,126,133,140,147],1675800,[23,29,31,37,41,43,47,53,59,61,67,71,73,97,101,103,107,109,113,127,131,137,139],[]⟩,
  ⟨96,31,23,140,[96,104,108,112,117,120,126,130,140],1572480,[19,23,29,31,37,41,43,53,59,61,67,97,101,103,107,109,113,127,131,137,139],[]⟩,
  ⟨98,73,68,180,[98,112,119,126,136,140,153,160,180],2399040,[31,37,41,43,47,53,59,61,67,71,73,79,83,89,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179],[]⟩,
  ⟨99,31,23,143,[99,108,110,117,120,121,130,132,143],1698840,[19,23,29,31,37,41,43,47,53,59,61,67,71,101,103,107,109,113,127,131,137,139],[]⟩,
  ⟨100,37,27,154,[100,105,110,120,126,132,140,147,154],1940400,[23,29,31,37,41,43,47,53,59,61,67,71,73,101,103,107,109,113,127,131,137,139,149,151],[]⟩,
  ⟨102,37,27,152,[102,108,114,119,126,133,136,144,152],1953504,[23,29,31,37,41,43,47,53,59,61,67,71,73,103,107,109,113,127,131,137,139,149,151],[]⟩,
  ⟨104,31,23,150,[104,112,117,120,126,130,135,140,150],1965600,[17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,107,109,113,127,131,137,139,149],[]⟩,
  ⟨105,31,23,153,[105,112,119,120,128,135,136,144,153],2056320,[23,29,31,37,41,43,47,53,59,61,67,71,73,107,109,113,127,131,137,139,149,151],[]⟩]
set_option maxRecDepth 35000 in
set_option maxHeartbeats 2000000 in
private theorem blockOk5 : block5.all good=true := by decide +kernel
private def block6 : List Row := [
  ⟨106,103,106,220,[106,108,110,159,162,165,212,216,220],3777840,[47,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211],[]⟩,
  ⟨108,19,12,128,[108,128],24,[13,17,19,23,29,31,37,41,59,61,109,113,127],[]⟩,
  ⟨110,43,35,168,[110,115,120,132,138,144,154,161,168],2550240,[29,31,37,41,43,47,53,59,61,67,71,73,79,83,113,127,131,137,139,149,151,157,163,167],[]⟩,
  ⟨111,73,68,195,[111,114,117,148,152,156,185,190,195],3290040,[41,43,47,53,59,61,67,71,73,79,83,89,97,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193],[]⟩,
  ⟨112,31,23,160,[112,120,126,128,135,140,144,150,160],2419200,[23,29,31,37,41,43,47,53,59,61,67,71,73,79,113,127,131,137,139,149,151,157],[]⟩,
  ⟨114,43,35,168,[114,120,126,133,140,147,152,160,168],2681280,[29,31,37,41,43,47,53,59,61,67,71,73,79,83,127,131,137,139,149,151,157,163,167],[]⟩,
  ⟨115,43,35,175,[115,120,125,138,144,150,161,168,175],2898000,[31,37,41,43,47,53,59,61,67,71,73,79,83,127,131,137,139,149,151,157,163,167,173],[]⟩,
  ⟨116,53,45,186,[116,120,124,145,150,155,174,180,186],3236400,[37,41,43,47,53,59,61,67,71,73,79,83,89,127,131,137,139,149,151,157,163,167,173,179,181],[]⟩,
  ⟨117,31,23,165,[117,126,130,135,140,143,150,154,165],2702700,[19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,127,131,137,139,149,151,157,163],[]⟩,
  ⟨118,103,106,244,[118,120,122,177,180,183,236,240,244],5182560,[53,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241],[]⟩,
  ⟨119,37,27,171,[119,126,133,136,144,152,153,162,171],2930256,[23,29,31,37,41,43,47,53,61,67,71,73,79,83,127,131,137,139,149,151,157,163,167],[]⟩,
  ⟨120,31,23,168,[120,130,132,140,143,144,154,156,168],2882880,[17,19,23,29,31,37,41,43,47,53,61,67,71,73,79,83,127,131,137,139,149,151,157,163,167],[]⟩]
set_option maxRecDepth 35000 in
set_option maxHeartbeats 2000000 in
private theorem blockOk6 : block6.all good=true := by decide +kernel
private def block7 : List Row := [
  ⟨121,73,68,221,[121,132,143,154,168,182,187,204,221],4492488,[37,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211],[]⟩,
  ⟨122,103,106,252,[122,124,126,183,186,189,244,248,252],5718384,[53,59,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251],[]⟩,
  ⟨123,73,68,215,[123,126,129,164,168,172,205,210,215],4442760,[37,47,53,59,61,67,71,73,79,83,89,97,101,103,107,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211],[]⟩,
  ⟨124,53,45,198,[124,128,132,155,160,165,186,192,198],3928320,[29,37,41,43,47,53,59,61,67,71,73,79,83,89,97,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197],[]⟩,
  ⟨125,11,3,125,[125],5,[],[]⟩,
  ⟨126,37,27,176,[126,135,140,144,150,154,160,165,176],3326400,[23,29,31,37,41,43,47,53,67,71,73,79,83,127,131,137,139,149,151,157,163,167,173],[]⟩,
  ⟨128,53,45,204,[128,132,136,160,165,170,192,198,204],4308480,[31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199],[]⟩,
  ⟨129,73,68,225,[129,132,135,172,176,180,215,220,225],5108400,[41,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223],[]⟩,
  ⟨130,31,23,180,[130,140,143,150,154,156,165,168,180],3603600,[23,29,31,37,41,43,47,53,59,67,71,73,79,83,89,131,137,139,149,151,157,163,167,173,179],[]⟩,
  ⟨132,43,35,192,[132,138,144,154,161,168,176,184,192],4080384,[29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,137,139,149,151,157,163,167,173,179,181,191],[]⟩,
  ⟨133,37,27,189,[133,140,147,152,160,168,171,180,189],4021920,[29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,137,139,149,151,157,163,167,173,179,181],[]⟩,
  ⟨134,103,106,276,[134,136,138,201,204,207,268,272,276],7544736,[59,61,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271],[]⟩]
set_option maxRecDepth 35000 in
set_option maxHeartbeats 2000000 in
private theorem blockOk7 : block7.all good=true := by decide +kernel
private def block8 : List Row := [
  ⟨135,31,23,187,[135,144,150,153,160,165,170,176,187],4039200,[19,29,31,37,41,43,47,53,59,61,71,73,79,83,89,137,139,149,151,157,163,167,173,179,181],[]⟩,
  ⟨136,37,27,190,[136,144,152,153,162,170,171,180,190],4186080,[29,31,37,41,43,47,53,59,61,71,73,79,83,89,137,139,149,151,157,163,167,173,179,181],[]⟩,
  ⟨138,43,35,200,[138,144,150,161,168,175,184,192,200],4636800,[29,31,37,41,43,47,53,59,61,71,73,79,83,89,97,139,149,151,157,163,167,173,179,181,191,193,197,199],[]⟩,
  ⟨140,31,23,192,[140,150,154,160,165,168,176,180,192],4435200,[23,29,31,37,41,43,47,53,59,61,71,73,79,83,89,149,151,157,163,167,173,179,181,191],[]⟩,
  ⟨141,73,68,245,[141,144,147,188,192,196,235,240,245],6632640,[41,43,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241],[]⟩,
  ⟨142,103,106,292,[142,144,146,213,216,219,284,288,292],8956224,[59,61,67,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283],[]⟩,
  ⟨143,31,23,195,[143,154,156,165,168,169,180,182,195],4684680,[23,29,31,37,41,43,47,53,59,61,73,79,83,89,97,149,151,157,163,167,173,179,181,191,193],[]⟩,
  ⟨144,37,27,198,[144,153,160,162,170,176,180,187,198],4847040,[23,29,31,37,41,43,47,53,59,61,73,79,83,89,97,149,151,157,163,167,173,179,181,191,193,197],[]⟩,
  ⟨145,53,45,217,[145,150,155,174,180,186,203,210,217],5663700,[37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,149,151,157,163,167,173,179,181,191,193,197,199,211],[]⟩,
  ⟨146,103,106,300,[146,148,150,219,222,225,292,296,300],9723600,[61,67,71,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293],[]⟩,
  ⟨147,43,35,207,[147,154,161,168,176,184,189,198,207],5355504,[29,31,37,41,43,47,53,59,61,67,79,83,89,97,101,103,149,151,157,163,167,173,179,181,191,193,197,199],[]⟩,
  ⟨148,73,68,234,[148,152,156,185,190,195,222,228,234],6580080,[41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233],[]⟩]
set_option maxRecDepth 35000 in
set_option maxHeartbeats 2000000 in
private theorem blockOk8 : block8.all good=true := by decide +kernel
private def allRows := block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8
private theorem allGood : allRows.all good=true := by
  simp only [allRows,List.all_append,blockOk0,blockOk1,blockOk2,blockOk3,blockOk4,blockOk5,blockOk6,blockOk7,blockOk8,Bool.and_self]
set_option maxRecDepth 35000 in
set_option maxHeartbeats 2000000 in
private theorem completeTable : ∀ i : Fin 150, (decide (i.val < 11) || primeTest i.val ||
    allRows.any (fun r => r.n==i.val))=true := by decide +kernel

theorem middle_certificate {n : Nat} (lo : 11 ≤ n) (hi : n < 150) (np : ¬ Atomic n) :
    ∃ p e, p < n ∧ Upper n e ∧ Lower p e := by
  have hit := completeTable ⟨n,hi⟩
  simp only [Bool.or_eq_true,decide_eq_true_eq] at hit
  have found : (allRows.any fun r => r.n==n)=true := by
    rcases hit with (h|h)|h
    · omega
    · exact False.elim (np (primeTest_sound h))
    · exact h
  obtain ⟨r,mem,eq⟩ := List.any_eq_true.mp found
  have h := List.all_eq_true.mp allGood r mem
  simp only [good,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at h
  have ok := row_sound h.1.1 (fun q hq => catalogPrime _ (h.1.2 q hq))
  have rn : r.n=n := beq_iff_eq.mp eq
  exact ⟨r.p,r.e,rn ▸ ok.1,rn ▸ ok.2,certifiedLower _ _ h.2⟩
end OMA.Record329733CubePrime.Mid


namespace OMA.Record329733CubePrime.Mid
open OMA.S_oeis_a329733

private theorem prod_to_set (s : List Nat) (nd : s.Nodup) : (∏ n ∈ s.toFinset,n)=s.prod := by
  induction s with
  | nil => simp
  | cons n s ih =>
    have hn := List.nodup_cons.mp nd
    have fresh : n∉s.toFinset := by simpa using hn.1
    simp only [List.toFinset_cons,Finset.prod_insert fresh,List.prod_cons,ih hn.2]

private theorem valid_as_set {n m : Nat} {s : List Nat} (nd : s.Nodup) :
    Valid n m s ↔ validSet n m s.toFinset := by
  simp only [Valid,validSet,nd,true_and,List.mem_toFinset,prod_to_set s nd]

theorem upper_count {n e : Nat} (hu : Upper n e) : a n ≤ 2^e := by
  classical
  obtain ⟨M,⟨w,vw⟩,family,size,cover⟩ := hu
  let F := (family.map (fun s => s.toFinset)).toFinset
  have mM : a732 n ≤ M := Nat.sInf_le (s := {m : Nat | ∃ S : Finset Nat, validSet n m S})
    (show M ∈ {m : Nat | ∃ S : Finset Nat, validSet n m S} from
      ⟨w.toFinset,(valid_as_set vw.1).mp vw⟩)
  have sub : {S : Finset Nat | validSet n (a732 n) S} ⊆ (F : Set (Finset Nat)) := by
    intro S hs
    change validSet n (a732 n) S at hs
    have vs : Valid n (a732 n) S.toList := (valid_as_set S.nodup_toList).mpr
      (by simpa only [Finset.toList_toFinset] using hs)
    obtain ⟨t,ht,equiv⟩ := cover mM vs
    have eq : t.toFinset=S := by
      ext x
      simpa only [List.mem_toFinset,Finset.mem_toList] using (equiv x).symm
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,ht,eq⟩)
  calc
    a n ≤ (F : Set (Finset Nat)).ncard := Set.ncard_le_ncard sub F.finite_toSet
    _ = F.card := Set.ncard_coe_finset F
    _ ≤ (family.map (fun s => s.toFinset)).length := List.toFinset_card_le _
    _ = family.length := List.length_map _
    _ ≤ 2^e := size

theorem lower_count {p e : Nat} (hl : Lower p e) : 2^e ≤ a p := by
  classical
  obtain ⟨m,minimal,family,size,valid,separate⟩ := hl
  have ex : ∃ s, Valid p m s := by
    cases family with
    | nil =>
      have hp : 0 < 2^e := Nat.pow_pos (by decide)
      change 2^e ≤ 0 at size
      omega
    | cons s t => exact ⟨s,valid s (by simp)⟩
  obtain ⟨w,vw⟩ := ex
  let A := {m' : Nat | ∃ S : Finset Nat, validSet p m' S}
  have wit : m∈A := ⟨w.toFinset,(valid_as_set vw.1).mp vw⟩
  have optimal : a732 p=m := by
    apply Nat.le_antisymm (Nat.sInf_le wit)
    obtain ⟨S,hS⟩ := Nat.sInf_mem (s := A) ⟨m,wit⟩
    apply minimal _ S.toList
    exact (valid_as_set S.nodup_toList).mpr (by simpa only [Finset.toList_toFinset] using hS)
  let L := family.map (fun s => s.toFinset)
  let F := L.toFinset
  have du : L.Nodup := separate.map _ (fun s t hn eq => hn (fun x => by
    simpa only [List.mem_toFinset] using Iff.of_eq (congrArg (fun u : Finset Nat => x∈u) eq)))
  have sub : (F : Set (Finset Nat)) ⊆ {S : Finset Nat | validSet p (a732 p) S} := by
    intro S hs
    obtain ⟨s,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs : S∈L)
    change validSet p (a732 p) s.toFinset
    rw [optimal]
    exact (valid_as_set (valid s hm).1).mp (valid s hm)
  have finite : ({S : Finset Nat | validSet p (a732 p) S} : Set (Finset Nat)).Finite := by
    apply (Finset.finite_toSet ((Finset.Icc p (a732 p)).powerset)).subset
    intro S hs
    exact Finset.mem_powerset.mpr (fun z hz => Finset.mem_Icc.mpr (hs.2.2.1 z hz))
  calc
    2^e ≤ family.length := size
    _ = L.length := (List.length_map _).symm
    _ = F.card := (List.toFinset_card_of_nodup du).symm
    _ = (F : Set (Finset Nat)).ncard := (Set.ncard_coe_finset F).symm
    _ ≤ a p := Set.ncard_le_ncard sub finite

theorem middle_composite {n : Nat} (lo : 11 ≤ n) (hi : n < 150) (np : ¬n.Prime) :
    ∃ p < n, a n ≤ a p := by
  obtain ⟨p,e,previous,upper,lower⟩ := middle_certificate lo hi
    (fun h => np (Nat.prime_def.mpr h))
  exact ⟨p,previous,(upper_count upper).trans (lower_count lower)⟩

end OMA.Record329733CubePrime.Mid

open OMA OMA.S_oeis_a329733

theorem OMA.recordFinite : OMA.A329733RecordSplit.H1 := by
  intro n positive hi exceptional
  by_cases small : n ≤ 10
  · by_contra missing
    have record : ∀ k < n, a k < a n := fun k prev =>
      Nat.lt_of_not_ge (fun le => missing ⟨k,prev,le⟩)
    rcases (Record329733CubeSmall.small_records small).mp record with zero | ⟨prime,odd⟩
    · omega
    · exact exceptional.elim (fun np => np prime) odd
  have np : ¬ n.Prime := by
    rcases exceptional with h|h
    · exact h
    · omega
  by_cases mid : n < 150
  · exact Record329733CubePrime.Mid.middle_composite (by omega) mid np
  obtain ⟨p,previous,_,minimal,family,count,valid,separate⟩ :=
    Record329733CubePrime.Numerical.finite_prime_comparison n (by omega) hi
  have lower : Record329733CubePrime.Mid.Lower p (n+7) := ⟨3*p,minimal,family,count,valid,separate⟩
  exact ⟨p,previous,(Record329733CubeRecord.composite_count_all n (by omega) np).trans
    (Record329733CubePrime.Mid.lower_count lower)⟩


namespace OMA.Record329733CubePrime

open OMA.S_oeis_a329733

theorem atomic_iff_prime (p : Nat) : Atomic p ↔ p.Prime := Nat.prime_def.symm

theorem piN_eq_primeCounting (n : Nat) : piN n = Nat.primeCounting n := by
  classical
  unfold piN primes Nat.primeCounting Nat.primeCounting' Nat.count
  rw [List.countP_eq_length_filter]
  apply congrArg (fun f : Nat → Bool => ((List.range (n+1)).filter f).length)
  funext q
  by_cases h : q.Prime <;> simp [atomic_iff_prime,h]

private theorem prod_finset_of_nodup (s : List Nat) (h : s.Nodup) :
    (∏ n ∈ s.toFinset, n) = s.prod := by
  induction s with
  | nil => simp
  | cons n s ih =>
    have hn := List.nodup_cons.mp h
    have hf : n ∉ s.toFinset := by simpa using hn.1
    simp only [List.toFinset_cons,Finset.prod_insert hf,List.prod_cons,ih hn.2]

private theorem list_valid_iff {p m : Nat} {s : List Nat} (hd : s.Nodup) :
    Valid p m s ↔ validSet p m s.toFinset := by
  simp only [Valid,validSet,hd,true_and,List.mem_toFinset,prod_finset_of_nodup s hd]

theorem prime_a732 {p : Nat} (hp : p.Prime) (p0 : 972 ≤ p) : a732 p=3*p := by
  obtain ⟨⟨s,hs⟩,minimal⟩ := prime_endpoint_exact ((atomic_iff_prime p).mpr hp) p0
  let A := {m : Nat | ∃ S : Finset Nat, validSet p m S}
  have wit : 3*p ∈ A := ⟨s.toFinset,(list_valid_iff hs.1).mp hs⟩
  apply Nat.le_antisymm (Nat.sInf_le wit)
  obtain ⟨F,hF⟩ := Nat.sInf_mem (s := A) ⟨_,wit⟩
  exact minimal _ F.toList ((list_valid_iff F.nodup_toList).mpr (by simpa only [Finset.toList_toFinset] using hF))

theorem prime_count (p : Nat) (hp : p.Prime) (p0 : 972 ≤ p) :
    2^(2*p-1-2*Nat.primeCounting (3*p)) ≤ a p := by
  classical
  obtain ⟨family,count,valid,separate⟩ := prime_family ((atomic_iff_prime p).mpr hp) p0
  let L := family.map (fun s => s.toFinset)
  let F := L.toFinset
  have sep : L.Nodup := by
    exact separate.map _ (fun S T hn e => hn (fun n => by
      simpa only [List.mem_toFinset] using Iff.of_eq (congrArg (fun u : Finset Nat => n ∈ u) e)))
  have incl : (F : Set (Finset Nat)) ⊆ {S : Finset Nat | validSet p (a732 p) S} := by
    intro S hS
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hS : S ∈ L)
    rw [Set.mem_ofPred_eq,prime_a732 hp p0]
    exact (list_valid_iff (valid s hs).1).mp (valid s hs)
  have fin : ({S : Finset Nat | validSet p (a732 p) S} : Set (Finset Nat)).Finite := by
    apply ((Finset.Icc p (a732 p)).powerset.finite_toSet).subset
    intro S hS
    exact Finset.mem_powerset.mpr (fun n hn => Finset.mem_Icc.mpr (hS.2.2.1 n hn))
  rw [← piN_eq_primeCounting]
  calc
    _ ≤ family.length := count
    _ = L.length := (List.length_map ..).symm
    _ = F.card := (List.toFinset_card_of_nodup sep).symm
    _ = (F : Set (Finset Nat)).ncard := (Set.ncard_coe_finset F).symm
    _ ≤ a p := Set.ncard_le_ncard incl fin

end OMA.Record329733CubePrime


/-!
# Earlier primes with sufficient cube-count exponent

We combine the even case of El Bachraoui's prime interval argument with
two elementary upper estimates for the prime-counting function. The estimates
use Mathlib's primorial bound and count the missing base-two digits of the
small primes. The finite overlap uses kernel-checked trial division mod 30.

Reference: M. El Bachraoui, “Primes in the interval [2n, 3n]”, International
Journal of Contemporary Mathematical Sciences 1 (2006), 617–621.
-/

namespace OMA.Record329733PrimeInterval

/-- For t < p ≤ 4t, a base-p carry in 2t + 4t forces a carry in t + 2t. -/
theorem medium_carry {t p : Nat} (lo : t < p) (hi : p ≤ 4*t)
    (carry : p ≤ (2*t)%p + (4*t)%p) : p ≤ t%p+(2*t)%p := by
  rw [Nat.mod_eq_of_lt lo]
  by_cases h : 2*t < p
  · rw [Nat.mod_eq_of_lt h] at carry ⊢
    by_cases h3 : p ≤ 3*t
    · omega
    · rw [Nat.mod_eq_sub_mod hi, Nat.mod_eq_of_lt (by omega)] at carry
      omega
  · have h2 : p ≤ 2*t := by omega
    have r2 : (2*t)%p = 2*t-p := by
      rw [Nat.mod_eq_sub_mod h2,Nat.mod_eq_of_lt (by omega)]
    rw [r2] at carry ⊢
    by_cases h3 : 2*p ≤ 3*t
    · omega
    · have s1 : p ≤ 4*t-p := by omega
      have s2 : 4*t-p-p < p := by omega
      rw [Nat.mod_eq_sub_mod hi, Nat.mod_eq_sub_mod s1,Nat.mod_eq_of_lt s2] at carry
      omega

theorem dyadic_linear (k : Nat) (hk : 8 ≤ k) : 10*(2*k+5) ≤ 2^k := by
  obtain ⟨j,rfl⟩ := Nat.le.dest hk
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 8+(j+1)=(8+j)+1 by omega, Nat.pow_succ]
    omega

theorem geometric_bracket (t : Nat) (ht : 65536 ≤ t) :
    ∃ k, 8 ≤ k ∧ 4^k ≤ t ∧ t < 4^(k+1) := by
  have covers (n : Nat) : ∃ k, 8 ≤ k ∧ 4^k ≤ 65536+n ∧ 65536+n < 4^(k+1) := by
    induction n with
    | zero => exact ⟨8,by decide,by decide,by decide⟩
    | succ n ih =>
      obtain ⟨k,hk,lo,hi⟩ := ih
      by_cases grow : 65536+(n+1) < 4^(k+1)
      · exact ⟨k,hk,by omega,grow⟩
      · exact ⟨k+1,by omega,by omega,by rw [Nat.pow_succ 4 (k+1)]; omega⟩
  obtain ⟨j,rfl⟩ := Nat.le.dest ht
  exact covers j

theorem exp_comparison {t s : Nat} (ht : 65536 ≤ t) (sq : s*s ≤ 6*t) :
    (6*t)^(2*s) ≤ 2^t := by
  obtain ⟨k,hk,lo,hi⟩ := geometric_bracket t ht
  have pow4 : 4^k = 2^k * 2^k := by
    rw [← Nat.pow_add,← Nat.two_mul, Nat.pow_mul]
  rw [Nat.pow_succ, pow4] at hi
  rw [pow4] at lo
  have small : s ≤ 5*2^k := by
    by_cases h : s ≤ 5*2^k
    · exact h
    · have hs : (5*2^k)*(5*2^k) ≤ s*s := Nat.mul_le_mul (by omega) (by omega)
      have eq : (5*2^k)*(5*2^k) = (2^k*2^k)*(5*5) := by ac_rfl
      rw [eq] at hs
      omega
  have base : 6*t ≤ 2^(2*k+5) := by
    rw [Nat.pow_add, Nat.pow_mul]
    change 6*t ≤ 4^k*32
    rw [pow4]
    omega
  have step := Nat.mul_le_mul_right (2^k) (dyadic_linear k hk)
  have sm := Nat.mul_le_mul_left (2*(2*k+5)) small
  have expo : (2*k+5)*(2*s) ≤ t := by
    calc
      (2*k+5)*(2*s) = (2*(2*k+5))*s := by ac_rfl
      _ ≤ (2*(2*k+5))*(5*2^k) := sm
      _ = (10*(2*k+5))*2^k := by
        change (2*(2*k+5))*(5*2^k) = ((2*5)*(2*k+5))*2^k
        ac_rfl
      _ ≤ 2^k*2^k := step
      _ ≤ t := lo
  exact Nat.le_trans (Nat.pow_le_pow_left base _)
    (by rw [←Nat.pow_mul];exact Nat.pow_le_pow_right (by decide) expo)

/-- The factorial ratio for F(k) = choose (3k) k grows by a factor of at least six. -/
theorem six_step {k : Nat} (hk : 4 ≤ k) :
    6 * ((2*k+1)*(2*k+2)) ≤ 3*((3*k+1)*(3*k+2)) := by
  obtain ⟨u,rfl⟩ := Nat.le.dest hk
  grind

theorem binomial_growth (F : Nat → Nat)
    (ratio : ∀ k, F (k+1) * ((2*k+1)*(2*k+2)) = F k * (3*((3*k+1)*(3*k+2))))
    (t : Nat) (ht : 4 ≤ t) : 6^t*F t ≤ F (2*t) := by
  have step (k : Nat) (hk : 4 ≤ k) : 6*F k ≤ F (k+1) := by
    have h := Nat.mul_le_mul_left (F k) (six_step hk)
    rw [←ratio] at h
    have e : F k*(6*((2*k+1)*(2*k+2))) = (6*F k)*((2*k+1)*(2*k+2)) := by ac_rfl
    rw [e] at h
    exact Nat.le_of_mul_le_mul_right h (Nat.mul_pos (by omega) (by omega))
  have grow (j : Nat) : 6^j*F t ≤ F (t+j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.pow_succ,show (6^j*6)*F t = 6*(6^j*F t) by ac_rfl]
      exact Nat.le_trans (Nat.mul_le_mul_left 6 ih) (step (t+j) (by omega))
  simpa [Nat.two_mul] using grow t

theorem impossible_upper {t s lhs rhs : Nat} (large : 65536 ≤ t) (sqr : s*s ≤ 6*t)
    (pos : 0 < rhs) (lower : 6^t*rhs ≤ lhs)
    (upper : lhs ≤ (6*t)^s*4^t*rhs) : False := by
  have bounded := Nat.le_of_mul_le_mul_right (Nat.le_trans lower upper) pos
  have sqb := Nat.mul_le_mul bounded bounded
  have eqleft : 6^t*6^t = 36^t := by rw [←Nat.mul_pow]
  have eqright : (6*t)^s*4^t*((6*t)^s*4^t)=(6*t)^(2*s)*16^t := by
    rw [Nat.two_mul, Nat.pow_add,show 16=4*4 by decide,Nat.mul_pow 4 4 t]
    ac_rfl
  rw [eqleft,eqright] at sqb
  have h := Nat.le_trans sqb (Nat.mul_le_mul_right (16^t) (exp_comparison large sqr))
  rw [←Nat.mul_pow] at h
  have lt : 32^t < 36^t := Nat.pow_lt_pow_left (by decide) (by omega)
  exact Nat.not_le_of_lt lt h

end OMA.Record329733PrimeInterval

open Finset
namespace OMA.Record329733PrimeInterval

private theorem comparison_of_carries {t p : ℕ} (ht : 6 ≤ t) (hp : p.Prime)
    (lo : t < p) (hi : p ≤ 4*t) :
    ((6*t).choose (2*t)).factorization p ≤ ((3*t).choose t).factorization p := by
  have square : 6*t < p^2 := by nlinarith
  rw [Nat.factorization_choose hp (by omega) (b := 2) (Nat.log_lt_of_lt_pow (by omega) square),
    Nat.factorization_choose hp (by omega) (b := 2) (Nat.log_lt_of_lt_pow (by omega) (by omega : 3*t < p^2))]
  apply Finset.card_le_card
  intro i hi'
  obtain ⟨hin,hcarry⟩ := Finset.mem_filter.mp hi'
  have : i = 1 := by have := Finset.mem_Ico.mp hin; omega
  subst i
  have argB : 6*t-2*t = 4*t := by omega
  have argC : 3*t-t = 2*t := by omega
  refine Finset.mem_filter.mpr ⟨hin,?_⟩
  simpa only [pow_one,argC] using medium_carry lo hi (by simpa only [pow_one,argB] using hcarry)

private theorem padded_factorization {n k u : ℕ} (hk : k ≤ n) (hu : n ≤ u) :
    ∏ p ∈ (Finset.range (u+1)).filter Nat.Prime, p^(n.choose k).factorization p = n.choose k := by
  calc
    _ = ∏ p ∈ Finset.range (u+1), p^(n.choose k).factorization p := by
       apply Finset.prod_filter_of_ne
       intro p hp he
       by_contra h
       exact he (by rw [Nat.factorization_eq_zero_of_not_prime _ h, pow_zero])
    _ = ∏ p ∈ Finset.range (n+1), p^(n.choose k).factorization p := by
       symm
       apply Finset.prod_subset (by intro x hx; apply Finset.mem_range.mpr; have := Finset.mem_range.mp hx; omega)
       intro p hp hpn
       rw [Nat.factorization_choose_eq_zero_of_lt (by simpa [Finset.mem_range] using hpn),pow_zero]
    _ = _ := Nat.prod_pow_factorization_choose _ _ hk

private theorem binomial_no_prime {t : ℕ} (ht : 6 ≤ t)
    (absent : ∀ p, p.Prime → 4*t < p → p ≤ 6*t → False) :
    (6*t).choose (2*t) ≤ (6*t)^((6*t).sqrt)*4^t*((3*t).choose t) := by
  let S := (Finset.range (6*t+1)).filter Nat.Prime
  let f (p : ℕ) := p^((6*t).choose (2*t)).factorization p
  let g (p : ℕ) := p^((3*t).choose t).factorization p
  let m (p : ℕ) := if p ≤ t then p else 1
  let s (p : ℕ) := if p ≤ (6*t).sqrt then 6*t else 1
  have bound (p : ℕ) (member : p ∈ S) : f p ≤ s p * m p * g p := by
    obtain ⟨hp6,hp⟩ := Finset.mem_filter.mp member
    have up := Finset.mem_range.mp hp6
    have gpos : 0 < g p := pow_pos hp.pos _
    have mpos : 0 < m p := by dsimp [m]; split <;> first | exact hp.pos | decide
    by_cases small : p ≤ (6*t).sqrt
    · simp only [s,if_pos small]
      exact (Nat.pow_factorization_choose_le (by omega) : f p ≤ 6*t).trans (Nat.le_trans (Nat.le_mul_of_pos_right _ mpos) (Nat.le_mul_of_pos_right _ gpos))
    have leone := Nat.factorization_choose_le_one (k := 2*t) (Nat.sqrt_lt'.mp (Nat.lt_of_not_ge small))
    simp only [s,if_neg small,one_mul]
    by_cases mid : p ≤ t
    · simp only [m, if_pos mid]
      exact (show f p ≤ p by simpa [f] using Nat.pow_le_pow_right hp.pos leone).trans (by nlinarith)
    · simp only [m,if_neg mid,one_mul]
      exact Nat.pow_le_pow_right hp.pos (comparison_of_carries ht hp (by omega) (by by_contra h; exact absent p hp (by omega) (by omega)))
  have prodSmall : ∏ p ∈ S, s p ≤ (6*t)^((6*t).sqrt) := by
    change (∏ p ∈ S, if p ≤ (6*t).sqrt then 6*t else 1) ≤ _
    rw [← Finset.prod_filter,Finset.prod_const]
    apply Nat.pow_le_pow_right (by omega)
    have sub : S.filter (· ≤ (6*t).sqrt) ⊆ Finset.Icc 1 ((6*t).sqrt) := by
      intro p hp
      obtain ⟨hs,hp'⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hs).2.one_lt.le,hp'⟩
    simpa using Finset.card_le_card sub
  have prodMid : ∏ p ∈ S, m p ≤ 4^t := by
    apply le_trans ?_ (primorial_le_four_pow t)
    change (∏ p ∈ S, if p ≤ t then p else 1) ≤ ∏ p ∈ (Finset.range (t+1)).filter Nat.Prime, p
    rw [← Finset.prod_filter]
    apply Finset.prod_le_prod_of_subset_of_one_le'
    · intro p hp
      obtain ⟨hs,hl⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),(Finset.mem_filter.mp hs).2⟩
    · intro p hp _
      exact (Finset.mem_filter.mp hp).2.one_lt.le
  have tot := Finset.prod_le_prod' (s := S) bound
  simp only [Finset.prod_mul_distrib] at tot
  have hb : (∏ p ∈ S, f p) = (6*t).choose (2*t) := padded_factorization (by omega) (by omega)
  have hc : (∏ p ∈ S, g p) = (3*t).choose t := padded_factorization (by omega) (by omega)
  rw [hb,hc] at tot
  exact tot.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul prodSmall prodMid))

private theorem factorial_ratio (k : ℕ) :
    (3*(k+1)).choose (k+1) * ((2*k+1)*(2*k+2)) =
    (3*k).choose k * (3*((3*k+1)*(3*k+2))) := by
  have a := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 3*k)
  have b := Nat.choose_mul_factorial_mul_factorial (by omega : k+1 ≤ 3*(k+1))
  rw [show 3*k-k = 2*k by omega] at a
  rw [show 3*(k+1)-(k+1) = 2*k+2 by omega, show 3*(k+1) = 3*k+3 by omega] at b
  simp only [Nat.factorial_succ] at b
  have c : k.factorial * (2*k).factorial * (k+1) > 0 := by positivity
  apply Nat.eq_of_mul_eq_mul_right c
  rw [show 3*(k+1) = 3*k+3 by omega]
  calc
    _ = (3*k+3).choose (k+1) * ((k+1)*k.factorial) *
        ((2*k+2)*((2*k+1)*(2*k).factorial)) := by ring
    _ = (3*k+3)*((3*k+2)*((3*k+1)*(3*k).factorial)) := b
    _ = _ := by rw [← a]; ring

/-- The even case of El Bachraoui's 2006 prime interval argument. -/
theorem prime_between_four_and_six (t : ℕ) (ht : 65536 ≤ t) :
    ∃ p, p.Prime ∧ 4*t < p ∧ p < 6*t := by
  by_contra! h
  have absent (p : ℕ) (hp : p.Prime) (lo : 4*t < p) (hi : p ≤ 6*t) : False := by
    have eq : p = 6*t := by have := h p hp lo; omega
    subst p
    exact (Nat.not_prime_mul (by decide : 6 ≠ 1) (by omega : t ≠ 1)) hp
  exact impossible_upper ht (Nat.sqrt_le _)
    (Nat.choose_pos (by omega : t ≤ 3*t))
    (by simpa only [show 3*(2*t)=6*t by omega] using binomial_growth (fun i => (3*i).choose i) factorial_ratio t (by omega))
    (binomial_no_prime (by omega) absent)

end OMA.Record329733PrimeInterval

/-! Integer bounds on the prime-counting function from the primorial bound.
An element r below 2^K incurs one extra binary digit for each j ≤ K with
r < 2^j. The excess is charged only to small elements, independently of the
endpoint of the prime count. -/
namespace OMA.Record329733CubeTail

def digitsMissing : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,r => digitsMissing k r + if r < 2^(k+1) then 1 else 0

def totalMissing : Nat → List Nat → Nat
  | 0,_ => 0
  | k+1,xs => totalMissing k xs + xs.countP (fun x => x < 2^(k+1))

private theorem restore (k r : Nat) (hr : 0 < r) : 2^k ≤ r*2^(digitsMissing k r) := by
  induction k with
  | zero => simp [digitsMissing];omega
  | succ k ih =>
    by_cases h : r < 2^(k+1)
    · rw [digitsMissing,if_pos h,Nat.pow_succ,Nat.pow_succ]
      have hm := Nat.mul_le_mul_right 2 ih
      simpa [Nat.mul_assoc] using hm
    · simp only [digitsMissing,if_neg h,Nat.add_zero]
      have := Nat.mul_le_mul_left r (Nat.pow_pos (n := digitsMissing k r) (by decide : 0 < 2))
      omega

private theorem total_cons (k r : Nat) (xs : List Nat) :
    totalMissing k (r::xs) = digitsMissing k r+totalMissing k xs := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [totalMissing,digitsMissing,List.countP_cons,ih]
    by_cases h : r < 2^(k+1) <;> simp [h] <;> omega

private theorem product_restores (k : Nat) (xs : List Nat) (h : ∀ r∈xs,0 < r) :
    2^(k*xs.length) ≤ xs.prod*2^(totalMissing k xs) := by
  induction xs with
  | nil =>
    have z : totalMissing k []=0 := by induction k <;> simp_all [totalMissing]
    simp [z]
  | cons r xs ih =>
    have a := restore k r (h r (by simp))
    have b := ih (fun p hp => h p (by simp [hp]))
    have bound := Nat.mul_le_mul b a
    simpa [Nat.mul_succ,Nat.pow_add,total_cons,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using bound

/-- Quantitative binary-index bound for any list whose product is at most 4^y. -/
theorem count_from_product (k y : Nat) (xs : List Nat) (positive : ∀ r∈xs,0 < r)
    (product : xs.prod ≤ 4^y) : k*xs.length ≤ 2*y+totalMissing k xs := by
  have base := product_restores k xs positive
  have cap := Nat.mul_le_mul_right (2^(totalMissing k xs)) product
  have final : 2^(k*xs.length) ≤ 2^(2*y+totalMissing k xs) := by
    rw [Nat.pow_add,show 2^(2*y)=4^y from Nat.pow_mul 2 2 y];exact Nat.le_trans base cap
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp final

private theorem length_dominated (xs ys : List Nat) (h : xs.Nodup)
    (sub : ∀ r∈xs,r∈ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons r xs ih =>
    obtain ⟨nf,nd⟩ := List.nodup_cons.mp h
    have mem := sub r (by simp)
    have hl := ih (ys.erase r) nd (fun x hx => (List.mem_erase_of_ne (show x≠r from
      fun e => nf (e ▸ hx))).mpr (sub x (by simp [hx])))
    rw [List.length_erase_of_mem mem] at hl
    have := List.length_pos_of_mem mem
    simp;omega

def allowed (x : Nat) : Bool :=
  (x==2 || x==3 || x==5 || x==7) ||
    (x%2 != 0 && x%3 != 0 && x%5 != 0 && x%7 != 0)

private theorem count_small (xs : List Nat) (nd : xs.Nodup) (b : Nat)
    (ok : ∀ r∈xs, allowed r=true) :
    xs.countP (fun x => x < b) ≤ (List.range b).countP allowed := by
  simp only [List.countP_eq_length_filter]
  apply length_dominated _ _ (nd.filter _)
  intro r hr
  obtain ⟨hm,lt⟩ := List.mem_filter.mp hr
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (of_decide_eq_true lt),ok r hm⟩

def sieveBudget : Nat → Nat
  | 0 => 0
  | k+1 => sieveBudget k+(List.range (2^(k+1))).countP allowed

theorem budget_le_sieve (k : Nat) (xs : List Nat) (nd : xs.Nodup) (ok : ∀ r∈xs,allowed r=true) :
    totalMissing k xs ≤ sieveBudget k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.add_le_add ih (count_small xs nd _ ok)

theorem budget_le_power (k : Nat) (xs : List Nat) (nd : xs.Nodup) :
    totalMissing k xs+2 ≤ 2^(k+1) := by
  induction k with
  | zero => simp [totalMissing]
  | succ k ih =>
    have c : xs.countP (fun x => x < 2^(k+1)) ≤ 2^(k+1) := by
      rw [List.countP_eq_length_filter]
      have h := length_dominated _ (List.range (2^(k+1))) (nd.filter (fun x => x < 2^(k+1)))
        (fun x hx => List.mem_range.mpr (of_decide_eq_true (List.mem_filter.mp hx).2))
      simpa using h
    change totalMissing k xs + _ + 2 ≤ 2^(k+1)*2
    omega

end OMA.Record329733CubeTail

namespace OMA.Record329733CubeTail
set_option maxRecDepth 60000 in
set_option maxHeartbeats 1000000 in
theorem sieveBudget14 : sieveBudget 14 ≤ 7600 := by decide +kernel
end OMA.Record329733CubeTail

namespace OMA.Record329733CubeTail

def Atomic (p : Nat) := 1 < p ∧ ∀ d, d∣p → d=1 ∨ d=p

/-- The eight residue classes coprime to 30, grouped into a block of divisors. -/
private def wheelBlock (p i : Nat) : Bool :=
  let b := 30*i
  (i==0 || p%(b+1)!=0) && p%(b+7)!=0 && p%(b+11)!=0 && p%(b+13)!=0 &&
  p%(b+17)!=0 && p%(b+19)!=0 && p%(b+23)!=0 && p%(b+29)!=0

private def wheel : Nat → Nat → Nat → Bool
  | 0,p,i => wheelBlock p i
  | k+1,p,i => wheel k p i && wheel k p (i+2^k)

private theorem wheel_point (k p i j : Nat) (h : wheel k p i=true) (lo : i ≤ j)
    (hi : j < i + 2^k) : wheelBlock p j=true := by
  induction k generalizing i with
  | zero =>
    have eq : i=j := by omega
    exact eq ▸ h
  | succ k ih =>
    simp only [wheel,Bool.and_eq_true] at h
    by_cases before : j < i + 2^k
    · exact ih i h.1 lo before
    · apply ih (i+2^k) h.2 (by omega)
      simp only [Nat.pow_succ] at hi
      omega

private theorem wheel_residues : ∀ r : Fin 30, r.val%2≠0 → r.val%3≠0 → r.val%5≠0 →
    r.val=1 ∨ r.val=7 ∨ r.val=11 ∨ r.val=13 ∨
    r.val=17 ∨ r.val=19 ∨ r.val=23 ∨ r.val=29 := by decide +kernel

private theorem wheel_clear (p j r : Nat) (base : wheelBlock p j=true)
    (low : 2 ≤ 30*j+r) (hr : r=1 ∨ r=7 ∨ r=11 ∨ r=13 ∨
        r=17 ∨ r=19 ∨ r=23 ∨ r=29) : ¬ (30*j+r)∣p := by
  simp only [wheelBlock,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at base
  obtain ⟨⟨⟨⟨⟨⟨⟨h1,h7⟩,h11⟩,h13⟩,h17⟩,h19⟩,h23⟩,h29⟩ := base
  intro hd
  have hz := Nat.mod_eq_zero_of_dvd hd
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases h1 with e|e
    · omega
    · exact e hz
  all_goals contradiction

def wheelPrimeCheck (p k : Nat) := decide (1 < p ∧ p < (30*2^k)^2 ∧ p%2≠0 ∧ p%3≠0 ∧ p%5≠0) && wheel k p 0

theorem wheelPrime_sound {p k : Nat} (ok : wheelPrimeCheck p k=true) : Atomic p := by
  simp only [wheelPrimeCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨hp,cap,h2,h3,h5⟩,tests⟩ := ok
  have lower (d : Nat) (hd : d∣p) (dd : 2 ≤ d) : 30*2^k ≤ d := by
    apply Nat.le_of_not_lt
    intro small
    let r := d%30
    let j := d/30
    have dr : 30*j+r=d := Nat.div_add_mod d 30
    have mx : r < 30 := Nat.mod_lt _ (by decide)
    have residue (q : Nat) (qd : q∣30) (h : p%q≠0) : r%q≠0 := by
      intro h0
      have jr : q∣30*j := Nat.dvd_trans qd (Nat.dvd_mul_right 30 j)
      have dr' := Nat.dvd_add jr (Nat.dvd_of_mod_eq_zero h0)
      rw [dr] at dr'
      exact h (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans dr' hd))
    have cls := wheel_residues ⟨r,mx⟩ (residue 2 (by decide) h2) (residue 3 (by decide) h3)
        (residue 5 (by decide) h5)
    have hj : j < 0+2^k := by omega
    exact wheel_clear p j r (wheel_point k p 0 j tests (Nat.zero_le _) hj) (by omega) cls (dr ▸ hd)
  refine ⟨hp,?_⟩
  intro d hd
  by_cases d1 : d=1
  · exact Or.inl d1
  by_cases dp : d=p
  · exact Or.inr dp
  obtain ⟨u,mul⟩ := hd
  have d0 : d≠0 := by intro e;simp [e] at mul;omega
  have u0 : u≠0 := by intro e;simp [e] at mul;omega
  have u1 : u≠1 := by intro e;simp [e] at mul;omega
  have ca := lower d ⟨u,mul⟩ (by omega)
  have cb := lower u ⟨d,mul.trans (Nat.mul_comm ..)⟩ (by omega)
  have lim := Nat.mul_le_mul ca cb
  rw [←Nat.pow_two,←mul] at lim
  omega

def ladder : Nat → List (Nat × Nat) → Bool
  | hi,[] => decide (hi < 10000)
  | hi,(p,k)::xs => decide (972 ≤ p ∧ 14*(hi+10)+15200 ≤ 16*p) && wheelPrimeCheck p k && ladder p xs

theorem ladder_sound (π : Nat→Nat) (count : ∀ y,14*π y ≤ 2*y+7600)
    (xs : List (Nat×Nat)) (hi : Nat) (ok : ladder hi xs=true) (n : Nat)
    (lo : 10000 ≤ n) (hn : n ≤ hi) :
    ∃ p < n, Atomic p ∧ 972 ≤ p ∧ n+9 ≤ 2*p-1-2*π (3*p) := by
  induction xs generalizing hi with
  | nil => simp [ladder] at ok; omega
  | cons a xs ih =>
    obtain ⟨p,k⟩ := a
    simp only [ladder,Bool.and_eq_true,decide_eq_true_eq] at ok
    by_cases prev : p < n
    · have c := count (3*p)
      exact ⟨p,prev,wheelPrime_sound ok.1.2,ok.1.1.1,by omega⟩
    · exact ih p ok.2 (by omega)

theorem infinite_bridge (π : Nat→Nat) (count : ∀ y,26*π y+2 ≤ 2*y+2^27)
    (gap : ∀ t : Nat, 2^20 ≤ t → ∃ p, Atomic p ∧ 4*t < p ∧ p ≤ 6*t)
    (n : Nat) (lo : 2^30 ≤ n) : ∃ p < n, Atomic p ∧ 972 ≤ p ∧ n+9 ≤ 2*p-1-2*π (3*p) := by
  let t := (n-1)/6
  have h : n ≤ 6*t+6 ∧ 6*t < n := by dsimp [t];omega
  have cut : 2^20 ≤ t := by omega
  obtain ⟨p,prime,pl,pu⟩ := gap t cut
  have c := count (3*p)
  exact ⟨p,by omega,prime,by omega,by omega⟩

end OMA.Record329733CubeTail

namespace OMA.Record329733CubeTail

theorem allowed_of_atomic {p : Nat} (hp : Atomic p) : allowed p=true := by
  have safe (q : Nat) (q1 : q≠1) (ne : p≠q) : p%q≠0 := by
    intro fail
    exact (hp.2 q (Nat.dvd_of_mod_eq_zero fail)).elim q1 (fun h => ne h.symm)
  by_cases h2 : p=2
  · simp [allowed,h2]
  by_cases h3 : p=3
  · simp [allowed,h3]
  by_cases h5 : p=5
  · simp [allowed,h5]
  by_cases h7 : p=7
  · simp [allowed,h7]
  have odd : p%2=1 := by have := safe 2 (by decide) h2;omega
  simp [allowed,odd,safe 3 (by decide) h3,
    safe 5 (by decide) h5,safe 7 (by decide) h7]

theorem both_counts (y : Nat) (xs : List Nat) (nd : xs.Nodup) (prime : ∀ p∈xs,Atomic p)
    (product : xs.prod ≤ 4^y) :
    14*xs.length ≤ 2*y+7600 ∧ 26*xs.length+2 ≤ 2*y+2^27 := by
  have pos (p : Nat) (h : p∈xs) : 0 < p := Nat.lt_trans (by decide : 0 < 1) (prime p h).1
  have a := count_from_product 14 y xs pos product
  have b := count_from_product 26 y xs pos product
  have c := budget_le_sieve 14 xs nd (fun p h => allowed_of_atomic (prime p h))
  have d := sieveBudget14
  have e := budget_le_power 26 xs nd
  omega

end OMA.Record329733CubeTail

namespace OMA.Record329733CubeTail

private def anchorsData : List (Nat×Nat) := [
  (939525073,10), (822085399,10), (719325697,10), (629410963,10), (550735567,10),
  (481894591,10), (421658759,10), (368952373,10), (322834297,10), (282480971,10),
  (247171829,10), (216276317,9), (189242737,9), (165588359,9), (144890773,9),
  (126780403,9), (110933819,9), (97068089,9), (84935549,9), (74319571,9),
  (65030587,9), (56902733,8), (49790857,8), (43567973,8), (38122939,8),
  (33358531,8), (29189683,8), (25541933,8), (22350151,8), (19557401,8),
  (17113697,8), (14975509,8), (13104557,7), (11467453,7), (10034987,7),
  (8781583,7), (7684871,7), (6725239,7), (5885543,7), (5150819,7),
  (4507949,7), (3945427,7), (3453217,6), (3022543,6), (2645701,6),
  (2315953,6), (2027423,6), (1774957,6), (1554073,6), (1360781,6),
  (1191643,6), (1043657,6), (914161,5), (800861,5), (701719,5),
  (614963,5), (539089,5), (472669,5), (414553,5), (363719,5),
  (319223,5), (280297,5), (246223,5), (216421,4), (190331,4),
  (167521,4), (147541,4), (130069,4), (114773,4), (101399,4),
  (89689,4), (79451,4), (70481,4), (62633,4), (55763,3),
  (49757,3), (44497,3), (39901,3), (35879,3), (32353,3),
  (29269,3), (26573,3), (24223,3), (22157,3), (20347,3),
  (18773,3), (17387,3), (16183,3), (15121,3), (14197,2),
  (13397,2), (12689,2), (12071,2), (11527,2), (11047,2),
  (10627,2), (10259,2), (9941,2)
]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem anchorsData_ok : ladder (2^30) anchorsData=true := by decide +kernel

theorem finite_bridge (π : Nat→Nat) (count : ∀ y,14*π y ≤ 2*y+7600)
    (n : Nat) (lo : 10000 ≤ n) (hi : n ≤ 2^30) :
    ∃ p < n, Atomic p ∧ 972 ≤ p ∧ n+9 ≤ 2*p-1-2*π (3*p) :=
  ladder_sound π count anchorsData (2^30) anchorsData_ok n lo hi

end OMA.Record329733CubeTail

namespace OMA.Record329733CubeTail

private theorem list_prod_eq (xs : List Nat) (hx : xs.Nodup) :
    (∏ p ∈ xs.toFinset,p) = xs.prod := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    have hn := List.nodup_cons.mp hx
    have fresh : p ∉ xs.toFinset := by simpa using hn.1
    simp only [List.toFinset_cons,Finset.prod_insert fresh,List.prod_cons,ih hn.2]

theorem count_bounds (y : Nat) : 14*Nat.primeCounting y ≤ 2*y+7600 ∧
    26*Nat.primeCounting y+2 ≤ 2*y+2^27 := by
  classical
  let s := Nat.primesLE y
  have lens : s.toList.length=Nat.primeCounting y := by
    calc
      _ = s.toList.toFinset.card := (List.toFinset_card_of_nodup s.nodup_toList).symm
      _ = Nat.primeCounting y := by rw [Finset.toList_toFinset];exact Nat.primesLE_card_eq_primeCounting y
  have prod : s.toList.prod ≤ 4^y := by
    calc
      _ = ∏ p ∈ s.toList.toFinset,p := (list_prod_eq s.toList s.nodup_toList).symm
      _ = primorial y := by rw [Finset.toList_toFinset];exact (primorial_eq_prod_primesLE y).symm
      _ ≤ _ := primorial_le_four_pow y
  have hp (p : Nat) (h : p∈s.toList) : Atomic p :=
    Nat.prime_def.mp (Nat.prime_of_mem_primesLE (Finset.mem_toList.mp h))
  rw [←lens]
  exact both_counts y s.toList s.nodup_toList hp prod

/-- Reduction of the large-index prime comparison to the integer prime interval (4t,6t]. -/
theorem comparison_of_interval
    (gap : ∀ t : Nat,65536 ≤ t → ∃ p,p.Prime ∧ 4*t < p ∧ p ≤ 6*t)
    (n : Nat) (hn : 10000 ≤ n) :
    ∃ p < n, p.Prime ∧ 972 ≤ p ∧ n+9 ≤ 2*p-1-2*Nat.primeCounting (3*p) := by
  have r : ∃ p < n,Atomic p ∧ 972 ≤ p ∧ n+9 ≤ 2*p-1-2*Nat.primeCounting (3*p) := by
    by_cases hi : n ≤ 2^30
    · exact finite_bridge Nat.primeCounting (fun y => (count_bounds y).1) n hn hi
    · apply infinite_bridge Nat.primeCounting (fun y => (count_bounds y).2) _ n (by omega)
      intro t ht
      obtain ⟨p,hp,hl,hu⟩ := gap t (by omega)
      exact ⟨p,Nat.prime_def.mp hp,hl,hu⟩
  obtain ⟨p,lt,hp,cut,comparison⟩ := r
  exact ⟨p,lt,Nat.prime_def.mpr hp,cut,comparison⟩

end OMA.Record329733CubeTail

theorem OMA.recordTail : OMA.A329733RecordSplit.H3 := by
  apply OMA.Record329733CubeTail.comparison_of_interval
  intro t ht
  obtain ⟨p,hp,lower,upper⟩ := OMA.Record329733PrimeInterval.prime_between_four_and_six t ht
  exact ⟨p,hp,lower,Nat.le_of_lt upper⟩

theorem OMA.solution : OMA.R_oeis_a329733_R1.H1 :=
  OMA.A329733RecordSplit.main OMA.recordFinite OMA.Record329733CubePrime.prime_count OMA.recordTail
