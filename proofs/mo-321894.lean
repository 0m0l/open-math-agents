import OMAStatements.S_mo_321894
import Mathlib

-- Credit: @damred

/-!
# A shifted-conjugacy quotient cannot retain the free one-generator shelf

Negative answer to https://mathoverflow.net/questions/321894. In fact it suffices
to assume freeness at the identity braid. We work directly with the given Artin
presentation; in particular, no faithfulness or ordering theorem is needed.

Write a tuple of terms as the product of their values, shifted successively.
Every positive m-strand braid c is such a product of m colors, by applying
positive crossings (a,b) ↦ (a*b,a) to a tuple of generators. The value of the
corresponding right-nested term, ending with one more generator, is

    c Dₘ sh(c)⁻¹,   Dₘ = σₘ₋₁ ⋯ σ₀.

This test is unchanged by right multiplication by an m-strand braid, so merely
comparing two m-strand colorings is not enough. Instead take TWO copies of a
coloring and pass the first color over the next m. The last m colors again give
the original tuple; the product of the first m is

    R(c) = c shᵐ(c) Pₘ shᵐ(c)⁻¹,   Pₘ = σ₀ ⋯ σₘ₋₁.

For a kernel element g write g = c⁻¹d with c,d positive. Freeness forces the
tests of R(c), R(d) to be equal as actual braids. Deleting strand m (numbered
from zero) therefore leaves x = R(c)⁻¹ R(d) unchanged, so x has support on
the first m strands. Cancellation now gives Pₘ x shᵐ(g) = g shᵐ(g) Pₘ.
Successively deleting the first strand reduces this to sh(g) commuting with σ₀.
One final deletion shows g is the shift of a kernel element on fewer strands.
-/

namespace BraidSeparation
open OMA.S_mo_321894

/-! ### Finite supports, shifts and the two crossing strings -/

lemma art (i : ℕ) : σ i * σ (i+1) * σ i = σ (i+1) * σ i * σ (i+1) := by
  apply mul_inv_eq_one.mp
  simpa only [map_mul,map_inv,σ,PresentedGroup.of] using PresentedGroup.one_of_mem (rels := braidRels)
    (show FreeGroup.of i * FreeGroup.of (i+1) * FreeGroup.of i *
      (FreeGroup.of (i+1) * FreeGroup.of i * FreeGroup.of (i+1))⁻¹ ∈ braidRels from
       Or.inl ⟨i,rfl⟩)

lemma far {i j : ℕ} (h : i+2 ≤ j) : Commute (σ i) (σ j) := by
  apply mul_inv_eq_one.mp
  simpa only [map_mul,map_inv,σ,PresentedGroup.of] using PresentedGroup.one_of_mem (rels := braidRels)
    (show FreeGroup.of i * FreeGroup.of j * (FreeGroup.of j * FreeGroup.of i)⁻¹ ∈
      braidRels from Or.inr ⟨i,j,h,rfl⟩)

lemma move (i : ℕ) : sh (σ i) = σ (i+1) := by
  simp [σ,sh]

def push : ℕ → BInf →* BInf
  | 0 => MonoidHom.id _
  | n+1 => sh.comp (push n)

lemma ps (n : ℕ) (x : BInf) : push (n+1) x = sh (push n x) := rfl
lemma pe (x : BInf) : push 0 x = x := rfl

lemma ps' (n : ℕ) (x : BInf) : push n (sh x) = push (n+1) x := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg sh ih

lemma pi (n i : ℕ) : push n (σ i) = σ (i+n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ps,ih,move,Nat.add_assoc]

lemma bi (P : BInf → Prop) (o : P 1) (s : ∀ i, P (σ i))
    (m : ∀ x y, P x → P y → P (x*y)) (v : ∀ x, P x → P x⁻¹) (x : BInf) : P x := by
  exact PresentedGroup.generated_by braidRels
    { carrier := {x | P x}
      one_mem' := o
      mul_mem' := fun {x y} => m x y
      inv_mem' := fun {x} => v x } s x

def lane (n : ℕ) : Subgroup BInf :=
  Subgroup.closure {x | ∃ i : ℕ, i+1<n ∧ x = σ i}

lemma strand {n i : ℕ} (h : i+1<n) : σ i ∈ lane n :=
  Subgroup.subset_closure ⟨i,h,rfl⟩

lemma wider {m n : ℕ} (h : m ≤ n) : lane m ≤ lane n := by
  apply Subgroup.closure_mono
  rintro _ ⟨i,hi,rfl⟩
  exact ⟨i,by omega,rfl⟩

lemma inLane (x : BInf) : ∃ n : ℕ, x ∈ lane n := by
  refine bi (fun g => ∃ n, g ∈ lane n) ⟨0,one_mem _⟩
    (fun i => ⟨i+2,strand (by omega)⟩) ?_ ?_ x
  · rintro a b ⟨i,hi⟩ ⟨j,hj⟩
    exact ⟨max i j, mul_mem (wider (le_max_left ..) hi) (wider (le_max_right ..) hj)⟩
  · rintro g ⟨i,hi⟩
    exact ⟨i,inv_mem hi⟩

lemma across {i n : ℕ} (h : i+2≤n) (x : BInf) :
    Commute (σ i) (push n x) := by
  refine bi (fun g => Commute (σ i) (push n g)) ?_ ?_ ?_ ?_ x
  · rw [map_one]; exact Commute.one_right _
  · intro j; rw [pi]; exact far (by omega)
  · intro a b ha hb; rw [map_mul]; exact ha.mul_right hb
  · intro a ha; rw [map_inv]; exact ha.inv_right

lemma beside {x : BInf} {m n : ℕ} (h : x ∈ lane m) (hm : m ≤ n) (y : BInf) :
    Commute x (push n y) := by
  induction h using Subgroup.closure_induction with
  | mem g h => obtain ⟨i,hi,rfl⟩ := h; exact across (by omega) _
  | one => exact Commute.one_left _
  | mul _ _ _ _ a b => exact a.mul_left b
  | inv _ _ a => exact a.inv_left

def asc : ℕ → BInf
  | 0 => 1
  | n+1 => asc n * σ n

def desc : ℕ → BInf
  | 0 => 1
  | n+1 => σ n * desc n

lemma aLane (n : ℕ) : asc n ∈ lane (n+1) := by
  induction n with
  | zero => exact one_mem _
  | succ n ih => exact mul_mem (wider (Nat.le_succ _) ih) (strand (by omega))

lemma dLane (n : ℕ) : desc n ∈ lane (n+1) := by
  induction n with
  | zero => exact one_mem _
  | succ n ih => exact mul_mem (strand (by omega)) (wider (Nat.le_succ _) ih)

lemma asc' (n : ℕ) : asc (n+1) = σ 0 * sh (asc n) := by
  induction n with
  | zero => simp [asc]
  | succ n ih => change asc (n+1) * σ (n+1) = σ 0 * sh (asc n * σ n)
                 rw [ih,map_mul,move,mul_assoc]

lemma desc' (n : ℕ) : desc (n+1) = sh (desc n) * σ 0 := by
  induction n with
  | zero => simp [desc]
  | succ n ih => change σ (n+1) * desc (n+1) = sh (σ n * desc n) * σ 0
                 rw [ih,map_mul,move,mul_assoc]

lemma edgeFar {n i : ℕ} {x : BInf} (h : x ∈ lane n) (hi : n ≤ i) :
    Commute x (σ i) := by
  simpa only [pi,Nat.zero_add] using beside h hi (σ 0)

lemma slideOne {i n : ℕ} (h : i+1<n) :
    asc n * σ i = σ (i+1) * asc n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases a : i+1<n
    · rw [asc,mul_assoc,(far (show i+2≤n by omega)).symm.eq,← mul_assoc,ih a,mul_assoc]
    · have en : n=i+1 := by omega
      subst n
      change asc i * σ i * σ (i+1) * σ i = σ (i+1) * (asc i * σ i * σ (i+1))
      rw [mul_assoc, mul_assoc,← mul_assoc (σ i),art,← mul_assoc,← mul_assoc,
        (edgeFar (aLane i) le_rfl).eq]
      group

lemma slide {n : ℕ} {x : BInf} (h : x ∈ lane n) :
    asc n * x = sh x * asc n := by
  induction h using Subgroup.closure_induction with
  | mem x h =>
    obtain ⟨i,hi,rfl⟩ := h
    rw [move,slideOne hi]
  | one => simp
  | mul x y _ _ a b => rw [← mul_assoc,a,mul_assoc,b, map_mul,mul_assoc]
  | inv x _ a => rw [map_inv, mul_inv_eq_iff_eq_mul, mul_assoc, a, inv_mul_cancel_left]

def plus (n : ℕ) : Submonoid BInf :=
  Submonoid.closure {x | ∃ i : ℕ, i+1<n ∧ x = σ i}

lemma widerP {m n : ℕ} (h : m ≤ n) : plus m ≤ plus n := by
  apply Submonoid.closure_mono
  rintro _ ⟨i,hi,rfl⟩
  exact ⟨i,by omega,rfl⟩

lemma pos {n i : ℕ} (h : i+1<n) : σ i ∈ plus n :=
  Submonoid.subset_closure ⟨i,h,rfl⟩

lemma pLane {n : ℕ} {x : BInf} (h : x ∈ plus n) : x ∈ lane n := by
  induction h using Submonoid.closure_induction with
  | mem x h => exact Subgroup.subset_closure h
  | one => exact one_mem _
  | mul _ _ _ _ a b => exact mul_mem a b

lemma aPlus (n : ℕ) : asc n ∈ plus (n+1) := by
  induction n with
  | zero => exact one_mem _
  | succ n ih => exact mul_mem (widerP (Nat.le_succ _) ih) (pos (by omega))

lemma roll {i n j : ℕ} (h : i+j<n) :
    asc n ^ j * σ i = σ (i+j) * asc n ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',mul_assoc,ih (by omega),← mul_assoc,slideOne (by omega),
      Nat.add_assoc, mul_assoc]

lemma wrap (n : ℕ) :
    asc (n+1) ^ 2 * σ n = σ 0 * asc (n+1) ^ 2 := by
  have h : asc (n+1)^2 = σ 0 * asc (n+1) * asc n := by
    rw [pow_two,mul_assoc,slide (aLane n),← mul_assoc,← asc']
  conv_lhs => rw [h, mul_assoc, show asc n * σ n = asc (n+1) from rfl,mul_assoc]
  rw [pow_two]

lemma centerOne {i n : ℕ} (h : i < n) :
    Commute (asc n ^ (n+1)) (σ i) := by
  cases n with
  | zero => omega
  | succ n =>
    let z := asc (n+1)
    have eqn : z ^ (n+1+1) = z^i * z^2 * z^(n-i) := by
      rw [← pow_add,← pow_add,show i+2+(n-i)=n+1+1 by omega]
    have a : z^(n-i) * σ i = σ n * z^(n-i) := by
      simpa only [show i+(n-i)=n by omega] using
        roll (n:=n+1) (i:=i) (j:=n-i) (by omega)
    have b : z^i * σ 0 = σ i * z^i := by
      simpa only [Nat.zero_add] using roll (n:=n+1) (i:=0) (j:=i) (by omega)
    change z ^ (n+1+1) * σ i = σ i * z ^ (n+1+1)
    rw [eqn,mul_assoc,a,← mul_assoc,mul_assoc (z^i),show z^2 * σ n = _ from wrap n,
      ← mul_assoc,b]
    simp only [mul_assoc,z]

lemma centerAll {n : ℕ} {x : BInf} (h : x ∈ lane (n+1)) :
    Commute (asc n ^ (n+1)) x := by
  induction h using Subgroup.closure_induction with
  | mem x h => obtain ⟨i,hi,rfl⟩ := h; exact centerOne (by omega)
  | one => exact Commute.one_right _
  | mul _ _ _ _ a b => exact a.mul_right b
  | inv _ _ a => exact a.inv_right

lemma clear {n i : ℕ} (h : i<n) : asc n ^ (n+1) * (σ i)⁻¹ ∈ plus (n+1) := by
  cases n with
  | zero => omega
  | succ n =>
    have a : asc (n+1) ^ (n-i) * (σ i)⁻¹ = (σ n)⁻¹ * asc (n+1) ^ (n-i) := by
      rw [mul_inv_eq_iff_eq_mul, mul_assoc, roll (by omega),
        show i+(n-i)=n by omega,inv_mul_cancel_left]
    rw [show asc (n+1) ^ (n+1+1) = asc (n+1) ^ (i+1+1)*asc (n+1) ^ (n-i) by
        rw [← pow_add,show i+1+1+(n-i)=n+1+1 by omega],
      mul_assoc,a,← mul_assoc,pow_succ, mul_assoc _ _ (σ n)⁻¹,show asc (n+1) * (σ n)⁻¹ = asc n by
        rw [asc,mul_inv_cancel_right]]
    exact mul_mem (mul_mem (pow_mem (aPlus _) _) (widerP (Nat.le_succ _) (aPlus _)))
      (pow_mem (aPlus _) _)

lemma fractions {n : ℕ} {x : BInf} (h : x ∈ lane (n+1)) :
    ∃ c ∈ plus (n+1), c * x ∈ plus (n+1) := by
  induction h using Subgroup.closure_induction_right with
  | one => exact ⟨1,one_mem _,by simp⟩
  | mul_right x hx y hy ih =>
    obtain ⟨i,hi,rfl⟩ := hy
    obtain ⟨c,hc,hd⟩ := ih
    exact ⟨c,hc,by rw [← mul_assoc]; exact mul_mem hd (pos hi)⟩
  | mul_inv_cancel x hx y hy ih =>
    obtain ⟨i,hi,rfl⟩ := hy
    obtain ⟨c,hc,hd⟩ := ih
    refine ⟨c * asc n ^ (n+1),mul_mem hc (pow_mem (aPlus _) _),?_⟩
    rw [mul_assoc,← mul_assoc _ x,(centerAll hx).eq,mul_assoc x,← mul_assoc c x]
    exact mul_mem hd (clear (by omega))

/-! ### Deleting one marked strand
Read from right to left. Track the position of the missing strand, and record
exactly those crossings which survive. This needs no geometric braid theory. -/

abbrev Track := ℕ × BInf

def cut (i : ℕ) (a : BInf → BInf) (t : Track) : Track :=
  let (j,b) := t
  if j < i then (j,a (σ (i-1))*b) else
  if j=i then (j+1,b) else
  if j=i+1 then (i,b) else (j,a (σ i)*b)

def pass (i : ℕ) : Equiv.Perm Track where
  toFun := cut i id
  invFun := cut i Inv.inv
  left_inv := by
    rintro ⟨j,b⟩
    simp only [cut,id_eq]
    split_ifs <;> first | omega | simp_all
  right_inv := by
    rintro ⟨j,b⟩
    simp only [cut,id_eq]
    split_ifs <;> first | omega | simp_all

lemma passEq (i j : ℕ) (b : BInf) :
    pass i (j,b) =
      if j < i then (j,σ (i-1)*b) else
      if j=i then (j+1,b) else if j=i+1 then (i,b) else (j,σ i*b) := rfl

lemma passInv (i j : ℕ) (b : BInf) :
    (pass i)⁻¹ (j,b) =
      if j < i then (j,(σ (i-1))⁻¹*b) else
      if j=i then (j+1,b) else if j=i+1 then (i,b) else (j,(σ i)⁻¹*b) := rfl

lemma passArt (i : ℕ) :
    pass i * pass (i+1) * pass i = pass (i+1) * pass i * pass (i+1) := by
  apply Equiv.ext
  rintro ⟨j,b⟩
  simp only [Equiv.Perm.mul_apply]
  rcases lt_trichotomy j i with a|a|a
  · have e : i-1+1=i := by omega
    have h := art (i-1)
    rw [e] at h
    simp [passEq,a,show j < i+1 by omega,← mul_assoc,h]
  · subst j; simp [passEq,show ¬i+1+1 < i by omega,show i+1+1≠i by omega]
  · rcases lt_trichotomy j (i+1+1) with d|d|d
    · have e : j=i+1 := by omega
      subst j; simp [passEq,show ¬i+1+1 < i by omega,show i+1+1≠i by omega]
    · subst j; simp [passEq,show ¬i+1+1 < i by omega,show i+1+1≠i by omega]
    · simp [passEq,show ¬j < i by omega,show ¬j < i+1 by omega,show j≠i by omega,
        show j≠i+1 by omega,show j≠i+1+1 by omega,← mul_assoc,art]

lemma passFar {i k : ℕ} (h : i+2≤k) : pass i * pass k = pass k * pass i := by
  apply Equiv.ext
  rintro ⟨j,b⟩
  simp only [Equiv.Perm.mul_apply]
  by_cases a : j < i
  · have e := far (i:=i-1) (j:=k-1) (by omega)
    simp [passEq,a,show j<k by omega,← mul_assoc,e.eq]
  by_cases d : j=i
  · subst j; simp [passEq,show i<k by omega,show i+1<k by omega]
  by_cases e : j=i+1
  · subst j; simp [passEq,show i<k by omega,show i+1<k by omega]
  by_cases f : j<k
  · have c := far (i:=i) (j:=k-1) (by omega)
    simp [passEq,a,d,e,f,← mul_assoc,c.eq]
  by_cases g : j=k
  · subst j
    simp [passEq,a,d,e,show ¬ k+1 < i by omega,show k+1≠i by omega]
  by_cases l : j=k+1
  · subst j
    simp [passEq,a,d,show ¬ k < i by omega,show k≠i by omega,show k≠i+1 by omega]
  simp [passEq,a,d,e,f,g,l,← mul_assoc,(far h).eq]

def dropStrand : BInf →* Equiv.Perm Track :=
  PresentedGroup.toGroup (f := pass) (by
    rintro r (⟨i,rfl⟩ | ⟨i,j,h,rfl⟩)
    · simp only [map_mul,map_inv,FreeGroup.lift_apply_of,passArt i,mul_inv_cancel]
    · simp only [map_mul,map_inv,FreeGroup.lift_apply_of,passFar h,mul_inv_cancel])

lemma dropσ (i : ℕ) : dropStrand (σ i) = pass i := by
  simp [dropStrand,σ]

lemma invAct (e : Equiv.Perm Track) (t : Track) : e (e⁻¹ t) = t :=
  e.apply_symm_apply t

lemma trackMul (g : BInf) (j : ℕ) (b : BInf) :
    dropStrand g (j,b) =
      ((dropStrand g (j,1)).1,(dropStrand g (j,1)).2*b) := by
  suffices h : ∀ t : Track, dropStrand g (t.1,t.2*b) =
      ((dropStrand g t).1,(dropStrand g t).2*b) by
    simpa using h (j,1)
  refine bi (fun a => ∀ t : Track, dropStrand a (t.1,t.2*b) =
      ((dropStrand a t).1,(dropStrand a t).2*b)) ?_ ?_ ?_ ?_ g
  · simp
  · rintro i ⟨k,x⟩
    simp only [dropσ,passEq]
    split_ifs <;> simp [mul_assoc]
  · intro x y a c t
    rw [map_mul,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,c,a]
  · intro x a t
    rw [map_inv]
    apply (dropStrand x).injective
    rw [invAct,a,invAct]

lemma trackLane {n : ℕ} {g : BInf} (h : g ∈ lane n) {j : ℕ} (hj : j<n) :
    (dropStrand g (j,1)).1 < n ∧ (dropStrand g (j,1)).2 ∈ lane (n-1) := by
  induction h using Subgroup.closure_induction_left with
  | one => simpa using And.intro hj (one_mem (lane (n-1)))
  | mul_left x hx y hy ih =>
    obtain ⟨i,hi,rfl⟩ := hx
    rw [map_mul,Equiv.Perm.mul_apply,dropσ]
    generalize dropStrand y (j,1)=t at *
    rcases t with ⟨k,a⟩
    change k<n ∧ a ∈ lane (n-1) at ih
    rw [passEq]
    split_ifs
    · exact ⟨ih.1,mul_mem (strand (by omega)) ih.2⟩
    · exact ⟨by dsimp; omega,ih.2⟩
    · exact ⟨by dsimp; omega,ih.2⟩
    · exact ⟨ih.1,mul_mem (strand (by omega)) ih.2⟩
  | inv_mul_cancel x hx y hy ih =>
    obtain ⟨i,hi,rfl⟩ := hx
    rw [map_mul,Equiv.Perm.mul_apply,map_inv,dropσ]
    generalize dropStrand y (j,1)=t at *
    rcases t with ⟨k,a⟩
    change k<n ∧ a ∈ lane (n-1) at ih
    rw [passInv]
    split_ifs
    · exact ⟨ih.1,mul_mem (inv_mem (strand (by omega))) ih.2⟩
    · exact ⟨by dsimp; omega,ih.2⟩
    · exact ⟨by dsimp; omega,ih.2⟩
    · exact ⟨ih.1,mul_mem (inv_mem (strand (by omega))) ih.2⟩

lemma vacuous {x : BInf} (h : x ∈ lane 1) : x=1 := by
  induction h using Subgroup.closure_induction with
  | mem _ h => obtain ⟨i,hi,_⟩ := h; omega
  | one => rfl
  | mul _ _ _ _ a b => simp [a,b]
  | inv _ _ a => simp [a]

lemma dropSh (g x : BInf) : dropStrand (sh g) (0,x) = (0,g*x) := by
  revert x
  refine bi (fun y => ∀ x, dropStrand (sh y) (0,x) = (0,y*x)) ?_ ?_ ?_ ?_ g
  · simp
  · intro i x; rw [move,dropσ,passEq]; simp
  · intro a b ha hb x; rw [map_mul,map_mul,Equiv.Perm.mul_apply,hb,ha,mul_assoc]
  · intro a ha x
    rw [map_inv,map_inv]
    apply (dropStrand (sh a)).injective
    rw [invAct,ha,mul_inv_cancel_left]

lemma dropD (n : ℕ) (x : BInf) : dropStrand (desc n) (0,x) = (n,x) := by
  induction n with
  | zero => simp [desc]
  | succ n ih => rw [desc,map_mul,Equiv.Perm.mul_apply,ih,dropσ,passEq]; simp

lemma fixedSupport {x : BInf} {m : ℕ} (h : x * desc m = desc m * sh x) :
    x ∈ lane m := by
  have e := congrArg (fun a => dropStrand a (0,1)) h
  rw [map_mul,map_mul,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,dropD,dropSh,dropD,mul_one] at e
  obtain ⟨n,hn⟩ := inLane x
  induction n with
  | zero => exact wider (Nat.zero_le _) hn
  | succ n ih =>
    by_cases a : m<n+1
    · have hl := (trackLane hn a).2
      rw [e] at hl
      exact ih hl
    · exact wider (by omega) hn

/-- Shrink a two-block identity until the blocks touch the first strand.
At each step the marked strand cannot exit the first block. -/
lemma squeeze (g : BInf) (n : ℕ) {x y : BInf}
    (hx : x ∈ lane (n+1)) (hy : y ∈ lane (n+1))
    (eq : x * push (n+1) g = (σ n)⁻¹ * y * push (n+1) g * σ n) :
    sh g * σ 0 = σ 0 * sh g := by
  induction n generalizing x y with
  | zero =>
    rw [vacuous hx,vacuous hy,one_mul,mul_one,mul_assoc] at eq
    exact (eq_inv_mul_iff_mul_eq.mp eq).symm
  | succ n ih =>
    have h := congrArg (fun z => dropStrand z (0,1)) eq
    rw [map_mul,map_mul,map_mul,map_mul,map_inv,dropσ,
      Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,
      ps (n+1),dropSh,passEq,if_pos (Nat.zero_lt_succ _),Nat.add_sub_cancel,
      mul_one,mul_one,dropSh,trackMul x,trackMul y] at h
    have a := trackLane hx (Nat.zero_lt_succ _)
    have b := trackLane hy (Nat.zero_lt_succ _)
    generalize dropStrand x (0,1)=p at *
    generalize dropStrand y (0,1)=q at *
    rcases p with ⟨j,t⟩
    rcases q with ⟨k,s⟩
    change j<n+2 ∧ t ∈ lane (n+1) at a
    change k<n+2 ∧ s ∈ lane (n+1) at b
    dsimp only at h
    rw [passInv] at h
    have kl : k<n+1 := by
      by_contra hl
      rw [if_neg hl,if_pos (show k=n+1 by omega)] at h
      have h' : j=k+1 := congrArg Prod.fst h
      omega
    rw [if_pos kl,Nat.add_sub_cancel] at h
    have h' := congrArg Prod.snd h
    dsimp only at h'
    apply ih a.2 b.2
    simpa only [mul_assoc] using h'

lemma shorten (g : BInf) (e : sh g * σ 0 = σ 0 * sh g) {n : ℕ}
    (h : g ∈ lane (n+1)) : ∃ x ∈ lane n, g = sh x := by
  have a := congrArg (fun y => dropStrand y (0,1)) e
  rw [map_mul,map_mul,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,dropSh,dropσ,
    passEq,passEq,mul_one] at a
  simp only [lt_self_iff_false,↓reduceIte] at a
  have b := trackLane h (Nat.zero_lt_succ _)
  have ds : ∀ z : BInf, ∀ j : ℕ, ∀ w : BInf,
      dropStrand (sh z) (j+1,sh w) =
        ((dropStrand z (j,w)).1+1,sh (dropStrand z (j,w)).2) := by
    intro z
    let up : Track → Track := fun t => (t.1+1,sh t.2)
    suffices h : ∀ t, dropStrand (sh z) (up t) = up (dropStrand z t) from
      fun j w => h (j,w)
    refine bi (fun y => ∀ t, dropStrand (sh y) (up t) = up (dropStrand y t)) ?_ ?_ ?_ ?_ z
    · simp
    · rintro i ⟨j,w⟩
      dsimp only [up]
      rw [move,dropσ,dropσ,passEq,passEq]
      simp only [Nat.add_lt_add_iff_right,Nat.add_right_cancel_iff]
      split_ifs <;> simp [map_mul,move]
      all_goals rw [Nat.sub_add_cancel (by omega)]
    · intro x y c d t; rw [map_mul,map_mul,map_mul,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,d,c]
    · intro x c t
      rw [map_inv,map_inv]
      apply (dropStrand (sh x)).injective
      rw [invAct,c,map_inv,invAct]
  have f := ds g 0 1
  rw [map_one,a,mul_one] at f
  exact ⟨_, b.2, congrArg Prod.snd f⟩

/-! ### Coloring a positive word, and detecting a product by a term -/

lemma farTwo (x : BInf) : Commute (σ 0) (sh (sh x)) :=
  across (n:=2) (by omega) x

lemma distrib (x y z : BInf) :
    shiftedConj x (shiftedConj y z) =
      shiftedConj (shiftedConj x y) (shiftedConj x z) := by
  have h : σ 0 * σ 1 * σ 0 * (σ 1)⁻¹ = σ 1 * σ 0 := by
    rw [art 0,mul_inv_cancel_right]
  simp only [shiftedConj,map_mul,map_inv,move,mul_inv_rev,mul_assoc,inv_mul_cancel_left]
  rw [(farTwo y).inv_right.symm.left_comm,(farTwo z).left_comm,
    (farTwo x).inv_right.symm.left_comm,inv_inv,inv_mul_cancel_left]
  have he (w : BInf) : σ 0 * (σ 1 * (σ 0 * ((σ 1)⁻¹ * w))) = σ 1 * (σ 0 * w) := by
    simpa only [mul_assoc] using congrArg (fun b => b*w) h
  rw [he]

lemma genuine {s t : Term} (h : LDEq s t) : eval 1 s = eval 1 t := by
  induction h with
  | refl _ => rfl
  | symm _ a => exact a.symm
  | trans _ _ a b => exact a.trans b
  | congr _ _ a b => exact congrArg₂ shiftedConj a b
  | ld _ _ _ => exact distrib _ _ _

def word : List Term → BInf
  | [] => 1
  | a::t => eval 1 a * sh (word t)

lemma joinWords (u v : List Term) :
    word (u++v) = word u * push u.length (word v) := by
  induction u with
  | nil => simp [word,pe]
  | cons a u ih => rw [List.cons_append,List.length_cons,word,ih,word,ps,map_mul,mul_assoc]

lemma exchange (a b : Term) (l : List Term) :
    word (a::b::l) * σ 0 = word (a.op b::a::l) := by
  simp only [word,eval,shiftedConj,map_mul,mul_assoc,inv_mul_cancel_left]
  rw [(farTwo _).eq]

lemma crossOne (l : List Term) (i : ℕ) (hi : i+1<l.length) :
    ∃ v, List.length v = l.length ∧ word v = word l * σ i := by
  induction i generalizing l with
  | zero =>
    match l with
    | [] | [_] => simp at hi
    | a::b::u => exact ⟨a.op b::a::u,rfl,(exchange a b u).symm⟩
  | succ i ih =>
    cases l with
    | nil => simp at hi
    | cons a l =>
      rw [List.length_cons] at hi
      obtain ⟨v,hv,e⟩ := ih l (by omega)
      exact ⟨a::v,by simp [hv],by rw [word,e,word,map_mul,move,mul_assoc]⟩

lemma startWord (m : ℕ) : word (List.replicate m Term.var) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ,word,ih,map_one,mul_one]; rfl

lemma colors {m : ℕ} {c : BInf} (h : c ∈ plus m) :
    ∃ l, List.length l = m ∧ word l = c := by
  induction h using Submonoid.closure_induction_right with
  | one => exact ⟨_,List.length_replicate,startWord m⟩
  | mul_right x hx y hy ih =>
    obtain ⟨i,hi,rfl⟩ := hy
    obtain ⟨l,e,rfl⟩ := ih
    obtain ⟨v,hv,hg⟩ := crossOne l i (by omega)
    exact ⟨v,hv.trans e,hg⟩

def nest : List Term → Term
  | [] => .var
  | a::l => a.op (nest l)

lemma detect (l : List Term) :
    eval 1 (nest l) = word l * desc l.length * (sh (word l))⁻¹ := by
  induction l with
  | nil => simp [word,desc,eval,nest]
  | cons a l ih =>
    rw [nest,eval,ih,shiftedConj,List.length_cons,desc',word]
    simp only [map_mul,map_inv,mul_inv_rev,mul_assoc]
    rw [(farTwo _).inv_right.symm.left_comm]

lemma walk (a : Term) (l : List Term) :
    word (a::l) * asc l.length = word (l.map a.op ++ [a]) := by
  induction l with
  | nil => simp [asc]
  | cons b l ih =>
    rw [List.length_cons,asc',← mul_assoc,exchange,List.map_cons,List.cons_append,
      word, mul_assoc,← map_mul,ih,word]

/-- Use two consecutive copies of the same coloring. Pass the first color
over the next m colors. The last m then repeat the original coloring. -/
def residue (m : ℕ) (c : BInf) : BInf := c * push m c * asc m * (push m c)⁻¹

lemma duplicate {n : ℕ} {c : BInf} (h : c ∈ plus (n+1)) :
    ∃ l, List.length l = n+1 ∧ word l = residue (n+1) c := by
  obtain ⟨l,e,ec⟩ := colors h
  cases l with
  | nil => simp at e
  | cons a u =>
    simp only [List.length_cons,Nat.succ.injEq] at e
    let v := u++[a]
    have hv : v.length=n+1 := by simp [v,e]
    refine ⟨v.map a.op,by simp [hv],?_⟩
    have k : word ((a::v)++u) = c * push (n+1) c := by
      rw [show (a::v)++u = (a::u)++(a::u) by simp [v],joinWords,List.length_cons,e,ec]
    unfold residue
    apply eq_mul_inv_iff_mul_eq.mpr
    rw [← k]
    have w := joinWords (v.map a.op) (a::u)
    rw [List.length_map,hv,ec] at w
    rw [← w,show v.map a.op ++ (a::u) = (v.map a.op ++ [a]) ++ u by simp,
      joinWords, ← walk, joinWords (a::v), hv, List.length_append,List.length_map,
      List.length_singleton,List.length_cons,hv,mul_assoc,mul_assoc]
    rw [(beside (aLane (n+1)) le_rfl _).eq]

/-! ### A free quotient forces the two-block identity -/

lemma compareColors (N : Subgroup BInf) [N.Normal] (free : IsFreeQuot N 1)
    (stable : ∀ x ∈ N, sh x ∈ N)
    {n : ℕ} {c g : BInf} (hc : c ∈ plus n) (hd : c*g ∈ plus n) (hg : g ∈ N)
    (hn : 0<n) : (residue n c)⁻¹ * residue n (c*g) ∈ lane n := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨s,hs,es⟩ := duplicate hc
    obtain ⟨t,ht,et⟩ := duplicate hd
    let q := QuotientGroup.mk' N
    have a : ∀ k, push k g ∈ N := by
      intro k
      induction k with
      | zero => exact hg
      | succ k ih => exact stable _ ih
    have r : q g = 1 := (QuotientGroup.eq_one_iff g).mpr hg
    have b : q (push (n+1) g) = 1 := (QuotientGroup.eq_one_iff _).mpr (a _)
    have e : q (word s) = q (word t) := by
      rw [es,et]
      simp only [residue,map_mul,map_inv,r,b,mul_one]
    have f : q (sh (word s)) = q (sh (word t)) := by
      have h : (word s)⁻¹ * word t ∈ N := by
        apply (QuotientGroup.eq_one_iff _).mp
        change q _ = _
        rw [map_mul,map_inv,e,inv_mul_cancel]
      have k : q (sh ((word s)⁻¹ * word t)) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (stable _ h)
      rw [map_mul,map_inv,map_mul,map_inv] at k
      exact (inv_mul_eq_one.mp k)
    have h : eval 1 (nest s) = eval 1 (nest t) := by
      apply genuine
      apply free
      apply (QuotientGroup.eq_one_iff _).mp
      change q _ = _
      rw [detect,detect,hs,ht]
      simp only [map_mul,map_inv,e,f,inv_mul_cancel]
    rw [detect,detect,hs,ht,es,et] at h
    apply fixedSupport
    rw [map_mul,map_inv]
    have k := congrArg (fun x => (residue (n+1) c)⁻¹ * x * sh (residue (n+1) (c*g))) h

    group at k
    simpa only [mul_assoc,zpow_neg_one,Nat.add_comm 1 n] using k.symm

lemma interlock {c g : BInf} {n : ℕ} (hg : g ∈ lane (n+1))
    (h : (residue (n+1) c)⁻¹ * residue (n+1) (c*g) ∈ lane (n+1)) :
    sh g * σ 0 = σ 0 * sh g := by
  let x := (residue (n+1) c)⁻¹ * residue (n+1) (c*g)
  let a := push (n+1) c
  let b := push (n+1) g
  let p := asc (n+1)
  have ga : Commute g a := beside hg le_rfl c
  have xa : Commute x a := beside h le_rfl c
  have hx : c * a * p * a⁻¹ * x = c * g * (a*b) * p * (a*b)⁻¹ := by
    have r : residue (n+1) c * x = residue (n+1) (c*g) := mul_inv_cancel_left _ _
    unfold residue at r
    rw [map_mul] at r
    exact r
  have k : p * x * b = g * b * p := by
    have k := congrArg (fun w => a⁻¹*c⁻¹*w*a*b) hx

    rw [mul_assoc c g (a*b),← mul_assoc g,ga.eq] at k
    rw [mul_assoc (c*a*p),xa.inv_right.symm.eq] at k
    group at k
    exact k
  let y := (asc n)⁻¹*g*asc n
  have hy : y ∈ lane (n+1) := mul_mem (mul_mem (inv_mem (aLane n)) hg) (aLane n)
  apply squeeze g n h hy
  change asc n * σ n * x * b = g * b * (asc n * σ n) at k
  have ab : Commute (asc n) b := beside (aLane n) le_rfl g
  rw [← mul_assoc (g*b),mul_assoc g,ab.symm.eq] at k
  change x*b = (σ n)⁻¹*((asc n)⁻¹*g*asc n)*b*σ n
  have e := congrArg (fun w => (σ n)⁻¹*(asc n)⁻¹*w) k

  group at e
  simpa only [mul_assoc,zpow_neg_one] using e

theorem separate (N : Subgroup BInf) [N.Normal] (stable : ∀ x ∈ N, sh x ∈ N)
    (free : IsFreeQuot N 1) : N = ⊥ := by
  suffices h : ∀ n : ℕ, ∀ g ∈ lane (n+1), g ∈ N → g = 1 by
    apply bot_unique
    intro g hg
    obtain ⟨n,hn⟩ := inLane g
    exact h n g (wider (Nat.le_succ _) hn) hg
  intro n
  induction n with
  | zero => exact fun _ hg _ => vacuous hg
  | succ n ih =>
    intro g hg hN
    obtain ⟨c,hc,hd⟩ := fractions hg
    have e := interlock hg (compareColors N free stable hc hd hN (Nat.succ_pos _))
    obtain ⟨x,hx,rfl⟩ := shorten g e hg
    have h' : x ∈ N := by
      have k := Subgroup.Normal.conj_mem (inferInstance : N.Normal) _ hN (asc (n+1))⁻¹
      rwa [inv_inv,mul_assoc,← slide hx,inv_mul_cancel_left] at k
    rw [ih x hx h',map_one]
end BraidSeparation

open BraidSeparation

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321894.main) := by
  rintro ⟨N,hN,ne,stable,free⟩
  letI := hN
  exact ne (separate N stable (free 1))
