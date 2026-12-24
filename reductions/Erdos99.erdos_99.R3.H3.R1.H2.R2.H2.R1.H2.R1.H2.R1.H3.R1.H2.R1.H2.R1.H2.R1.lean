import OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic

/-!
# Reduction Erdos99.erdos_99.R3.H3.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1
A triangle-free truss with a closed unit rim and small positive turns has
at most twice as many bars as active interior vertices if it lies in two
layers. This leaves an absent rim or an active vertex deeper than two.
-/

section
open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal

namespace OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop,
  let t := Real.sqrt 3; let D0 := Real.sqrt (2*t/Real.pi*n)
  let K := (Real.pi/t*D0+Real.pi/3)/(Real.pi/18-t/12)
  ∀ A : Finset ℝ², A.card=n →let D := diam (A : Set ℝ²)
  let V := A.filter (fun p => ∃ q∈A, dist p q = D)
  let I := A.filter (fun p => p∉V ∧ ∃ q∈A, dist p q = 1)
  (∀ p∈A, ∀ q∈A, p ≠ q →1 ≤ dist p q)→D0-2/t ≤ D →D < D0→
  (n-K ≤ ((A.filter (fun p => 6 ≤ ((A.erase p).filter (fun q => dist p q < 2/t)).card)).card : ℝ))→
  ((V.card : ℝ) ≤ K)→
  (∀ w : ℝ² →ℝ², (∀ p∈V, w p = 0)→
    (∀ p∈A, ∀ q∈A, dist p q = 1 →⟪p-q, w p-w q⟫_ℝ = 0)→
    ∀ p∈A, ∀ q∈A, dist p q = 1 →w p = w q)→
  (∃ ω lam : ℝ² →ℝ² →ℝ, (∀ p q, 0 ≤ ω p q ∧ ω p q = ω q p) ∧
    (∀ p∈A, ∀ q∈A, ω p q ≠ 0 →dist p q = 1) ∧
    (∀ p q, 0 ≤ lam p q ∧ lam p q = lam q p) ∧
    (∀ p∈A, ∀ q∈A, lam p q ≠ 0 →dist p q = D) ∧
    (∑ p∈A, ∑ q∈A, lam p q = 1) ∧
    (∀ p∈A, ∑ q∈A, ω p q • (p-q) = ∑ q∈A, lam p q • (p-q)))→
  (4*I.card+2 ≤ ((A ×ˢ A).filter fun z => dist z.1 z.2=1 ∧ (z.1∉V ∨ z.2∉V)).card)→
  (∃ p∈A, p∉V ∧ ∃ q∈A, ∃ r∈A, dist p q = 1 ∧ dist p r = 1 ∧
    (p-q) 0*(p-r) 1-(p-q) 1*(p-r) 0 ≠ 0)→
  (∃ s : ℝ² →ℝ² →ℝ, (∀ p q, 0 ≤ s p q ∧ s p q=s q p) ∧
    (∀ p∈A, ∀ q∈A, s p q ≠ 0 →dist p q=1 ∧ (p∉V ∨ q∉V)) ∧
    (∀ p∈A, ∀ q∈A, dist p q=1→p∉V∨q∉V→0<s p q) ∧
    ∀ p∈A, p∉V →∑ q∈A, s p q • (p-q)=0)→
  (¬ ∃ p∈A, ∃ q∈A, ∃ r∈A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)→
  (¬ ∃ (m:ℕ) (q:Fin (m+1)→ℝ²) (a:Fin (m+1)→Real.Angle) (t:Fin (m+1)→ℝ),
    let r:=finRotate (m+1)
    let u:=fun x:ℝ=> WithLp.toLp 2 ![cos x,sin x]
    let h:=fun i (p:ℝ²)=>⟪p-q i,u ((a i).toReal+π/2)⟫_ℝ
    Finset.univ.image q=V ∧ Function.Injective q ∧ (∀ i,0<t i ∧ t i≤1/100) ∧ (∑ i,t i)=2*π ∧
    (∀ i,q (r i)-q i=u (a i).toReal ∧ a (r i)=a i+(t (r i):Real.Angle)) ∧
    (∀ i j,0≤h i (q j)) ∧ (∀ p∈A,∀ i,0≤h i p))→
  ∃ B : Finset ℝ², B.card=n ∧ (∀ p∈B, ∀ q∈B, p ≠ q →1 ≤ dist p q) ∧ diam (B : Set ℝ²) < D

def H2 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop,
  let t := Real.sqrt 3; let D0 := Real.sqrt (2*t/Real.pi*n)
  let K := (Real.pi/t*D0+Real.pi/3)/(Real.pi/18-t/12)
  ∀ A : Finset ℝ², A.card=n →let D := diam (A : Set ℝ²)
  let V := A.filter (fun p => ∃ q∈A, dist p q = D)
  let I := A.filter (fun p => p∉V ∧ ∃ q∈A, dist p q = 1)
  (∀ p∈A, ∀ q∈A, p ≠ q →1 ≤ dist p q)→D0-2/t ≤ D →D < D0→
  (n-K ≤ ((A.filter (fun p => 6 ≤ ((A.erase p).filter (fun q => dist p q < 2/t)).card)).card : ℝ))→
  ((V.card : ℝ) ≤ K)→
  (∀ w : ℝ² →ℝ², (∀ p∈V, w p = 0)→
    (∀ p∈A, ∀ q∈A, dist p q = 1 →⟪p-q, w p-w q⟫_ℝ = 0)→
    ∀ p∈A, ∀ q∈A, dist p q = 1 →w p = w q)→
  (∃ ω lam : ℝ² →ℝ² →ℝ, (∀ p q, 0 ≤ ω p q ∧ ω p q = ω q p) ∧
    (∀ p∈A, ∀ q∈A, ω p q ≠ 0 →dist p q = 1) ∧
    (∀ p q, 0 ≤ lam p q ∧ lam p q = lam q p) ∧
    (∀ p∈A, ∀ q∈A, lam p q ≠ 0 →dist p q = D) ∧
    (∑ p∈A, ∑ q∈A, lam p q = 1) ∧
    (∀ p∈A, ∑ q∈A, ω p q • (p-q) = ∑ q∈A, lam p q • (p-q)))→
  (4*I.card+2 ≤ ((A ×ˢ A).filter fun z => dist z.1 z.2=1 ∧ (z.1∉V ∨ z.2∉V)).card)→
  (∃ p∈A, p∉V ∧ ∃ q∈A, ∃ r∈A, dist p q = 1 ∧ dist p r = 1 ∧
    (p-q) 0*(p-r) 1-(p-q) 1*(p-r) 0 ≠ 0)→
  (∃ s : ℝ² →ℝ² →ℝ, (∀ p q, 0 ≤ s p q ∧ s p q=s q p) ∧
    (∀ p∈A, ∀ q∈A, s p q ≠ 0 →dist p q=1 ∧ (p∉V ∨ q∉V)) ∧
    (∀ p∈A, ∀ q∈A, dist p q=1→p∉V∨q∉V→0<s p q) ∧
    ∀ p∈A, p∉V →∑ q∈A, s p q • (p-q)=0)→
  (¬ ∃ p∈A, ∃ q∈A, ∃ r∈A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)→
  (∃ (m:ℕ) (q:Fin (m+1)→ℝ²) (a:Fin (m+1)→Real.Angle) (t:Fin (m+1)→ℝ),
    let r:=finRotate (m+1)
    let u:=fun x:ℝ=> WithLp.toLp 2 ![cos x,sin x]
    let h:=fun i (p:ℝ²)=>⟪p-q i,u ((a i).toReal+π/2)⟫_ℝ
    Finset.univ.image q=V ∧ Function.Injective q ∧ (∀ i,0<t i ∧ t i≤1/100) ∧ (∑ i,t i)=2*π ∧
    (∀ i,q (r i)-q i=u (a i).toReal ∧ a (r i)=a i+(t (r i):Real.Angle)) ∧
    (∀ i j,0≤h i (q j)) ∧ (∀ p∈A,∀ i,0≤h i p) ∧ (∃ p∈I,∀ i,2<h i p))→
  ∃ B : Finset ℝ², B.card=n ∧ (∀ p∈B, ∀ q∈B, p ≠ q →1 ≤ dist p q) ∧ diam (B : Set ℝ²) < D

end OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
end

open Set Metric Real Finset
open scoped InnerProductSpace BigOperators Classical
namespace H1Planar

/- Planar drawings, rotation orbits and Euler characteristic -/
private abbrev P2:=EuclideanSpace ℝ (Fin 2)
private def det2 (u v:P2):ℝ:=u 0*v 1 - u 1*v 0
lemma det2_skew (u v:P2):det2 v u= -det2 u v:=by simp [det2]; ring
lemma det2_self (u:P2):det2 u u=0:=by simp [det2]; ring
private noncomputable def orbitOf {α:Type*} [Fintype α] (φ:Equiv.Perm α) (x:α):Finset α:=
 Finset.univ.filter (fun y => φ.SameCycle x y)
private noncomputable def orbitsOf {α:Type*} [Fintype α] (φ:Equiv.Perm α):Finset (Finset α):=
 Finset.univ.image (orbitOf φ)
private noncomputable def orbitCount {α:Type*} (φ:Equiv.Perm α):ℕ:=
 Nat.card (Quot (fun x y:α => φ.SameCycle x y))
lemma mem_orbitOf_iff {α:Type*} [Fintype α] (φ:Equiv.Perm α) {x y:α}:
   y∈orbitOf φ x↔φ.SameCycle x y:=by
 simp [orbitOf]
lemma orbitOf_eq_iff {α:Type*} [Fintype α] (φ:Equiv.Perm α) {x y:α}:
   orbitOf φ x= orbitOf φ y↔φ.SameCycle x y:=by
 constructor
 · intro h
   have hx:x∈orbitOf φ x:=(mem_orbitOf_iff φ).mpr Equiv.Perm.SameCycle.rfl
   rw [h,mem_orbitOf_iff] at hx
   exact hx.symm
 · intro h
   ext z
   simp only [mem_orbitOf_iff]
   exact ⟨fun hxz => h.symm.trans hxz,fun hyz => h.trans hyz⟩
lemma orbitCount_eq_card_orbitsOf {α:Type*} [Fintype α] (φ:Equiv.Perm α):
   orbitCount φ=(orbitsOf φ).card:=by
 unfold orbitCount
 have heqv:Quot (fun x y:α => φ.SameCycle x y)≃(orbitsOf φ):=
   { toFun:=Quot.lift (fun x => ⟨orbitOf φ x,Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩)
       (fun x y hxy => Subtype.ext ((orbitOf_eq_iff φ).mpr hxy))
     invFun:=fun O =>
       let x:=Classical.choose (Finset.mem_image.mp O.2)
       Quot.mk _ x
     left_inv:=fun q => Quot.inductionOn q fun x => by
       dsimp only
       have hspec:=Classical.choose_spec (Finset.mem_image.mp
         (Finset.mem_image_of_mem (orbitOf φ) (Finset.mem_univ x)))
       exact Quot.sound ((orbitOf_eq_iff φ).mp hspec.2)
     right_inv:=fun O => by
       dsimp only
       have hspec:=Classical.choose_spec (Finset.mem_image.mp O.2)
       exact Subtype.ext hspec.2 }
 rw [Nat.card_congr heqv,Nat.card_eq_fintype_card,Fintype.card_coe]
lemma mem_orbitsOf_iff {α:Type*} [Fintype α] (φ:Equiv.Perm α) {O:Finset α}:
   O∈orbitsOf φ↔∃ x:α,orbitOf φ x= O:=by
 simp [orbitsOf]
lemma conj_zpow_apply {α β:Type*} (e:α≃β) (φ:Equiv.Perm β) (k:ℤ) (x:α):
   ((e.trans (φ.trans e.symm))^k) x= e.symm ((φ^k) (e x)):=by
 let ψ:Equiv.Perm α:=e.trans (φ.trans e.symm)
 have h1:∀ y,ψ y= e.symm (φ (e y)):=fun _ => rfl
 have hm1:∀ y,ψ⁻¹ y= e.symm (φ⁻¹ (e y)):=by
   intro y; apply ψ.injective
   change ψ (ψ.symm y)=ψ (e.symm (φ.symm (e y)))
   rw [Equiv.apply_symm_apply,h1,Equiv.apply_symm_apply,Equiv.apply_symm_apply,
     Equiv.symm_apply_apply]
 induction k using Int.induction_on generalizing x with
 | zero => simp
 | succ n ih =>
   rw [zpow_add,zpow_one,Equiv.Perm.mul_apply,h1,ih,Equiv.apply_symm_apply,
     zpow_add,zpow_one,Equiv.Perm.mul_apply]
 | pred n ih =>
   rw [zpow_sub,zpow_one,Equiv.Perm.mul_apply,hm1,ih,Equiv.apply_symm_apply,
     zpow_sub,zpow_one,Equiv.Perm.mul_apply]
lemma orbitCount_conj {α β:Type*} [Fintype α] [Fintype β]
   (e:α≃β) (φ:Equiv.Perm β):
   orbitCount (e.trans (φ.trans e.symm))= orbitCount φ:=by
 rw [orbitCount_eq_card_orbitsOf,orbitCount_eq_card_orbitsOf]
 let ψ:Equiv.Perm α:=e.trans (φ.trans e.symm)
 have hsc:∀ x y:α,ψ.SameCycle x y↔φ.SameCycle (e x) (e y):=by
   intro x y
   constructor
   · rintro ⟨k,hk⟩
     refine ⟨k,?_⟩
     rw [conj_zpow_apply] at hk
     exact e.symm.injective (hk.trans (Equiv.symm_apply_apply e y).symm)
   · rintro ⟨k,hk⟩
     exact ⟨k,by rw [conj_zpow_apply,hk,Equiv.symm_apply_apply]⟩
 refine Finset.card_bij (fun O _ => Finset.univ.filter (fun y:β => e.symm y∈O)) ?_ ?_ ?_
 · intro O hO
   obtain ⟨x,rfl⟩:=(mem_orbitsOf_iff ψ).mp hO
   have heq:Finset.univ.filter (fun y:β => e.symm y∈orbitOf ψ x)= orbitOf φ (e x):=by
     ext y; simp [orbitOf,hsc]
   rw [heq]; exact (mem_orbitsOf_iff φ).mpr ⟨e x,rfl⟩
 · intro O1 _ O2 _ heq
   ext x
   have h1:e x∈Finset.univ.filter (fun y:β => e.symm y∈O1)↔x∈O1:=by simp
   have h2:e x∈Finset.univ.filter (fun y:β => e.symm y∈O2)↔x∈O2:=by simp
   rw [← h1,heq,h2]
 · intro O2 hO2
   obtain ⟨y,rfl⟩:=(mem_orbitsOf_iff φ).mp hO2
   refine ⟨orbitOf ψ (e.symm y),(mem_orbitsOf_iff ψ).mpr ⟨e.symm y,rfl⟩,?_⟩
   ext z; simp [orbitOf,hsc]
lemma orbitsOf_disjoint {α:Type*} [Fintype α] (φ:Equiv.Perm α):
   ((orbitsOf φ:Set (Finset α)).PairwiseDisjoint id):=by
 intro O1 hO1 O2 hO2 hne
 obtain ⟨x1,_,rfl⟩:=Finset.mem_image.mp hO1
 obtain ⟨x2,_,rfl⟩:=Finset.mem_image.mp hO2
 rw [Function.onFun,Finset.disjoint_left]
 intro z hz1 hz2
 dsimp only [id] at hz1 hz2
 rw [mem_orbitOf_iff] at hz1 hz2
 exact hne ((orbitOf_eq_iff φ).mpr (hz1.trans hz2.symm))
lemma sum_orbitsOf {α β:Type*} [Fintype α] [AddCommMonoid β]
   (φ:Equiv.Perm α) (g:α→β):
   ∑ O∈orbitsOf φ,∑ x∈O,g x=∑ x:α,g x:=by
 have hbi:∑ x∈(orbitsOf φ).biUnion id,g x=∑ O∈orbitsOf φ,∑ x∈O,g x:=
   Finset.sum_biUnion (orbitsOf_disjoint φ)
 rw [← hbi]
 congr 1
 ext x
 simp only [Finset.mem_biUnion,id,Finset.mem_univ,iff_true]
 exact ⟨orbitOf φ x,Finset.mem_image_of_mem _ (Finset.mem_univ x),
   (mem_orbitOf_iff φ).mpr Equiv.Perm.SameCycle.rfl⟩
lemma swap_mul_merge_orbits {α:Type*} [Fintype α] (φ:Equiv.Perm α) {a b:α}
   (hdiff:¬ φ.SameCycle a b):
   let ψ:Equiv.Perm α:=Equiv.swap (φ a) (φ b)*φ
   (∀ x,¬ φ.SameCycle a x→¬ φ.SameCycle b x→ orbitOf ψ x= orbitOf φ x)∧
   orbitOf ψ a= orbitOf φ a∪orbitOf φ b∧
   orbitCount ψ+1= orbitCount φ:=by
 classical
 intro ψ
 have hab:a≠b:=fun h => hdiff (h ▸ Equiv.Perm.SameCycle.rfl)
 have hψ_a:ψ a=φ b:=by simp [ψ]
 have hψ_b:ψ b=φ a:=by simp [ψ]
 have hψ_other:∀ x,x≠a→x≠b→ψ x=φ x:=by
   intro x hxa hxb
   simp only [ψ,Equiv.Perm.mul_apply]
   exact Equiv.swap_apply_of_ne_of_ne (fun h => hxa (φ.injective h)) (fun h => hxb (φ.injective h))
 have hpow_other:∀ x,¬ φ.SameCycle a x→¬ φ.SameCycle b x→
     ∀ n:ℕ,(ψ^n) x=(φ^n) x:=by
   intro x hax hbx n
   induction n with
   | zero => rfl
   | succ n ih =>
     rw [pow_succ',Equiv.Perm.mul_apply,ih,pow_succ',Equiv.Perm.mul_apply]
     have hna:(φ^n) x≠a:=fun h => hax (Equiv.Perm.SameCycle.symm ⟨(n:ℤ),by simpa using h⟩)
     have hnb:(φ^n) x≠b:=fun h => hbx (Equiv.Perm.SameCycle.symm ⟨(n:ℤ),by simpa using h⟩)
     exact hψ_other _ hna hnb
 have hsame_other:∀ x,¬ φ.SameCycle a x→¬ φ.SameCycle b x→
     ∀ y,ψ.SameCycle x y↔φ.SameCycle x y:=by
   intro x hax hbx y
   constructor
   · intro h
     obtain ⟨n,rfl⟩:=h.exists_nat_pow_eq
     rw [hpow_other x hax hbx n]
     exact ⟨(n:ℤ),by simp⟩
   · intro h
     obtain ⟨n,rfl⟩:=h.exists_nat_pow_eq
     rw [← hpow_other x hax hbx n]
     exact ⟨(n:ℤ),by simp⟩
 have horb_other:∀ x,¬ φ.SameCycle a x→¬ φ.SameCycle b x→ orbitOf ψ x= orbitOf φ x:=by
   intro x hax hbx
   ext y
   simp only [mem_orbitOf_iff,hsame_other x hax hbx y]
 have hreach_from_φb:∀ n:ℕ,(∀ k < n,(φ^k) (φ b)≠b)→
     (ψ^n) (φ b)=(φ^n) (φ b):=by
   intro n hnb
   induction n with
   | zero => rfl
   | succ n ih =>
     rw [pow_succ',Equiv.Perm.mul_apply,ih (fun k hk => hnb k (Nat.lt_succ_of_lt hk)),
       pow_succ',Equiv.Perm.mul_apply]
     have hne_b:(φ^n) (φ b)≠b:=hnb n (Nat.lt_succ_self n)
     have hne_a:(φ^n) (φ b)≠a:=by
       intro h
       apply hdiff
       have hsc:φ.SameCycle b ((φ^n) (φ b)):=
         ⟨((n+1:ℕ):ℤ),by rw [zpow_natCast,pow_succ,Equiv.Perm.mul_apply]⟩
       rw [h] at hsc; exact hsc.symm
     exact hψ_other _ hne_a hne_b
 have hreach_from_φa:∀ n:ℕ,(∀ k < n,(φ^k) (φ a)≠a)→
     (ψ^n) (φ a)=(φ^n) (φ a):=by
   intro n hna
   induction n with
   | zero => rfl
   | succ n ih =>
     rw [pow_succ',Equiv.Perm.mul_apply,ih (fun k hk => hna k (Nat.lt_succ_of_lt hk)),
       pow_succ',Equiv.Perm.mul_apply]
     have hne_a:(φ^n) (φ a)≠a:=hna n (Nat.lt_succ_self n)
     have hne_b:(φ^n) (φ a)≠b:=by
       intro h
       apply hdiff
       have hsc:φ.SameCycle a ((φ^n) (φ a)):=
         ⟨((n+1:ℕ):ℤ),by rw [zpow_natCast,pow_succ,Equiv.Perm.mul_apply]⟩
       rwa [h] at hsc
     exact hψ_other _ hne_a hne_b
 have hsc_b:∀ y,φ.SameCycle b y→ψ.SameCycle a y:=by
   intro y hby
   have hby':φ.SameCycle (φ b) y:=(Equiv.Perm.sameCycle_apply_left (f:=φ)).mpr hby
   have hex:∃ n:ℕ,(φ^n) (φ b)= y:=hby'.exists_nat_pow_eq
   let m:=Nat.find hex
   have hm:(φ^m) (φ b)= y:=Nat.find_spec hex
   by_cases hhit:∃ k < m,(φ^k) (φ b)= b
   · exfalso
     obtain ⟨k,hkm,hk⟩:=hhit
     have hper:(φ^(k+1)) b= b:=by rw [pow_succ,Equiv.Perm.mul_apply]; exact hk
     have hlt:m - (k+1) < m:=by omega
     have hcomm:φ ((φ^(k+1)) b)=(φ^(k+1)) (φ b):=by
       rw [← Equiv.Perm.mul_apply,← pow_succ',pow_succ,Equiv.Perm.mul_apply]
     have hhit':(φ^(m - (k+1))) (φ b)= y:=by
       have hsum:m - (k+1)+(k+1)= m:=by omega
       calc (φ^(m - (k+1))) (φ b)
           = (φ^(m - (k+1))) (φ ((φ^(k+1)) b)):=by rw [hper]
         _=(φ^(m - (k+1))) ((φ^(k+1)) (φ b)):=by rw [hcomm]
         _=(φ^(m - (k+1)+(k+1))) (φ b):=by rw [← Equiv.Perm.mul_apply,← pow_add]
         _=(φ^m) (φ b):=by rw [hsum]
         _= y:=hm
     exact Nat.find_min hex hlt hhit'
   · push Not at hhit
     have hψm:(ψ^m) (φ b)= y:=(hreach_from_φb m hhit).trans hm
     have h1:ψ.SameCycle a (φ b):=by rw [← hψ_a]; exact ⟨1,by simp⟩
     exact h1.trans ⟨(m:ℤ),by simpa using hψm⟩
 have hψ_ab:ψ.SameCycle a b:=hsc_b b Equiv.Perm.SameCycle.rfl
 have hsc_a:∀ y,φ.SameCycle a y→ψ.SameCycle a y:=by
   intro y hay
   have hay':φ.SameCycle (φ a) y:=(Equiv.Perm.sameCycle_apply_left (f:=φ)).mpr hay
   have hex:∃ n:ℕ,(φ^n) (φ a)= y:=hay'.exists_nat_pow_eq
   let m:=Nat.find hex
   have hm:(φ^m) (φ a)= y:=Nat.find_spec hex
   by_cases hhit:∃ k < m,(φ^k) (φ a)= a
   · exfalso
     obtain ⟨k,hkm,hk⟩:=hhit
     have hper:(φ^(k+1)) a= a:=by rw [pow_succ,Equiv.Perm.mul_apply]; exact hk
     have hlt:m - (k+1) < m:=by omega
     have hcomm:φ ((φ^(k+1)) a)=(φ^(k+1)) (φ a):=by
       rw [← Equiv.Perm.mul_apply,← pow_succ',pow_succ,Equiv.Perm.mul_apply]
     have hhit':(φ^(m - (k+1))) (φ a)= y:=by
       have hsum:m - (k+1)+(k+1)= m:=by omega
       calc (φ^(m - (k+1))) (φ a)
           = (φ^(m - (k+1))) (φ ((φ^(k+1)) a)):=by rw [hper]
         _=(φ^(m - (k+1))) ((φ^(k+1)) (φ a)):=by rw [hcomm]
         _=(φ^(m - (k+1)+(k+1))) (φ a):=by rw [← Equiv.Perm.mul_apply,← pow_add]
         _=(φ^m) (φ a):=by rw [hsum]
         _= y:=hm
     exact Nat.find_min hex hlt hhit'
   · push Not at hhit
     have hψm:(ψ^m) (φ a)= y:=(hreach_from_φa m hhit).trans hm
     have h1:ψ.SameCycle b (φ a):=by rw [← hψ_b]; exact ⟨1,by simp⟩
     exact hψ_ab.trans (h1.trans ⟨(m:ℤ),by simpa using hψm⟩)
 have horb_ab:orbitOf ψ a= orbitOf φ a∪orbitOf φ b:=by
   ext y
   simp only [mem_orbitOf_iff,Finset.mem_union]
   constructor
   · intro hψy
     by_contra hnot
     push Not at hnot
     have hback:φ.SameCycle y a:=(hsame_other y hnot.1 hnot.2 a).mp hψy.symm
     exact hnot.1 hback.symm
   · rintro (ha | hb)
     · exact hsc_a y ha
     · exact hsc_b y hb
 have hOa_mem:orbitOf φ a∈orbitsOf φ:=Finset.mem_image_of_mem _ (Finset.mem_univ a)
 have hOb_mem:orbitOf φ b∈orbitsOf φ:=Finset.mem_image_of_mem _ (Finset.mem_univ b)
 have hOab_ne:orbitOf φ a≠orbitOf φ b:=fun h => hdiff ((orbitOf_eq_iff φ).mp h)
 let rest:=((orbitsOf φ).erase (orbitOf φ a)).erase (orbitOf φ b)
 have hrest_card:rest.card+2=(orbitsOf φ).card:=by
   have hOb_mem':orbitOf φ b∈(orbitsOf φ).erase (orbitOf φ a):=
     Finset.mem_erase.mpr ⟨hOab_ne.symm,hOb_mem⟩
   have h1:=Finset.card_erase_add_one hOb_mem'
   have h2:=Finset.card_erase_add_one hOa_mem
   dsimp only [rest]; omega
 have horbits_eq:orbitsOf ψ= insert (orbitOf φ a∪orbitOf φ b) rest:=by
   ext O
   simp only [Finset.mem_insert,orbitsOf,Finset.mem_image,Finset.mem_univ,true_and,rest,
     Finset.mem_erase]
   constructor
   · rintro ⟨x,rfl⟩
     by_cases hax:φ.SameCycle a x
     · left; rw [← horb_ab]; exact ((orbitOf_eq_iff ψ).mpr (hsc_a x hax)).symm
     · by_cases hbx:φ.SameCycle b x
       · left; rw [← horb_ab]; exact ((orbitOf_eq_iff ψ).mpr (hsc_b x hbx)).symm
       · right
         rw [horb_other x hax hbx]
         exact ⟨fun h => hbx ((orbitOf_eq_iff φ).mp h.symm),
           fun h => hax ((orbitOf_eq_iff φ).mp h.symm),x,rfl⟩
   · rintro (rfl | ⟨hnb,hna,x,rfl⟩)
     · exact ⟨a,horb_ab⟩
     · have hax:¬ φ.SameCycle a x:=fun h => hna ((orbitOf_eq_iff φ).mpr h.symm)
       have hbx:¬ φ.SameCycle b x:=fun h => hnb ((orbitOf_eq_iff φ).mpr h.symm)
       exact ⟨x,horb_other x hax hbx⟩
 have hnot_mem_rest:orbitOf φ a∪orbitOf φ b∉rest:=by
   intro hmem
   obtain ⟨_,h1⟩:=Finset.mem_erase.mp hmem
   obtain ⟨hna,h2⟩:=Finset.mem_erase.mp h1
   obtain ⟨x,_,hx⟩:=Finset.mem_image.mp h2
   have ha_in:a∈orbitOf φ x:=by
     rw [hx]; exact Finset.mem_union_left _ ((mem_orbitOf_iff φ).mpr Equiv.Perm.SameCycle.rfl)
   exact hna (hx.symm.trans ((orbitOf_eq_iff φ).mpr ((mem_orbitOf_iff φ).mp ha_in)))
 have hcount:orbitCount ψ+1= orbitCount φ:=by
   rw [orbitCount_eq_card_orbitsOf,orbitCount_eq_card_orbitsOf]
   have hψ_card:(orbitsOf ψ).card= rest.card+1:=by
     rw [horbits_eq,Finset.card_insert_of_notMem hnot_mem_rest]
   omega
 exact ⟨horb_other,horb_ab,hcount⟩
lemma orbitCount_swap_mul {α:Type*} [Fintype α] (φ:Equiv.Perm α) {a b:α} (hab:a≠b):
   let ψ:Equiv.Perm α:=Equiv.swap (φ a) (φ b)*φ
   (φ.SameCycle a b→ orbitCount ψ= orbitCount φ+1)∧
   (¬ φ.SameCycle a b→ orbitCount ψ+1= orbitCount φ):=by
 intro ψ
 refine ⟨?_,fun hdiff => (swap_mul_merge_orbits φ hdiff).2.2⟩
 intro hsame
 have hψ_diff:¬ ψ.SameCycle a b:=by
   have hex:∃ n:ℕ,(φ^n) (φ a)= b:=
     ((Equiv.Perm.sameCycle_apply_left (f:=φ)).mpr hsame).exists_nat_pow_eq
   let m:=Nat.find hex
   have hm:(φ^m) (φ a)= b:=Nat.find_spec hex
   have hno_a:∀ k≤ m,(φ^k) (φ a)≠a:=by
     intro k hkm hka
     by_cases hlt:k < m
     · have hper:(φ^(k+1)) a= a:=by rw [pow_succ,Equiv.Perm.mul_apply]; exact hka
       have hlt':m - (k+1) < m:=by omega
       have hcomm:φ ((φ^(k+1)) a)=(φ^(k+1)) (φ a):=by
         rw [← Equiv.Perm.mul_apply,← pow_succ',pow_succ,Equiv.Perm.mul_apply]
       have hhit:(φ^(m - (k+1))) (φ a)= b:=by
         have hsum:m - (k+1)+(k+1)= m:=by omega
         calc (φ^(m - (k+1))) (φ a)
             = (φ^(m - (k+1))) (φ ((φ^(k+1)) a)):=by rw [hper]
           _=(φ^(m - (k+1))) ((φ^(k+1)) (φ a)):=by rw [hcomm]
           _=(φ^(m - (k+1)+(k+1))) (φ a):=by rw [← Equiv.Perm.mul_apply,← pow_add]
           _=(φ^m) (φ a):=by rw [hsum]
           _= b:=hm
       exact Nat.find_min hex hlt' hhit
     · have heq:k= m:=by omega
       rw [heq,hm] at hka
       exact hab hka.symm
   have hno_b:∀ k < m,(φ^k) (φ a)≠b:=fun k hk => Nat.find_min hex hk
   have hψ_step:∀ k≤ m,(ψ^k) (φ a)=(φ^k) (φ a):=by
     intro k hk
     induction k with
     | zero => rfl
     | succ k ih =>
       rw [pow_succ',Equiv.Perm.mul_apply,ih (Nat.le_of_succ_le hk),pow_succ',Equiv.Perm.mul_apply]
       have hne_a:=hno_a k (Nat.le_of_succ_le hk)
       have hne_b:=hno_b k (Nat.lt_of_succ_le hk)
       simp only [ψ,Equiv.Perm.mul_apply]
       exact Equiv.swap_apply_of_ne_of_ne (fun h => hne_a (φ.injective h)) (fun h => hne_b (φ.injective h))
   have hψ_per:(ψ^(m+1)) b= b:=by
     rw [pow_succ,Equiv.Perm.mul_apply,show ψ b=φ a by simp [ψ],hψ_step m le_rfl,hm]
   have hψ_mod:∀ n:ℕ,(ψ^n) b=(ψ^(n % (m+1))) b:=by
     intro n
     have hdiv:n=(m+1)*(n/(m+1))+n % (m+1):=(Nat.div_add_mod n (m+1)).symm
     conv_lhs => rw [hdiv,add_comm,pow_add,Equiv.Perm.mul_apply]
     have hmul:∀ q:ℕ,(ψ^((m+1)*q)) b= b:=by
       intro q; induction q with
       | zero => simp
       | succ q ih => rw [Nat.mul_succ,pow_add,Equiv.Perm.mul_apply,hψ_per,ih]
     rw [hmul]
   intro hψ_ab
   obtain ⟨n,hn⟩:=hψ_ab.symm.exists_nat_pow_eq
   rw [hψ_mod n] at hn
   let r:=n % (m+1)
   change (ψ^r) b= a at hn
   have hr_lt:r < m+1:=Nat.mod_lt n (Nat.succ_pos m)
   by_cases hr0:r=0
   · rw [hr0] at hn; exact hab hn.symm
   · have hr1:r - 1 < m:=by omega
     have hr_eq:r=(r - 1)+1:=by omega
     have heq:(ψ^r) b=(φ^(r - 1)) (φ a):=by
       conv_lhs => rw [hr_eq]
       rw [pow_succ,Equiv.Perm.mul_apply,show ψ b=φ a by simp [ψ],
         hψ_step (r - 1) (le_of_lt hr1)]
     rw [heq] at hn
     exact hno_a (r - 1) (le_of_lt hr1) hn
 have hrev:Equiv.swap (ψ a) (ψ b)*ψ=φ:=by
   have ha:ψ a=φ b:=by simp [ψ]
   have hb:ψ b=φ a:=by simp [ψ]
   rw [ha,hb,Equiv.swap_comm]
   simp [ψ,← mul_assoc]
 have hres:=(swap_mul_merge_orbits ψ hψ_diff).2.2
 rw [hrev] at hres
 exact hres.symm
end H1Planar
namespace H1Planar
private noncomputable def contractOne {α:Type*} (φ:Equiv.Perm α) (d:α) (hd:φ d≠d):
   Equiv.Perm {x:α // x≠d} where
 toFun x:=⟨if φ x.1= d then φ d else φ x.1,by
   split_ifs with h
   · exact hd
   · exact h⟩
 invFun y:=⟨if φ.symm y.1= d then φ.symm d else φ.symm y.1,by
   split_ifs with h
   · intro heq; exact hd (by conv_lhs => rw [← heq]; exact Equiv.apply_symm_apply φ d)
   · exact h⟩
 left_inv x:=by
   apply Subtype.ext
   dsimp only
   by_cases h:φ x.1= d
   · simp only [h,↓reduceIte,Equiv.symm_apply_apply]
     exact (Equiv.symm_apply_eq φ).mpr h.symm
   · simp only [h,↓reduceIte,Equiv.symm_apply_apply,x.2]
 right_inv y:=by
   apply Subtype.ext
   dsimp only
   by_cases h:φ.symm y.1= d
   · simp only [h,↓reduceIte,Equiv.apply_symm_apply]
     exact (Equiv.eq_symm_apply φ).mp h.symm
   · simp only [h,↓reduceIte,Equiv.apply_symm_apply,y.2]
lemma contractOne_sameCycle_iff {α:Type*} [Fintype α]
   (φ:Equiv.Perm α) (d:α) (hd:φ d≠d) (x y:{x:α // x≠d}):
   (contractOne φ d hd).SameCycle x y↔φ.SameCycle x.1 y.1:=by
 let ψ:=contractOne φ d hd
 constructor
 · intro h
   obtain ⟨n,rfl⟩:=h.exists_nat_pow_eq
   clear h
   have hstep:∀ z:{x:α // x≠d},φ.SameCycle z.1 (ψ z).1:=by
     intro z
     change φ.SameCycle z.1 (if φ z.1= d then φ d else φ z.1)
     split_ifs with hz
     · exact ⟨2,by rw [show (2:ℤ)=(2:ℕ) by rfl,zpow_natCast,pow_two,Equiv.Perm.mul_apply,hz]⟩
     · exact ⟨1,by simp⟩
   induction n with
   | zero => exact Equiv.Perm.SameCycle.rfl
   | succ n ih =>
     rw [pow_succ',Equiv.Perm.mul_apply]
     exact ih.trans (hstep ((ψ^n) x))
 · intro h
   obtain ⟨n,hn⟩:=h.exists_nat_pow_eq
   suffices hstrong:∀ m:ℕ,∀ a:{x:α // x≠d},(φ^m) a.1= y.1→ψ.SameCycle a y by
     exact hstrong n x hn
   intro m
   induction m using Nat.strong_induction_on with
   | h m ih =>
     intro a ha
     cases m with
     | zero =>
       have:a= y:=Subtype.ext ha
       rw [this]
     | succ m =>
       rw [pow_succ,Equiv.Perm.mul_apply] at ha
       by_cases hfa:φ a.1= d
       · cases m with
         | zero =>
           simp only [pow_zero,Equiv.Perm.coe_one,id_eq] at ha
           exact (y.2 (ha.symm.trans hfa)).elim
         | succ m =>
           rw [pow_succ,Equiv.Perm.mul_apply,hfa] at ha
           have hψa:(ψ a).1=φ d:=by simp [ψ,contractOne,hfa]
           rw [← hψa] at ha
           have hrec:=ih m (by omega) (ψ a) ha
           have h1:ψ.SameCycle a (ψ a):=⟨1,by simp⟩
           exact h1.trans hrec
       · have hψa:(ψ a).1=φ a.1:=by simp [ψ,contractOne,hfa]
         rw [← hψa] at ha
         have hrec:=ih m (by omega) (ψ a) ha
         have h1:ψ.SameCycle a (ψ a):=⟨1,by simp⟩
         exact h1.trans hrec
lemma contractOne_of_eq {α:Type*} (φ:Equiv.Perm α) (d:α) (hd:φ d≠d)
   (x:{x:α // x≠d}) (hx:φ x.1= d):
   (contractOne φ d hd x).1=φ d:=by
 change (if φ x.1= d then φ d else φ x.1)=φ d
 rw [if_pos hx]
lemma contractOne_of_ne {α:Type*} (φ:Equiv.Perm α) (d:α) (hd:φ d≠d)
   (x:{x:α // x≠d}) (hx:φ x.1≠d):
   (contractOne φ d hd x).1=φ x.1:=by
 change (if φ x.1= d then φ d else φ x.1)=φ x.1
 rw [if_neg hx]
lemma contractOne_orbitCount {α:Type*} [Fintype α]
   (φ:Equiv.Perm α) (d:α) (hd:φ d≠d):
   orbitCount (contractOne φ d hd)= orbitCount φ:=by
 rw [orbitCount_eq_card_orbitsOf,orbitCount_eq_card_orbitsOf]
 let ψ:=contractOne φ d hd
 refine Finset.card_bij (fun O' _ => Finset.univ.filter (fun z:α => ∃ x∈O',φ.SameCycle x.1 z))
   ?_ ?_ ?_
 · intro O' hO'
   obtain ⟨x,rfl⟩:=(mem_orbitsOf_iff ψ).mp hO'
   have heq:Finset.univ.filter (fun z:α => ∃ y∈orbitOf ψ x,φ.SameCycle y.1 z)=
       orbitOf φ x.1:=by
     ext z
     simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_orbitOf_iff]
     exact ⟨fun ⟨y,hxy,hyz⟩ => ((contractOne_sameCycle_iff φ d hd x y).mp hxy).trans hyz,
       fun hxz => ⟨x,Equiv.Perm.SameCycle.rfl,hxz⟩⟩
   rw [heq]
   exact (mem_orbitsOf_iff φ).mpr ⟨x.1,rfl⟩
 · intro O1 hO1 O2 hO2 heq
   obtain ⟨x1,rfl⟩:=(mem_orbitsOf_iff ψ).mp hO1
   obtain ⟨x2,rfl⟩:=(mem_orbitsOf_iff ψ).mp hO2
   have h1:x1.1∈Finset.univ.filter (fun z:α => ∃ y∈orbitOf ψ x1,φ.SameCycle y.1 z):=
     Finset.mem_filter.mpr ⟨Finset.mem_univ _,x1,(mem_orbitOf_iff ψ).mpr Equiv.Perm.SameCycle.rfl,
       Equiv.Perm.SameCycle.rfl⟩
   rw [heq] at h1
   obtain ⟨y,hy2,hyx1⟩:=(Finset.mem_filter.mp h1).2
   have hsc2:φ.SameCycle x2.1 y.1:=(contractOne_sameCycle_iff φ d hd x2 y).mp ((mem_orbitOf_iff ψ).mp hy2)
   exact (orbitOf_eq_iff ψ).mpr ((contractOne_sameCycle_iff φ d hd x1 x2).mpr (hsc2.trans hyx1).symm)
 · intro O hO
   obtain ⟨z,rfl⟩:=(mem_orbitsOf_iff φ).mp hO
   have hex:∃ w:{x:α // x≠d},φ.SameCycle z w.1:=by
     by_cases hzd:z= d
     · exact ⟨⟨φ d,hd⟩,hzd ▸ ⟨1,by simp⟩⟩
     · exact ⟨⟨z,hzd⟩,Equiv.Perm.SameCycle.rfl⟩
   obtain ⟨w,hzw⟩:=hex
   refine ⟨orbitOf ψ w,(mem_orbitsOf_iff ψ).mpr ⟨w,rfl⟩,?_⟩
   ext u
   simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_orbitOf_iff]
   exact ⟨fun ⟨y,hwy,hyu⟩ => hzw.trans (((contractOne_sameCycle_iff φ d hd w y).mp hwy).trans hyu),
     fun hzu => ⟨w,Equiv.Perm.SameCycle.rfl,hzw.symm.trans hzu⟩⟩
private structure CombMap (V:Finset P2) (E:Finset (P2×P2)) where
 mem_V:∀ z∈E,z.1∈V∧z.2∈V∧z.1≠z.2
 symm:∀ z∈E,(z.2,z.1)∈E
 sigma:Equiv.Perm {z // z∈E}
 sigma_fst:∀ d:{z // z∈E},(sigma d).1.1= d.1.1
 sigma_trans:∀ d1 d2:{z // z∈E},d1.1.1= d2.1.1→sigma.SameCycle d1 d2
private def CombMap.alpha {V:Finset P2} {E:Finset (P2×P2)} (M:CombMap V E):
   Equiv.Perm {z // z∈E} where
 toFun d:=⟨(d.1.2,d.1.1),M.symm d.1 d.2⟩
 invFun d:=⟨(d.1.2,d.1.1),M.symm d.1 d.2⟩
 left_inv d:=by apply Subtype.ext; simp
 right_inv d:=by apply Subtype.ext; simp
private def CombMap.phi {V:Finset P2} {E:Finset (P2×P2)} (M:CombMap V E):
   Equiv.Perm {z // z∈E}:=
 M.sigma*M.alpha
lemma CombMap.alpha_ne_self {V:Finset P2} {E:Finset (P2×P2)} (M:CombMap V E)
   (d:{z // z∈E}):M.alpha d≠d:=by
 intro h
 have h1:=congrArg (fun x:{z // z∈E} => x.1.1) h
 exact (M.mem_V d.1 d.2).2.2 h1.symm
lemma CombMap.phi_ne_self {V:Finset P2} {E:Finset (P2×P2)} (M:CombMap V E)
   (d:{z // z∈E}):M.phi d≠d:=by
 intro h
 have h1:=congrArg (fun x:{z // z∈E} => x.1.1) h
 dsimp only [CombMap.phi,Equiv.Perm.mul_apply] at h1
 rw [M.sigma_fst] at h1
 exact (M.mem_V d.1 d.2).2.2 h1.symm
lemma contractTwo_orbitCount {α β:Type*} [Fintype α] [Fintype β]
   (φ:Equiv.Perm α) (d1 d2:α) (hd1:φ d1≠d1) (h21:d2≠d1)
   (hd2:contractOne φ d1 hd1 ⟨d2,h21⟩≠⟨d2,h21⟩)
   (e:β≃{y:{x:α // x≠d1} // y≠⟨d2,h21⟩})
   (ψ:Equiv.Perm β)
   (heq:ψ= e.trans ((contractOne (contractOne φ d1 hd1) ⟨d2,h21⟩ hd2).trans e.symm)):
   orbitCount ψ= orbitCount φ:=by
 rw [heq,orbitCount_conj,contractOne_orbitCount,contractOne_orbitCount]
lemma CombMap.deleteEdge_orbitCount {V:Finset P2} {E:Finset (P2×P2)} (M:CombMap V E)
   (d1:{z // z∈E}) (hdeg1:M.sigma d1≠d1) (hdeg2:M.sigma (M.alpha d1)≠M.alpha d1):
   let d2:=M.alpha d1
   let E':Finset (P2×P2):=(E.erase d1.1).erase d2.1
   ∃ M':CombMap V E',
     E'.card+2= E.card∧
     (M.phi.SameCycle d1 d2→ orbitCount M'.phi= orbitCount M.phi+1)∧
     (¬ M.phi.SameCycle d1 d2→ orbitCount M'.phi+1= orbitCount M.phi)∧
     (∀ d:{z // z∈E'},
       let dE:{z // z∈E}:=⟨d.1,Finset.mem_of_mem_erase (Finset.mem_of_mem_erase d.2)⟩
       (M'.sigma d).1= if M.sigma dE= d1 then (M.sigma d1).1
         else if M.sigma dE= d2 then (M.sigma d2).1 else (M.sigma dE).1)∧
     (¬ M.phi.SameCycle d1 d2→∀ a b:{z // z∈E'},
       let aE:{z // z∈E}:=⟨a.1,Finset.mem_of_mem_erase (Finset.mem_of_mem_erase a.2)⟩
       let bE:{z // z∈E}:=⟨b.1,Finset.mem_of_mem_erase (Finset.mem_of_mem_erase b.2)⟩
       M.phi.SameCycle aE bE→M'.phi.SameCycle a b):=by
 intro d2 E'
 have hd12:d1≠d2:=(M.alpha_ne_self d1).symm
 have hd12_val:d1.1≠d2.1:=fun h => hd12 (Subtype.ext h)
 have hE'_card:E'.card+2= E.card:=by
   have hd2_mem:d2.1∈E.erase d1.1:=Finset.mem_erase.mpr ⟨hd12_val.symm,d2.2⟩
   have h1:=Finset.card_erase_add_one hd2_mem
   have h2:=Finset.card_erase_add_one d1.2
   dsimp only [E']; omega
 let s1:=contractOne M.sigma d1 hdeg1
 have hd2_ne_d1:d2≠d1:=hd12.symm
 let d2_sub:{x:{z // z∈E} // x≠d1}:=⟨d2,hd2_ne_d1⟩
 have hs1_d2_ne:s1 d2_sub≠d2_sub:=by
   intro h
   have hmd2:M.sigma d2≠d1:=by
     intro heq; have hf:=M.sigma_fst d2; rw [heq] at hf; exact (M.mem_V d1.1 d1.2).2.2 hf
   have hv:(s1 d2_sub).1= M.sigma d2:=contractOne_of_ne M.sigma d1 hdeg1 d2_sub hmd2
   exact hdeg2 (hv.symm.trans (congrArg Subtype.val h))
 let s2:=contractOne s1 d2_sub hs1_d2_ne
 let eqv:{z // z∈E'}≃{y:{x:{z // z∈E} // x≠d1} // y≠d2_sub}:=
   { toFun:=fun z =>
       ⟨⟨⟨z.1,Finset.mem_of_mem_erase (Finset.mem_of_mem_erase z.2)⟩,
         fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase z.2)).1 (congrArg Subtype.val h)⟩,
         fun h => (Finset.mem_erase.mp z.2).1 (congrArg (fun w => w.1.1) h)⟩
     invFun:=fun w =>
       ⟨w.1.1.1,Finset.mem_erase.mpr ⟨fun h => w.2 (Subtype.ext (Subtype.ext h)),
         Finset.mem_erase.mpr ⟨fun h => w.1.2 (Subtype.ext h),w.1.1.2⟩⟩⟩
     left_inv:=fun z => by apply Subtype.ext; rfl
     right_inv:=fun w => by apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; rfl }
 let sigma':Equiv.Perm {z // z∈E'}:=eqv.trans (s2.trans eqv.symm)
 have hsigma'_val:∀ d:{z // z∈E'},
     let dE:{z // z∈E}:=⟨d.1,Finset.mem_of_mem_erase (Finset.mem_of_mem_erase d.2)⟩
     (sigma' d).1= if M.sigma dE= d1 then (M.sigma d1).1
       else if M.sigma dE= d2 then (M.sigma d2).1 else (M.sigma dE).1:=by
   intro d dE
   have hsd1_ne_d2:M.sigma d1≠d2:=by
     intro h; have hf:=M.sigma_fst d1; rw [h] at hf; exact (M.mem_V d1.1 d1.2).2.2 hf.symm
   have hsd2_ne_d1:M.sigma d2≠d1:=by
     intro h; have hf:=M.sigma_fst d2; rw [h] at hf; exact (M.mem_V d1.1 d1.2).2.2 hf
   have hs1_d2_val:(s1 d2_sub).1= M.sigma d2:=
     contractOne_of_ne M.sigma d1 hdeg1 d2_sub hsd2_ne_d1
   change ((s2 (eqv d)).1.1).1=_
   by_cases h1:M.sigma dE= d1
   · have hs1:(s1 (eqv d).1).1= M.sigma d1:=contractOne_of_eq M.sigma d1 hdeg1 (eqv d).1 h1
     have hne:s1 (eqv d).1≠d2_sub:=fun h => hsd1_ne_d2 (hs1.symm.trans (congrArg Subtype.val h))
     have hs2:(s2 (eqv d)).1= s1 (eqv d).1:=contractOne_of_ne s1 d2_sub hs1_d2_ne (eqv d) hne
     rw [if_pos h1,hs2,hs1]
   · have hs1:(s1 (eqv d).1).1= M.sigma dE:=contractOne_of_ne M.sigma d1 hdeg1 (eqv d).1 h1
     by_cases h2:M.sigma dE= d2
     · have heq:s1 (eqv d).1= d2_sub:=Subtype.ext (hs1.trans h2)
       have hs2:(s2 (eqv d)).1= s1 d2_sub:=contractOne_of_eq s1 d2_sub hs1_d2_ne (eqv d) heq
       rw [if_neg h1,if_pos h2,hs2,hs1_d2_val]
     · have hne:s1 (eqv d).1≠d2_sub:=fun h => h2 (hs1.symm.trans (congrArg Subtype.val h))
       have hs2:(s2 (eqv d)).1= s1 (eqv d).1:=contractOne_of_ne s1 d2_sub hs1_d2_ne (eqv d) hne
       rw [if_neg h1,if_neg h2,hs2,hs1]
 let M':CombMap V E':=
   { mem_V:=fun z hz => M.mem_V z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))
     symm:=fun z hz => by
       have hne2:z≠d2.1:=(Finset.mem_erase.mp hz).1
       have hne1:z≠d1.1:=(Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).1
       have hmem:z∈E:=Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
       refine Finset.mem_erase.mpr ⟨fun h => hne1 ?_,Finset.mem_erase.mpr ⟨fun h => hne2 ?_,M.symm z hmem⟩⟩
       · exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
       · exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
     sigma:=sigma'
     sigma_fst:=fun d => by
       let dE:{z // z∈E}:=⟨d.1,Finset.mem_of_mem_erase (Finset.mem_of_mem_erase d.2)⟩
       have hv:=hsigma'_val d
       dsimp only at hv
       rw [hv]
       split_ifs with h1 h2
       · rw [M.sigma_fst,← h1,M.sigma_fst]
       · rw [M.sigma_fst,← h2,M.sigma_fst]
       · exact M.sigma_fst dE
     sigma_trans:=fun x y hxy => by
       have hsc:M.sigma.SameCycle (eqv x).1.1 (eqv y).1.1:=M.sigma_trans _ _ hxy
       have hsc1:s1.SameCycle (eqv x).1 (eqv y).1:=(contractOne_sameCycle_iff M.sigma d1 hdeg1 _ _).mpr hsc
       have hsc2:s2.SameCycle (eqv x) (eqv y):=(contractOne_sameCycle_iff s1 d2_sub hs1_d2_ne _ _).mpr hsc1
       obtain ⟨k,hk⟩:=hsc2
       exact ⟨k,by rw [conj_zpow_apply,hk,Equiv.symm_apply_apply]⟩ }
 let p1:{z // z∈E}:=M.phi⁻¹ d1
 have hp1_ne_d2:p1≠d2:=by
   intro h
   have h1:M.phi d2= d1:=by rw [← h]; simp [p1]
   dsimp only [CombMap.phi,Equiv.Perm.mul_apply] at h1
   have ha:M.alpha d2= d1:=by apply Subtype.ext; simp [CombMap.alpha,d2]
   rw [ha] at h1
   exact hdeg1 h1
 let φ₁:Equiv.Perm {z // z∈E}:=Equiv.swap (M.phi p1) (M.phi d2)*M.phi
 have hφ₁_d2:φ₁ d2= d1:=by
   simp [φ₁,p1]
 have hφ₁_d1:φ₁ d1= M.phi d1:=by
   have hd1_ne_p1:d1≠p1:=fun h =>
     M.phi_ne_self d1 ((Equiv.eq_symm_apply M.phi).mp h)
   simp only [φ₁,Equiv.Perm.mul_apply]
   exact Equiv.swap_apply_of_ne_of_ne (fun h => hd1_ne_p1 (M.phi.injective h)) (fun h => hd12 (M.phi.injective h))
 have hφ₁_d1_ne:φ₁ d1≠d1:=by rw [hφ₁_d1]; exact M.phi_ne_self d1
 have hφ₁_d2_ne_d2:φ₁ d2≠d2:=by rw [hφ₁_d2]; exact hd12
 let ψ1:=contractOne φ₁ d1 hφ₁_d1_ne
 have hψ1_d2_ne:ψ1 d2_sub≠d2_sub:=by
   intro h
   have hv:(ψ1 d2_sub).1=φ₁ d1:=contractOne_of_eq φ₁ d1 hφ₁_d1_ne d2_sub hφ₁_d2
   have h2:M.phi d1= d2:=by rw [← hφ₁_d1,← hv]; exact congrArg Subtype.val h
   dsimp only [CombMap.phi,Equiv.Perm.mul_apply] at h2
   exact hdeg2 h2
 let ψ2:=contractOne ψ1 d2_sub hψ1_d2_ne
 have hphi_eq:M'.phi= eqv.trans (ψ2.trans eqv.symm):=by
   apply Equiv.ext
   intro d
   apply Subtype.ext
   dsimp only [CombMap.phi,Equiv.Perm.mul_apply,M',Equiv.trans_apply]
   let dE:{z // z∈E}:=⟨d.1,Finset.mem_of_mem_erase (Finset.mem_of_mem_erase d.2)⟩
   have hdE_ne1:dE≠d1:=fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase d.2)).1 (congrArg Subtype.val h)
   have hdE_ne2:dE≠d2:=fun h => (Finset.mem_erase.mp d.2).1 (congrArg Subtype.val h)
   have hα_eq:(⟨(M'.alpha d).1,Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (M'.alpha d).2)⟩:{z // z∈E})= M.alpha dE:=by
     apply Subtype.ext; rfl
   have hlhs:=hsigma'_val (M'.alpha d)
   dsimp only at hlhs
   rw [hα_eq] at hlhs
   have hψ1_d2_val:(ψ1 d2_sub).1= M.sigma d2:=
     (contractOne_of_eq φ₁ d1 hφ₁_d1_ne d2_sub hφ₁_d2).trans hφ₁_d1
   change (sigma' (M'.alpha d)).1=(ψ2 (eqv d)).1.1.1
   rw [hlhs]
   have hφdE:M.phi dE= M.sigma (M.alpha dE):=rfl
   by_cases h1:M.sigma (M.alpha dE)= d1
   · have hdE_p1:dE= p1:=by apply M.phi.injective; rw [hφdE,h1]; simp [p1]
     have hφ₁_val:φ₁ dE= M.sigma d1:=by
       rw [hdE_p1]; simp only [φ₁,Equiv.Perm.mul_apply,Equiv.swap_apply_left]
       dsimp only [CombMap.phi,Equiv.Perm.mul_apply]
       congr 1
     have hne1:φ₁ dE≠d1:=by rw [hφ₁_val]; exact hdeg1
     have hψ1:(ψ1 (eqv d).1).1= M.sigma d1:=
       (contractOne_of_ne φ₁ d1 hφ₁_d1_ne (eqv d).1 hne1).trans hφ₁_val
     have hne2:ψ1 (eqv d).1≠d2_sub:=by
       intro h; have hv:=hψ1.symm.trans (congrArg Subtype.val h)
       have hf:=M.sigma_fst d1; rw [hv] at hf; exact (M.mem_V d1.1 d1.2).2.2 hf.symm
     have hψ2:(ψ2 (eqv d)).1=ψ1 (eqv d).1:=contractOne_of_ne ψ1 d2_sub hψ1_d2_ne (eqv d) hne2
     rw [if_pos h1,hψ2,hψ1]
   · have hdE_nep1:dE≠p1:=fun h => h1 (by rw [← hφdE,h]; simp [p1])
     have hφ₁_val:φ₁ dE= M.sigma (M.alpha dE):=by
       simp only [φ₁,Equiv.Perm.mul_apply]
       exact Equiv.swap_apply_of_ne_of_ne (fun h => hdE_nep1 (M.phi.injective h)) (fun h => hdE_ne2 (M.phi.injective h))
     have hne1:φ₁ dE≠d1:=by rw [hφ₁_val]; exact h1
     have hψ1:(ψ1 (eqv d).1).1= M.sigma (M.alpha dE):=
       (contractOne_of_ne φ₁ d1 hφ₁_d1_ne (eqv d).1 hne1).trans hφ₁_val
     by_cases h2:M.sigma (M.alpha dE)= d2
     · have heq2:ψ1 (eqv d).1= d2_sub:=Subtype.ext (hψ1.trans h2)
       have hψ2:(ψ2 (eqv d)).1=ψ1 d2_sub:=contractOne_of_eq ψ1 d2_sub hψ1_d2_ne (eqv d) heq2
       rw [if_neg h1,if_pos h2,hψ2,hψ1_d2_val]
     · have hne2:ψ1 (eqv d).1≠d2_sub:=fun h => h2 (hψ1.symm.trans (congrArg Subtype.val h))
       have hψ2:(ψ2 (eqv d)).1=ψ1 (eqv d).1:=contractOne_of_ne ψ1 d2_sub hψ1_d2_ne (eqv d) hne2
       rw [if_neg h1,if_neg h2,hψ2,hψ1]
 have horb_c:orbitCount M'.phi= orbitCount φ₁:=
   contractTwo_orbitCount φ₁ d1 d2 hφ₁_d1_ne hd2_ne_d1 hψ1_d2_ne eqv M'.phi hphi_eq
 have hsc_equiv:M.phi.SameCycle p1 d2↔M.phi.SameCycle d1 d2:=by
   have:M.phi p1= d1:=by simp [p1]
   rw [← this,Equiv.Perm.sameCycle_apply_left]
 have hsw:=orbitCount_swap_mul M.phi hp1_ne_d2
 have hφ₁_eq:φ₁=@Equiv.swap _ (fun a b => Classical.propDecidable (a= b)) (M.phi p1) (M.phi d2)*M.phi:=by
   apply Equiv.ext; intro x; simp [φ₁,Equiv.swap_apply_def]
 refine ⟨M',hE'_card,?_,?_,hsigma'_val,?_⟩
 · intro hsame
   have h:=hsw.1 (hsc_equiv.mpr hsame)
   rw [horb_c,hφ₁_eq]; exact h
 · intro hdiff
   have h:=hsw.2 (fun hc => hdiff (hsc_equiv.mp hc))
   rw [horb_c,hφ₁_eq]; exact h
 · intro hdiff a b aE bE hab
   let:DecidableEq {z // z∈E}:=fun a b => Classical.propDecidable (a= b)
   obtain ⟨hother,hjoin,_⟩:=swap_mul_merge_orbits M.phi
     (fun h => hdiff (hsc_equiv.mp h))
   rw [← hφ₁_eq] at hother hjoin
   have hnew:φ₁.SameCycle aE bE:=by
     by_cases ha:M.phi.SameCycle p1 aE
     · have h₁:aE∈orbitOf φ₁ p1:=by
         rw [hjoin]
         exact Finset.mem_union.mpr (Or.inl ((mem_orbitOf_iff _).mpr ha))
       have h₂:bE∈orbitOf φ₁ p1:=by
         rw [hjoin]
         exact Finset.mem_union.mpr (Or.inl ((mem_orbitOf_iff _).mpr (ha.trans hab)))
       exact ((mem_orbitOf_iff _).mp h₁).symm.trans ((mem_orbitOf_iff _).mp h₂)
     · by_cases hb:M.phi.SameCycle d2 aE
       · have h₁:aE∈orbitOf φ₁ p1:=by
           rw [hjoin]
           exact Finset.mem_union.mpr (Or.inr ((mem_orbitOf_iff _).mpr hb))
         have h₂:bE∈orbitOf φ₁ p1:=by
           rw [hjoin]
           exact Finset.mem_union.mpr (Or.inr ((mem_orbitOf_iff _).mpr (hb.trans hab)))
         exact ((mem_orbitOf_iff _).mp h₁).symm.trans ((mem_orbitOf_iff _).mp h₂)
       · apply (mem_orbitOf_iff _).mp
         rw [hother aE ha hb]
         exact (mem_orbitOf_iff _).mpr hab
   have h₁:=(contractOne_sameCycle_iff φ₁ d1 hφ₁_d1_ne (eqv a).1 (eqv b).1).mpr hnew
   have h₂:=(contractOne_sameCycle_iff ψ1 d2_sub hψ1_d2_ne (eqv a) (eqv b)).mpr h₁
   obtain ⟨n,hn⟩:=h₂
   exact ⟨n,by rw [hphi_eq,conj_zpow_apply,hn,Equiv.symm_apply_apply]⟩
end H1Planar
namespace H1Planar
private def GraphConnected (V:Finset P2) (E:Finset (P2×P2)):Prop:=
 ∀ u∈V,∀ v∈V,Relation.ReflTransGen (fun x y => (x,y)∈E) u v
lemma CombMap.deleteLeaf_orbitCount {V:Finset P2} {E:Finset (P2×P2)} (M:CombMap V E)
   (d1:{z // z∈E}) (hleaf:M.sigma d1= d1) (hdeg2:M.sigma (M.alpha d1)≠M.alpha d1):
   let u:=d1.1.1
   let d2:=M.alpha d1
   let V':Finset P2:=V.erase u
   let E':Finset (P2×P2):=(E.erase d1.1).erase d2.1
   ∃ M':CombMap V' E',
     V'.card+1= V.card∧E'.card+2= E.card∧orbitCount M'.phi= orbitCount M.phi:=by
 intro u d2 V' E'
 have huV:u∈V:=(M.mem_V d1.1 d1.2).1
 have hV'_card:V'.card+1= V.card:=Finset.card_erase_add_one huV
 have hd12:d1≠d2:=(M.alpha_ne_self d1).symm
 have hd12_val:d1.1≠d2.1:=fun h => hd12 (Subtype.ext h)
 have hE'_card:E'.card+2= E.card:=by
   have hd2_mem:d2.1∈E.erase d1.1:=Finset.mem_erase.mpr ⟨hd12_val.symm,d2.2⟩
   have h1:=Finset.card_erase_add_one hd2_mem
   have h2:=Finset.card_erase_add_one d1.2
   dsimp only [E']; omega
 have honly_u:∀ d:{z // z∈E},d.1.1= u→d= d1:=by
   intro d hd
   have hsc:M.sigma.SameCycle d1 d:=M.sigma_trans d1 d hd.symm
   exact (Equiv.Perm.SameCycle.eq_of_left hsc hleaf).symm
 have honly_u_snd:∀ d:{z // z∈E},d.1.2= u→d= d2:=by
   intro d hd
   have h1:M.alpha d= d1:=honly_u (M.alpha d) hd
   apply M.alpha.injective
   rw [h1]; apply Subtype.ext; simp [CombMap.alpha,d2]
 have hd2_ne_d1:d2≠d1:=hd12.symm
 let d2_sub:{x:{z // z∈E} // x≠d1}:=⟨d2,hd2_ne_d1⟩
 let eqv:{z // z∈E'}≃{y:{x:{z // z∈E} // x≠d1} // y≠d2_sub}:=
   { toFun:=fun z =>
       ⟨⟨⟨z.1,Finset.mem_of_mem_erase (Finset.mem_of_mem_erase z.2)⟩,
         fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase z.2)).1 (congrArg Subtype.val h)⟩,
         fun h => (Finset.mem_erase.mp z.2).1 (congrArg (fun w => w.1.1) h)⟩
     invFun:=fun w =>
       ⟨w.1.1.1,Finset.mem_erase.mpr ⟨fun h => w.2 (Subtype.ext (Subtype.ext h)),
         Finset.mem_erase.mpr ⟨fun h => w.1.2 (Subtype.ext h),w.1.1.2⟩⟩⟩
     left_inv:=fun z => by apply Subtype.ext; rfl
     right_inv:=fun w => by apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; rfl }
 let s1:Equiv.Perm {x:{z // z∈E} // x≠d1}:=
   { toFun:=fun x => ⟨M.sigma x.1,fun h => x.2 (M.sigma.injective (h.trans hleaf.symm))⟩
     invFun:=fun y => ⟨M.sigma.symm y.1,fun h =>
       y.2 (((Equiv.symm_apply_eq M.sigma).mp h).trans hleaf)⟩
     left_inv:=fun x => Subtype.ext (Equiv.symm_apply_apply M.sigma x.1)
     right_inv:=fun y => Subtype.ext (Equiv.apply_symm_apply M.sigma y.1) }
 have hs1_d2_ne:s1 d2_sub≠d2_sub:=fun h => hdeg2 (congrArg Subtype.val h)
 let s2:=contractOne s1 d2_sub hs1_d2_ne
 let sigma':Equiv.Perm {z // z∈E'}:=eqv.trans (s2.trans eqv.symm)
 have hsigma'_val:∀ d:{z // z∈E'},
     let dE:{z // z∈E}:=⟨d.1,Finset.mem_of_mem_erase (Finset.mem_of_mem_erase d.2)⟩
     (sigma' d).1= if M.sigma dE= d2 then (M.sigma d2).1 else (M.sigma dE).1:=by
   intro d dE
   change ((s2 (eqv d)).1.1).1=_
   by_cases h2:M.sigma dE= d2
   · have heq:s1 (eqv d).1= d2_sub:=Subtype.ext h2
     have hs2:=contractOne_of_eq s1 d2_sub hs1_d2_ne (eqv d) heq
     rw [if_pos h2,hs2]; rfl
   · have hne:s1 (eqv d).1≠d2_sub:=fun h => h2 (congrArg Subtype.val h)
     have hs2:=contractOne_of_ne s1 d2_sub hs1_d2_ne (eqv d) hne
     rw [if_neg h2,hs2]; rfl
 let M':CombMap V' E':=
   { mem_V:=fun z hz => by
       have hmem:=Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
       have hmV:=M.mem_V z hmem
       have hne1:z≠d1.1:=(Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).1
       have hne2:z≠d2.1:=(Finset.mem_erase.mp hz).1
       refine ⟨Finset.mem_erase.mpr ⟨fun h => hne1 (congrArg Subtype.val (honly_u ⟨z,hmem⟩ h)),hmV.1⟩,
         Finset.mem_erase.mpr ⟨fun h => hne2 (congrArg Subtype.val (honly_u_snd ⟨z,hmem⟩ h)),hmV.2.1⟩,hmV.2.2⟩
     symm:=fun z hz => by
       have hne2:z≠d2.1:=(Finset.mem_erase.mp hz).1
       have hne1:z≠d1.1:=(Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).1
       have hmem:z∈E:=Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
       refine Finset.mem_erase.mpr ⟨fun h => hne1 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)),
         Finset.mem_erase.mpr ⟨fun h => hne2 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)),M.symm z hmem⟩⟩
     sigma:=sigma'
     sigma_fst:=fun d => by
       let dE:{z // z∈E}:=⟨d.1,Finset.mem_of_mem_erase (Finset.mem_of_mem_erase d.2)⟩
       have hv:=hsigma'_val d; dsimp only at hv; rw [hv]
       split_ifs with h2
       · rw [M.sigma_fst,← h2,M.sigma_fst]
       · exact M.sigma_fst dE
     sigma_trans:=fun x y hxy => by
       have hsc:M.sigma.SameCycle (eqv x).1.1 (eqv y).1.1:=M.sigma_trans _ _ hxy
       have hsc1:s1.SameCycle (eqv x).1 (eqv y).1:=by
         obtain ⟨k,hk⟩:=hsc
         refine ⟨k,Subtype.ext ?_⟩
         have hs1_pow:∀ (m:ℤ) (a:{z:{z // z∈E} // z≠d1}),((s1^m) a).1=(M.sigma^m) a.1:=by
           intro m a
           induction m using Int.induction_on generalizing a with
           | zero => simp
           | succ n ih =>
             rw [zpow_add,zpow_one,Equiv.Perm.mul_apply,zpow_add,zpow_one,Equiv.Perm.mul_apply]
             exact ih (s1 a)
           | pred n ih =>
             rw [zpow_sub,zpow_one,Equiv.Perm.mul_apply,zpow_sub,zpow_one,Equiv.Perm.mul_apply]
             exact ih (s1⁻¹ a)
         rw [hs1_pow,hk]
       have hsc2:s2.SameCycle (eqv x) (eqv y):=
         (contractOne_sameCycle_iff s1 d2_sub hs1_d2_ne _ _).mpr hsc1
       obtain ⟨k,hk⟩:=hsc2
       exact ⟨k,by rw [conj_zpow_apply,hk,Equiv.symm_apply_apply]⟩ }
 have hphi_d2:M.phi d2= d1:=by
   dsimp only [CombMap.phi,Equiv.Perm.mul_apply]
   have ha:M.alpha d2= d1:=by apply Subtype.ext; simp [CombMap.alpha,d2]
   rw [ha,hleaf]
 have hphi_d1_ne:M.phi d1≠d1:=M.phi_ne_self d1
 let ψ1:=contractOne M.phi d1 hphi_d1_ne
 have hψ1_d2_ne:ψ1 d2_sub≠d2_sub:=by
   intro h
   have hv:=(contractOne_of_eq M.phi d1 hphi_d1_ne d2_sub hphi_d2).symm.trans (congrArg Subtype.val h)
   exact hdeg2 hv
 let ψ2:=contractOne ψ1 d2_sub hψ1_d2_ne
 have hphi_eq:M'.phi= eqv.trans (ψ2.trans eqv.symm):=by
   apply Equiv.ext; intro d; apply Subtype.ext
   dsimp only [CombMap.phi,Equiv.Perm.mul_apply,M',Equiv.trans_apply]
   let dE:{z // z∈E}:=⟨d.1,Finset.mem_of_mem_erase (Finset.mem_of_mem_erase d.2)⟩
   have hα_eq:(⟨(M'.alpha d).1,Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (M'.alpha d).2)⟩:{z // z∈E})= M.alpha dE:=by
     apply Subtype.ext; rfl
   have hlhs:=hsigma'_val (M'.alpha d); dsimp only at hlhs; rw [hα_eq] at hlhs
   have hmd_ne1:M.phi dE≠d1:=by
     intro h
     have hdeq:dE= d2:=M.phi.injective (h.trans hphi_d2.symm)
     exact (Finset.mem_erase.mp d.2).1 (congrArg Subtype.val hdeq)
   have hψ1:(ψ1 (eqv d).1).1= M.sigma (M.alpha dE):=
     contractOne_of_ne M.phi d1 hphi_d1_ne (eqv d).1 hmd_ne1
   have hψ1_d2:(ψ1 d2_sub).1= M.sigma d2:=
     contractOne_of_eq M.phi d1 hphi_d1_ne d2_sub hphi_d2
   change (sigma' (M'.alpha d)).1=(ψ2 (eqv d)).1.1.1
   rw [hlhs]
   by_cases h2:M.sigma (M.alpha dE)= d2
   · have heq:ψ1 (eqv d).1= d2_sub:=Subtype.ext (hψ1.trans h2)
     have hψ2:=contractOne_of_eq ψ1 d2_sub hψ1_d2_ne (eqv d) heq
     rw [if_pos h2,hψ2,hψ1_d2]
   · have hne:ψ1 (eqv d).1≠d2_sub:=fun h => h2 (hψ1.symm.trans (congrArg Subtype.val h))
     have hψ2:=contractOne_of_ne ψ1 d2_sub hψ1_d2_ne (eqv d) hne
     rw [if_neg h2,hψ2,hψ1]
 have horb:orbitCount M'.phi= orbitCount M.phi:=
   contractTwo_orbitCount M.phi d1 d2 hphi_d1_ne hd2_ne_d1 hψ1_d2_ne eqv M'.phi hphi_eq
 exact ⟨M',hV'_card,hE'_card,horb⟩
lemma exists_leaf_of_all_bridges {V:Finset P2} {E:Finset (P2×P2)}
   (hmem:∀ z∈E,z.1∈V∧z.2∈V∧z.1≠z.2)
   (hsymm:∀ z∈E,(z.2,z.1)∈E)
   (hconn:GraphConnected V E) (hV3:3≤ V.card)
   (hbridge:∀ z∈E,¬ GraphConnected V ((E.erase z).erase (z.2,z.1))):
   ∃ u w:P2,(u,w)∈E∧
     (∀ q,(u,q)∈E→q= w)∧(∃ r,(w,r)∈E∧r≠u):=by
 let IsSimplePath (l:List P2):Prop:=
   l≠[]∧l.Nodup∧(∀ x∈l,x∈V)∧l.IsChain (fun a b => (a,b)∈E)
 have hlen_le:∀ l,IsSimplePath l→l.length≤ V.card:=by
   intro l ⟨_,hnd,hsub,_⟩
   have h1:l.toFinset⊆V:=fun x hx => hsub x (List.mem_toFinset.mp hx)
   calc l.length= l.toFinset.card:=(List.toFinset_card_of_nodup hnd).symm
     _≤ V.card:=Finset.card_le_card h1
 have hex_k:∃ k:ℕ,∃ l:List P2,IsSimplePath l∧l.length= k:=by
   obtain ⟨v0,hv0⟩:=Finset.card_pos.mp (by omega:0 < V.card)
   exact ⟨1,[v0],⟨by simp,by simp,by simp [hv0],by simp⟩,rfl⟩
 let S:Finset ℕ:=(Finset.range (V.card+1)).filter (fun k => ∃ l,IsSimplePath l∧l.length= k)
 have hSne:S.Nonempty:=by
   obtain ⟨k,l,hl,hlk⟩:=hex_k
   exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have:=hlen_le l hl; omega),l,hl,hlk⟩⟩
 obtain ⟨kmax,hkmax_mem,hkmax_ge⟩:=Finset.exists_max_image S id hSne
 obtain ⟨l,⟨hl_ne,hl_nd,hl_sub,hl_ch⟩,hllen⟩:=(Finset.mem_filter.mp hkmax_mem).2
 have hk2:2≤ kmax:=by
   by_contra hlt
   have hk1:kmax=1:=by
     have:0 < l.length:=List.length_pos_of_ne_nil hl_ne; omega
   obtain ⟨v0,rfl⟩:∃ v0,l= [v0]:=by
     cases l with
     | nil => exact (hl_ne rfl).elim
     | cons a t =>
       cases t with
       | nil => exact ⟨a,rfl⟩
       | cons b t' => simp at hllen; omega
   have hv0:v0∈V:=hl_sub v0 (by simp)
   obtain ⟨v1,hv1,hv10⟩:∃ v1∈V,v1≠v0:=by
     by_contra! hall
     have hsub:V⊆{v0}:=fun x hx => Finset.mem_singleton.mpr (hall x hx)
     have:=Finset.card_le_card hsub; simp at this; omega
   have hreach:=hconn v0 hv0 v1 hv1
   rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨b,hstep,_⟩
   · exact hv10 rfl
   · have hbV:=(hmem _ hstep).2.1
     have hne:=(hmem _ hstep).2.2
     have hp2:IsSimplePath [v0,b]:=
       ⟨by simp,by simp [hne],by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption,
        by simp [hstep]⟩
     have hmem2:2∈S:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),[v0,b],hp2,rfl⟩
     have:=hkmax_ge 2 hmem2
     dsimp only [id] at this; omega
 let r:=l.reverse
 have hr_len:r.length= kmax:=by simp [r,hllen]
 have hr_nd:r.Nodup:=List.nodup_reverse.mpr hl_nd
 have hr_sub:∀ x∈r,x∈V:=fun x hx => hl_sub x (List.mem_reverse.mp hx)
 have hr_ch:r.IsChain (fun a b => (a,b)∈E):=
   List.isChain_reverse.mpr (hl_ch.imp fun _ _ h => hsymm _ h)
 cases hr_eq:r with
 | nil => simp [hr_eq] at hr_len; omega
 | cons u rest =>
   cases hrest:rest with
   | nil => simp [hr_eq,hrest] at hr_len; omega
   | cons w tail =>
     rw [hr_eq,hrest] at hr_ch hr_nd hr_sub hr_len
     have huw:(u,w)∈E:=List.isChain_cons_cons.mp hr_ch |>.1
     have hu_not_rest:u∉w :: tail:=(List.nodup_cons.mp hr_nd).1
     have honly:∀ q,(u,q)∈E→q= w:=by
       intro q huq
       by_contra hqw
       have hqV:q∈V:=(hmem _ huq).2.1
       have hqu:q≠u:=(hmem _ huq).2.2.symm
       by_cases hq_mem:q∈u :: w :: tail
       ·
         have hq_tail:q∈tail:=by
           simp only [List.mem_cons] at hq_mem
           rcases hq_mem with rfl | rfl | ht
           · exact (hqu rfl).elim
           · exact (hqw rfl).elim
           · exact ht
         let E':=(E.erase (u,q)).erase (q,u)
         have hchain_E':(u :: w :: tail).IsChain (fun a b => (a,b)∈E'):=by
           have hnodup_u:∀ x∈w :: tail,x≠u:=fun x hx hxu => hu_not_rest (hxu ▸ hx)
           have htail_ch:(w :: tail).IsChain (fun a b => (a,b)∈E'):=by
             suffices ∀ lst:List P2,lst.IsChain (fun a b => (a,b)∈E)→
                 (∀ x∈lst,x≠u)→lst.IsChain (fun a b => (a,b)∈E') from
               this (w :: tail) (List.isChain_cons_cons.mp hr_ch).2 hnodup_u
             intro lst
             induction lst with
             | nil => intro _ _; simp
             | cons a t ih =>
               intro hch2 hnu
               cases t with
               | nil => simp
               | cons b t' =>
                 rw [List.isChain_cons_cons] at hch2 ⊢
                 refine ⟨?_,ih hch2.2 (fun x hx => hnu x (List.mem_cons_of_mem a hx))⟩
                 have ha_ne:a≠u:=hnu a (by simp)
                 have hb_ne:b≠u:=hnu b (by simp)
                 exact Finset.mem_erase.mpr ⟨fun h => hb_ne (congrArg Prod.snd h),
                   Finset.mem_erase.mpr ⟨fun h => ha_ne (congrArg Prod.fst h),hch2.1⟩⟩
           rw [List.isChain_cons_cons]
           refine ⟨?_,htail_ch⟩
           exact Finset.mem_erase.mpr ⟨fun h => hqu (congrArg Prod.fst h).symm,
             Finset.mem_erase.mpr ⟨fun h => hqw (congrArg Prod.snd h).symm,huw⟩⟩
         have hreach_uq:Relation.ReflTransGen (fun x y => (x,y)∈E') u q:=by
           have hgen:∀ (lst:List P2) (a:P2),(a :: lst).IsChain (fun x y => (x,y)∈E')→
               ∀ x∈a :: lst,Relation.ReflTransGen (fun x y => (x,y)∈E') a x:=by
             intro lst
             induction lst with
             | nil => intro a _ x hx; simp at hx; rw [hx]
             | cons b t ih =>
               intro a hc x hx
               rw [List.isChain_cons_cons] at hc
               rcases List.mem_cons.mp hx with rfl | hbt
               · exact Relation.ReflTransGen.refl
               · exact Relation.ReflTransGen.head hc.1 (ih b hc.2 x hbt)
           exact hgen (w :: tail) u hchain_E' q (by simp [hq_tail])
         have hsymm':∀ a b,(a,b)∈E'→(b,a)∈E':=by
           intro a b hab
           have h1:=(Finset.mem_erase.mp hab).1
           have h2:=(Finset.mem_erase.mp (Finset.mem_of_mem_erase hab)).1
           have h3:=Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hab)
           exact Finset.mem_erase.mpr ⟨fun h => h2 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)),
             Finset.mem_erase.mpr ⟨fun h => h1 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)),hsymm _ h3⟩⟩
         have hreach_qu:Relation.ReflTransGen (fun x y => (x,y)∈E') q u:=by
           suffices ∀ p,Relation.ReflTransGen (fun x y => (x,y)∈E') u p→
               Relation.ReflTransGen (fun x y => (x,y)∈E') p u from this q hreach_uq
           intro p hp
           induction hp with
           | refl => exact Relation.ReflTransGen.refl
           | tail _ hstep ih => exact Relation.ReflTransGen.head (hsymm' _ _ hstep) ih
         apply hbridge (u,q) huq
         intro x hx y hy
         have hxy:=hconn x hx y hy
         clear hy
         induction hxy with
         | refl => exact Relation.ReflTransGen.refl
         | @tail a b _ hstep ih =>
           by_cases h1:(a,b)=(u,q)
           · have ha:a= u:=congrArg Prod.fst h1
             have hb:b= q:=congrArg Prod.snd h1
             subst ha; subst hb; exact ih.trans hreach_uq
           · by_cases h2:(a,b)=(q,u)
             · have ha:a= q:=congrArg Prod.fst h2
               have hb:b= u:=congrArg Prod.snd h2
               subst ha; subst hb; exact ih.trans hreach_qu
             · exact Relation.ReflTransGen.tail ih
                 (Finset.mem_erase.mpr ⟨h2,Finset.mem_erase.mpr ⟨h1,hstep⟩⟩)
       ·
         have hp_ext:IsSimplePath (q :: u :: w :: tail):=by
           refine ⟨by simp,List.nodup_cons.mpr ⟨hq_mem,hr_nd⟩,?_,?_⟩
           · intro x hx
             rcases List.mem_cons.mp hx with rfl | hrest'
             · exact hqV
             · exact hr_sub x hrest'
           · exact List.isChain_cons_cons.mpr ⟨hsymm _ huq,hr_ch⟩
         have hlen_ext:(q :: u :: w :: tail).length= kmax+1:=by simp [hr_len]
         have hle_V:=hlen_le _ hp_ext
         have hmem_ext:kmax+1∈S:=
           Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),_,hp_ext,hlen_ext⟩
         have:=hkmax_ge (kmax+1) hmem_ext
         dsimp only [id] at this; omega
     have hex_r:∃ r,(w,r)∈E∧r≠u:=by
       obtain ⟨z,hzV,hzu,hzw⟩:∃ z∈V,z≠u∧z≠w:=by
         by_contra! hall
         have hsub:V⊆{u,w}:=fun x hx => by
           by_cases hxu:x= u
           · simp [hxu]
           · simp [hall x hx hxu]
         have:=Finset.card_le_card hsub
         have h2:({u,w}:Finset P2).card≤2:=Finset.card_le_two
         omega
       have hreach:=hconn w (hr_sub w (by simp)) z hzV
       suffices ∀ y,Relation.ReflTransGen (fun a b => (a,b)∈E) w y→y≠w→y≠u→
           ∃ r,(w,r)∈E∧r≠u from this z hreach hzw hzu
       intro y hy
       induction hy with
       | refl => intro h; exact (h rfl).elim
       | @tail a b _ hstep ih =>
         intro hbw hbu
         by_cases haw:a= w
         · rw [haw] at hstep; exact ⟨b,hstep,hbu⟩
         · by_cases hau:a= u
           · rw [hau] at hstep; exact (hbw (honly b hstep)).elim
           · exact ih haw hau
     exact ⟨u,w,huw,honly,hex_r⟩
theorem CombMap.euler_le_two {V:Finset P2} {E:Finset (P2×P2)} (M:CombMap V E)
   (hV2:2≤ V.card) (hconn:GraphConnected V E):
   2*V.card+2*orbitCount M.phi≤ E.card+4:=by
 suffices h:∀ k:ℕ,∀ (V:Finset P2) (E:Finset (P2×P2)) (M:CombMap V E),
     E.card= k→2≤ V.card→GraphConnected V E→
     2*V.card+2*orbitCount M.phi≤ E.card+4 from h E.card V E M rfl hV2 hconn
 intro k
 induction k using Nat.strong_induction_on with
 | h k ih =>
   intro V E M hk hV2 hconn
   by_cases hnonbridge:∃ z∈E,GraphConnected V ((E.erase z).erase (z.2,z.1))
   · obtain ⟨z,hzE,hconn'⟩:=hnonbridge
     let d1:{w // w∈E}:=⟨z,hzE⟩
     let d2:=M.alpha d1
     let E':=(E.erase d1.1).erase d2.1
     have hdeg1:M.sigma d1≠d1:=by
       intro hfix
       obtain ⟨v,hvV,hvne⟩:∃ v∈V,v≠z.1:=by
         by_contra! hall
         have hsub:V⊆{z.1}:=fun x hx => Finset.mem_singleton.mpr (hall x hx)
         have:=Finset.card_le_card hsub; simp at this; omega
       have hr:=hconn' z.1 (M.mem_V z hzE).1 v hvV
       rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨b,hstep,_⟩
       · exact hvne rfl
       · have hbE:(z.1,b)∈E:=Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hstep)
         have hsc:=M.sigma_trans d1 ⟨(z.1,b),hbE⟩ rfl
         have heq:(z.1,b)= d1.1:=congrArg Subtype.val (Equiv.Perm.SameCycle.eq_of_left hsc hfix).symm
         exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hstep)).1 heq
     have hdeg2:M.sigma d2≠d2:=by
       intro hfix
       obtain ⟨v,hvV,hvne⟩:∃ v∈V,v≠z.2:=by
         by_contra! hall
         have hsub:V⊆{z.2}:=fun x hx => Finset.mem_singleton.mpr (hall x hx)
         have:=Finset.card_le_card hsub; simp at this; omega
       have hr:=hconn' z.2 (M.mem_V z hzE).2.1 v hvV
       rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨b,hstep,_⟩
       · exact hvne rfl
       · have hbE:(z.2,b)∈E:=Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hstep)
         have hsc:=M.sigma_trans d2 ⟨(z.2,b),hbE⟩ rfl
         have heq:(z.2,b)= d2.1:=congrArg Subtype.val (Equiv.Perm.SameCycle.eq_of_left hsc hfix).symm
         exact (Finset.mem_erase.mp hstep).1 heq
     obtain ⟨M',hE'_card,hsame,hdiff,_,_⟩:=M.deleteEdge_orbitCount d1 hdeg1 hdeg2
     have hrec:=ih ((E.erase d1.1).erase (M.alpha d1).1).card (by omega)
       V ((E.erase d1.1).erase (M.alpha d1).1) M' rfl hV2 hconn'
     by_cases hsc:M.phi.SameCycle d1 d2
     · have:=hsame hsc; omega
     · have:=hdiff hsc; omega
   · push Not at hnonbridge
     by_cases hV3:3≤ V.card
     · obtain ⟨u,w,huw,honly,r,hwr,hru⟩:=
         exists_leaf_of_all_bridges M.mem_V M.symm hconn hV3 hnonbridge
       let d1:{z // z∈E}:=⟨(u,w),huw⟩
       have hleaf:M.sigma d1= d1:=by
         have hf:(M.sigma d1).1.1= u:=M.sigma_fst d1
         apply Subtype.ext
         have h2:=honly (M.sigma d1).1.2 (by rw [← hf]; exact (M.sigma d1).2)
         exact Prod.ext hf h2
       have hdeg2:M.sigma (M.alpha d1)≠M.alpha d1:=by
         intro hfix
         have hsc:=M.sigma_trans (M.alpha d1) ⟨(w,r),hwr⟩ rfl
         have heq:=congrArg (fun x:{z // z∈E} => x.1.2) (Equiv.Perm.SameCycle.eq_of_left hsc hfix)
         exact hru heq.symm
       obtain ⟨M',hV'_card,hE'_card,horb⟩:=M.deleteLeaf_orbitCount d1 hleaf hdeg2
       have hconn':GraphConnected (V.erase u) ((E.erase (u,w)).erase (w,u)):=by
         intro x hx y hy
         have hxV:=Finset.mem_of_mem_erase hx
         have hyV:=Finset.mem_of_mem_erase hy
         have hxu:=(Finset.mem_erase.mp hx).1
         have hyu:=(Finset.mem_erase.mp hy).1
         have hxy:=hconn x hxV y hyV
         suffices ∀ b,Relation.ReflTransGen (fun a c => (a,c)∈E) x b→
             (b≠u→Relation.ReflTransGen (fun a c => (a,c)∈(E.erase (u,w)).erase (w,u)) x b)∧
             (b= u→Relation.ReflTransGen (fun a c => (a,c)∈(E.erase (u,w)).erase (w,u)) x w) from
           (this y hxy).1 hyu
         intro b hb
         induction hb with
         | refl => exact ⟨fun _ => Relation.ReflTransGen.refl,fun h => (hxu h).elim⟩
         | @tail a c _ hstep ih =>
           constructor
           · intro hcu
             by_cases hau:a= u
             · rw [hau] at hstep
               have hcw:c= w:=honly c hstep
               rw [hcw]; exact ih.2 hau
             · have h1:(a,c)≠(u,w):=fun h => hau (congrArg Prod.fst h)
               have h2:(a,c)≠(w,u):=fun h => hcu (congrArg Prod.snd h)
               exact Relation.ReflTransGen.tail (ih.1 hau)
                 (Finset.mem_erase.mpr ⟨h2,Finset.mem_erase.mpr ⟨h1,hstep⟩⟩)
           · intro hcu
             rw [hcu] at hstep
             have haw:a= w:=honly a (M.symm _ hstep)
             exact haw ▸ ih.1 (by rw [haw]; exact (M.mem_V _ huw).2.2.symm)
       have hV'_card':(V.erase u).card+1= V.card:=hV'_card
       have hE'_card':((E.erase (u,w)).erase (w,u)).card+2= E.card:=hE'_card
       have hrec:=ih ((E.erase d1.1).erase (M.alpha d1).1).card (by omega)
         (V.erase d1.1.1) ((E.erase d1.1).erase (M.alpha d1).1) M' rfl (by omega) hconn'
       rw [horb] at hrec
       omega
     ·
       have hVeq2:V.card=2:=by omega
       obtain ⟨a,b,hab,rfl⟩:=Finset.card_eq_two.mp hVeq2
       have habE:(a,b)∈E:=by
         have hr:=hconn a (by simp) b (by simp)
         rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨c,hstep,_⟩
         · exact (hab rfl).elim
         · have hcV:=(M.mem_V _ hstep).2.1
           have hca:=(M.mem_V _ hstep).2.2
           simp only [Finset.mem_insert,Finset.mem_singleton] at hcV
           rcases hcV with rfl | rfl
           · exact (hca rfl).elim
           · exact hstep
       have hbaE:(b,a)∈E:=M.symm (a,b) habE
       have hE_eq:E={(a,b),(b,a)}:=by
         ext ⟨x,y⟩
         simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
         constructor
         · intro hxy
           obtain ⟨hx,hy,hne⟩:=M.mem_V (x,y) hxy
           simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
           rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
           · exact (hne rfl).elim
           · exact Or.inl ⟨rfl,rfl⟩
           · exact Or.inr ⟨rfl,rfl⟩
           · exact (hne rfl).elim
         · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> assumption
       have hE2:E.card=2:=by
         rw [hE_eq,Finset.card_pair (fun h => hab (congrArg Prod.fst h))]
       have hE_mem:∀ z∈E,z=(a,b)∨z=(b,a):=fun z hz => by
         rw [hE_eq] at hz; simpa using hz
       have horb1:orbitCount M.phi=1:=by
         rw [orbitCount_eq_card_orbitsOf]
         have hsc:∀ x y:{z // z∈E},M.phi.SameCycle x y:=by
           intro x y
           have hx_cases:x= ⟨(a,b),habE⟩∨x= ⟨(b,a),hbaE⟩:=by
             rcases hE_mem x.1 x.2 with h | h <;> [left; right] <;> exact Subtype.ext h
           have hy_cases:y= ⟨(a,b),habE⟩∨y= ⟨(b,a),hbaE⟩:=by
             rcases hE_mem y.1 y.2 with h | h <;> [left; right] <;> exact Subtype.ext h
           have hstep1:M.phi ⟨(a,b),habE⟩= ⟨(b,a),hbaE⟩:=by
             have hf:(M.phi ⟨(a,b),habE⟩).1.1= b:=M.sigma_fst (M.alpha ⟨(a,b),habE⟩)
             apply Subtype.ext
             rcases hE_mem (M.phi ⟨(a,b),habE⟩).1 (M.phi ⟨(a,b),habE⟩).2 with h | h
             · exfalso; have h1:(M.phi ⟨(a,b),habE⟩).1.1= a:=congrArg Prod.fst h
               exact hab (h1.symm.trans hf)
             · exact h
           have hpair:M.phi.SameCycle ⟨(a,b),habE⟩ ⟨(b,a),hbaE⟩:=⟨1,by simp [hstep1]⟩
           rcases hx_cases with rfl | rfl <;> rcases hy_cases with rfl | rfl
           · exact Equiv.Perm.SameCycle.rfl
           · exact hpair
           · exact hpair.symm
           · exact Equiv.Perm.SameCycle.rfl
         have hEq:orbitsOf M.phi={orbitOf M.phi ⟨(a,b),habE⟩}:=by
           ext O
           simp only [mem_orbitsOf_iff,Finset.mem_singleton]
           exact ⟨fun ⟨x,hx⟩ => hx.symm.trans ((orbitOf_eq_iff M.phi).mpr (hsc x _)),
             fun h => ⟨⟨(a,b),habE⟩,h.symm⟩⟩
         rw [hEq,Finset.card_singleton]
       rw [hE2,horb1,Finset.card_pair hab]
end H1Planar
namespace H1Planar
private structure NonCrossing (V:Finset P2) (E:Finset (P2×P2)):Prop where
 mem_V:∀ z∈E,z.1∈V∧z.2∈V∧z.1≠z.2
 symm:∀ z∈E,(z.2,z.1)∈E
 vertex_clear:∀ z∈E,∀ p∈V,p∉openSegment ℝ z.1 z.2
 edge_clear:∀ z∈E,∀ w∈E,w≠z→w≠(z.2,z.1)→
   Disjoint (openSegment ℝ z.1 z.2) (openSegment ℝ w.1 w.2)
private def asComplex (p:P2):ℂ:=⟨p 0,p 1⟩
private lemma asComplex_ne_zero {p:P2} (hp:p≠0):asComplex p≠0:=by
 intro h
 apply hp
 ext i
 fin_cases i
 · exact congrArg Complex.re h
 · exact congrArg Complex.im h
private noncomputable def dartArg (z:P2×P2):ℝ:=(asComplex (z.2 - z.1)).arg
private lemma NonCrossing.no_same_ray {V:Finset P2} {E:Finset (P2×P2)}
   (h:NonCrossing V E) {p q r:P2} (hq:(p,q)∈E) (hr:(p,r)∈E)
   {t:ℝ} (ht:0 < t) (heq:r - p= t•(q - p)):q= r:=by
 have inside (a b:P2) (s:ℝ) (hs:0 < s) (hs':s < 1)
     (x:P2) (hx:x - a= s•(b - a)):x∈openSegment ℝ a b:=by
   have hm:=lineMap_mem_openSegment ℝ a b ⟨hs,hs'⟩
   rwa [AffineMap.lineMap_apply_module',← hx,sub_add_cancel] at hm
 rcases lt_trichotomy t 1 with hlt | he | hgt
 · exact (h.vertex_clear _ hq r (h.mem_V _ hr).2.1 (inside p q t ht hlt r heq)).elim
 · simpa [he,eq_comm] using heq
 · have hinv:q - p= t⁻¹•(r - p):=by
     rw [heq,smul_smul,inv_mul_cancel₀ ht.ne',one_smul]
   exact (h.vertex_clear _ hr q (h.mem_V _ hq).2.1
     (inside p r t⁻¹ (inv_pos.mpr ht) (inv_lt_one_of_one_lt₀ hgt) q hinv)).elim
lemma NonCrossing.dartArg_inj {V:Finset P2} {E:Finset (P2×P2)}
   (h:NonCrossing V E) {p q r:P2} (hq:(p,q)∈E) (hr:(p,r)∈E)
   (ha:dartArg (p,q)= dartArg (p,r)):q= r:=by
 let x:=asComplex (q - p)
 let y:=asComplex (r - p)
 have hx:x≠0:=asComplex_ne_zero (sub_ne_zero.mpr (h.mem_V _ hq).2.2.symm)
 have hy:y≠0:=asComplex_ne_zero (sub_ne_zero.mpr (h.mem_V _ hr).2.2.symm)
 let t:ℝ:=‖y‖/‖x‖
 have ht:0 < t:=div_pos (norm_pos_iff.mpr hy) (norm_pos_iff.mpr hx)
 have he:(t:ℂ)*x= y:=by
   simpa [t] using (Complex.arg_eq_arg_iff hx hy).mp ha
 apply h.no_same_ray hq hr ht
 ext i
 fin_cases i
 · simpa [x,y,asComplex,Complex.mul_re] using (congrArg Complex.re he).symm
 · simpa [x,y,asComplex,Complex.mul_im] using (congrArg Complex.im he).symm
private noncomputable def angularStar (E:Finset (P2×P2)) (p:P2):List {z // z∈E}:=
 ((Finset.univ.filter fun d:{z // z∈E} => d.1.1= p).toList).mergeSort
   (fun d e => decide (dartArg d.1≤ dartArg e.1))
@[simp] lemma mem_angularStar {E:Finset (P2×P2)} {p:P2} {d:{z // z∈E}}:
   d∈angularStar E p↔d.1.1= p:=by
 simp [angularStar]
lemma angularStar_nodup (E:Finset (P2×P2)) (p:P2):
   (angularStar E p).Nodup:=by
 unfold angularStar
 exact (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)
lemma angularStar_sorted (E:Finset (P2×P2)) (p:P2):
   (angularStar E p).Pairwise (fun d e => dartArg d.1≤ dartArg e.1):=by
 unfold angularStar
 simpa using List.pairwise_mergeSort
   (le:=fun (d e:{z // z∈E}) => decide (dartArg d.1≤ dartArg e.1))
   (fun _ _ _ h₁ h₂ => by simpa using le_trans (of_decide_eq_true h₁) (of_decide_eq_true h₂))
   (fun a b => by simpa using le_total (dartArg a.1) (dartArg b.1)) _
private noncomputable def starPerm {E:Finset (P2×P2)} (p:P2):
   Equiv.Perm {z // z∈E}:=(angularStar E p).formPerm
private lemma starPerm_fst {E:Finset (P2×P2)} (p:P2) (d:{z // z∈E}):
   (starPerm p d).1.1= d.1.1:=by
 by_cases hd:d∈angularStar E p
 · exact (mem_angularStar.mp (List.formPerm_apply_mem_of_mem hd)).trans
     (mem_angularStar.mp hd).symm
 · rw [starPerm,List.formPerm_apply_of_notMem hd]
private lemma starPerm_symm_fst {E:Finset (P2×P2)} (p:P2) (d:{z // z∈E}):
   ((starPerm p).symm d).1.1= d.1.1:=by
 simpa using (starPerm_fst p ((starPerm p).symm d)).symm
private noncomputable def geometricSigma (E:Finset (P2×P2)):Equiv.Perm {z // z∈E} where
 toFun d:=starPerm d.1.1 d
 invFun d:=(starPerm d.1.1).symm d
 left_inv d:=by dsimp; rw [starPerm_fst,Equiv.symm_apply_apply]
 right_inv d:=by dsimp; rw [starPerm_symm_fst,Equiv.apply_symm_apply]
private lemma geometricSigma_pow {E:Finset (P2×P2)} (d:{z // z∈E}) (n:ℕ):
   (geometricSigma E^n) d=(starPerm d.1.1^n) d:=by
 suffices (geometricSigma E^n) d=(starPerm d.1.1^n) d∧
     ((starPerm d.1.1^n) d).1.1= d.1.1 from this.1
 induction n with
 | zero => simp
 | succ n ih =>
   rw [pow_succ',pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,ih.1]
   exact ⟨by simp only [geometricSigma,Equiv.coe_fn_mk,ih.2],
     (starPerm_fst _ _).trans ih.2⟩
private noncomputable def NonCrossing.toCombMap {V:Finset P2} {E:Finset (P2×P2)}
   (h:NonCrossing V E):CombMap V E where
 mem_V:=h.mem_V
 symm:=h.symm
 sigma:=geometricSigma E
 sigma_fst d:=starPerm_fst d.1.1 d
 sigma_trans d e he:=by
   have hd:d∈angularStar E d.1.1:=mem_angularStar.mpr rfl
   have he':e∈angularStar E d.1.1:=mem_angularStar.mpr he.symm
   have hc:(starPerm d.1.1).SameCycle d e:=
     (angularStar_nodup E d.1.1).isCycleOn_formPerm.2 hd he'
   obtain ⟨n,hn⟩:=hc.exists_nat_pow_eq
   exact ⟨n,by simpa only [zpow_natCast] using (geometricSigma_pow d n).trans hn⟩
end H1Planar
namespace H1Planar
private noncomputable def contactDarts (C:Finset P2):Finset (P2×P2):=
 (C ×ˢ C).filter fun z => dist z.1 z.2=1
@[simp] lemma mem_contactDarts {C:Finset P2} {p q:P2}:
   (p,q)∈contactDarts C↔p∈C∧q∈C∧dist p q=1:=by
 simp [contactDarts,and_assoc]
private lemma dist_sq_lineMap (p a b:P2) (t:ℝ):
   dist p (AffineMap.lineMap a b t)^2=
     (1 - t)*dist p a^2+t*dist p b^2 - t*(1 - t)*dist a b^2:=by
 rw [AffineMap.lineMap_apply_module']
 have he:p - (t•(b - a)+a)=(p - a) - t•(b - a):=by abel
 have hb:p - b=(p - a) - (b - a):=by abel
 rw [dist_comm a b]
 simp only [dist_eq_norm,he,hb,norm_sub_sq_real (p - a),norm_smul,
   real_inner_smul_right,Real.norm_eq_abs,mul_pow,sq_abs]
 ring
private lemma unit_openSegment_near {a b x:P2} (hab:dist a b=1)
   (hx:x∈openSegment ℝ a b):
   dist x a≤1/2∨dist x b≤1/2:=by
 rw [openSegment_eq_image_lineMap] at hx
 obtain ⟨t,ht,rfl⟩:=hx
 rw [dist_lineMap_left,dist_lineMap_right,hab,mul_one,mul_one,Real.norm_eq_abs,
   Real.norm_eq_abs,abs_of_nonneg ht.1.le,abs_of_nonneg (sub_nonneg.mpr ht.2.le)]
 by_cases h:t≤1/2
 · exact Or.inl h
 · exact Or.inr (by linarith)
private lemma not_mem_unit_openSegment {a b p:P2} (hab:dist a b=1)
   (hpa:p≠a→1≤ dist p a) (hpb:p≠b→1≤ dist p b):
   p∉openSegment ℝ a b:=by
 intro hp
 have hn:a≠b:=by intro h; simp [h] at hab
 have hpa':p≠a:=fun h => hn (left_mem_openSegment_iff.mp (h ▸ hp))
 have hpb':p≠b:=fun h => hn (right_mem_openSegment_iff.mp (h ▸ hp))
 rcases unit_openSegment_near hab hp with h | h
 · linarith [hpa hpa']
 · linarith [hpb hpb']
private lemma shared_unit_openSegment {a b c x:P2} (hab:dist a b=1)
   (hac:dist a c=1) (hx:x∈openSegment ℝ a b) (hy:x∈openSegment ℝ a c):
   b= c:=by
 rw [openSegment_eq_image_lineMap] at hx hy
 obtain ⟨t,ht,htx⟩:=hx
 obtain ⟨s,hs,hsx⟩:=hy
 have hd:=congrArg (fun y:P2 => dist y a) (htx.trans hsx.symm)
 simp only [dist_lineMap_left,hab,hac,mul_one,Real.norm_eq_abs,
   abs_of_nonneg ht.1.le,abs_of_nonneg hs.1.le] at hd
 subst s
 rw [AffineMap.lineMap_apply_module'] at htx hsx
 have hsc:=add_right_cancel (htx.trans hsx.symm)
 have hh:b - a= c - a:=smul_right_injective P2 ht.1.ne' hsc
 simpa only [sub_add_cancel] using congrArg (fun y:P2 => y+a) hh
lemma contactDarts_nonCrossing {C:Finset P2}
   (hsep:∀ p∈C,∀ q∈C,p≠q→1≤ dist p q):
   NonCrossing C (contactDarts C):=by
 refine ⟨?_,?_,?_,?_⟩
 · rintro ⟨a,b⟩ h
   obtain ⟨ha,hb,hab⟩:=mem_contactDarts.mp h
   exact ⟨ha,hb,fun h => by change a= b at h; subst b; exact zero_ne_one ((dist_self a).symm.trans hab)⟩
 · rintro ⟨a,b⟩ h
   obtain ⟨ha,hb,hab⟩:=mem_contactDarts.mp h
   exact mem_contactDarts.mpr ⟨hb,ha,(dist_comm b a).trans hab⟩
 · rintro ⟨a,b⟩ h p hp
   obtain ⟨ha,hb,hab⟩:=mem_contactDarts.mp h
   exact not_mem_unit_openSegment hab (hsep p hp a ha) (hsep p hp b hb)
 · rintro ⟨a,b⟩ hz ⟨c,d⟩ hw hn hn'
   obtain ⟨ha,hb,hab⟩:=mem_contactDarts.mp hz
   obtain ⟨hc,hd,hcd⟩:=mem_contactDarts.mp hw
   rw [Set.disjoint_left]
   intro x hx hy
   change x∈openSegment ℝ a b at hx
   change x∈openSegment ℝ c d at hy
   have hba:=(dist_comm b a).trans hab
   have hdc:=(dist_comm d c).trans hcd
   have hx':x∈openSegment ℝ b a:=openSegment_symm ℝ a b ▸ hx
   have hy':x∈openSegment ℝ d c:=openSegment_symm ℝ c d ▸ hy
   have hac:a≠c:=by
     rintro rfl
     obtain rfl:=shared_unit_openSegment hab hcd hx hy
     exact hn rfl
   have had:a≠d:=by
     rintro rfl
     obtain rfl:=shared_unit_openSegment hab hdc hx hy'
     exact hn' rfl
   have hbc:b≠c:=by
     rintro rfl
     obtain rfl:=shared_unit_openSegment hba hcd hx' hy
     exact hn' rfl
   have hbd:b≠d:=by
     rintro rfl
     obtain rfl:=shared_unit_openSegment hba hdc hx' hy'
     exact hn rfl
   have impossible (p:P2) (hpc:1≤ dist p c) (hpd:1≤ dist p d)
       (hpx:dist x p≤1/2):False:=by
     rw [openSegment_eq_image_lineMap] at hy
     obtain ⟨t,ht,rfl⟩:=hy
     rw [dist_comm] at hpx
     have h:=dist_sq_lineMap p c d t
     rw [hcd] at h
     have h1:0≤ dist p c^2 - 1:=by nlinarith
     have h2:0≤ dist p d^2 - 1:=by nlinarith
     nlinarith [mul_nonneg (sub_nonneg.mpr ht.2.le) h1,mul_nonneg ht.1.le h2,
       sq_nonneg (t - 1/2),dist_nonneg (x:=p) (y:=AffineMap.lineMap c d t)]
   rcases unit_openSegment_near hab hx with h | h
   · exact impossible a (hsep a ha c hc hac) (hsep a ha d hd had) h
   · exact impossible b (hsep b hb c hc hbc) (hsep b hb d hd hbd) h
theorem NonCrossing.exists_maximal_extension {V:Finset P2} {G:Finset (P2×P2)}
   (hG:NonCrossing V G):
   ∃ T:Finset (P2×P2),NonCrossing V T∧G⊆T∧
     ∀ T',NonCrossing V T'→T⊆T'→T'= T:=by
 classical
 have hsubset {E:Finset (P2×P2)} (hE:NonCrossing V E):E⊆V ×ˢ V:=by
   intro z hz
   exact Finset.mem_product.mpr ⟨(hE.mem_V _ hz).1,(hE.mem_V _ hz).2.1⟩
 let candidates:=(V ×ˢ V).powerset.filter fun E => NonCrossing V E∧G⊆E
 have hmem {E:Finset (P2×P2)}:E∈candidates↔NonCrossing V E∧G⊆E:=by
   simp only [candidates,Finset.mem_filter,Finset.mem_powerset]
   exact ⟨And.right,fun h => ⟨hsubset h.1,h⟩⟩
 obtain ⟨T,hT,hmax⟩:=
   Finset.exists_max_image candidates Finset.card ⟨G,hmem.mpr ⟨hG,Finset.Subset.rfl⟩⟩
 refine ⟨T,(hmem.mp hT).1,(hmem.mp hT).2,?_⟩
 intro T' hT' hTT'
 exact ((Finset.eq_iff_card_le_of_subset hTT').mp
   (hmax _ (hmem.mpr ⟨hT',(hmem.mp hT).2.trans hTT'⟩))).symm
end H1Planar
namespace H1Planar
lemma CombMap.deleteEdge_preserves_euler_eq {V:Finset P2} {E:Finset (P2×P2)}
   (M:CombMap V E) (d:{z // z∈E}) (hV:2≤ V.card)
   (hdeg₁:M.sigma d≠d) (hdeg₂:M.sigma (M.alpha d)≠M.alpha d)
   (he:2*V.card+2*orbitCount M.phi= E.card+4)
   (hc:GraphConnected V ((E.erase d.1).erase (M.alpha d).1)):
   let E':=(E.erase d.1).erase (M.alpha d).1
   ∃ M':CombMap V E',
     2*V.card+2*orbitCount M'.phi= E'.card+4∧
     ¬ M.phi.SameCycle d (M.alpha d)∧
     (∀ a:{z // z∈E'},
       let aE:{z // z∈E}:=⟨a.1,Finset.mem_of_mem_erase (Finset.mem_of_mem_erase a.2)⟩
       (M'.sigma a).1= if M.sigma aE= d then (M.sigma d).1
         else if M.sigma aE= M.alpha d then (M.sigma (M.alpha d)).1 else (M.sigma aE).1)∧
     (∀ a b:{z // z∈E'},
       let aE:{z // z∈E}:=⟨a.1,Finset.mem_of_mem_erase (Finset.mem_of_mem_erase a.2)⟩
       let bE:{z // z∈E}:=⟨b.1,Finset.mem_of_mem_erase (Finset.mem_of_mem_erase b.2)⟩
       M.phi.SameCycle aE bE→M'.phi.SameCycle a b):=by
 obtain ⟨M',hcard,hsplit,hmerge,hσ,hsc⟩:=M.deleteEdge_orbitCount d hdeg₁ hdeg₂
 have he':=M'.euler_le_two hV hc
 have hns:¬ M.phi.SameCycle d (M.alpha d):=by
   intro hs
   have:=hsplit hs
   omega
 have:=hmerge hns
 exact ⟨M',by omega,hns,hσ,hsc hns⟩
lemma sum_orbit_cards {α:Type*} [Fintype α] (φ:Equiv.Perm α):
   ∑ O∈orbitsOf φ,O.card= Fintype.card α:=by
 classical
 have hc:(orbitsOf φ).biUnion id=(Finset.univ:Finset α):=by
   ext x
   simp only [Finset.mem_biUnion,id_eq,Finset.mem_univ,iff_true]
   exact ⟨orbitOf φ x,(mem_orbitsOf_iff φ).mpr ⟨x,rfl⟩,
     (mem_orbitOf_iff φ).mpr Equiv.Perm.SameCycle.rfl⟩
 have hd:(↑(orbitsOf φ):Set (Finset α)).PairwiseDisjoint id:=by
   intro A hA B hB hne
   obtain ⟨a,rfl⟩:=(mem_orbitsOf_iff φ).mp hA
   obtain ⟨b,rfl⟩:=(mem_orbitsOf_iff φ).mp hB
   refine Finset.disjoint_left.mpr fun x ha hb => hne ?_
   exact (orbitOf_eq_iff φ).mpr (((mem_orbitOf_iff φ).mp ha).trans ((mem_orbitOf_iff φ).mp hb).symm)
 simpa only [hc,Finset.card_univ,id_eq] using (Finset.card_biUnion hd).symm
end H1Planar
namespace H1Planar
private lemma CombMap.phi_fst {V:Finset P2} {E:Finset (P2×P2)}
   (M:CombMap V E) (d:{z // z∈E}):(M.phi d).1.1= d.1.2:=
 M.sigma_fst (M.alpha d)
private lemma CombMap.phi_two_ne {V:Finset P2} {E:Finset (P2×P2)}
   (M:CombMap V E) (hV:3≤ V.card) (hconn:GraphConnected V E)
   (d:{z // z∈E}):M.phi (M.phi d)≠d:=by
 intro h
 have he:M.phi d= M.alpha d:=by
   apply Subtype.ext
   apply Prod.ext
   · exact M.phi_fst d
   · rw [← M.phi_fst (M.phi d),h]
     rfl
 have hσe:M.sigma (M.alpha d)= M.alpha d:=he
 have hσd:M.sigma d= d:=by
   rw [he] at h
   exact h
 have hout (z:{z // z∈E}) (hz:z.1.1= d.1.1∨z.1.1= d.1.2):
     z.1.2= d.1.1∨z.1.2= d.1.2:=by
   rcases hz with hz | hz
   · have hdz:=(M.sigma_trans d z hz.symm).eq_of_left hσd
     exact Or.inr (congrArg (fun a:{z // z∈E} => a.1.2) hdz.symm)
   · have hdz:=(M.sigma_trans (M.alpha d) z hz.symm).eq_of_left hσe
     exact Or.inl (congrArg (fun a:{z // z∈E} => a.1.2) hdz.symm)
 have hsub:V⊆{d.1.1,d.1.2}:=by
   intro v hv
   have path:=hconn d.1.1 (M.mem_V _ d.2).1 v hv
   suffices v= d.1.1∨v= d.1.2 by simpa using this
   clear hv
   induction path with
   | refl => exact Or.inl rfl
   | tail _ hxy ih => exact hout ⟨_,hxy⟩ ih
 have:=Finset.card_le_card hsub
 rw [Finset.card_pair (M.mem_V _ d.2).2.2] at this
 omega
lemma contact_face_card_ge_four {C:Finset P2} (M:CombMap C (contactDarts C))
   (hC:3≤ C.card) (hconn:GraphConnected C (contactDarts C))
   (htri:¬ ∃ p∈C,∃ q∈C,∃ r∈C,dist p q=1∧dist q r=1∧dist p r=1)
   {F:Finset {z // z∈contactDarts C}} (hF:F∈orbitsOf M.phi):4≤ F.card:=by
 obtain ⟨d,rfl⟩:=(mem_orbitsOf_iff M.phi).mp hF
 let e:=M.phi d
 let f:=M.phi e
 let g:=M.phi f
 have hde:d≠e:=(M.phi_ne_self d).symm
 have hef:e≠f:=(M.phi_ne_self e).symm
 have hfg:f≠g:=(M.phi_ne_self f).symm
 have hdf:d≠f:=(M.phi_two_ne hC hconn d).symm
 have heg:e≠g:=(M.phi_two_ne hC hconn e).symm
 have hdg:d≠g:=by
   intro h
   have h₁:e.1.1= d.1.2:=M.phi_fst d
   have h₂:f.1.1= e.1.2:=M.phi_fst e
   have h₃:d.1.1= f.1.2:=h ▸ M.phi_fst f
   obtain ⟨hp,hq,hpq⟩:=mem_contactDarts.mp d.2
   obtain ⟨_,hr,hqr⟩:=mem_contactDarts.mp e.2
   obtain ⟨_,_,hrp⟩:=mem_contactDarts.mp f.2
   rw [h₁] at hqr
   rw [h₂,← h₃,dist_comm] at hrp
   exact htri ⟨_,hp,_,hq,_,hr,hpq,hqr,hrp⟩
 have hs (x:{z // z∈contactDarts C}):M.phi.SameCycle x (M.phi x):=
   ⟨1,by simp⟩
 have hsub:({d,e,f,g}:Finset {z // z∈contactDarts C})⊆orbitOf M.phi d:=by
   simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,mem_orbitOf_iff]
   exact ⟨Equiv.Perm.SameCycle.rfl,hs d,(hs d).trans (hs e),((hs d).trans (hs e)).trans (hs f)⟩
 simpa [hde,hdf,hdg,hef,heg,hfg] using Finset.card_le_card hsub
private def ContactEulerInput:Prop:=
 ∀ (C:Finset P2)
   (hsep:∀ p∈C,∀ q∈C,p≠q→1≤ dist p q),
   2≤ C.card→GraphConnected C (contactDarts C)→
   let M:=(contactDarts_nonCrossing hsep).toCombMap
   2*C.card+2*orbitCount M.phi=(contactDarts C).card+4
end H1Planar
namespace H1Planar
private lemma formPerm_map_apply {α β:Type*} [DecidableEq α] [DecidableEq β]
   {f:α→β} (hf:Function.Injective f) {l:List α} (hl:l.Nodup)
   {x:α} (hx:x∈l):
   (l.map f).formPerm (f x)= f (l.formPerm x):=by
 obtain ⟨i,hi,rfl⟩:=List.getElem_of_mem hx
 have hm:=hl.map hf
 have hi':i < (l.map f).length:=by simpa using hi
 rw [← List.getElem_map (h:=hi'),List.formPerm_apply_getElem _ hm,
   List.formPerm_apply_getElem _ hl]
 simp
private lemma formPerm_filter_ne {α:Type*} [DecidableEq α] (l:List α)
   (hl:l.Nodup) {d a:α} (ha:a≠d):
   (l.filter fun x => decide (x≠d)).formPerm a=
     if l.formPerm a= d then l.formPerm d else l.formPerm a:=by
 by_cases hd:d∈l
 · obtain ⟨u,v,rfl⟩:=List.append_of_mem hd
   have hu:d∉u:=by
     exact fun h => (List.nodup_append.mp hl).2.2 _ h _ (by simp) rfl
   have hv:d∉v:=(List.nodup_append.mp hl).2.1.notMem
   have hfilter:((u ++ d :: v).filter fun x => decide (x≠d))= u ++ v:=by
     simp only [List.filter_append,List.filter_cons,ne_eq,not_true_eq_false,decide_false,
       Bool.false_eq_true,↓reduceIte]
     rw [List.filter_eq_self.mpr,List.filter_eq_self.mpr]
     · intro x hx; exact decide_eq_true (fun h => hv (h ▸ hx))
     · intro x hx; exact decide_eq_true (fun h => hu (h ▸ hx))
   have hr:(d :: (v ++ u)).formPerm=(u ++ d :: v).formPerm:=by
     change ((d :: v) ++ u).formPerm=_
     rw [← List.rotate_append_length_eq u (d :: v),List.formPerm_rotate _ hl]
   have hn:(u ++ v).Nodup:=by
     rw [← hfilter]
     exact hl.filter _
   have hr':(v ++ u).formPerm=(u ++ v).formPerm:=by
     rw [← List.rotate_append_length_eq u v,List.formPerm_rotate _ hn]
   rw [hfilter,← hr,← hr']
   have hdu:d∉v ++ u:=by simp [hv,hu]
   generalize htail:v ++ u= w at hdu ⊢
   cases w with
   | nil => simp [ha]
   | cons b w =>
     have hna:(b :: w).formPerm a≠d:=by
       intro h
       have hmem:a∈b :: w:=
         List.mem_of_formPerm_apply_ne (h.trans_ne ha.symm)
       exact hdu (h ▸ List.formPerm_apply_mem_of_mem hmem)
     rw [List.formPerm_cons_cons]
     simp only [Equiv.Perm.mul_apply,List.formPerm_apply_of_notMem hdu,Equiv.swap_apply_left]
     by_cases h:(b :: w).formPerm a= b
     · simp [h]
     · simp [Equiv.swap_apply_of_ne_of_ne hna h,hna]
 · have hf:(l.filter fun x => decide (x≠d))= l:=
     List.filter_eq_self.mpr fun x hx => decide_eq_true (fun h => hd (h ▸ hx))
   rw [hf]
   have hn:l.formPerm a≠d:=by
     intro h
     exact hd (h ▸ List.formPerm_apply_mem_of_mem
       (List.mem_of_formPerm_apply_ne (h.trans_ne ha.symm)))
   simp [hn]
private noncomputable def rawStar (E:Finset (P2×P2)) (p:P2):List (P2×P2):=
 (angularStar E p).map Subtype.val
private lemma mem_rawStar {E:Finset (P2×P2)} {p:P2} {z:P2×P2}:
   z∈rawStar E p↔z∈E∧z.1= p:=by
 simp only [rawStar,List.mem_map,mem_angularStar]
 exact ⟨fun ⟨d,h,hd⟩ => hd ▸ ⟨d.2,h⟩,fun ⟨hz,hp⟩ => ⟨⟨z,hz⟩,hp,rfl⟩⟩
private lemma rawStar_strict {V:Finset P2} {E:Finset (P2×P2)}
   (h:NonCrossing V E) (p:P2):
   (rawStar E p).Pairwise (fun a b => dartArg a < dartArg b):=by
 have hn:=(angularStar_nodup E p).map Subtype.val_injective
 have hs:(rawStar E p).Pairwise (fun a b => dartArg a≤ dartArg b):=
   List.pairwise_map.mpr (angularStar_sorted E p)
 apply (hs.and hn).imp_of_mem
 intro a b ha hb ⟨hle,hne⟩
 apply lt_of_le_of_ne hle
 intro he
 obtain ⟨haE,haP⟩:=mem_rawStar.mp ha
 obtain ⟨hbE,hbP⟩:=mem_rawStar.mp hb
 apply hne
 rcases a with ⟨a,x⟩
 rcases b with ⟨b,y⟩
 change a= p at haP
 change b= p at hbP
 subst a b
 exact congrArg (Prod.mk p) (h.dartArg_inj haE hbE he)
private lemma rawStar_of_subset {V:Finset P2} {E F:Finset (P2×P2)}
   (hE:NonCrossing V E) (hF:NonCrossing V F) (hFE:F⊆E) (p:P2):
   rawStar F p=(rawStar E p).filter (fun z => decide (z∈F)):=by
 let r:=fun a b:P2×P2 => dartArg a < dartArg b
 let:Std.Irrefl r:=⟨fun _ => lt_irrefl _⟩
 apply List.Pairwise.eq_of_mem_iff (r:=r) (rawStar_strict hF p)
   ((rawStar_strict hE p).filter _)
 intro z
 simp only [mem_rawStar,List.mem_filter,decide_eq_true_eq]
 exact ⟨fun ⟨hz,hp⟩ => ⟨⟨hFE hz,hp⟩,hz⟩,fun ⟨⟨_,hp⟩,hz⟩ => ⟨hz,hp⟩⟩
private lemma sigma_val {V:Finset P2} {E:Finset (P2×P2)}
   (hE:NonCrossing V E) (d:{z // z∈E}):
   (hE.toCombMap.sigma d).1=(rawStar E d.1.1).formPerm d.1:=by
 exact (formPerm_map_apply Subtype.val_injective (angularStar_nodup E d.1.1)
   (mem_angularStar.mpr rfl:d∈angularStar E d.1.1)).symm
private lemma NonCrossing.erase_pair {V:Finset P2} {E:Finset (P2×P2)}
   (hE:NonCrossing V E) (d:P2×P2):
   NonCrossing V ((E.erase d).erase (d.2,d.1)):=by
 let F:=(E.erase d).erase (d.2,d.1)
 have hFE:F⊆E:=(Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
 refine ⟨fun z hz => hE.mem_V z (hFE hz),?_,
   fun z hz => hE.vertex_clear z (hFE hz),
   fun z hz w hw => hE.edge_clear z (hFE hz) w (hFE hw)⟩
 intro z hz
 have hn:=Finset.mem_erase.mp hz
 have hn':=Finset.mem_erase.mp hn.2
 exact Finset.mem_erase.mpr ⟨fun h => hn'.1 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)),
   Finset.mem_erase.mpr ⟨fun h => hn.1 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)),
     hE.symm z (hFE hz)⟩⟩
private lemma rawStar_erase_skip {V:Finset P2} {E:Finset (P2×P2)}
   (hE:NonCrossing V E) (d:P2×P2) (hd:d∈E)
   {a:P2×P2} (ha:a∈(E.erase d).erase (d.2,d.1)):
   (rawStar ((E.erase d).erase (d.2,d.1)) a.1).formPerm a=
     if (rawStar E a.1).formPerm a= d then (rawStar E d.1).formPerm d
     else if (rawStar E a.1).formPerm a=(d.2,d.1) then
       (rawStar E d.2).formPerm (d.2,d.1) else (rawStar E a.1).formPerm a:=by
 let r:=(d.2,d.1)
 let F:=(E.erase d).erase r
 let l:=rawStar E a.1
 have hFE:F⊆E:=(Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
 have hn:l.Nodup:=(angularStar_nodup E a.1).map Subtype.val_injective
 have hm:l.formPerm a∈l:=List.formPerm_apply_mem_of_mem (mem_rawStar.mpr ⟨hFE ha,rfl⟩)
 have hp:=(mem_rawStar.mp hm).2
 have hne:=(hE.mem_V d hd).2.2
 have ha₁:a≠d:=(Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
 have ha₂:a≠r:=(Finset.mem_erase.mp ha).1
 change (rawStar F a.1).formPerm a= if l.formPerm a= d then
   (rawStar E d.1).formPerm d else if l.formPerm a= r then
     (rawStar E d.2).formPerm r else l.formPerm a
 rw [rawStar_of_subset hE (hE.erase_pair d) hFE]
 by_cases h₁:a.1= d.1
 · have hr:r∉l:=fun h => hne (h₁.symm.trans (mem_rawStar.mp h).2.symm)
   have hf:(l.filter fun z => decide (z∈F))= l.filter (fun z => decide (z≠d)):=by
     apply List.filter_congr
     intro z hz
     have he:=(mem_rawStar.mp hz).1
     have hn':z≠r:=fun h => hr (h ▸ hz)
     simp [F,he,hn']
   rw [hf,formPerm_filter_ne l hn ha₁,← h₁]
   by_cases h:l.formPerm a= d
   · simp [h,l]
   · simp [h,show l.formPerm a≠r from fun e => hr (e ▸ hm)]
 · have hd':d∉l:=fun h => h₁ (mem_rawStar.mp h).2.symm
   rw [if_neg (show l.formPerm a≠d from fun e => hd' (e ▸ hm))]
   have hf:(l.filter fun z => decide (z∈F))= l.filter (fun z => decide (z≠r)):=by
     apply List.filter_congr
     intro z hz
     have he:=(mem_rawStar.mp hz).1
     have hn':z≠d:=fun h => hd' (h ▸ hz)
     simp [F,he,hn']
   rw [hf,formPerm_filter_ne l hn ha₂]
   split_ifs with h
   · have h₂:a.1= d.2:=hp.symm.trans (congrArg Prod.fst h)
     simp only [l,h₂]
   · rfl
lemma NonCrossing.erase_pair_sigma {V:Finset P2} {E:Finset (P2×P2)}
   (hE:NonCrossing V E) (d:{z // z∈E}):
   let M:=hE.toCombMap
   let r:=M.alpha d
   let F:=(E.erase d.1).erase r.1
   ∀ a:{z // z∈F},
     let aE:{z // z∈E}:=⟨a.1,Finset.mem_of_mem_erase (Finset.mem_of_mem_erase a.2)⟩
     ((hE.erase_pair d.1).toCombMap.sigma a).1=
       if M.sigma aE= d then (M.sigma d).1
       else if M.sigma aE= r then (M.sigma r).1 else (M.sigma aE).1:=by
 intro M r F a aE
 have hd:M.sigma aE= d↔(M.sigma aE).1= d.1:=Subtype.ext_iff
 have hr:M.sigma aE= r↔(M.sigma aE).1= r.1:=Subtype.ext_iff
 rw [if_congr hd rfl (if_congr hr rfl rfl)]
 rw [@sigma_val V ((E.erase d.1).erase (d.1.2,d.1.1)) (hE.erase_pair d.1) a]
 simpa only [M,r,aE,CombMap.alpha,Equiv.coe_fn_mk,sigma_val] using
   rawStar_erase_skip hE d.1 d.2 a.2
private lemma CombMap.orbit_cover_of_erase {V:Finset P2} {T:Finset (P2×P2)}
   (M:CombMap V T) (d:{z // z∈T})
   (hsep:¬ M.phi.SameCycle d (M.alpha d))
   (M':CombMap V ((T.erase d.1).erase (M.alpha d).1))
   (hsc:∀ a b:{z // z∈(T.erase d.1).erase (M.alpha d).1},
     let aT:{z // z∈T}:=⟨a.1,Finset.mem_of_mem_erase (Finset.mem_of_mem_erase a.2)⟩
     let bT:{z // z∈T}:=⟨b.1,Finset.mem_of_mem_erase (Finset.mem_of_mem_erase b.2)⟩
     M.phi.SameCycle aT bT→M'.phi.SameCycle a b)
   (O:Finset {z // z∈T}) (hO:O∈orbitsOf M.phi):
   ∃ O'∈orbitsOf M'.phi,∀ a∈O,∃ b∈O',b.1.1= a.1.1:=by
 let r:=M.alpha d
 let F:=(T.erase d.1).erase r.1
 let lift (a:{z // z∈F}):{z // z∈T}:=
   ⟨a.1,Finset.mem_of_mem_erase (Finset.mem_of_mem_erase a.2)⟩
 have hm (u:{z // z∈T}) (hu:u≠d) (hu':u≠r):u.1∈F:=
   Finset.mem_erase.mpr ⟨fun h => hu' (Subtype.ext h),
     Finset.mem_erase.mpr ⟨fun h => hu (Subtype.ext h),u.2⟩⟩
 have hforward (u:{z // z∈T}):M.phi.SameCycle u (M.phi u):=
   ⟨1,by simp⟩
 have hlift (u:{z // z∈T}):∃ a:{z // z∈F},
     M.phi.SameCycle u (lift a)∧(a.1.1= u.1.1∨a.1.2= u.1.1):=by
   by_cases h:u= d∨u= r
   · let v:=M.phi.symm u
     have hv:M.phi v= u:=M.phi.apply_symm_apply u
     have hvsc:M.phi.SameCycle u v:=hv ▸ (hforward v).symm
     have hvu:v≠u:=fun h => M.phi_ne_self u (h ▸ hv)
     have hd':v≠d:=by
       intro h'
       rcases h with h | h
       · exact hvu (h'.trans h.symm)
       · apply hsep
         change M.phi.SameCycle d r
         rw [← h',← h]
         exact hvsc.symm
     have hr':v≠r:=by
       intro h'
       rcases h with h | h
       · apply hsep
         change M.phi.SameCycle d r
         rw [← h',← h]
         exact hvsc
       · exact hvu (h'.trans h.symm)
     refine ⟨⟨v.1,hm v hd' hr'⟩,hvsc,Or.inr ?_⟩
     have hf:(M.phi v).1.1= v.1.2:=M.sigma_fst (M.alpha v)
     rw [hv] at hf
     exact hf.symm
   · exact ⟨⟨u.1,hm u (fun h' => h (Or.inl h')) (fun h' => h (Or.inr h'))⟩,
       Equiv.Perm.SameCycle.rfl,Or.inl rfl⟩
 obtain ⟨a,rfl⟩:=(mem_orbitsOf_iff M.phi).mp hO
 obtain ⟨e,he,_⟩:=hlift a
 refine ⟨orbitOf M'.phi e,(mem_orbitsOf_iff M'.phi).mpr ⟨e,rfl⟩,?_⟩
 intro u hu
 obtain ⟨v,hv,hvsrc⟩:=hlift u
 have huv:=((mem_orbitOf_iff M.phi).mp hu).trans hv
 have he':M'.phi.SameCycle e v:=hsc e v (he.symm.trans huv)
 rcases hvsrc with h | h
 · exact ⟨v,(mem_orbitOf_iff M'.phi).mpr he',h⟩
 · exact ⟨M'.phi v,(mem_orbitOf_iff M'.phi).mpr he'.apply_right,
     (M'.sigma_fst (M'.alpha v)).trans h⟩
private theorem NonCrossing.restrict_euler_eq_and_orbit_cover {V:Finset P2} {G T:Finset (P2×P2)}
   (hG:NonCrossing V G) (hT:NonCrossing V T) (hGT:G⊆T)
   (hV:2≤ V.card) (hc:GraphConnected V G)
   (he:2*V.card+2*orbitCount hT.toCombMap.phi= T.card+4):
   (2*V.card+2*orbitCount hG.toCombMap.phi= G.card+4)∧
   (∀ O∈orbitsOf hT.toCombMap.phi,∃ O'∈orbitsOf hG.toCombMap.phi,
     ∀ a∈O,∃ b∈O',b.1.1= a.1.1):=by
 classical
 revert hT hGT he
 refine Finset.strongInductionOn T ?_
 intro T ih hT hGT he
 by_cases hTG:T⊆G
 · obtain rfl:=Finset.Subset.antisymm hTG hGT
   exact ⟨he,fun O hO => ⟨O,hO,fun a ha => ⟨a,ha,rfl⟩⟩⟩
 · obtain ⟨z,hz,hzG⟩:=Finset.not_subset.mp hTG
   let d:{z // z∈T}:=⟨z,hz⟩
   let M:=hT.toCombMap
   let r:=M.alpha d
   let F:=(T.erase d.1).erase r.1
   have hrG:r.1∉G:=fun h => hzG (hG.symm _ h)
   have hGF:G⊆F:=by
     intro a ha
     exact Finset.mem_erase.mpr ⟨fun h => hrG (h ▸ ha),
       Finset.mem_erase.mpr ⟨fun h => hzG (show d.1∈G from h ▸ ha),hGT ha⟩⟩
   have hdeg (a:{z // z∈T}) (ha:a.1∉G):M.sigma a≠a:=by
     intro hfix
     have hmem:=M.mem_V a.1 a.2
     rcases Relation.ReflTransGen.cases_head (hc a.1.1 hmem.1 a.1.2 hmem.2.1) with
       h | ⟨w,hw,_⟩
     · exact hmem.2.2 h
     · let e:{z // z∈T}:=⟨(a.1.1,w),hGT hw⟩
       have hae:a= e:=(M.sigma_trans a e rfl).eq_of_left hfix
       exact ha (congrArg Subtype.val hae ▸ hw)
   have hcF:GraphConnected V F:=fun u hu v hv =>
     Relation.ReflTransGen.mono (fun _ _ h => hGF h) u v (hc u hu v hv)
   obtain ⟨M',he',hsep,hs,hsc⟩:=
     M.deleteEdge_preserves_euler_eq d hV (hdeg d hzG) (hdeg r hrG) he hcF
   let hF:=hT.erase_pair z
   have hs':M'.sigma= hF.toCombMap.sigma:=by
     apply Equiv.ext
     intro a
     exact Subtype.ext ((hs a).trans (hT.erase_pair_sigma d a).symm)
   have hp:M'.phi= hF.toCombMap.phi:=by
     rw [CombMap.phi,CombMap.phi,hs']
     rfl
   rw [hp] at he'
   have hFT:F⊂T:=
     ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)).ssubset_of_ne
       (fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (h.symm ▸ hz))).1 rfl)
   obtain ⟨heG,hcover⟩:=ih F hFT hF hGF he'
   refine ⟨heG,?_⟩
   intro O hO
   obtain ⟨O₁,hO₁,h₁⟩:=M.orbit_cover_of_erase d hsep M' hsc O hO
   rw [hp] at hO₁
   obtain ⟨O₂,hO₂,h₂⟩:=hcover O₁ hO₁
   refine ⟨O₂,hO₂,?_⟩
   intro a ha
   obtain ⟨b,hb,hb'⟩:=h₁ a ha
   obtain ⟨c,hc,hc'⟩:=h₂ b hb
   exact ⟨c,hc,hc'.trans hb'⟩
theorem NonCrossing.restrict_euler_eq {V:Finset P2} {G T:Finset (P2×P2)}
   (hG:NonCrossing V G) (hT:NonCrossing V T) (hGT:G⊆T)
   (hV:2≤ V.card) (hc:GraphConnected V G)
   (he:2*V.card+2*orbitCount hT.toCombMap.phi= T.card+4):
   2*V.card+2*orbitCount hG.toCombMap.phi= G.card+4:=
 (hG.restrict_euler_eq_and_orbit_cover hT hGT hV hc he).1
lemma NonCrossing.mem_of_visible {V:Finset P2} {T:Finset (P2×P2)}
   (hT:NonCrossing V T)
   (hmax:∀ T',NonCrossing V T'→T⊆T'→T'= T)
   {a b:P2} (ha:a∈V) (hb:b∈V) (hab:a≠b)
   (hvertices:∀ p∈V,p∉openSegment ℝ a b)
   (hedges:∀ z∈T,Disjoint (openSegment ℝ a b) (openSegment ℝ z.1 z.2)):
   (a,b)∈T:=by
 let d:=(a,b)
 let r:=(b,a)
 let T':=insert d (insert r T)
 have hsub:T⊆T':=fun z hz => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
 have hcases {z:P2×P2} (hz:z∈T'):z= d∨z= r∨z∈T:=by
   simpa only [T',Finset.mem_insert] using hz
 have hT':NonCrossing V T':=by
   refine ⟨?_,?_,?_,?_⟩
   · intro z hz
     rcases hcases hz with rfl | rfl | hz
     · exact ⟨ha,hb,hab⟩
     · exact ⟨hb,ha,hab.symm⟩
     · exact hT.mem_V _ hz
   · intro z hz
     rcases hcases hz with rfl | rfl | hz
     · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
     · exact Finset.mem_insert_self _ _
     · exact hsub (hT.symm _ hz)
   · intro z hz p hp
     rcases hcases hz with rfl | rfl | hz
     · exact hvertices p hp
     · simpa only [r,openSegment_symm ℝ b a] using hvertices p hp
     · exact hT.vertex_clear _ hz p hp
   · intro z hz w hw hne hrev
     rcases hcases hz with rfl | rfl | hz <;> rcases hcases hw with rfl | rfl | hw
     · exact (hne rfl).elim
     · exact (hrev rfl).elim
     · exact hedges _ hw
     · exact (hrev rfl).elim
     · exact (hne rfl).elim
     · simpa only [r,openSegment_symm ℝ b a] using hedges _ hw
     · exact (hedges _ hz).symm
     · simpa only [r,openSegment_symm ℝ b a] using (hedges _ hz).symm
     · exact hT.edge_clear _ hz _ hw hne hrev
 exact hmax T' hT' hsub ▸ Finset.mem_insert_self d (insert r T)
private lemma dartArg_reverse {a b:P2} (hab:a≠b):
   dartArg (b,a)= dartArg (a,b)+π - 2*π*(if 0 < dartArg (a,b) then 1 else 0):=by
 let z:=asComplex (b - a)
 have hz:z≠0:=asComplex_ne_zero (sub_ne_zero.mpr hab.symm)
 have he:asComplex (a - b)= -z:=by
   have hv:a - b= -(b - a):=by abel
   rw [hv]
   rfl
 change (asComplex (a - b)).arg= z.arg+π -
   2*π*(if 0 < z.arg then 1 else 0)
 rw [he]
 have hpos:0 < z.im→0 < z.arg:=fun hi =>
   lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hi.le)
     (fun h => hi.ne' (Complex.arg_eq_zero_iff.mp h.symm).2)
 rcases lt_trichotomy z.im 0 with hi | hi | hi
 · rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg hi,
     if_neg (Complex.arg_neg_iff.mpr hi).not_gt]
   ring
 · have hreal:z=(z.re:ℂ):=Complex.ext (by simp) (by simpa using hi)
   rcases lt_trichotomy z.re 0 with hr | hr | hr
   · rw [Complex.arg_neg_eq_arg_sub_pi_iff.mpr (Or.inr ⟨hi,hr⟩),
       if_pos ((Complex.arg_eq_pi_iff.mpr ⟨hr,hi⟩).symm ▸ pi_pos)]
     ring
   · exact (hz (by rw [hreal,hr]; simp)).elim
   · rw [Complex.arg_neg_eq_arg_add_pi_iff.mpr (Or.inr ⟨hi,hr⟩),
       if_neg (by rw [Complex.arg_eq_zero_iff.mpr ⟨hr.le,hi⟩]; exact lt_irrefl _)]
     ring
 · rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos hi,if_pos (hpos hi)]
   ring
private lemma NonCrossing.arg_alpha {V:Finset P2} {E:Finset (P2×P2)}
   (hE:NonCrossing V E) (d:{z // z∈E}):
   dartArg (hE.toCombMap.alpha d).1=
     dartArg d.1+π - 2*π*(if 0 < dartArg d.1 then 1 else 0):=
 dartArg_reverse (hE.mem_V _ d.2).2.2
private lemma rawStar_wrap_iff {V:Finset P2} {E:Finset (P2×P2)}
   (hE:NonCrossing V E) {p:P2} {d:P2×P2} (hd:d∈rawStar E p):
   dartArg ((rawStar E p).formPerm d)≤ dartArg d ↔
     d=(rawStar E p).getLast (List.ne_nil_of_mem hd):=by
 let l:=rawStar E p
 have hn:l.Nodup:=(angularStar_nodup E p).map Subtype.val_injective
 have hs:∀ (i j:ℕ) (hi:i < l.length) (hj:j < l.length),
     i < j→dartArg l[i] < dartArg l[j]:=
   List.pairwise_iff_getElem.mp (rawStar_strict hE p)
 obtain ⟨i,hi,he⟩:=List.getElem_of_mem hd
 change i < l.length at hi
 change l[i]= d at he
 have hl:l≠[]:=List.ne_nil_of_mem hd
 change dartArg (l.formPerm d)≤ dartArg d↔d= l.getLast hl
 rw [← he,List.formPerm_apply_getElem _ hn]
 by_cases h:i+1 < l.length
 · simp only [Nat.mod_eq_of_lt h,List.getLast_eq_getElem]
   refine iff_of_false (not_le.mpr (hs _ _ hi h (by omega))) ?_
   intro heq
   have hh:=hs i (l.length - 1) hi (by omega) (by omega)
   rw [heq] at hh
   exact (lt_irrefl _ hh)
 · have hlen:i+1= l.length:=by omega
   have hlast:l.getLast hl= l[i]:=by
     simp only [List.getLast_eq_getElem]
     congr 1
     omega
   simp only [hlast,hlen,Nat.mod_self,iff_true]
   by_cases hzero:i=0
   · subst i
     exact le_rfl
   · exact (hs 0 i (by omega) hi (by omega)).le
lemma NonCrossing.card_angular_wraps {V:Finset P2} {E:Finset (P2×P2)}
   (hE:NonCrossing V E) (hV:2≤ V.card) (hc:GraphConnected V E):
   (Finset.univ.filter fun d:{z // z∈E} =>
     dartArg (hE.toCombMap.sigma d).1≤ dartArg d.1).card= V.card:=by
 classical
 apply Finset.card_bij (fun d _ => d.1.1)
 · intro d _
   exact (hE.mem_V _ d.2).1
 · intro d hd e he hp
   apply Subtype.ext
   have hd':d.1∈rawStar E d.1.1:=mem_rawStar.mpr ⟨d.2,rfl⟩
   have he':e.1∈rawStar E d.1.1:=mem_rawStar.mpr ⟨e.2,hp.symm⟩
   have hda:=(Finset.mem_filter.mp hd).2
   have hea:=(Finset.mem_filter.mp he).2
   rw [sigma_val] at hda hea
   rw [← hp] at hea
   exact ((rawStar_wrap_iff hE hd').mp hda).trans ((rawStar_wrap_iff hE he').mp hea).symm
 · intro p hp
   have hne:(V.erase p).Nonempty:=Finset.card_pos.mp (by
     have hh:=Finset.card_erase_add_one hp
     omega)
   obtain ⟨q,hq⟩:=hne
   obtain ⟨hqp,hqV⟩:=Finset.mem_erase.mp hq
   have hstar:rawStar E p≠[]:=by
     rcases Relation.ReflTransGen.cases_head (hc p hp q hqV) with h | ⟨a,ha,_⟩
     · exact (hqp h.symm).elim
     · exact List.ne_nil_of_mem (mem_rawStar.mpr ⟨ha,rfl⟩)
   let z:=(rawStar E p).getLast hstar
   have hz:z∈rawStar E p:=List.getLast_mem hstar
   obtain ⟨hzE,hzp⟩:=mem_rawStar.mp hz
   refine ⟨⟨z,hzE⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hzp⟩
   rw [sigma_val]
   change dartArg ((rawStar E z.1).formPerm z)≤ dartArg z
   rw [hzp]
   exact (rawStar_wrap_iff hE hz).mpr rfl
private noncomputable def CombMap.cornerIndex {V:Finset P2} {E:Finset (P2×P2)}
   (M:CombMap V E) (d:{z // z∈E}):ℤ:=
 (if dartArg (M.phi d).1≤ dartArg (M.alpha d).1 then 1 else 0) +
   (if 0 < dartArg d.1 then 1 else 0) - 1
private noncomputable def CombMap.faceTurn {V:Finset P2} {E:Finset (P2×P2)}
   (M:CombMap V E) (O:Finset {z // z∈E}):ℤ:=
 ∑ d∈O,M.cornerIndex d
private lemma sum_orbits {α:Type*} [Fintype α] (φ:Equiv.Perm α) (f:α→ℤ):
   ∑ O∈orbitsOf φ,∑ d∈O,f d=∑ d,f d:=by
 classical
 have hc:(orbitsOf φ).biUnion id=(Finset.univ:Finset α):=by
   ext x
   simp only [Finset.mem_biUnion,id_eq,Finset.mem_univ,iff_true]
   exact ⟨orbitOf φ x,(mem_orbitsOf_iff φ).mpr ⟨x,rfl⟩,
     (mem_orbitOf_iff φ).mpr Equiv.Perm.SameCycle.rfl⟩
 have hd:(↑(orbitsOf φ):Set (Finset α)).PairwiseDisjoint id:=by
   intro A hA B hB hne
   obtain ⟨a,rfl⟩:=(mem_orbitsOf_iff φ).mp hA
   obtain ⟨b,rfl⟩:=(mem_orbitsOf_iff φ).mp hB
   refine Finset.disjoint_left.mpr fun x ha hb => hne ?_
   exact (orbitOf_eq_iff φ).mpr (((mem_orbitOf_iff φ).mp ha).trans
     ((mem_orbitOf_iff φ).mp hb).symm)
 simpa only [hc,id_eq] using (Finset.sum_biUnion (f:=f) hd).symm
lemma NonCrossing.sum_faceTurn {V:Finset P2} {E:Finset (P2×P2)}
   (hE:NonCrossing V E) (hV:2≤ V.card) (hc:GraphConnected V E):
   let M:=hE.toCombMap
   2*(∑ O∈orbitsOf M.phi,M.faceTurn O)=2*(V.card:ℤ) - E.card:=by
 classical
 intro M
 let W (d:{z // z∈E}):ℤ:=if dartArg (M.sigma d).1≤ dartArg d.1 then 1 else 0
 let P (d:{z // z∈E}):ℤ:=if 0 < dartArg d.1 then 1 else 0
 have hW:∑ d,W d= V.card:=by
   simpa only [W,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one] using
     (congrArg (fun n:ℕ => (n:ℤ)) (hE.card_angular_wraps hV hc))
 have hP (d:{z // z∈E}):P d+P (M.alpha d)=1:=by
   have ha:=hE.arg_alpha d
   have hlo:=Complex.neg_pi_lt_arg (asComplex (d.1.2 - d.1.1))
   have hhi:=Complex.arg_le_pi (asComplex (d.1.2 - d.1.1))
   change -π < dartArg d.1 at hlo
   change dartArg d.1≤π at hhi
   by_cases h:0 < dartArg d.1
   · simp only [if_pos h] at ha
     have hh:¬ 0 < dartArg (M.alpha d).1:=by change ¬ 0 < dartArg (hE.toCombMap.alpha d).1; linarith
     simp [P,h,hh]
   · simp only [if_neg h] at ha
     have hh:0 < dartArg (M.alpha d).1:=by change 0 < dartArg (hE.toCombMap.alpha d).1; linarith
     simp [P,h,hh]
 have h₂P:2*∑ d,P d=(E.card:ℤ):=by
   have hsum:∑ d,(P d+P (M.alpha d))=∑ _:{z // z∈E},(1:ℤ):=
     Finset.sum_congr rfl fun d _ => hP d
   rw [Finset.sum_add_distrib,Equiv.sum_comp M.alpha P] at hsum
   simpa [two_mul] using hsum
 change 2*(∑ O∈orbitsOf M.phi,∑ d∈O,M.cornerIndex d)=_
 rw [sum_orbits]
 change 2*(∑ d,(W (M.alpha d)+P d - 1))=_
 rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Equiv.sum_comp M.alpha W,hW]
 simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ,Fintype.card_coe]
 omega
private lemma NonCrossing.corner_pos {V:Finset P2} {E:Finset (P2×P2)}
   (hE:NonCrossing V E) (d:{z // z∈E}):
   let M:=hE.toCombMap
   0 < (π+2*π*(M.cornerIndex d:ℝ)) +
     (dartArg (M.phi d).1 - dartArg d.1):=by
 intro M
 have ha:=hE.arg_alpha d
 change dartArg (M.alpha d).1=_ at ha
 have hl:=Complex.neg_pi_lt_arg (asComplex ((M.phi d).1.2 - (M.phi d).1.1))
 have hu:=Complex.arg_le_pi (asComplex ((M.alpha d).1.2 - (M.alpha d).1.1))
 change -π < dartArg (M.phi d).1 at hl
 change dartArg (M.alpha d).1≤π at hu
 unfold CombMap.cornerIndex
 by_cases hw:dartArg (M.phi d).1≤ dartArg (M.alpha d).1 <;>
   by_cases hp:0 < dartArg d.1 <;>
   simp only [hw,hp,↓reduceIte,Int.reduceAdd,Int.reduceSub,Int.cast_zero,Int.cast_one,
     Int.cast_neg,mul_zero,mul_one] at ha ⊢ <;> linarith
private noncomputable def CombMap.cornerExcess {V:Finset P2} {E:Finset (P2×P2)}
   (M:CombMap V E) (d:{z // z∈E}):ℝ:=
 2*π*(M.cornerIndex d:ℝ)+(dartArg (M.phi d).1 - dartArg d.1)
private lemma CombMap.sum_cornerExcess {V:Finset P2} {E:Finset (P2×P2)}
   (M:CombMap V E) {O:Finset {z // z∈E}} (hO:O∈orbitsOf M.phi):
   ∑ d∈O,M.cornerExcess d=2*π*(M.faceTurn O:ℝ):=by
 obtain ⟨a,rfl⟩:=(mem_orbitsOf_iff M.phi).mp hO
 let O:=orbitOf M.phi a
 change ∑ d∈O,M.cornerExcess d=_
 let arg (d:{z // z∈E}):=dartArg d.1
 have harg:∑ d∈O,arg (M.phi d)=∑ d∈O,arg d:=by
   refine Finset.sum_equiv M.phi ?_ (fun _ _ => rfl)
   intro d
   have hs:M.phi.SameCycle d (M.phi d):=⟨1,by simp⟩
   change d∈orbitOf M.phi a↔M.phi d∈orbitOf M.phi a
   rw [mem_orbitOf_iff,mem_orbitOf_iff]
   exact ⟨fun h => h.trans hs,fun h => h.trans hs.symm⟩
 change (∑ d∈O,(2*π*(M.cornerIndex d:ℝ)+(arg (M.phi d) - arg d)))=_
 rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,harg,sub_self,
   add_zero,← Finset.mul_sum]
 simp [CombMap.faceTurn,O]
lemma CombMap.faceTurn_pos_of_cornerExcess {V:Finset P2} {E:Finset (P2×P2)}
   (M:CombMap V E) {O:Finset {z // z∈E}} (hO:O∈orbitsOf M.phi)
   (hn:∀ d∈O,0≤ M.cornerExcess d) (hp:∃ d∈O,0 < M.cornerExcess d):
   1≤ M.faceTurn O:=by
 have he:=Finset.sum_pos' hn hp
 rw [M.sum_cornerExcess hO] at he
 have ht:=pos_of_mul_pos_right he (show 0≤2*π by positivity)
 have ht':0 < M.faceTurn O:=by exact_mod_cast ht
 omega
private lemma NonCrossing.cornerExcess_eq_gap {V:Finset P2} {E:Finset (P2×P2)}
   (hE:NonCrossing V E) (d:{z // z∈E}):
   let M:=hE.toCombMap
   M.cornerExcess d=
     dartArg (M.phi d).1 - dartArg (M.alpha d).1 +
       (if dartArg (M.phi d).1≤ dartArg (M.alpha d).1 then 2*π else 0) - π:=by
 intro M
 have ha:=hE.arg_alpha d
 change dartArg (M.alpha d).1=_ at ha
 unfold CombMap.cornerExcess CombMap.cornerIndex
 by_cases hw:dartArg (M.phi d).1≤ dartArg (M.alpha d).1 <;>
   by_cases hp:0 < dartArg d.1 <;>
   simp only [hw,hp,↓reduceIte,Int.reduceAdd,Int.reduceSub,Int.cast_zero,Int.cast_one,
     Int.cast_neg,mul_zero,mul_one] at ha ⊢ <;> linarith
lemma NonCrossing.exists_pos_cornerExcess {V:Finset P2} {E:Finset (P2×P2)}
   (hE:NonCrossing V E) (hV:2≤ V.card) (hc:GraphConnected V E):
   ∃ d:{z // z∈E},0 < hE.toCombMap.cornerExcess d:=by
 obtain ⟨p₀,hp₀,hp₀min⟩:=
   Finset.exists_min_image V (fun p => p 1) (Finset.card_pos.mp (by omega))
 let bottom:=V.filter fun p => p 1= p₀ 1
 obtain ⟨p,hp,hpmin⟩:=Finset.exists_min_image bottom (fun p => p 0)
   ⟨p₀,Finset.mem_filter.mpr ⟨hp₀,rfl⟩⟩
 have hpV:=(Finset.mem_filter.mp hp).1
 have hpy:=(Finset.mem_filter.mp hp).2
 have harg (d:{z // z∈E}) (hd:d.1.1= p):
     0≤ dartArg d.1∧dartArg d.1 < π:=by
   have hq:=(hE.mem_V _ d.2).2.1
   let x:=asComplex (d.1.2 - d.1.1)
   have hxim:x.im= d.1.2 1 - p 1:=by
     change d.1.2 1 - d.1.1 1=_
     rw [hd]
   have hxre:x.re= d.1.2 0 - p 0:=by
     change d.1.2 0 - d.1.1 0=_
     rw [hd]
   change 0≤ x.arg∧x.arg < π
   refine ⟨Complex.arg_nonneg_iff.mpr (by rw [hxim,hpy]; exact sub_nonneg.mpr (hp₀min _ hq)),?_⟩
   apply Complex.arg_lt_pi_iff.mpr
   by_cases h:x.im=0
   · left
     rw [hxre]
     have hqbottom:d.1.2∈bottom:=by
       rw [hxim,sub_eq_zero] at h
       exact Finset.mem_filter.mpr ⟨hq,h.trans hpy⟩
     exact sub_nonneg.mpr (hpmin _ hqbottom)
   · exact Or.inr h
 have hstar:rawStar E p≠[]:=by
   have hne:(V.erase p).Nonempty:=Finset.card_pos.mp (by
     have hh:=Finset.card_erase_add_one hpV
     omega)
   obtain ⟨q,hq⟩:=hne
   obtain ⟨hqp,hqV⟩:=Finset.mem_erase.mp hq
   rcases Relation.ReflTransGen.cases_head (hc p hpV q hqV) with h | ⟨a,ha,_⟩
   · exact (hqp h.symm).elim
   · exact List.ne_nil_of_mem (mem_rawStar.mpr ⟨ha,rfl⟩)
 let z:=(rawStar E p).getLast hstar
 have hz:z∈rawStar E p:=List.getLast_mem hstar
 obtain ⟨hzE,hzp⟩:=mem_rawStar.mp hz
 let e:{z // z∈E}:=⟨z,hzE⟩
 let M:=hE.toCombMap
 let d:=M.alpha e
 have hr:M.alpha d= e:=rfl
 have hf:M.phi d= M.sigma e:=by
   change M.sigma (M.alpha d)= M.sigma e
   rw [hr]
 have hw:dartArg (M.sigma e).1≤ dartArg e.1:=by
   change dartArg (hE.toCombMap.sigma e).1≤_
   rw [sigma_val]
   change dartArg ((rawStar E z.1).formPerm z)≤ dartArg z
   rw [hzp]
   exact (rawStar_wrap_iff hE hz).mpr rfl
 refine ⟨d,?_⟩
 change 0 < M.cornerExcess d
 rw [hE.cornerExcess_eq_gap d,hf,hr,if_pos hw]
 have h₁:=(harg e hzp).2
 have h₂:=(harg (M.sigma e) ((M.sigma_fst e).trans hzp)).1
 linarith
private noncomputable def dartGap (a b:P2×P2):ℝ:=
 dartArg b - dartArg a+if dartArg b≤ dartArg a then 2*π else 0
lemma NonCrossing.sigma_minimizes_dartGap {V:Finset P2} {E:Finset (P2×P2)}
   (hE:NonCrossing V E) (d z:{z // z∈E}) (hz:z.1.1= d.1.1):
   dartGap d.1 (hE.toCombMap.sigma d).1≤ dartGap d.1 z.1:=by
 let l:=rawStar E d.1.1
 have hn:l.Nodup:=(angularStar_nodup E d.1.1).map Subtype.val_injective
 have hs:∀ (i j:ℕ) (hi:i < l.length) (hj:j < l.length),
     i < j→dartArg l[i] < dartArg l[j]:=
   List.pairwise_iff_getElem.mp (rawStar_strict hE d.1.1)
 have hd:d.1∈l:=mem_rawStar.mpr ⟨d.2,rfl⟩
 have hz':z.1∈l:=mem_rawStar.mpr ⟨z.2,hz⟩
 obtain ⟨i,hi,he⟩:=List.getElem_of_mem hd
 obtain ⟨j,hj,hzj⟩:=List.getElem_of_mem hz'
 rw [sigma_val]
 change dartGap d.1 (l.formPerm d.1)≤ dartGap d.1 z.1
 rw [← he,← hzj,List.formPerm_apply_getElem _ hn]
 by_cases hnxt:i+1 < l.length
 · have hlt:=hs i (i+1) hi hnxt (by omega)
   simp only [Nat.mod_eq_of_lt hnxt,dartGap,if_neg hlt.not_ge,add_zero]
   by_cases hjgt:i < j
   · have hlt':=hs i j hi hj hjgt
     rw [if_neg hlt'.not_ge,add_zero]
     by_cases h:i+1= j
     · subst j
       exact le_rfl
     · linarith [hs (i+1) j hnxt hj (by omega)]
   · have hle:dartArg l[j]≤ dartArg l[i]:=by
       rcases lt_or_eq_of_le (Nat.le_of_not_gt hjgt) with h | rfl
       · exact (hs j i hj hi h).le
       · exact le_rfl
     rw [if_pos hle]
     have hhi:=Complex.arg_le_pi (asComplex (l[i+1].2 - l[i+1].1))
     have hlo:=Complex.neg_pi_lt_arg (asComplex (l[j].2 - l[j].1))
     change dartArg l[i+1]≤π at hhi
     change -π < dartArg l[j] at hlo
     linarith
 · have hend:i+1= l.length:=by omega
   have hle (k:ℕ) (hk:k < l.length):dartArg l[k]≤ dartArg l[i]:=by
     rcases lt_or_eq_of_le (show k≤ i by omega) with h | rfl
     · exact (hs k i hk hi h).le
     · exact le_rfl
   simp only [hend,Nat.mod_self,dartGap,if_pos (hle 0 (by omega)),if_pos (hle j hj)]
   rcases Nat.eq_zero_or_pos j with rfl | hjpos
   · exact le_rfl
   · linarith [hs 0 j (by omega) hj hjpos]
private lemma dartGap_bounds (a b:P2×P2):0 < dartGap a b∧dartGap a b≤2*π:=by
 have ha:=Complex.neg_pi_lt_arg (asComplex (a.2 - a.1))
 have hb:=Complex.neg_pi_lt_arg (asComplex (b.2 - b.1))
 have hc:=Complex.arg_le_pi (asComplex (a.2 - a.1))
 have hd:=Complex.arg_le_pi (asComplex (b.2 - b.1))
 change -π < dartArg a at ha
 change -π < dartArg b at hb
 change dartArg a≤π at hc
 change dartArg b≤π at hd
 unfold dartGap
 split_ifs with h
 · exact ⟨by linarith,by linarith⟩
 · exact ⟨by linarith [lt_of_not_ge h],by linarith⟩
private lemma dartGap_add (a b c:P2×P2) (h:dartGap a b+dartGap b c≤2*π):
   dartGap a c= dartGap a b+dartGap b c:=by
 obtain ⟨ha,ha'⟩:=dartGap_bounds a c
 have hb:=(dartGap_bounds a b).1
 have hc:=(dartGap_bounds b c).1
 unfold dartGap at *
 split_ifs at*<;> linarith
private lemma dartGap_sub (a b c:P2×P2) (h:dartGap a b < dartGap a c):
   dartGap b c= dartGap a c - dartGap a b:=by
 have ha:=(dartGap_bounds a c).2
 have hb:=(dartGap_bounds a b).1
 have hc:=dartGap_bounds b c
 unfold dartGap at *
 split_ifs at*<;> linarith
private lemma dartArg_eq_of_gap_eq {a b c:P2×P2}
   (h:dartGap a b= dartGap a c):dartArg b= dartArg c:=by
 have hb₁:=Complex.neg_pi_lt_arg (asComplex (b.2 - b.1))
 have hc₁:=Complex.neg_pi_lt_arg (asComplex (c.2 - c.1))
 have hb₂:=Complex.arg_le_pi (asComplex (b.2 - b.1))
 have hc₂:=Complex.arg_le_pi (asComplex (c.2 - c.1))
 change -π < dartArg b at hb₁
 change -π < dartArg c at hc₁
 change dartArg b≤π at hb₂
 change dartArg c≤π at hc₂
 unfold dartGap at h
 split_ifs at h <;> linarith
private lemma dartGap_lt_pi_iff_det (a b:P2×P2) (ha:a.1≠a.2) (hb:b.1≠b.2):
   dartGap a b < π↔0 < det2 (a.2 - a.1) (b.2 - b.1):=by
 let x:=asComplex (a.2 - a.1)
 let y:=asComplex (b.2 - b.1)
 let θ:=dartGap a b
 have hx:x≠0:=asComplex_ne_zero (sub_ne_zero.mpr ha.symm)
 have hy:y≠0:=asComplex_ne_zero (sub_ne_zero.mpr hb.symm)
 have hθ:θ= y.arg - x.arg+(if y.arg≤ x.arg then 2*π else 0):=rfl
 obtain ⟨hθpos,hθle⟩:=dartGap_bounds a b
 have hsin:Real.sin θ= Real.sin (y.arg - x.arg):=by
   rw [hθ]
   split_ifs <;> simp only [Real.sin_add_two_pi,add_zero]
 have hdet:det2 (a.2 - a.1) (b.2 - b.1)=(‖x‖*‖y‖)*Real.sin θ:=by
   change x.re*y.im - x.im*y.re=_
   rw [hsin,Real.sin_sub,← Complex.norm_mul_cos_arg x,← Complex.norm_mul_sin_arg x,
     ← Complex.norm_mul_cos_arg y,← Complex.norm_mul_sin_arg y]
   ring
 have hnorm:=mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)
 rw [hdet]
 constructor
 · intro h
   exact mul_pos hnorm (Real.sin_pos_of_pos_of_lt_pi hθpos h)
 · intro h
   have hs:=pos_of_mul_pos_right h hnorm.le
   by_contra! hno
   have hnon:Real.sin (θ - 2*π)≤0:=
     Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
   rw [Real.sin_sub_two_pi] at hnon
   exact (not_lt_of_ge hnon) hs
private lemma NonCrossing.cornerExcess_neg_iff_det {V:Finset P2}
   {E:Finset (P2×P2)} (hE:NonCrossing V E) (d:{z // z∈E}):
   let M:=hE.toCombMap
   M.cornerExcess d < 0 ↔
     0 < det2 (d.1.1 - d.1.2) ((M.phi d).1.2 - d.1.2):=by
 intro M
 have he:=hE.cornerExcess_eq_gap d
 change M.cornerExcess d= dartGap (M.alpha d).1 (M.phi d).1 - π at he
 rw [he,sub_neg]
 have h:=dartGap_lt_pi_iff_det (M.alpha d).1 (M.phi d).1
   (M.mem_V _ (M.alpha d).2).2.2 (M.mem_V _ (M.phi d).2).2.2
 rw [M.phi_fst d] at h
 exact h
private lemma NonCrossing.triangle_corners_neg {V:Finset P2} {E:Finset (P2×P2)}
   (hE:NonCrossing V E) (hV:3≤ V.card) (hc:GraphConnected V E)
   {O:Finset {z // z∈E}} (hO:O∈orbitsOf hE.toCombMap.phi) (hcard:O.card=3)
   {d:{z // z∈E}} (hd:d∈O) (hneg:hE.toCombMap.cornerExcess d < 0):
   ∀ a∈O,hE.toCombMap.cornerExcess a < 0:=by
 let M:=hE.toCombMap
 obtain ⟨a,rfl⟩:=(mem_orbitsOf_iff M.phi).mp hO
 have heq:orbitOf M.phi a= orbitOf M.phi d:=
   (orbitOf_eq_iff M.phi).mpr ((mem_orbitOf_iff M.phi).mp hd)
 rw [heq] at hcard ⊢
 let e:=M.phi d
 let f:=M.phi e
 have hde:d≠e:=(M.phi_ne_self d).symm
 have hdf:d≠f:=(M.phi_two_ne hV hc d).symm
 have hef:e≠f:=(M.phi_ne_self e).symm
 have ho:orbitOf M.phi d={d,e,f}:=by
   have hs:({d,e,f}:Finset {z // z∈E})⊆orbitOf M.phi d:=by
     simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,
       mem_orbitOf_iff,e,f,Equiv.Perm.sameCycle_apply_right,Equiv.Perm.SameCycle.rfl,
       and_self]
   have hle:(orbitOf M.phi d).card≤({d,e,f}:Finset {z // z∈E}).card:=by
     rw [hcard]
     simp [hde,hdf,hef]
   exact ((Finset.eq_iff_card_le_of_subset hs).mp hle).symm
 have hfd:M.phi f= d:=by
   have hm:M.phi f∈orbitOf M.phi d:=by
     rw [mem_orbitOf_iff,Equiv.Perm.sameCycle_apply_right]
     exact Equiv.Perm.SameCycle.rfl.apply_right.apply_right
   rw [ho] at hm
   simp only [Finset.mem_insert,Finset.mem_singleton] at hm
   rcases hm with h | h | h
   · exact h
   · exact (hdf (M.phi.injective h).symm).elim
   · exact (M.phi_ne_self f h).elim
 have h₁:e.1.1= d.1.2:=M.phi_fst d
 have h₂:f.1.1= e.1.2:=M.phi_fst e
 have h₃:d.1.1= f.1.2:=hfd ▸ M.phi_fst f
 have hdpos:=(hE.cornerExcess_neg_iff_det d).mp hneg
 change 0 < det2 (d.1.1 - d.1.2) (e.1.2 - d.1.2) at hdpos
 rw [ho]
 intro z hz
 simp only [Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz with rfl | rfl | rfl
 · exact hneg
 · apply (hE.cornerExcess_neg_iff_det e).mpr
   change 0 < det2 (e.1.1 - e.1.2) (f.1.2 - e.1.2)
   rw [h₁,← h₃]
   convert hdpos using 1
   simp only [det2,PiLp.sub_apply]
   ring
 · apply (hE.cornerExcess_neg_iff_det f).mpr
   change 0 < det2 (f.1.1 - f.1.2) ((M.phi f).1.2 - f.1.2)
   rw [hfd,h₂,← h₃]
   convert hdpos using 1
   simp only [det2,PiLp.sub_apply]
   ring
lemma NonCrossing.faceTurn_ge_neg_one_of_card_le_three {V:Finset P2}
   {E:Finset (P2×P2)} (hE:NonCrossing V E)
   {O:Finset {z // z∈E}} (hO:O∈orbitsOf hE.toCombMap.phi) (hcard:O.card≤3):
   -1≤ hE.toCombMap.faceTurn O:=by
 let M:=hE.toCombMap
 have hne:O.Nonempty:=by
   obtain ⟨a,rfl⟩:=(mem_orbitsOf_iff M.phi).mp hO
   exact ⟨a,(mem_orbitOf_iff M.phi).mpr Equiv.Perm.SameCycle.rfl⟩
 have hpos:0 < ∑ d∈O,(π+M.cornerExcess d):=by
   refine Finset.sum_pos (fun d _ => ?_) hne
   have h:=hE.corner_pos d
   change 0 < (π+2*π*(M.cornerIndex d:ℝ)) +
     (dartArg (M.phi d).1 - dartArg d.1) at h
   simpa only [CombMap.cornerExcess,add_assoc] using h
 rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,M.sum_cornerExcess hO] at hpos
 change -1≤ M.faceTurn O
 by_contra! h
 have hn:(M.faceTurn O:ℝ)≤ -2:=by exact_mod_cast (show M.faceTurn O≤ -2 by omega)
 have hc:(O.card:ℝ)≤3:=by exact_mod_cast hcard
 have h₁:=mul_le_mul_of_nonneg_right hc pi_pos.le
 have h₂:=mul_le_mul_of_nonneg_left hn (show 0≤2*π by positivity)
 linarith [pi_pos]
theorem NonCrossing.euler_eq_of_faceTurn_bounds {V:Finset P2} {E:Finset (P2×P2)}
   (hE:NonCrossing V E) (hV:2≤ V.card) (hc:GraphConnected V E)
   (O:Finset {z // z∈E}) (hO:O∈orbitsOf hE.toCombMap.phi)
   (hout:1≤ hE.toCombMap.faceTurn O)
   (hin:∀ F∈(orbitsOf hE.toCombMap.phi).erase O,-1≤ hE.toCombMap.faceTurn F):
   2*V.card+2*orbitCount hE.toCombMap.phi= E.card+4:=by
 let M:=hE.toCombMap
 let Fs:=(orbitsOf M.phi).erase O
 change 1≤ M.faceTurn O at hout
 have hmin:-(Fs.card:ℤ)≤∑ F∈Fs,M.faceTurn F:=by
   simpa using Finset.sum_le_sum (s:=Fs) (f:=fun _ => (-1:ℤ)) hin
 have hs:(∑ F∈Fs,M.faceTurn F)+M.faceTurn O=∑ F∈orbitsOf M.phi,M.faceTurn F:=
   Finset.sum_erase_add _ _ hO
 have hcard:Fs.card+1= orbitCount M.phi:=by
   rw [orbitCount_eq_card_orbitsOf]
   exact Finset.card_erase_add_one hO
 have hi:(Fs.card:ℤ)+1= orbitCount M.phi:=by exact_mod_cast hcard
 have he:2*(∑ F∈orbitsOf M.phi,M.faceTurn F)=2*(V.card:ℤ) - E.card:=
   hE.sum_faceTurn hV hc
 change 2*V.card+2*orbitCount M.phi= E.card+4
 have hu:=M.euler_le_two hV hc
 omega
theorem NonCrossing.euler_eq_of_triangular_faces {V:Finset P2} {E:Finset (P2×P2)}
   (hE:NonCrossing V E) (hV:2≤ V.card) (hc:GraphConnected V E)
   (O:Finset {z // z∈E}) (hO:O∈orbitsOf hE.toCombMap.phi)
   (hout:1≤ hE.toCombMap.faceTurn O)
   (hin:∀ F∈(orbitsOf hE.toCombMap.phi).erase O,F.card≤3):
   2*V.card+2*orbitCount hE.toCombMap.phi= E.card+4:=
 hE.euler_eq_of_faceTurn_bounds hV hc O hO hout fun F hF =>
   hE.faceTurn_ge_neg_one_of_card_le_three (Finset.mem_of_mem_erase hF) (hin F hF)
theorem NonCrossing.faces_of_small_corners {V:Finset P2} {E:Finset (P2×P2)}
   (hE:NonCrossing V E) (hV:3≤ V.card) (hc:GraphConnected V E)
   (hsmall:∀ F∈orbitsOf hE.toCombMap.phi,
     (∃ d∈F,hE.toCombMap.cornerExcess d < 0)→F.card=3):
   ∃ O∈orbitsOf hE.toCombMap.phi,1≤ hE.toCombMap.faceTurn O∧
     (∀ F∈(orbitsOf hE.toCombMap.phi).erase O,F.card≤3)∧
     (∀ d∈O,0≤ hE.toCombMap.cornerExcess d)∧
     (∀ d,0 < hE.toCombMap.cornerExcess d→d∈O):=by
 classical
 let M:=hE.toCombMap
 obtain ⟨d,hd⟩:=hE.exists_pos_cornerExcess (by omega) hc
 change 0 < M.cornerExcess d at hd
 let O:=orbitOf M.phi d
 have hO:O∈orbitsOf M.phi:=(mem_orbitsOf_iff M.phi).mpr ⟨d,rfl⟩
 have hdO:d∈O:=(mem_orbitOf_iff M.phi).mpr Equiv.Perm.SameCycle.rfl
 have hn:∀ e∈O,0≤ M.cornerExcess e:=by
   intro e he
   by_contra! hne
   have hcO:=hsmall O hO ⟨e,he,hne⟩
   exact (not_lt_of_ge hd.le) (hE.triangle_corners_neg hV hc hO hcO he hne d hdO)
 have hout:=M.faceTurn_pos_of_cornerExcess hO hn ⟨d,hdO,hd⟩
 let Fs:=(orbitsOf M.phi).erase O
 let w (F:Finset {z // z∈E}):=M.faceTurn F+1
 have hw (F:Finset {z // z∈E}) (hF:F∈Fs):0≤ w F:=by
   have hF':=Finset.mem_of_mem_erase hF
   by_cases h:∃ a∈F,M.cornerExcess a < 0
   · have h₃:=hsmall F hF' h
     have hh:=hE.faceTurn_ge_neg_one_of_card_le_three hF' h₃.le
     change -1≤ M.faceTurn F at hh
     dsimp [w]
     omega
   · push Not at h
     have hsum:0≤∑ a∈F,M.cornerExcess a:=Finset.sum_nonneg h
     rw [M.sum_cornerExcess hF'] at hsum
     have hh:=nonneg_of_mul_nonneg_right hsum (show 0 < 2*π by positivity)
     have hh':0≤ M.faceTurn F:=by exact_mod_cast hh
     dsimp [w]
     omega
 have hcard:(Fs.card:ℤ)+1= orbitCount M.phi:=by
   exact_mod_cast (show Fs.card+1= orbitCount M.phi by
     rw [orbitCount_eq_card_orbitsOf]
     exact Finset.card_erase_add_one hO)
 have hsum:=hE.sum_faceTurn (by omega) hc
 change 2*(∑ F∈orbitsOf M.phi,M.faceTurn F)=2*(V.card:ℤ) - E.card at hsum
 rw [← Finset.sum_erase_add _ _ hO] at hsum
 have hu:=M.euler_le_two (by omega) hc
 have hweights:∑ F∈Fs,w F≤0:=by
   change 2*((∑ F∈Fs,M.faceTurn F)+M.faceTurn O)=
     2*(V.card:ℤ) - E.card at hsum
   simp only [w,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one]
   omega
 have hnegative (F:Finset {z // z∈E}) (hF:F∈Fs):
     ∃ a∈F,M.cornerExcess a < 0:=by
   have hz:w F≤0:=(Finset.single_le_sum hw hF).trans hweights
   by_contra! hnon
   have hsumF:0≤∑ a∈F,M.cornerExcess a:=Finset.sum_nonneg hnon
   rw [M.sum_cornerExcess (Finset.mem_of_mem_erase hF)] at hsumF
   have hh:=nonneg_of_mul_nonneg_right hsumF (show 0 < 2*π by positivity)
   have hh':0≤ M.faceTurn F:=by exact_mod_cast hh
   dsimp [w] at hz
   omega
 refine ⟨O,hO,hout,fun F hF => (hsmall F (Finset.mem_of_mem_erase hF) (hnegative F hF)).le,
   hn,?_⟩
 intro e he
 by_contra hne
 let F:=orbitOf M.phi e
 have heF:e∈F:=(mem_orbitOf_iff M.phi).mpr Equiv.Perm.SameCycle.rfl
 have hF:F∈orbitsOf M.phi:=(mem_orbitsOf_iff M.phi).mpr ⟨e,rfl⟩
 have hF':F∈Fs:=Finset.mem_erase.mpr ⟨fun h => hne (h ▸ heF),hF⟩
 obtain ⟨a,ha,hneg⟩:=hnegative F hF'
 exact (not_lt_of_ge he.le)
   (hE.triangle_corners_neg hV hc hF (hsmall F hF ⟨a,ha,hneg⟩) ha hneg e heF)
private lemma CombMap.three_le_vertices_of_three_le_darts {V:Finset P2}
   {E:Finset (P2×P2)} (M:CombMap V E) (hV:2≤ V.card) (hE:3≤ E.card):
   3≤ V.card:=by
 by_contra! h
 have h₂:V.card=2:=by omega
 obtain ⟨a,b,hab,rfl⟩:=Finset.card_eq_two.mp h₂
 have hs:E⊆{(a,b),(b,a)}:=by
   rintro ⟨x,y⟩ hxy
   obtain ⟨hx,hy,hne⟩:=M.mem_V _ hxy
   simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
   rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all
 have hle:=Finset.card_le_card hs
 rw [Finset.card_pair (fun e => hab (congrArg Prod.fst e))] at hle
 omega
private structure TriangleFrame (p u w:P2) where
 x:P2 →ᵃ[ℝ] ℝ
 y:P2 →ᵃ[ℝ] ℝ
 injective:Function.Injective fun q => (x q,y q)
 at_p:(x p,y p)=(0,0)
 at_u:(x u,y u)=(1,0)
 at_w:(x w,y w)=(0,1)
private lemma affine_lineMap_real (f:P2 →ᵃ[ℝ] ℝ) (a b:P2) (t:ℝ):
   f (AffineMap.lineMap a b t)=(1 - t)*f a+t*f b:=by
 rw [AffineMap.apply_lineMap,AffineMap.lineMap_apply_module]
 rfl
private noncomputable def detWith (u:P2):P2 →ₗ[ℝ] ℝ where
 toFun v:=det2 u v
 map_add' v w:=by simp only [det2,PiLp.add_apply]; ring
 map_smul' t v:=by simp only [det2,PiLp.smul_apply,smul_eq_mul,RingHom.id_apply]; ring
private noncomputable def triangleFrame {p u w:P2} (h:det2 (u - p) (w - p)≠0):
   TriangleFrame p u w:=by
 let D:=det2 (u - p) (w - p)
 let A:P2 →ᵃ[ℝ] P2:=AffineMap.id ℝ P2 -ᵥ AffineMap.const ℝ P2 p
 let x:=((-D⁻¹)•detWith (w - p)).toAffineMap.comp A
 let y:=(D⁻¹•detWith (u - p)).toAffineMap.comp A
 have hx (q:P2):x q= -D⁻¹*det2 (w - p) (q - p):=rfl
 have hy (q:P2):y q= D⁻¹*det2 (u - p) (q - p):=rfl
 have hD:D≠0:=h
 refine ⟨x,y,?_,?_,?_,?_⟩
 · intro a b hab
   have hxa:=congrArg Prod.fst hab
   have hya:=congrArg Prod.snd hab
   change x a= x b at hxa
   change y a= y b at hya
   rw [hx,hx,mul_right_inj' (neg_ne_zero.mpr (inv_ne_zero hD))] at hxa
   rw [hy,hy,mul_right_inj' (inv_ne_zero hD)] at hya
   have heq (j:Fin 2):D*(a j - b j)=0:=by
     fin_cases j
     · change D*(a 0 - b 0)=0
       simp only [D,det2,PiLp.sub_apply] at hxa hya ⊢
       linear_combination (w 0 - p 0)*hya - (u 0 - p 0)*hxa
     · change D*(a 1 - b 1)=0
       simp only [D,det2,PiLp.sub_apply] at hxa hya ⊢
       linear_combination (w 1 - p 1)*hya - (u 1 - p 1)*hxa
   apply PiLp.ext
   intro j
   exact sub_eq_zero.mp ((mul_eq_zero.mp (heq j)).resolve_left hD)
 · simp [hx,hy,det2,sub_self]
 · simp only [hx,hy,det2_skew (u - p) (w - p),det2_self,mul_zero,neg_mul_neg,
     inv_mul_cancel₀ hD,D]
 · simp only [hx,hy,det2_self,mul_zero,inv_mul_cancel₀ hD,D]
private lemma openSegment_nested {a b q z:P2} (hq:q∈openSegment ℝ a b)
   (hz:z∈openSegment ℝ q a):z∈openSegment ℝ a b:=by
 rw [openSegment_eq_image_lineMap] at hq hz ⊢
 obtain ⟨r,hr,rfl⟩:=hq
 obtain ⟨s,hs,rfl⟩:=hz
 refine ⟨(1 - s)*r,⟨mul_pos (sub_pos.mpr hs.2) hr.1,?_⟩,?_⟩
 · calc
     (1 - s)*r≤1*r:=mul_le_mul_of_nonneg_right (by linarith [hs.1]) hr.1.le
     _ < 1:=by simpa using hr.2
 · simp only [AffineMap.lineMap_apply_module,smul_add,smul_smul]
   module
private lemma quadrant_exit {p u w a q:P2} (K:TriangleFrame p u w)
   (hqx:0 < K.x q) (hqy:0 < K.y q) (ha:K.x a < 0∨K.y a < 0):
   ∃ z∈openSegment ℝ q a,0≤ K.x z∧0≤ K.y z∧(K.x z=0∨K.y z=0):=by
 let crossing (c d:ℝ):=if d < 0 then c/(c - d) else 1
 have hcross {c d:ℝ} (hc:0 < c):0 < crossing c d∧crossing c d≤1:=by
   unfold crossing
   split_ifs with h
   · exact ⟨div_pos hc (by linarith),(div_le_iff₀ (by linarith)).mpr (by linarith)⟩
   · exact ⟨zero_lt_one,le_rfl⟩
 have hcross_lt {c d:ℝ} (hc:0 < c) (hd:d < 0):crossing c d < 1:=by
   rw [show crossing c d= c/(c - d) from if_pos hd]
   exact (div_lt_iff₀ (by linarith)).mpr (by linarith)
 have hnonneg {c d t:ℝ} (hc:0 < c) (ht:0≤ t) (ht':t≤ crossing c d):
     0≤(1 - t)*c+t*d:=by
   by_cases hd:d < 0
   · have h:=(le_div_iff₀ (show 0 < c - d by linarith)).mp
       (show t≤ c/(c - d) by simpa [crossing,hd] using ht')
     linarith
   · exact add_nonneg
       (mul_nonneg (sub_nonneg.mpr (by simpa [crossing,hd] using ht')) hc.le)
       (mul_nonneg ht (le_of_not_gt hd))
 have hzero {c d:ℝ} (hc:0 < c) (hd:d < 0):
     (1 - crossing c d)*c+crossing c d*d=0:=by
   dsimp [crossing]
   rw [if_pos hd]
   field_simp [show c - d≠0 by linarith]
   ring
 let tx:=crossing (K.x q) (K.x a)
 let ty:=crossing (K.y q) (K.y a)
 let t:=min tx ty
 have ht:0 < t:=lt_min (hcross hqx).1 (hcross hqy).1
 have ht':t < 1:=ha.elim (fun h => (min_le_left _ _).trans_lt (hcross_lt hqx h))
   (fun h => (min_le_right _ _).trans_lt (hcross_lt hqy h))
 refine ⟨AffineMap.lineMap q a t,lineMap_mem_openSegment ℝ q a ⟨ht,ht'⟩,?_⟩
 rw [affine_lineMap_real,affine_lineMap_real]
 refine ⟨hnonneg hqx ht.le (min_le_left _ _),hnonneg hqy ht.le (min_le_right _ _),?_⟩
 rcases min_choice tx ty with he | he
 · change t= tx at he
   left
   have hh:K.x a < 0:=by
     by_contra! h
     have hh':tx=1:=by simp [tx,crossing,h.not_gt]
     rw [he,hh'] at ht'
     exact (lt_irrefl _ ht')
   rw [he]
   exact hzero hqx hh
 · change t= ty at he
   right
   have hh:K.y a < 0:=by
     by_contra! h
     have hh':ty=1:=by simp [ty,crossing,h.not_gt]
     rw [he,hh'] at ht'
     exact (lt_irrefl _ ht')
   rw [he]
   exact hzero hqy hh
private lemma TriangleFrame.axis_classify {p u w z:P2} (K:TriangleFrame p u w)
   (hx:0≤ K.x z) (hy:0≤ K.y z) (hh:K.x z+K.y z≤1)
   (haxis:K.x z=0∨K.y z=0):
   z= p∨z= u∨z= w∨z∈openSegment ℝ p u∨z∈openSegment ℝ p w:=by
 have xp:K.x p=0:=congrArg Prod.fst K.at_p
 have yp:K.y p=0:=congrArg Prod.snd K.at_p
 have xu:K.x u=1:=congrArg Prod.fst K.at_u
 have yu:K.y u=0:=congrArg Prod.snd K.at_u
 have xw:K.x w=0:=congrArg Prod.fst K.at_w
 have yw:K.y w=1:=congrArg Prod.snd K.at_w
 rcases haxis with h | h
 · rcases hy.eq_or_lt with hy₀ | hy₀
   · exact Or.inl (K.injective (by change (K.x z,K.y z)=(K.x p,K.y p); rw [K.at_p]; exact Prod.ext h hy₀.symm))
   · have hle:K.y z≤1:=by linarith
     rcases hle.eq_or_lt with ht | ht
     · exact Or.inr (Or.inr (Or.inl (K.injective (by change (K.x z,K.y z)=(K.x w,K.y w); rw [K.at_w]; exact Prod.ext h ht))))
     · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
       rw [openSegment_eq_image_lineMap]
       refine ⟨K.y z,⟨hy₀,ht⟩,K.injective (Prod.ext ?_ ?_)⟩
       · change K.x (AffineMap.lineMap p w (K.y z))= K.x z
         rw [affine_lineMap_real,xp,xw,h]
         ring
       · change K.y (AffineMap.lineMap p w (K.y z))= K.y z
         rw [affine_lineMap_real,yp,yw]
         ring
 · rcases hx.eq_or_lt with hx₀ | hx₀
   · exact Or.inl (K.injective (by change (K.x z,K.y z)=(K.x p,K.y p); rw [K.at_p]; exact Prod.ext hx₀.symm h))
   · have hle:K.x z≤1:=by linarith
     rcases hle.eq_or_lt with ht | ht
     · exact Or.inr (Or.inl (K.injective (by change (K.x z,K.y z)=(K.x u,K.y u); rw [K.at_u]; exact Prod.ext ht h)))
     · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
       rw [openSegment_eq_image_lineMap]
       refine ⟨K.x z,⟨hx₀,ht⟩,K.injective (Prod.ext ?_ ?_)⟩
       · change K.x (AffineMap.lineMap p u (K.x z))= K.x z
         rw [affine_lineMap_real,xp,xu]
         ring
       · change K.y (AffineMap.lineMap p u (K.x z))= K.y z
         rw [affine_lineMap_real,yp,yu,h]
         ring
private lemma TriangleFrame.endpoint_in_quadrant {V:Finset P2} {T:Finset (P2×P2)}
   {p u w a b q:P2} (K:TriangleFrame p u w) (hT:NonCrossing V T)
   (hu:(p,u)∈T) (hw:(p,w)∈T) (hab:(a,b)∈T)
   (hq:q∈openSegment ℝ a b) (hqx:0 < K.x q) (hqy:0 < K.y q)
   (hhq:K.x q+K.y q≤1) (hha:K.x a+K.y a≤ K.x q+K.y q):
   0≤ K.x a∧0≤ K.y a:=by
 have hpV:=(hT.mem_V _ hu).1
 have huV:=(hT.mem_V _ hu).2.1
 have hwV:=(hT.mem_V _ hw).2.1
 by_contra h
 have hn:K.x a < 0∨K.y a < 0:=by
   by_cases hxa:0≤ K.x a
   · exact Or.inr (lt_of_not_ge (fun hya => h ⟨hxa,hya⟩))
   · exact Or.inl (lt_of_not_ge hxa)
 obtain ⟨z,hz,hx,hy,haxis⟩:=quadrant_exit K hqx hqy hn
 have hzab:=openSegment_nested hq hz
 have hhz:K.x z+K.y z≤1:=by
   rw [openSegment_eq_image_lineMap] at hz
   obtain ⟨t,ht,rfl⟩:=hz
   rw [affine_lineMap_real,affine_lineMap_real]
   have h₁:=mul_le_mul_of_nonneg_left hhq (sub_nonneg.mpr ht.2.le)
   have h₂:=mul_le_mul_of_nonneg_left (hha.trans hhq) ht.1.le
   linarith
 rcases K.axis_classify hx hy hhz haxis with rfl | rfl | rfl | hzu | hzw
 · exact hT.vertex_clear _ hab _ hpV hzab
 · exact hT.vertex_clear _ hab _ huV hzab
 · exact hT.vertex_clear _ hab _ hwV hzab
 · have ha₁:a≠p:=by
     intro he
     subst a
     rcases hn with h | h
     · exact (ne_of_lt h) (congrArg Prod.fst K.at_p)
     · exact (ne_of_lt h) (congrArg Prod.snd K.at_p)
   have ha₂:a≠u:=by
     intro he
     subst a
     rcases hn with h | h
     · have hv:K.x u=1:=congrArg Prod.fst K.at_u
       linarith
     · exact (ne_of_lt h) (congrArg Prod.snd K.at_u)
   exact Set.disjoint_left.mp (hT.edge_clear _ hu _ hab
     (fun he => ha₁ (congrArg Prod.fst he)) (fun he => ha₂ (congrArg Prod.fst he))) hzu hzab
 · have ha₁:a≠p:=by
     intro he
     subst a
     rcases hn with h | h
     · exact (ne_of_lt h) (congrArg Prod.fst K.at_p)
     · exact (ne_of_lt h) (congrArg Prod.snd K.at_p)
   have ha₂:a≠w:=by
     intro he
     subst a
     rcases hn with h | h
     · exact (ne_of_lt h) (congrArg Prod.fst K.at_w)
     · have hv:K.y w=1:=congrArg Prod.snd K.at_w
       linarith
   exact Set.disjoint_left.mp (hT.edge_clear _ hw _ hab
     (fun he => ha₁ (congrArg Prod.fst he)) (fun he => ha₂ (congrArg Prod.fst he))) hzw hzab
private noncomputable def TriangleFrame.height {p u w:P2} (K:TriangleFrame p u w)
   (a:P2):ℝ:=K.x a+K.y a
private lemma TriangleFrame.lower_endpoint {p u w a b q:P2} (K:TriangleFrame p u w)
   (hq:q∈openSegment ℝ a b):K.height a≤ K.height q∨K.height b≤ K.height q:=by
 by_contra! h
 obtain ⟨ha,hb⟩:=h
 rw [openSegment_eq_image_lineMap] at hq
 obtain ⟨t,ht,rfl⟩:=hq
 simp only [TriangleFrame.height,affine_lineMap_real] at ha hb
 have h₁:=mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr ha)
 have h₂:=mul_pos ht.1 (sub_pos.mpr hb)
 linarith
private lemma TriangleFrame.no_low_vertex {V:Finset P2} {T:Finset (P2×P2)}
   {p u w:P2} (K:TriangleFrame p u w) (hT:NonCrossing V T)
   (hmax:∀ T',NonCrossing V T'→T⊆T'→T'= T)
   (hu:(p,u)∈T) (hw:(p,w)∈T)
   (hno:∀ b,0 < K.x b→0 < K.y b→(p,b)∉T):
   ∀ a∈V,0 < K.x a→0 < K.y a→K.height a≤1→False:=by
 let candidates:=V.filter fun a => 0 < K.x a∧0 < K.y a∧K.height a≤1
 intro a ha hax hay hah
 obtain ⟨b,hb,hmin⟩:=Finset.exists_min_image candidates K.height
   ⟨a,Finset.mem_filter.mpr ⟨ha,hax,hay,hah⟩⟩
 obtain ⟨hbV,hbx,hby,hbh⟩:=Finset.mem_filter.mp hb
 have hpV:=(hT.mem_V _ hu).1
 have xp:K.x p=0:=congrArg Prod.fst K.at_p
 have yp:K.y p=0:=congrArg Prod.snd K.at_p
 have hpb:p≠b:=fun h => (ne_of_gt hbx) (h ▸ xp)
 have hqprops (q:P2) (hq:q∈openSegment ℝ p b):
     0 < K.x q∧0 < K.y q∧K.height q < K.height b:=by
   rw [openSegment_eq_image_lineMap] at hq
   obtain ⟨t,ht,rfl⟩:=hq
   simp only [TriangleFrame.height,affine_lineMap_real,xp,yp,mul_zero,zero_add]
   refine ⟨mul_pos ht.1 hbx,mul_pos ht.1 hby,?_⟩
   linarith [mul_pos (sub_pos.mpr ht.2) hbx,mul_pos (sub_pos.mpr ht.2) hby]
 have hmin' (q:P2) (hqV:q∈V) (hqx:0 < K.x q) (hqy:0 < K.y q)
     (hqh:K.height q < K.height b):False:=
   (not_lt_of_ge (hmin q (Finset.mem_filter.mpr ⟨hqV,hqx,hqy,hqh.le.trans hbh⟩))) hqh
 have hcross (c e q:P2) (hce:(c,e)∈T) (hq:q∈openSegment ℝ c e)
     (hqx:0 < K.x q) (hqy:0 < K.y q) (hqh:K.height q < K.height b)
     (hlow:K.height c≤ K.height q):False:=by
   obtain ⟨hcx,hcy⟩:=K.endpoint_in_quadrant hT hu hw hce hq hqx hqy
     (hqh.le.trans hbh) hlow
   have hcV:=(hT.mem_V _ hce).1
   have hch:=hlow.trans_lt hqh
   by_cases h:0 < K.x c∧0 < K.y c
   · exact hmin' c hcV h.1 h.2 hch
   · have haxis:K.x c=0∨K.y c=0:=by
       rcases hcx.eq_or_lt with h₁ | h₁
       · exact Or.inl h₁.symm
       · exact Or.inr (le_antisymm (le_of_not_gt (fun h₂ => h ⟨h₁,h₂⟩)) hcy)
     rcases K.axis_classify hcx hcy (hch.le.trans hbh) haxis with rfl | rfl | rfl | hcu | hcw
     · rw [openSegment_eq_image_lineMap] at hq
       obtain ⟨t,ht,rfl⟩:=hq
       simp only [affine_lineMap_real,xp,yp,mul_zero,zero_add] at hqx hqy
       exact hno e (pos_of_mul_pos_right hqx ht.1.le) (pos_of_mul_pos_right hqy ht.1.le) hce
     · have hh:K.height c=1:=by
         unfold TriangleFrame.height
         rw [show K.x c=1 from congrArg Prod.fst K.at_u,
           show K.y c=0 from congrArg Prod.snd K.at_u,add_zero]
       exact (not_lt_of_ge hbh) (hh ▸ hch)
     · have hh:K.height c=1:=by
         unfold TriangleFrame.height
         rw [show K.x c=0 from congrArg Prod.fst K.at_w,
           show K.y c=1 from congrArg Prod.snd K.at_w,zero_add]
       exact (not_lt_of_ge hbh) (hh ▸ hch)
     · exact hT.vertex_clear _ hu _ hcV hcu
     · exact hT.vertex_clear _ hw _ hcV hcw
 apply hno b hbx hby
 apply hT.mem_of_visible hmax hpV hbV hpb
 · intro q hqV hq
   obtain ⟨hqx,hqy,hqh⟩:=hqprops q hq
   exact hmin' q hqV hqx hqy hqh
 · rintro ⟨c,e⟩ hce
   apply Set.disjoint_left.mpr
   intro q hqp hq
   obtain ⟨hqx,hqy,hqh⟩:=hqprops q hqp
   have hq':q∈openSegment ℝ c e:=hq
   rcases K.lower_endpoint hq' with h | h
   · exact hcross c e q hce hq' hqx hqy hqh h
   · exact hcross e c q (hT.symm _ hce) (openSegment_symm ℝ c e ▸ hq') hqx hqy hqh h
private lemma shared_openSegments_compare {a b c q:P2}
   (hb:q∈openSegment ℝ a b) (hc:q∈openSegment ℝ a c):
   b= c∨c∈openSegment ℝ a b∨b∈openSegment ℝ a c:=by
 rw [openSegment_eq_image_lineMap] at hb hc
 obtain ⟨r,hr,hq⟩:=hb
 obtain ⟨s,hs,hq'⟩:=hc
 rw [AffineMap.lineMap_apply_module'] at hq hq'
 have he:=add_right_cancel (hq'.trans hq.symm)
 let t:=r/s
 have ht:0 < t:=div_pos hr.1 hs.1
 have ht':s*t= r:=by dsimp [t]; field_simp [hs.1.ne']
 have hca:c - a= t•(b - a):=by
   apply smul_right_injective P2 hs.1.ne'
   change s•(c - a)= s•(t•(b - a))
   rw [smul_smul,ht',he]
 rcases lt_trichotomy t 1 with h | h | h
 · right
   left
   have hm:=lineMap_mem_openSegment ℝ a b ⟨ht,h⟩
   rwa [AffineMap.lineMap_apply_module',← hca,sub_add_cancel] at hm
 · exact Or.inl (by simpa [h,eq_comm] using hca)
 · right
   right
   have hba:b - a= t⁻¹•(c - a):=by
     rw [hca,smul_smul,inv_mul_cancel₀ ht.ne',one_smul]
   have hm:=lineMap_mem_openSegment ℝ a c ⟨inv_pos.mpr ht,inv_lt_one_of_one_lt₀ h⟩
   rwa [AffineMap.lineMap_apply_module',← hba,sub_add_cancel] at hm
private lemma TriangleFrame.base_edge {V:Finset P2} {T:Finset (P2×P2)}
   {p u w:P2} (K:TriangleFrame p u w) (hT:NonCrossing V T)
   (hmax:∀ T',NonCrossing V T'→T⊆T'→T'= T)
   (hu:(p,u)∈T) (hw:(p,w)∈T)
   (hno:∀ b,0 < K.x b→0 < K.y b→(p,b)∉T)
   (hvert:∀ a∈V,0 < K.x a→0 < K.y a→K.height a≤1→False):
   (u,w)∈T:=by
 have huV:=(hT.mem_V _ hu).2.1
 have hwV:=(hT.mem_V _ hw).2.1
 have hne:u≠w:=by
   intro he
   have h₁:K.x u=1:=congrArg Prod.fst K.at_u
   have h₂:K.x w=0:=congrArg Prod.fst K.at_w
   linarith [congrArg K.x he]
 have hbase (q:P2) (hq:q∈openSegment ℝ u w):
     0 < K.x q∧0 < K.y q∧K.height q=1:=by
   rw [openSegment_eq_image_lineMap] at hq
   obtain ⟨t,ht,rfl⟩:=hq
   simp only [TriangleFrame.height,affine_lineMap_real,
     show K.x u=1 from congrArg Prod.fst K.at_u,show K.y u=0 from congrArg Prod.snd K.at_u,
     show K.x w=0 from congrArg Prod.fst K.at_w,show K.y w=1 from congrArg Prod.snd K.at_w,
     mul_zero,mul_one,add_zero,zero_add]
   exact ⟨sub_pos.mpr ht.2,ht.1,by ring⟩
 have hclear:∀ q∈V,q∉openSegment ℝ u w:=by
   intro q hqV hq
   obtain ⟨hx,hy,hh⟩:=hbase q hq
   exact hvert q hqV hx hy hh.le
 by_contra hmissing
 have hblock (a b q:P2) (hab:(a,b)∈T) (hqab:q∈openSegment ℝ a b)
     (hqbase:q∈openSegment ℝ u w) (hlow:K.height a≤ K.height q):False:=by
   obtain ⟨hqx,hqy,hqh⟩:=hbase q hqbase
   obtain ⟨hax,hay⟩:=K.endpoint_in_quadrant hT hu hw hab hqab hqx hqy hqh.le hlow
   have hha:K.height a≤1:=hlow.trans hqh.le
   have haV:=(hT.mem_V _ hab).1
   have hbV:=(hT.mem_V _ hab).2.1
   have haxis:K.x a=0∨K.y a=0:=by
     rcases hax.eq_or_lt with h₁ | h₁
     · exact Or.inl h₁.symm
     · exact Or.inr (hay.antisymm' (le_of_not_gt (fun h₂ => hvert a haV h₁ h₂ hha)))
   rcases K.axis_classify hax hay hha haxis with rfl | rfl | rfl | hau | haw
   · rw [openSegment_eq_image_lineMap] at hqab
     obtain ⟨t,ht,rfl⟩:=hqab
     simp only [affine_lineMap_real,show K.x a=0 from congrArg Prod.fst K.at_p,
       show K.y a=0 from congrArg Prod.snd K.at_p,mul_zero,zero_add] at hqx hqy
     exact hno b (pos_of_mul_pos_right hqx ht.1.le) (pos_of_mul_pos_right hqy ht.1.le) hab
   · rcases shared_openSegments_compare hqbase hqab with rfl | h | h
     · exact hmissing hab
     · exact hclear _ hbV h
     · exact hT.vertex_clear _ hab _ hwV h
   · rcases shared_openSegments_compare (openSegment_symm ℝ u a ▸ hqbase) hqab with rfl | h | h
     · exact hmissing (hT.symm _ hab)
     · exact hclear _ hbV (openSegment_symm ℝ a u ▸ h)
     · exact hT.vertex_clear _ hab _ huV h
   · exact hT.vertex_clear _ hu _ haV hau
   · exact hT.vertex_clear _ hw _ haV haw
 apply hmissing
 apply hT.mem_of_visible hmax huV hwV hne hclear
 rintro ⟨a,b⟩ hab
 apply Set.disjoint_left.mpr
 intro q hqbase hqab
 have hq:q∈openSegment ℝ a b:=hqab
 rcases K.lower_endpoint hq with h | h
 · exact hblock a b q hab hq hqbase h
 · exact hblock b a q (hT.symm _ hab) (openSegment_symm ℝ a b ▸ hq) hqbase h
private lemma TriangleFrame.reconstruct {p u w:P2} (K:TriangleFrame p u w) (q:P2):
   q - p= K.x q•(u - p)+K.y q•(w - p):=by
 let z:=K.x q•(u - p)+K.y q•(w - p)
 have he:z+p= q:=by
   apply K.injective
   refine Prod.ext ?_ ?_
   · change K.x (z +ᵥ p)= K.x q
     rw [AffineMap.map_vadd]
     dsimp [z]
     rw [map_add,map_smul,map_smul]
     change K.x q*K.x.linear (u -ᵥ p)+K.y q*K.x.linear (w -ᵥ p)+K.x p=_
     rw [AffineMap.linearMap_vsub,AffineMap.linearMap_vsub]
     simp only [show K.x p=0 from congrArg Prod.fst K.at_p,
       show K.x u=1 from congrArg Prod.fst K.at_u,show K.x w=0 from congrArg Prod.fst K.at_w]
     change K.x q*(1 - 0)+K.y q*(0 - 0)+0=_
     ring
   · change K.y (z +ᵥ p)= K.y q
     rw [AffineMap.map_vadd]
     dsimp [z]
     rw [map_add,map_smul,map_smul]
     change K.x q*K.y.linear (u -ᵥ p)+K.y q*K.y.linear (w -ᵥ p)+K.y p=_
     rw [AffineMap.linearMap_vsub,AffineMap.linearMap_vsub]
     simp only [show K.y p=0 from congrArg Prod.snd K.at_p,
       show K.y u=0 from congrArg Prod.snd K.at_u,show K.y w=1 from congrArg Prod.snd K.at_w]
     change K.x q*(0 - 0)+K.y q*(1 - 0)+0=_
     ring
 exact eq_sub_iff_add_eq.mpr he |>.symm
private lemma TriangleFrame.det_left {p u w:P2} (K:TriangleFrame p u w) (q:P2):
   det2 (u - p) (q - p)= K.y q*det2 (u - p) (w - p):=by
 change detWith (u - p) (q - p)=_
 rw [K.reconstruct q,map_add,map_smul,map_smul]
 simp [detWith,det2_self,smul_eq_mul]
private lemma TriangleFrame.det_right {p u w:P2} (K:TriangleFrame p u w) (q:P2):
   det2 (q - p) (w - p)= K.x q*det2 (u - p) (w - p):=by
 have he:det2 (q - p) (w - p)= -detWith (w - p) (q - p):=
   det2_skew _ _
 rw [he,K.reconstruct q,map_add,map_smul,map_smul]
 simp only [detWith,LinearMap.coe_mk,AddHom.coe_mk,det2_self,smul_eq_mul,
   mul_zero,add_zero,det2_skew (u - p) (w - p),mul_neg,neg_neg]
private lemma TriangleFrame.no_ray_of_successor {V:Finset P2} {T:Finset (P2×P2)}
   {p u w:P2} (K:TriangleFrame p u w) (hD:0 < det2 (u - p) (w - p))
   (hT:NonCrossing V T) (hu:(p,u)∈T) (hw:(p,w)∈T)
   (hs:hT.toCombMap.sigma ⟨(p,u),hu⟩= ⟨(p,w),hw⟩):
   ∀ b,0 < K.x b→0 < K.y b→(p,b)∉T:=by
 intro b hx hy hb
 have h₁:=(dartGap_lt_pi_iff_det (p,u) (p,b)
   (hT.mem_V _ hu).2.2 (hT.mem_V _ hb).2.2).mpr
     (by change 0 < det2 (u - p) (b - p); rw [K.det_left]; exact mul_pos hy hD)
 have h₂:=(dartGap_lt_pi_iff_det (p,b) (p,w)
   (hT.mem_V _ hb).2.2 (hT.mem_V _ hw).2.2).mpr
     (by change 0 < det2 (b - p) (w - p); rw [K.det_right]; exact mul_pos hx hD)
 have h:=hT.sigma_minimizes_dartGap ⟨(p,u),hu⟩ ⟨(p,b),hb⟩ rfl
 rw [hs] at h
 change dartGap (p,u) (p,w)≤ dartGap (p,u) (p,b) at h
 rw [dartGap_add _ (p,b) _ (by linarith)] at h
 linarith [(dartGap_bounds (p,b) (p,w)).1]
private lemma TriangleFrame.successor_of_no_ray {V:Finset P2} {T:Finset (P2×P2)}
   {p u w:P2} (K:TriangleFrame p u w) (hD:0 < det2 (u - p) (w - p))
   (hT:NonCrossing V T) (hu:(p,u)∈T) (hw:(p,w)∈T)
   (hno:∀ b,0 < K.x b→0 < K.y b→(p,b)∉T):
   hT.toCombMap.sigma ⟨(p,u),hu⟩= ⟨(p,w),hw⟩:=by
 let d:{z // z∈T}:=⟨(p,u),hu⟩
 let e:=hT.toCombMap.sigma d
 let b:=e.1.2
 have hp:e.1.1= p:=hT.toCombMap.sigma_fst d
 have he:e.1=(p,b):=Prod.ext hp rfl
 have hb:(p,b)∈T:=he ▸ e.2
 have hmin:=hT.sigma_minimizes_dartGap d ⟨(p,w),hw⟩ rfl
 change dartGap (p,u) e.1≤ dartGap (p,u) (p,w) at hmin
 rw [he] at hmin
 rcases hmin.eq_or_lt with heq | hlt
 · have hb':=hT.dartArg_inj hb hw (dartArg_eq_of_gap_eq heq)
   exact Subtype.ext (he.trans (congrArg (Prod.mk p) hb'))
 · have hg:=(dartGap_lt_pi_iff_det (p,u) (p,w)
     (hT.mem_V _ hu).2.2 (hT.mem_V _ hw).2.2).mpr hD
   have hg':=dartGap_sub (p,u) (p,b) (p,w) hlt
   have h₁:=(dartGap_lt_pi_iff_det (p,u) (p,b)
     (hT.mem_V _ hu).2.2 (hT.mem_V _ hb).2.2).mp (hlt.trans hg)
   have h₂:=(dartGap_lt_pi_iff_det (p,b) (p,w)
     (hT.mem_V _ hb).2.2 (hT.mem_V _ hw).2.2).mp
       (by linarith [(dartGap_bounds (p,u) (p,b)).1])
   change 0 < det2 (u - p) (b - p) at h₁
   change 0 < det2 (b - p) (w - p) at h₂
   rw [K.det_left] at h₁
   rw [K.det_right] at h₂
   exact (hno b (pos_of_mul_pos_left h₂ hD.le) (pos_of_mul_pos_left h₁ hD.le) hb).elim
private noncomputable def TriangleFrame.rotate {p u w:P2} (K:TriangleFrame p u w):
   TriangleFrame w p u:=by
 let f:=AffineMap.const ℝ P2 (1:ℝ) - K.x - K.y
 have hf (a:P2):f a=1 - K.x a - K.y a:=rfl
 refine ⟨f,K.x,?_,?_,?_,?_⟩
 · intro a b h
   have hh₁:f a= f b:=congrArg Prod.fst h
   have hh₂:K.x a= K.x b:=congrArg Prod.snd h
   rw [hf,hf] at hh₁
   exact K.injective (Prod.ext hh₂ (by change K.y a= K.y b; linarith))
 · rw [hf,show K.x w=0 from congrArg Prod.fst K.at_w,
     show K.y w=1 from congrArg Prod.snd K.at_w]
   norm_num
 · rw [hf,show K.x p=0 from congrArg Prod.fst K.at_p,
     show K.y p=0 from congrArg Prod.snd K.at_p]
   norm_num
 · rw [hf,show K.x u=1 from congrArg Prod.fst K.at_u,
     show K.y u=0 from congrArg Prod.snd K.at_u]
   norm_num
private lemma TriangleFrame.closed_vertices_rotate {V:Finset P2} {p u w:P2}
   (K:TriangleFrame p u w)
   (h:∀ a∈V,0≤ K.x a→0≤ K.y a→K.height a≤1→a= p∨a= u∨a= w):
   ∀ a∈V,0≤ K.rotate.x a→0≤ K.rotate.y a→K.rotate.height a≤1→
     a= w∨a= p∨a= u:=by
 intro a ha hx hy hh
 change 0≤1 - K.x a - K.y a at hx
 change 0≤ K.x a at hy
 change 1 - K.x a - K.y a+K.x a≤1 at hh
 rcases h a ha hy (by linarith) (by change K.x a+K.y a≤1; linarith) with hp | hu | hw
 · exact Or.inr (Or.inl hp)
 · exact Or.inr (Or.inr hu)
 · exact Or.inl hw
private lemma TriangleFrame.no_ray_of_closed_vertices {V:Finset P2} {T:Finset (P2×P2)}
   {p u w:P2} (K:TriangleFrame p u w)
   (hT:NonCrossing V T) (huw:(u,w)∈T)
   (h:∀ a∈V,0≤ K.x a→0≤ K.y a→K.height a≤1→a= p∨a= u∨a= w):
   ∀ b,0 < K.x b→0 < K.y b→(p,b)∉T:=by
 intro b hx hy hb
 have xp:K.x p=0:=congrArg Prod.fst K.at_p
 have yp:K.y p=0:=congrArg Prod.snd K.at_p
 have xu:K.x u=1:=congrArg Prod.fst K.at_u
 have yu:K.y u=0:=congrArg Prod.snd K.at_u
 have xw:K.x w=0:=congrArg Prod.fst K.at_w
 have yw:K.y w=1:=congrArg Prod.snd K.at_w
 have hbV:=(hT.mem_V _ hb).2.1
 have hh:1 < K.height b:=by
   by_contra! hle
   rcases h b hbV hx.le hy.le hle with he | he | he
   · exact (ne_of_gt hx) (he.symm ▸ xp)
   · exact (ne_of_gt hy) (he.symm ▸ yu)
   · exact (ne_of_gt hx) (he.symm ▸ xw)
 let t:=(K.height b)⁻¹
 have ht:t∈Set.Ioo (0:ℝ) 1:=⟨inv_pos.mpr (by linarith),inv_lt_one_of_one_lt₀ hh⟩
 let q:=AffineMap.lineMap p b t
 have hqp:q∈openSegment ℝ p b:=lineMap_mem_openSegment ℝ p b ht
 have hqx:K.x q= t*K.x b:=by
   change K.x (AffineMap.lineMap p b t)=_
   rw [affine_lineMap_real,xp,mul_zero,zero_add]
 have hqy:K.y q= t*K.y b:=by
   change K.y (AffineMap.lineMap p b t)=_
   rw [affine_lineMap_real,yp,mul_zero,zero_add]
 have hqh:K.x q+K.y q=1:=by
   rw [hqx,hqy,← mul_add]
   change (K.height b)⁻¹*K.height b=1
   exact inv_mul_cancel₀ (by linarith)
 have hqy':K.y q∈Set.Ioo (0:ℝ) 1:=by
   have hpos:=mul_pos ht.1 hx
   rw [← hqx] at hpos
   exact ⟨hqy ▸ mul_pos ht.1 hy,by linarith⟩
 have hquw:q∈openSegment ℝ u w:=by
   rw [openSegment_eq_image_lineMap]
   refine ⟨K.y q,hqy',K.injective (Prod.ext ?_ ?_)⟩
   · change K.x (AffineMap.lineMap u w (K.y q))= K.x q
     rw [affine_lineMap_real,xu,xw]
     linarith
   · change K.y (AffineMap.lineMap u w (K.y q))= K.y q
     rw [affine_lineMap_real,yu,yw]
     ring
 have hne:(p,b)≠(u,w):=fun he => by linarith [congrArg K.x (congrArg Prod.fst he)]
 have hrev:(p,b)≠(w,u):=fun he => by linarith [congrArg K.y (congrArg Prod.fst he)]
 exact Set.disjoint_left.mp (hT.edge_clear _ huw _ hb hne hrev) hquw hqp
private lemma CombMap.orbit_card_three_of_steps {V:Finset P2} {T:Finset (P2×P2)}
   (M:CombMap V T) (hV:3≤ V.card) (hc:GraphConnected V T)
   (d e f:{z // z∈T}) (hde:M.phi d= e) (hef:M.phi e= f) (hfd:M.phi f= d):
   (orbitOf M.phi d).card=3:=by
 have h₁:d≠e:=hde ▸ (M.phi_ne_self d).symm
 have h₂:e≠f:=hef ▸ (M.phi_ne_self e).symm
 have h₃:d≠f:=by
   intro he
   exact M.phi_two_ne hV hc d (hde.trans rfl ▸ hef.trans he.symm)
 have heq:orbitOf M.phi d={d,e,f}:=by
   ext a
   simp only [mem_orbitOf_iff,Finset.mem_insert,Finset.mem_singleton]
   constructor
   · intro h
     obtain ⟨n,rfl⟩:=h.exists_nat_pow_eq
     clear h
     induction n with
     | zero => simp
     | succ n ih =>
       rw [pow_succ',Equiv.Perm.mul_apply]
       rcases ih with h | h | h <;> simp [h,hde,hef,hfd]
   · rintro (rfl | rfl | rfl)
     · exact Equiv.Perm.SameCycle.rfl
     · rw [← hde]
       exact Equiv.Perm.SameCycle.rfl.apply_right
     · rw [← hef,← hde]
       exact Equiv.Perm.SameCycle.rfl.apply_right.apply_right
 rw [heq]
 simp [h₁,h₂,h₃]
private theorem NonCrossing.small_corner_triangle {V:Finset P2} {T:Finset (P2×P2)}
   (hT:NonCrossing V T) (hV:3≤ V.card) (hc:GraphConnected V T)
   (hmax:∀ T',NonCrossing V T'→T⊆T'→T'= T)
   (d:{z // z∈T}) (hneg:hT.toCombMap.cornerExcess d < 0):
   (orbitOf hT.toCombMap.phi d).card=3:=by
 let M:=hT.toCombMap
 let e:=M.phi d
 let u:=d.1.1
 let p:=d.1.2
 let w:=e.1.2
 have he:e.1=(p,w):=Prod.ext (M.phi_fst d) rfl
 have hd':d.1=(u,p):=rfl
 have hu:(p,u)∈T:=M.symm _ d.2
 have hw:(p,w)∈T:=he ▸ e.2
 have hD:0 < det2 (u - p) (w - p):=(hT.cornerExcess_neg_iff_det d).mp hneg
 let K:=triangleFrame hD.ne'
 have hs:M.sigma ⟨(p,u),hu⟩= ⟨(p,w),hw⟩:=
   show e= ⟨(p,w),hw⟩ from Subtype.ext he
 have hno:=K.no_ray_of_successor hD hT hu hw hs
 have hvert:=K.no_low_vertex hT hmax hu hw hno
 have huw:=K.base_edge hT hmax hu hw hno hvert
 have hclosed (a:P2) (ha:a∈V) (hx:0≤ K.x a) (hy:0≤ K.y a)
     (hh:K.height a≤1):a= p∨a= u∨a= w:=by
   have haxis:K.x a=0∨K.y a=0:=by
     rcases hx.eq_or_lt with heq | hlt
     · exact Or.inl heq.symm
     · exact Or.inr (le_antisymm (le_of_not_gt (fun h => hvert a ha hlt h hh)) hy)
   rcases K.axis_classify hx hy hh haxis with h | h | h | h | h
   · exact Or.inl h
   · exact Or.inr (Or.inl h)
   · exact Or.inr (Or.inr h)
   · exact (hT.vertex_clear _ hu _ ha h).elim
   · exact (hT.vertex_clear _ hw _ ha h).elim
 have hD₁:0 < det2 (p - w) (u - w):=by
   convert hD using 1
   simp only [det2,PiLp.sub_apply]
   ring
 have hD₂:0 < det2 (w - u) (p - u):=by
   convert hD using 1
   simp only [det2,PiLp.sub_apply]
   ring
 have hwp:=M.symm _ hw
 have hwu:=M.symm _ huw
 have hpu:=hu
 have hup:(u,p)∈T:=hd' ▸ d.2
 have hclosed₁:=K.closed_vertices_rotate hclosed
 have hclosed₂:=K.rotate.closed_vertices_rotate hclosed₁
 have hs₁:=K.rotate.successor_of_no_ray hD₁ hT hwp hwu
   (K.rotate.no_ray_of_closed_vertices hT hpu hclosed₁)
 have hs₂:=K.rotate.rotate.successor_of_no_ray hD₂ hT huw hup
   (K.rotate.rotate.no_ray_of_closed_vertices hT hwp hclosed₂)
 let f:{z // z∈T}:=⟨(w,u),hwu⟩
 have hαe:M.alpha e= ⟨(w,p),hwp⟩:=by
   apply Subtype.ext
   exact Prod.ext rfl (M.phi_fst d)
 have hef:M.phi e= f:=by
   change M.sigma (M.alpha e)= f
   rw [hαe]
   exact hs₁
 have hfd:M.phi f= d:=by
   change M.sigma ⟨(u,w),huw⟩= d
   exact hs₂.trans (Subtype.ext hd'.symm)
 exact M.orbit_card_three_of_steps hV hc d e f rfl hef hfd
lemma contact_euler_input:ContactEulerInput:=by
 intro C hsep hC hconn
 let G:=contactDarts C
 let hG:=contactDarts_nonCrossing hsep
 by_cases hsparse:G.card+2≤2*C.card
 · have hupper:2*C.card+2*orbitCount hG.toCombMap.phi≤ G.card+4:=
     hG.toCombMap.euler_le_two hC hconn
   obtain ⟨a,ha,b,hb,hab⟩:=Finset.one_lt_card.mp hC
   have hex:∃ z,z∈G:=by
     rcases Relation.ReflTransGen.cases_head (hconn a ha b hb) with h | ⟨w,hw,_⟩
     · exact (hab h).elim
     · exact ⟨(a,w),hw⟩
   obtain ⟨z,hz⟩:=hex
   have hpos:0 < orbitCount hG.toCombMap.phi:=by
     rw [orbitCount_eq_card_orbitsOf]
     exact Finset.card_pos.mpr ⟨_,(mem_orbitsOf_iff _).mpr ⟨⟨z,hz⟩,rfl⟩⟩
   change 2*C.card+2*orbitCount hG.toCombMap.phi= G.card+4
   omega
 · obtain ⟨T,hT,hGT,hmax⟩:=hG.exists_maximal_extension
   have hcT:GraphConnected C T:=fun a ha b hb =>
     Relation.ReflTransGen.mono (fun _ _ h => hGT h) a b (hconn a ha b hb)
   have h₃:3≤ G.card:=by omega
   have hC₃:=hG.toCombMap.three_le_vertices_of_three_le_darts hC h₃
   have hsmall:∀ F∈orbitsOf hT.toCombMap.phi,
       (∃ d∈F,hT.toCombMap.cornerExcess d < 0)→F.card=3:=by
     intro F hF ⟨d,hd,hneg⟩
     obtain ⟨e,rfl⟩:=(mem_orbitsOf_iff _).mp hF
     rw [(orbitOf_eq_iff _).mpr ((mem_orbitOf_iff _).mp hd)]
     exact hT.small_corner_triangle hC₃ hcT hmax d hneg
   obtain ⟨O,hO,hout,hin,_,_⟩:=hT.faces_of_small_corners hC₃ hcT hsmall
   exact hG.restrict_euler_eq hT hGT hC hconn
     (hT.euler_eq_of_triangular_faces hC hcT O hO hout hin)
private lemma asComplex_norm (u:P2):‖asComplex u‖=‖u‖:=by
 apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
 rw [← Complex.normSq_eq_norm_sq,← real_inner_self_eq_norm_sq,PiLp.inner_apply,
   Fin.sum_univ_two,Complex.normSq_apply]
 rfl
private lemma chord_gap_trig (a b c:P2) (h:dartGap (a,b) (b,c)≤π):
   |det2 (b - a) (c - b)|= Real.sin (dartGap (a,b) (b,c))*‖b - a‖*‖c - b‖∧
   ⟪b - a,c - b⟫_ℝ= Real.cos (dartGap (a,b) (b,c))*‖b - a‖*‖c - b‖:=by
 let u:=b - a
 let v:=c - b
 let x:=asComplex u
 let y:=asComplex v
 let θ:=dartGap (a,b) (b,c)
 have hθ:θ= y.arg - x.arg+(if y.arg≤ x.arg then 2*π else 0):=rfl
 have hs:Real.sin θ= Real.sin (y.arg - x.arg):=by
   rw [hθ]
   split_ifs <;> simp only [Real.sin_add_two_pi,add_zero]
 have hc:Real.cos θ= Real.cos (y.arg - x.arg):=by
   rw [hθ]
   split_ifs <;> simp only [Real.cos_add_two_pi,add_zero]
 have hs₀:0≤ Real.sin θ:=Real.sin_nonneg_of_nonneg_of_le_pi
   (dartGap_bounds (a,b) (b,c)).1.le h
 have hdet:det2 u v= Real.sin θ*‖u‖*‖v‖:=by
   change x.re*y.im - x.im*y.re=_
   rw [hs,Real.sin_sub,← asComplex_norm u,← asComplex_norm v]
   change _=_*‖x‖*‖y‖
   rw [← Complex.norm_mul_cos_arg x,← Complex.norm_mul_sin_arg x,
     ← Complex.norm_mul_cos_arg y,← Complex.norm_mul_sin_arg y]
   ring
 change |det2 u v|= Real.sin θ*‖u‖*‖v‖∧
   ⟪u,v⟫_ℝ= Real.cos θ*‖u‖*‖v‖
 refine ⟨by rw [hdet,abs_of_nonneg (by positivity)],?_⟩
 rw [PiLp.inner_apply,Fin.sum_univ_two,hc,Real.cos_sub,
   ← asComplex_norm u,← asComplex_norm v]
 simp only [RCLike.inner_apply]
 change y.re*x.re+y.im*x.im=_*‖x‖*‖y‖
 rw [← Complex.norm_mul_cos_arg x,← Complex.norm_mul_sin_arg x,
   ← Complex.norm_mul_cos_arg y,← Complex.norm_mul_sin_arg y]
 ring
private lemma dartGap_add_reverse {a b:P2×P2} (h:dartArg a≠dartArg b):
   dartGap a b+dartGap b a=2*π:=by
 unfold dartGap
 rcases h.lt_or_gt with h | h
 · rw [if_neg h.not_ge,if_pos h.le]
   ring
 · rw [if_pos h.le,if_neg h.not_ge]
   ring
private lemma det2_mul_det2 (a b u v:P2):
   det2 a b*det2 u v= ⟪a,u⟫_ℝ * ⟪b,v⟫_ℝ - ⟪a,v⟫_ℝ * ⟪b,u⟫_ℝ:=by
 simp [det2,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_two]
 ring
private lemma asComplex_normSq (u:P2):Complex.normSq (asComplex u)=‖u‖^2:=by
 rw [Complex.normSq_apply,EuclideanSpace.norm_sq_eq]
 simp [asComplex,Fin.sum_univ_two,pow_two]
private lemma norm_asComplex (u:P2):‖asComplex u‖=‖u‖:=by
 rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),Complex.sq_norm,asComplex_normSq]
private lemma asComplex_div_re (u v:P2):
   (asComplex v/asComplex u).re= ⟪u,v⟫_ℝ/‖u‖^2:=by
 rw [Complex.div_re,asComplex_normSq]
 simp [asComplex,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_two]
 ring
private lemma inner_eq_cos_mul_norms {u v:P2} (hu:u≠0) (hv:v≠0):
   ⟪u,v⟫_ℝ= Real.cos (asComplex v/asComplex u).arg*‖u‖*‖v‖:=by
 have hzu:asComplex u≠0:=asComplex_ne_zero hu
 have hzv:asComplex v≠0:=asComplex_ne_zero hv
 have hcos:=Complex.cos_arg (div_ne_zero hzv hzu)
 rw [asComplex_div_re,norm_div,norm_asComplex,norm_asComplex] at hcos
 have hnu:‖u‖≠0:=norm_ne_zero_iff.mpr hu
 have hnv:‖v‖≠0:=norm_ne_zero_iff.mpr hv
 rw [hcos]
 field_simp [hnu,hnv]
private lemma finRotate_val {b:ℕ} (hb:2≤ b) (i:Fin b):
   (finRotate b i).1=(i.1+1) % b:=by
 cases b with
 | zero => omega
 | succ n =>
   rw [finRotate_apply,Fin.val_add]
   have h1:(1:Fin (n+1)).1=1:=by
     show 1 % (n+1)=1
     exact Nat.mod_eq_of_lt (by omega)
   rw [h1]
end H1Planar
open Set Metric Real Finset
open scoped BigOperators Classical
namespace H1Planar
lemma sum_orbit_filter_cards {α:Type*} [Fintype α] (φ:Equiv.Perm α)
   (R:Finset α):
   ∑ F∈orbitsOf φ,(F.filter (fun d => d∈R)).card= R.card:=by
 classical
 simpa [Finset.sum_boole,Finset.filter_mem_eq_inter]
   using (sum_orbitsOf φ (fun d => if d∈R then (1:ℕ) else 0))
lemma CombMap.inner_face_excess {V:Finset P2} {E:Finset (P2×P2)}
   (M:CombMap V E) (P:Finset P2) (eI:ℕ) (O:Finset {z // z∈E})
   (hP:P⊆V) (hO:O∈orbitsOf M.phi) (houter:O.card= P.card)
   (hedges:E.card=2*P.card+2*eI)
   (he:2*V.card+2*orbitCount M.phi= E.card+4):
   ∑ F∈(orbitsOf M.phi).erase O,((F.card:ℤ) - 4)=
     (P.card:ℤ) - 4 - 2*((eI:ℤ) - 2*(V \ P).card):=by
 classical
 let Fs:=(orbitsOf M.phi).erase O
 have hsum:(∑ F∈Fs,F.card)+O.card= E.card:=by
   rw [Finset.sum_erase_add _ _ hO,sum_orbit_cards,Fintype.card_coe]
 have hfc:Fs.card+1= orbitCount M.phi:=by
   rw [orbitCount_eq_card_orbitsOf]
   exact Finset.card_erase_add_one hO
 have hVC:(V \ P).card+P.card= V.card:=
   Finset.card_sdiff_add_card_eq_card hP
 have hv:((V \ P).card:ℤ)+P.card= V.card:=by exact_mod_cast hVC
 have hf:(Fs.card:ℤ)+1= orbitCount M.phi:=by exact_mod_cast hfc
 have hd:(∑ F∈Fs,(F.card:ℤ))+O.card= E.card:=by exact_mod_cast hsum
 have hEuler:2*(V.card:ℤ)+2*orbitCount M.phi= E.card+4:=by exact_mod_cast he
 have hE:(E.card:ℤ)=2*P.card+2*eI:=by exact_mod_cast hedges
 have hOS:(O.card:ℤ)= P.card:=by exact_mod_cast houter
 change ∑ F∈Fs,((F.card:ℤ) - 4)=_
 rw [Finset.sum_sub_distrib]
 simp only [Finset.sum_const,nsmul_eq_mul]
 linarith

/- Balance of inner bars and sectors on a closed rim -/
private structure ClosedRimBalanceData {V:Finset P2} {E:Finset (P2×P2)}
   (M:CombMap V E) (P:Finset P2) where
 pins_subset:P⊆V
 outer:Finset {z // z∈E}
 outer_mem:outer∈orbitsOf M.phi
 outer_length:outer.card= P.card
 opposite_disjoint:Disjoint outer (outer.image M.alpha)
 pin_darts:∀ d:{z // z∈E},
   d∈outer∪outer.image M.alpha↔d.val.1∈P∧d.val.2∈P
theorem CombMap.closed_rim_bar_balance_with_spokes {V:Finset P2} {E:Finset (P2×P2)}
   (M:CombMap V E) (P:Finset P2) (rim:ClosedRimBalanceData M P) (eI:ℕ)
   (hI:((Finset.univ:Finset {z // z∈E}).filter
     (fun d => ¬ (d.val.1∈P∧d.val.2∈P))).card=2*eI)
   (he:2*V.card+2*orbitCount M.phi= E.card+4):
   let Fs:=(orbitsOf M.phi).erase rim.outer
   let R:=rim.outer.image M.alpha
   let S:=Fs.filter (fun F => (F.filter (fun d => d∈R)).Nonempty)
   let G:=Fs.filter (fun F => ¬ (F.filter (fun d => d∈R)).Nonempty)
   let spokes:=fun F:Finset {z // z∈E} => (F.filter (fun d =>
     (d.val.1∈P∧d.val.2∉P)∨(d.val.1∉P∧d.val.2∈P))).card
   2*((eI:ℤ) - 2*(V \ P).card)=
     (∑ F∈S,(4 - ((F.filter
       (fun d => d.val.1∉P∧d.val.2∉P)).card:ℤ) - spokes F)) - 4 -
     ∑ F∈G,((F.card:ℤ) - 4):=by
 classical
 intro Fs R S G spokes
 let O:=rim.outer
 let a (F:Finset {z // z∈E}):=(F.filter (fun d => d∈R)).card
 let c (F:Finset {z // z∈E}):=
   (F.filter (fun d => d.val.1∉P∧d.val.2∉P)).card
 have hR:R.card= P.card:=by
   dsimp only [R]
   rw [Finset.card_image_of_injective _ M.alpha.injective,rim.outer_length]
 have hpin:(Finset.univ.filter (fun d:{z // z∈E} =>
     d.val.1∈P∧d.val.2∈P))= O∪R:=by
   ext d
   simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using (rim.pin_darts d).symm
 have hedges:E.card=2*P.card+2*eI:=by
   have hh:=Finset.card_filter_add_card_filter_not
     (s:=(Finset.univ:Finset {z // z∈E})) (fun d => d.val.1∈P∧d.val.2∈P)
   rw [hpin,Finset.card_union_of_disjoint rim.opposite_disjoint,hR,hI,Finset.card_univ,
     Fintype.card_coe] at hh
   change O.card+P.card+2*eI= E.card at hh
   rw [rim.outer_length] at hh
   omega
 have without_outer (F:Finset {z // z∈E}) (hF:F∈Fs):Disjoint F O:=by
   have h:=Finset.mem_erase.mp hF
   exact orbitsOf_disjoint M.phi h.2 rim.outer_mem h.1
 have haO:a O=0:=by
   apply Finset.card_eq_zero.mpr
   apply Finset.eq_empty_iff_forall_notMem.mpr
   intro d hd
   exact Finset.disjoint_left.mp rim.opposite_disjoint
     (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2
 have haFs:∑ F∈Fs,a F= P.card:=by
   have hh:=Finset.sum_erase_add (orbitsOf M.phi) a rim.outer_mem
   change (∑ F∈Fs,a F)+a O=∑ F∈orbitsOf M.phi,a F at hh
   rw [haO,add_zero] at hh
   rw [hh]
   have hsum:∑ F∈orbitsOf M.phi,a F= R.card:=by
     refine Eq.trans ?_ (sum_orbit_filter_cards M.phi R)
     apply Finset.sum_congr rfl
     intro F _
     dsimp only [a]
     exact congrArg Finset.card (Finset.ext (fun d => by simp only [Finset.mem_filter]))
   exact hsum.trans hR
 have haS:∑ F∈S,a F= P.card:=by
   have hh:=Finset.sum_filter_add_sum_filter_not Fs
     (fun F => (F.filter (fun d => d∈R)).Nonempty) a
   change (∑ F∈S,a F)+(∑ F∈G,a F)=∑ F∈Fs,a F at hh
   have hz:∑ F∈G,a F=0:=by
     apply Finset.sum_eq_zero
     intro F hF
     exact Finset.card_eq_zero.mpr
       (Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hF).2)
   rwa [hz,add_zero,haFs] at hh
 have hsector (F:Finset {z // z∈E}) (hF:F∈S):
     F.card= a F+c F+spokes F:=by
   have hFs:=(Finset.mem_filter.mp hF).1
   let pp (d:{z // z∈E}):=d.val.1∈P∧d.val.2∈P
   let zz (d:{z // z∈E}):=d.val.1∉P∧d.val.2∉P
   have hpart:=Finset.card_filter_add_card_filter_not (s:=F) pp
   have hpart':=Finset.card_filter_add_card_filter_not (s:=F.filter (fun d => ¬ pp d)) zz
   have hpp:F.filter pp= F.filter (fun d => d∈R):=by
     ext d
     simp only [Finset.mem_filter]
     refine and_congr_right (fun hd => ?_)
     dsimp only [pp]
     rw [← rim.pin_darts d,Finset.mem_union]
     exact or_iff_right (fun h => Finset.disjoint_left.mp (without_outer F hFs) hd h)
   have hzz:(F.filter (fun d => ¬ pp d)).filter zz= F.filter zz:=by
     ext d
     simp only [Finset.mem_filter,pp,zz]
     tauto
   have hsp:(F.filter (fun d => ¬ pp d)).filter (fun d => ¬ zz d)=
       F.filter (fun d => (d.val.1∈P∧d.val.2∉P) ∨
         (d.val.1∉P∧d.val.2∈P)):=by
     ext d
     simp only [Finset.mem_filter,pp,zz]
     tauto
   rw [hpp] at hpart
   rw [hzz,hsp] at hpart'
   change a F+_= F.card at hpart
   change c F+spokes F=_ at hpart'
   omega
 have hsplit:=Finset.sum_filter_add_sum_filter_not Fs
   (fun F => (F.filter (fun d => d∈R)).Nonempty) (fun F => (F.card:ℤ) - 4)
 change (∑ F∈S,((F.card:ℤ) - 4))+(∑ F∈G,((F.card:ℤ) - 4))=
   ∑ F∈Fs,((F.card:ℤ) - 4) at hsplit
 have hS:∑ F∈S,((F.card:ℤ) - 4)=
     (P.card:ℤ) - ∑ F∈S,(4 - (c F:ℤ) - spokes F):=by
   have has:∑ F∈S,(a F:ℤ)= P.card:=by exact_mod_cast haS
   rw [← has,← Finset.sum_sub_distrib]
   apply Finset.sum_congr rfl
   intro F hF
   have hf:(F.card:ℤ)= a F+c F+spokes F:=by exact_mod_cast hsector F hF
   linarith
 have hb:=M.inner_face_excess P eI O rim.pins_subset rim.outer_mem rim.outer_length hedges he
 change ∑ F∈Fs,((F.card:ℤ) - 4)=
     (P.card:ℤ) - 4 - 2*((eI:ℤ) - 2*(V \ P).card) at hb
 rw [hS,hb] at hsplit
 change 2*((eI:ℤ) - 2*(V \ P).card)=
   (∑ F∈S,(4 - (c F:ℤ) - spokes F)) - 4 - ∑ F∈G,((F.card:ℤ) - 4)
 linarith
theorem CombMap.closed_rim_bar_balance {V:Finset P2} {E:Finset (P2×P2)}
   (M:CombMap V E) (P:Finset P2) (rim:ClosedRimBalanceData M P) (eI:ℕ)
   (hI:((Finset.univ:Finset {z // z∈E}).filter
     (fun d => ¬ (d.val.1∈P∧d.val.2∈P))).card=2*eI)
   (hspokes:∀ F∈(orbitsOf M.phi).erase rim.outer,
   (F.filter (fun d => d∈rim.outer.image M.alpha)).Nonempty→
   (F.filter (fun d =>
     (d.val.1∈P∧d.val.2∉P)∨(d.val.1∉P∧d.val.2∈P))).card=2)
   (he:2*V.card+2*orbitCount M.phi= E.card+4):
   let Fs:=(orbitsOf M.phi).erase rim.outer
   let R:=rim.outer.image M.alpha
   let S:=Fs.filter (fun F => (F.filter (fun d => d∈R)).Nonempty)
   let G:=Fs.filter (fun F => ¬ (F.filter (fun d => d∈R)).Nonempty)
   2*((eI:ℤ) - 2*(V \ P).card)=
     (∑ F∈S,(2 - ((F.filter
       (fun d => d.val.1∉P∧d.val.2∉P)).card:ℤ))) - 4 -
     ∑ F∈G,((F.card:ℤ) - 4):=by
 classical
 intro Fs R S G
 have h:=M.closed_rim_bar_balance_with_spokes P rim eI hI he
 dsimp only at h
 have hs:(∑ F∈S,(4 - ((F.filter
     (fun d => d.val.1∉P∧d.val.2∉P)).card:ℤ) -
     ((F.filter (fun d =>
       (d.val.1∈P∧d.val.2∉P)∨(d.val.1∉P∧d.val.2∈P))).card:ℤ)))=
     ∑ F∈S,(2 - ((F.filter (fun d => d.val.1∉P∧d.val.2∉P)).card:ℤ)):=by
   apply Finset.sum_congr rfl
   intro F hF
   obtain ⟨hFs,hmeet⟩:=Finset.mem_filter.mp hF
   rw [hspokes F hFs hmeet]
   push_cast
   ring
 change 2*((eI:ℤ) - 2*(V \ P).card)=
   (∑ F∈S,(4 - ((F.filter
     (fun d => d.val.1∉P∧d.val.2∉P)).card:ℤ) -
     ((F.filter (fun d =>
       (d.val.1∈P∧d.val.2∉P)∨(d.val.1∉P∧d.val.2∈P))).card:ℤ))) - 4 -
   ∑ F∈G,((F.card:ℤ) - 4) at h
 rwa [hs] at h
end H1Planar
open Set Metric Real Finset
open scoped InnerProductSpace BigOperators Classical

/- Nearest sides, winding numbers and deletion of darts -/
namespace H1Planar.L3Two
lemma near_angle_projection {μ h:ℝ} {k:ℕ}
   (hμ:0≤μ) (hμmax:μ≤3/2)
   (hh:h≤4) (hk:1≤ k)
   (hcount:100*μ≤(k:ℝ)+1/2):
   h*sin μ < (k:ℝ)*cos μ:=by
 have hp:=Real.pi_gt_d2
 have hμpi:μ≤π/2:=by linarith
 have hs:0≤ sin μ:=Real.sin_nonneg_of_nonneg_of_le_pi hμ (by linarith)
 have hc:0≤ cos μ:=Real.cos_nonneg_of_mem_Icc ⟨by linarith,hμpi⟩
 have hh':h*sin μ≤4*sin μ:=mul_le_mul_of_nonneg_right hh hs
 have hk':(1:ℝ)≤ k:=by exact_mod_cast hk
 by_cases hsmall:μ≤1/5
 · have hs':sin μ≤1/5:=(Real.sin_le hμ).trans hsmall
   have hc':(9:ℝ)/10≤ cos μ:=by
     have hμsq:μ^2≤1/25:=by nlinarith
     linarith [Real.one_sub_sq_div_two_le_cos (x:=μ)]
   have hkcos:=mul_le_mul_of_nonneg_right hk' hc
   linarith
 by_cases hmid:μ≤1
 · have hc':(1:ℝ)/2≤ cos μ:=by
     have hμsq:μ^2≤1:=by nlinarith
     linarith [Real.one_sub_sq_div_two_le_cos (x:=μ)]
   have hk19:(19:ℝ)≤ k:=by linarith
   have hkcos:=mul_le_mul_of_nonneg_right hk19 hc
   linarith [Real.sin_le_one μ]
 · have hc':(1:ℝ)/24 < cos μ:=by
     have hmul:(3:ℝ)/π < 23/24:=
       (div_lt_iff₀ Real.pi_pos).2 (by linarith)
     have hdiv:2/π*μ≤3/π:=by
       calc
         2/π*μ≤2/π*(3/2):=
           mul_le_mul_of_nonneg_left hμmax (by positivity)
         _=3/π:=by ring
     linarith [Real.one_sub_mul_le_cos hμ hμpi]
   have hk99:(99:ℝ)≤ k:=by linarith
   have hkcos:=mul_le_mul_of_nonneg_right hk99 hc
   linarith [Real.sin_le_one μ]
lemma far_angle_indices (θ:ℕ→ℝ) {n:ℕ}
   (hzero:θ 0=0) (hlarge:(3:ℝ)/2≤θ n)
   (hmono:Monotone θ)
   (hstep:∀ i < n,θ (i+1)≤θ i+1/100):
   ∃ B:Finset ℕ,B⊆Finset.Ioo 0 n∧B.card=17∧
     ∀ i∈B,π/6≤θ n - θ i∧θ n - θ i≤π/6+1/4:=by
 let L:=θ n - π/6 - 1/4
 have hL:0 < L:=by dsimp [L]; linarith [Real.pi_le_four]
 have hLn:L≤θ n:=by dsimp [L]; linarith [Real.pi_pos]
 have hex:∃ i:ℕ,L≤θ i:=⟨n,hLn⟩
 let j:=Nat.find hex
 have hj:L≤θ j:=Nat.find_spec hex
 have hjn:j≤ n:=Nat.find_min' hex hLn
 have hjpos:0 < j:=by
   by_contra! h
   have hz:j=0:=by omega
   rw [hz,hzero] at hj
   linarith
 have hjprev:θ (j - 1) < L:=lt_of_not_ge (Nat.find_min hex (m:=j - 1) (by omega))
 have hjstep:=hstep (j - 1) (by omega)
 rw [show j - 1+1= j by omega] at hjstep
 have hjhi:θ j < L+1/100:=by linarith
 have hchain (q:ℕ) (hq:j+q≤ n):
     θ (j+q)≤θ j+(q:ℝ)/100:=by
   induction q with
   | zero => simp
   | succ q ih =>
     have h:=hstep (j+q) (by omega)
     have hi:=ih (by omega)
     rw [show j+q+1= j+(q+1) by omega] at h
     push_cast
     linarith
 have hj16:j+16 < n:=by
   by_contra! hn
   have h:=hchain (n - j) (by omega)
   rw [show j+(n - j)= n by omega] at h
   have hc:((n - j:ℕ):ℝ)≤16:=by exact_mod_cast (show n - j≤16 by omega)
   dsimp [L] at hjhi
   linarith [Real.pi_pos]
 refine ⟨Finset.Icc j (j+16),?_,by simp; omega,?_⟩
 · intro i hi
   have h:=Finset.mem_Icc.mp hi
   exact Finset.mem_Ioo.mpr ⟨by omega,by omega⟩
 · intro i hi
   have h:=Finset.mem_Icc.mp hi
   have hhi:=hchain (i - j) (by omega)
   rw [show j+(i - j)= i by omega] at hhi
   have hc:((i - j:ℕ):ℝ)≤16:=by exact_mod_cast (show i - j≤16 by omega)
   have hlo:=hj.trans (hmono h.1)
   dsimp [L] at hjhi hlo
   constructor <;> linarith
lemma far_side_projection (θ:ℕ→ℝ) {n:ℕ} {t h:ℝ}
   (hzero:θ 0=0) (hlarge:(3:ℝ)/2≤θ n) (hpi:θ n≤π)
   (hmono:Monotone θ)
   (hstep:∀ i < n,θ (i+1)≤θ i+1/100)
   (ht:t≤1) (hh:0≤ h) (hh':h≤4):
   h < h*cos (θ n)+(1 - t)*sin (θ n) +
     ∑ i∈Finset.Ioo 0 n,sin (θ n - θ i):=by
 obtain ⟨B,hBsub,hBcard,hB⟩:=far_angle_indices θ hzero hlarge hmono hstep
 have hnon (i:ℕ) (hi:i∈Finset.Ioo 0 n):0≤ sin (θ n - θ i):=
   Real.sin_nonneg_of_nonneg_of_le_pi
     (sub_nonneg.mpr (hmono (Finset.mem_Ioo.mp hi).2.le))
     (by have:=hmono (Nat.zero_le i); linarith)
 have hBsum:(17:ℝ)/2≤∑ i∈B,sin (θ n - θ i):=by
   calc
     (17:ℝ)/2=∑ _i∈B,(1:ℝ)/2:=by simp [hBcard]; norm_num
     _≤∑ i∈B,sin (θ n - θ i):=by
       apply Finset.sum_le_sum
       intro i hi
       rw [← Real.sin_pi_div_six]
       exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
         (by linarith [(hB i hi).2,Real.pi_gt_three]) (hB i hi).1
 have hsum:(17:ℝ)/2≤∑ i∈Finset.Ioo 0 n,sin (θ n - θ i):=
   hBsum.trans (Finset.sum_le_sum_of_subset_of_nonneg hBsub fun i hi _ => hnon i hi)
 have hc:-h≤ h*cos (θ n):=by
   simpa using mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (θ n)) hh
 have ht':0≤(1 - t)*sin (θ n):=
   mul_nonneg (sub_nonneg.mpr ht)
     (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hpi)
 linarith
private noncomputable def chainSideDistance (θ:ℕ→ℝ) (t h:ℝ) (j:ℕ):ℝ:=
 h*cos (θ j) - t*sin (θ j)+∑ i∈Finset.range j,sin (θ j - θ i)
lemma chainSideDistance_step (θ:ℕ→ℝ) (t h:ℝ) (j:ℕ):
   let μ:=(θ (j+1)+θ j)/2
   let a:=(θ (j+1) - θ j)/2
   chainSideDistance θ t h (j+1) - chainSideDistance θ t h j=
     2*sin a *
       ((1 - t)*cos μ - h*sin μ +
         ∑ i∈Finset.range j,cos (μ - θ i) - cos μ+cos (μ - θ j)):=by
 intro μ a
 have ha:θ (j+1)=μ+a:=by dsimp [μ,a]; ring
 have hb:θ j=μ - a:=by dsimp [μ,a]; ring
 have hs (x:ℝ):sin (θ (j+1) - x) - sin (θ j - x)=
     2*sin a*cos (μ - x):=by
   rw [show θ (j+1) - x=(μ - x)+a by linarith only [ha],
       show θ j - x=(μ - x) - a by linarith only [hb]]
   simp only [sin_add,sin_sub]
   ring
 have hs0:sin (θ (j+1)) - sin (θ j)=2*sin a*cos μ:=by
   simpa using hs 0
 have hc:cos (θ (j+1)) - cos (θ j)= -(2*sin a*sin μ):=by
   rw [ha,hb,cos_add,cos_sub]
   ring
 have hj:sin (θ (j+1) - θ j)=2*sin a*cos (μ - θ j):=by
   simpa using hs (θ j)
 have hsum:(∑ i∈Finset.range j,sin (θ (j+1) - θ i)) -
     (∑ i∈Finset.range j,sin (θ j - θ i))=
     2*sin a*∑ i∈Finset.range j,cos (μ - θ i):=by
   rw [← Finset.sum_sub_distrib,Finset.mul_sum]
   exact Finset.sum_congr rfl fun i _ => hs (θ i)
 unfold chainSideDistance
 rw [Finset.sum_range_succ,hj]
 linear_combination h*hc - t*hs0+hsum
lemma near_side_step (θ:ℕ→ℝ) {j:ℕ} {t h:ℝ}
   (hzero:θ 0=0) (hmono:StrictMono θ)
   (hstep:∀ i < j+1,θ (i+1)≤θ i+1/100)
   (hj:1≤ j) (hsmall:θ (j+1)≤3/2)
   (ht:t≤1) (hh:h≤4):
   chainSideDistance θ t h j < chainSideDistance θ t h (j+1):=by
 let μ:=(θ (j+1)+θ j)/2
 let a:=(θ (j+1) - θ j)/2
 have hθ0 (i:ℕ):0≤θ i:=hzero ▸ hmono.monotone (Nat.zero_le i)
 have hθj:θ j < θ (j+1):=hmono (by omega)
 have hμ:0≤μ:=by dsimp [μ]; linarith [hθ0 j]
 have hμmax:μ≤3/2:=by dsimp [μ]; linarith
 have ha:0 < sin a:=Real.sin_pos_of_pos_of_lt_pi (by dsimp [a]; linarith)
   (by dsimp [a]; linarith [hstep j (by omega),Real.pi_gt_three])
 have hc:0≤ cos μ:=Real.cos_nonneg_of_mem_Icc
   ⟨by linarith [Real.pi_pos],by linarith [Real.pi_gt_three]⟩
 have hθbound (i:ℕ) (hi:i≤ j+1):θ i≤(i:ℝ)/100:=by
   induction i with
   | zero => simp [hzero]
   | succ i ih =>
     have h:=hstep i (by omega)
     have hi':=ih (by omega)
     push_cast
     linarith
 have hcount:100*μ≤(j:ℝ)+1/2:=by
   have h₁:=hθbound j (by omega)
   have h₂:=hθbound (j+1) le_rfl
   push_cast at h₂
   dsimp [μ]
   linarith
 have hp:=near_angle_projection hμ hμmax hh hj hcount
 have hcos (i:ℕ) (hi:i≤ j):cos μ≤ cos (μ - θ i):=by
   have h₁:=hmono.monotone hi
   have h₂:=hθ0 i
   exact Real.cos_le_cos_of_nonneg_of_le_pi
     (by dsimp [μ]; linarith) (by linarith [Real.pi_gt_three]) (by linarith)
 have hsum:(j:ℝ)*cos μ≤∑ i∈Finset.range j,cos (μ - θ i):=by
   calc
     (j:ℝ)*cos μ=∑ _i∈Finset.range j,cos μ:=by simp
     _≤∑ i∈Finset.range j,cos (μ - θ i):=
       Finset.sum_le_sum fun i hi => hcos i (Finset.mem_range.mp hi).le
 have hd:0 < (1 - t)*cos μ - h*sin μ +
     (∑ i∈Finset.range j,cos (μ - θ i)) - cos μ+cos (μ - θ j):=by
   have ht':=mul_nonneg (sub_nonneg.mpr ht) hc
   linarith [hcos j le_rfl]
 apply sub_pos.mp
 rw [chainSideDistance_step]
 exact mul_pos (mul_pos (by norm_num) ha) hd
theorem nearestSide_forward (θ:ℕ→ℝ) {n:ℕ} {t h:ℝ}
   (hzero:θ 0=0) (hmono:StrictMono θ)
   (hstep:∀ i < n,θ (i+1)≤θ i+1/100)
   (hn:2≤ n) (hpi:θ n≤π)
   (ht:t≤1) (hh:0≤ h) (hh':h≤4)
   (hadj:h≤ chainSideDistance θ t h 1):
   h < chainSideDistance θ t h n:=by
 by_cases hlarge:(3:ℝ)/2≤θ n
 · have h:=far_side_projection θ hzero hlarge hpi hmono.monotone hstep ht hh hh'
   have hset:Finset.range n= insert 0 (Finset.Ioo 0 n):=by
     ext i
     simp only [Finset.mem_range,Finset.mem_insert,Finset.mem_Ioo]
     omega
   unfold chainSideDistance
   rw [hset,Finset.sum_insert (by simp),hzero,sub_zero]
   linarith
 · have hs (j:ℕ) (hj:1≤ j) (hjn:j < n):
       chainSideDistance θ t h j < chainSideDistance θ t h (j+1):=
     near_side_step θ hzero hmono (fun i hi => hstep i (by omega)) hj
       ((hmono.monotone (by omega:j+1≤ n)).trans (le_of_not_ge hlarge)) ht hh'
   have hlt:StrictMonoOn (chainSideDistance θ t h) (Set.Icc 1 n):=by
     intro i hi j hj hij
     induction j,hij using Nat.le_induction with
     | base => exact hs i hi.1 (by have:=hj.2; omega)
     | succ j hij ih =>
       exact (ih ⟨by have:=hi.1; omega,by have:=hj.2; omega⟩).trans
         (hs j (by have:=hi.1; omega) (by have:=hj.2; omega))
   exact hadj.trans_lt (hlt ⟨le_rfl,by omega⟩ ⟨by omega,le_rfl⟩ (by omega))
lemma neighbor_coordinate (θ:ℕ→ℝ) {t h:ℝ}
   (hzero:θ 0=0) (hpos:0 < θ 1) (hstep:θ 1≤1/100):
   h≤ chainSideDistance θ t h 1↔t≤1 - h*tan (θ 1/2):=by
 have hp:0 < θ 1/2:=by linarith
 have hs:0 < sin (θ 1/2):=
   Real.sin_pos_of_pos_of_lt_pi hp (by linarith [Real.pi_gt_three])
 have hc:0 < cos (θ 1/2):=
   Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith [Real.pi_gt_three]⟩
 have hbase:chainSideDistance θ t h 0= h:=by simp [chainSideDistance,hzero]
 have he:=chainSideDistance_step θ t h 0
 simp [hzero,hbase] at he
 rw [← sub_nonneg,he,mul_nonneg_iff_of_pos_left (mul_pos (by norm_num) hs)]
 rw [Real.tan_eq_sin_div_cos,← mul_div_assoc]
 constructor
 · intro hn
   have hab:h*sin (θ 1/2)/cos (θ 1/2)≤1 - t:=
     (div_le_iff₀ hc).2 (by linarith)
   linarith
 · intro hn
   have hab:=(div_le_iff₀ hc).mp (show
     h*sin (θ 1/2)/cos (θ 1/2)≤1 - t by linarith)
   linarith
lemma depth_change_of_attaining_sides {ι:Type*}
   (q ν:ι→P2) {P v:P2} {d₀ d₁ ε:ℝ} {i j:ι}
   (h₀:d₀= ⟪P - q i,ν i⟫_ℝ)
   (h₁:d₁= ⟪P+v - q j,ν j⟫_ℝ)
   (hm₀:d₀≤ ⟪P - q j,ν j⟫_ℝ)
   (hm₁:d₁≤ ⟪P+v - q i,ν i⟫_ℝ)
   (hν:‖ν j - ν i‖≤2*ε):
   d₀+⟪v,ν i⟫_ℝ - 2*ε*‖v‖≤ d₁∧
     d₁≤ d₀+⟪v,ν i⟫_ℝ:=by
 have he (k:ι):⟪P+v - q k,ν k⟫_ℝ=
     ⟪P - q k,ν k⟫_ℝ+⟪v,ν k⟫_ℝ:=by
   rw [show P+v - q k=(P - q k)+v by abel,inner_add_left]
 rw [he i,← h₀] at hm₁
 refine ⟨?_,hm₁⟩
 have hC:|⟪v,ν j - ν i⟫_ℝ|≤‖v‖*(2*ε):=
   (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hν (norm_nonneg _))
 have hl:=(abs_le.mp hC).1
 rw [inner_sub_right] at hl
 rw [he j] at h₁
 linarith
theorem deletion_sameCycle_iff {V:Finset P2} {E:Finset (P2×P2)}
   (M:CombMap V E) (d:{z // z∈E})
   (M':CombMap V ((E.erase d.1).erase (M.alpha d).1))
   (hsep:¬ M.phi.SameCycle d (M.alpha d)):
   let r:=M.alpha d
   let F:=(E.erase d.1).erase r.1
   let lift (a:{z // z∈F}):{z // z∈E}:=
     ⟨a.1,Finset.mem_of_mem_erase (Finset.mem_of_mem_erase a.2)⟩
   (∀ a,(M'.sigma a).1= if M.sigma (lift a)= d then (M.sigma d).1
     else if M.sigma (lift a)= r then (M.sigma r).1 else (M.sigma (lift a)).1)→
   (∀ a b,M.phi.SameCycle (lift a) (lift b)→M'.phi.SameCycle a b)→
   ∀ a b,M'.phi.SameCycle a b ↔
     M.phi.SameCycle (lift a) (lift b) ∨
     (M.phi.SameCycle (lift a) d∧M.phi.SameCycle (lift b) r) ∨
     (M.phi.SameCycle (lift a) r∧M.phi.SameCycle (lift b) d):=by
 classical
 intro r F lift hσ hsc a b
 let old:=M.phi
 let face (x:{z // z∈E}):=
   if old.SameCycle x r then orbitOf old d else orbitOf old x
 have cycle (x:{z // z∈E}):old.SameCycle x (old x):=⟨1,by simp⟩
 have face_eq {x y:{z // z∈E}} (h:old.SameCycle x y):face x= face y:=by
   have hr:old.SameCycle x r↔old.SameCycle y r:=
     ⟨h.symm.trans,h.trans⟩
   simp only [face,hr]
   exact if_congr Iff.rfl rfl ((orbitOf_eq_iff old).mpr h)
 have fdr:face d= face r:=by
   simp [face,old,r,Equiv.Perm.SameCycle.rfl]
 have lift_step (x:{z // z∈F}):
     lift (M'.phi x)= if old (lift x)= d then old r
       else if old (lift x)= r then old d else old (lift x):=by
   apply Subtype.ext
   have h:=hσ (M'.alpha x)
   have hα:lift (M'.alpha x)= M.alpha (lift x):=by apply Subtype.ext; rfl
   rw [hα] at h
   change (M'.sigma (M'.alpha x)).1=
     (if old (lift x)= d then (old r).1
       else if old (lift x)= r then (old d).1 else (old (lift x)).1) at h
   change (M'.sigma (M'.alpha x)).1=_
   rw [h]
   by_cases hd:old (lift x)= d
   · simp [hd]
   · by_cases hr:old (lift x)= r <;> simp [hd,hr,show r≠d from M.alpha_ne_self d]
 have face_step (x:{z // z∈F}):face (lift x)= face (lift (M'.phi x)):=by
   rw [lift_step]
   split_ifs with h₁ h₂
   · exact (face_eq ((cycle _).trans (h₁ ▸ Equiv.Perm.SameCycle.rfl))).trans
       (fdr.trans (face_eq (cycle r)))
   · exact (face_eq ((cycle _).trans (h₂ ▸ Equiv.Perm.SameCycle.rfl))).trans
       (fdr.symm.trans (face_eq (cycle d)))
   · exact face_eq (cycle _)
 have merged:∃ x y:{z // z∈F},
     old.SameCycle (lift x) d∧old.SameCycle (lift y) r∧M'.phi.SameCycle x y:=by
   let p:=old.symm d
   have hp:old p= d:=old.apply_symm_apply _
   have hpcycle:old.SameCycle p d:=hp ▸ cycle p
   have hpd:p≠d:=fun h => M.phi_ne_self d (h ▸ hp)
   have hpr:p≠r:=fun h => hsep (h ▸ hpcycle).symm
   let x:{z // z∈F}:=⟨p.1,Finset.mem_erase.mpr
     ⟨fun h => hpr (Subtype.ext h),Finset.mem_erase.mpr ⟨fun h => hpd (Subtype.ext h),p.2⟩⟩⟩
   have hxp:lift x= p:=by apply Subtype.ext; rfl
   have hs:lift (M'.phi x)= old r:=by rw [lift_step,hxp,hp,if_pos rfl]
   refine ⟨x,M'.phi x,hxp.symm ▸ hpcycle,?_,⟨1,by simp⟩⟩
   rw [hs]
   exact (cycle r).symm
 constructor
 · intro h
   obtain ⟨n,hn⟩:=h.exists_nat_pow_eq
   have hpow (k:ℕ):face (lift a)= face (lift ((M'.phi^k) a)):=by
     induction k with
     | zero => rfl
     | succ k ih =>
       rw [pow_succ',Equiv.Perm.mul_apply]
       exact ih.trans (face_step _)
   have hf:=hpow n
   rw [hn] at hf
   by_cases ha:old.SameCycle (lift a) r <;> by_cases hb:old.SameCycle (lift b) r
   · exact Or.inl (ha.trans hb.symm)
   · rw [show face (lift a)= orbitOf old d by simp [face,ha],
         show face (lift b)= orbitOf old (lift b) by simp [face,hb]] at hf
     exact Or.inr (Or.inr ⟨ha,((orbitOf_eq_iff old).mp hf).symm⟩)
   · rw [show face (lift a)= orbitOf old (lift a) by simp [face,ha],
         show face (lift b)= orbitOf old d by simp [face,hb]] at hf
     exact Or.inr (Or.inl ⟨(orbitOf_eq_iff old).mp hf,hb⟩)
   · rw [show face (lift a)= orbitOf old (lift a) by simp [face,ha],
         show face (lift b)= orbitOf old (lift b) by simp [face,hb]] at hf
     exact Or.inl ((orbitOf_eq_iff old).mp hf)
 · rintro (h | ⟨ha,hb⟩ | ⟨ha,hb⟩)
   · exact hsc a b h
   · obtain ⟨x,y,hxd,hyr,hxy⟩:=merged
     exact (hsc a x (ha.trans hxd.symm)).trans (hxy.trans (hsc y b (hyr.trans hb.symm)))
   · obtain ⟨x,y,hxd,hyr,hxy⟩:=merged
     exact (hsc a y (ha.trans hyr.symm)).trans (hxy.symm.trans (hsc x b (hxd.trans hb.symm)))
theorem geometric_deletion_sameCycle_iff {V:Finset P2} {E:Finset (P2×P2)}
   (hE:NonCrossing V E) (d:{z // z∈E}) (hV:2≤ V.card)
   (he:2*V.card+2*orbitCount hE.toCombMap.phi= E.card+4)
   (hc:GraphConnected V ((E.erase d.1).erase (d.1.2,d.1.1))):
   let M:=hE.toCombMap
   let r:=M.alpha d
   let F:=(E.erase d.1).erase r.1
   let M':=(hE.erase_pair d.1).toCombMap
   let lift (a:{z // z∈F}):{z // z∈E}:=
     ⟨a.1,Finset.mem_of_mem_erase (Finset.mem_of_mem_erase a.2)⟩
   (2*V.card+2*orbitCount M'.phi= F.card+4)∧
   ¬ M.phi.SameCycle d r∧
   ∀ a b,M'.phi.SameCycle a b ↔
     M.phi.SameCycle (lift a) (lift b) ∨
     (M.phi.SameCycle (lift a) d∧M.phi.SameCycle (lift b) r) ∨
     (M.phi.SameCycle (lift a) r∧M.phi.SameCycle (lift b) d):=by
 intro M r F M' lift
 have hdeg (a:{z // z∈E}) (ha:a.1∉F):M.sigma a≠a:=by
   intro hfix
   obtain ⟨hu,hv,hne⟩:=M.mem_V a.1 a.2
   rcases Relation.ReflTransGen.cases_head (hc a.1.1 hu a.1.2 hv) with heq | ⟨p,hp,_⟩
   · exact hne heq
   · have hpF:(a.1.1,p)∈F:=hp
     let e:{z // z∈E}:=
       ⟨(a.1.1,p),Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hpF)⟩
     have hae:a= e:=(M.sigma_trans a e rfl).eq_of_left hfix
     exact ha (congrArg Subtype.val hae ▸ hpF)
 have hdF:d.1∉F:=by simp [F]
 have hrF:r.1∉F:=by simp [F]
 obtain ⟨M₁,he₁,hsep,hσ,hsc⟩:=
   M.deleteEdge_preserves_euler_eq d hV (hdeg d hdF) (hdeg r hrF) he hc
 have hσeq:M₁.sigma= M'.sigma:=by
   apply Equiv.ext
   intro x
   exact Subtype.ext ((hσ x).trans (hE.erase_pair_sigma d x).symm)
 have hφ:M₁.phi= M'.phi:=by
   rw [CombMap.phi,CombMap.phi,hσeq]
   rfl
 change (2*V.card+2*orbitCount M'.phi= F.card+4)∧_
 refine ⟨hφ ▸ he₁,hsep,?_⟩
 intro a b
 rw [← hφ]
 exact deletion_sameCycle_iff M d M₁ hsep hσ hsc a b
theorem internal_darts_bound (C:Finset P2)
   (hC:3≤ C.card)
   (hsep:∀ p∈C,∀ q∈C,p≠q→1≤ dist p q)
   (hc:GraphConnected C (contactDarts C))
   (htri:¬ ∃ p∈C,∃ q∈C,∃ r∈C,
     dist p q=1∧dist q r=1∧dist p r=1)
   : (contactDarts C).card+8≤4*C.card:=by
 let M:=(contactDarts_nonCrossing hsep).toCombMap
 have he:2*C.card+2*orbitCount M.phi=(contactDarts C).card+4:=
   contact_euler_input C hsep (by omega) hc
 have hsum:(∑ F∈orbitsOf M.phi,F.card)=(contactDarts C).card:=by
   rw [sum_orbit_cards,Fintype.card_coe]
 have hbound:4*(orbitsOf M.phi).card≤∑ F∈orbitsOf M.phi,F.card:=by
   simpa [mul_comm] using Finset.sum_le_sum (s:=orbitsOf M.phi) (f:=fun _ => 4)
     (fun _ hF => contact_face_card_ge_four M hC hc htri hF)
 rw [← orbitCount_eq_card_orbitsOf,hsum] at hbound
 omega
theorem orbit_surjection_of_merge {α β:Type*} [Fintype α] [Fintype β]
   (φ:Equiv.Perm α) (ψ:Equiv.Perm β) (lift:β→α) (d r:α)
   (hcover:∀ x,∃ a,φ.SameCycle x (lift a))
   (hmerge:∀ a b,ψ.SameCycle a b ↔
     φ.SameCycle (lift a) (lift b) ∨
     (φ.SameCycle (lift a) d∧φ.SameCycle (lift b) r) ∨
     (φ.SameCycle (lift a) r∧φ.SameCycle (lift b) d)):
   ∃ f:↥(orbitsOf φ)→↥(orbitsOf ψ),Function.Surjective f∧
     (∀ a,∀ A:↥(orbitsOf φ),A.1= orbitOf φ (lift a)→(f A).1= orbitOf ψ a)∧
     (∀ A B,f A= f B↔A= B ∨
       (A.1= orbitOf φ d∧B.1= orbitOf φ r) ∨
       (A.1= orbitOf φ r∧B.1= orbitOf φ d)):=by
 classical
 let oldOrbit (x:α):↥(orbitsOf φ):=
   ⟨orbitOf φ x,(mem_orbitsOf_iff φ).mpr ⟨x,rfl⟩⟩
 let newOrbit (a:β):↥(orbitsOf ψ):=
   ⟨orbitOf ψ a,(mem_orbitsOf_iff ψ).mpr ⟨a,rfl⟩⟩
 have hex (A:↥(orbitsOf φ)):∃ a,A.1= orbitOf φ (lift a):=by
   obtain ⟨x,hx⟩:=(mem_orbitsOf_iff φ).mp A.2
   obtain ⟨a,ha⟩:=hcover x
   exact ⟨a,hx.symm.trans ((orbitOf_eq_iff φ).mpr ha)⟩
 choose rep hrep using hex
 let f (A:↥(orbitsOf φ)):=newOrbit (rep A)
 have hf (a:β) (A:↥(orbitsOf φ)) (ha:A.1= orbitOf φ (lift a)):
     (f A).1= orbitOf ψ a:=by
   change orbitOf ψ (rep A)= orbitOf ψ a
   apply (orbitOf_eq_iff ψ).mpr
   exact (hmerge (rep A) a).mpr
     (Or.inl ((orbitOf_eq_iff φ).mp ((hrep A).symm.trans ha)))
 refine ⟨f,?_,hf,?_⟩
 · intro B
   obtain ⟨b,hb⟩:=(mem_orbitsOf_iff ψ).mp B.2
   exact ⟨oldOrbit (lift b),Subtype.ext ((hf b _ rfl).trans hb)⟩
 · intro A B
   simpa only [f,newOrbit,Subtype.ext_iff,orbitOf_eq_iff,
     hrep A,hrep B] using hmerge (rep A) (rep B)
theorem geometric_deletion_orbit_surjection {V:Finset P2} {E:Finset (P2×P2)}
   (hE:NonCrossing V E) (d:{z // z∈E}) (hV:2≤ V.card)
   (he:2*V.card+2*orbitCount hE.toCombMap.phi= E.card+4)
   (hc:GraphConnected V ((E.erase d.1).erase (d.1.2,d.1.1))):
   let M:=hE.toCombMap
   let r:=M.alpha d
   let F:=(E.erase d.1).erase r.1
   let M':=(hE.erase_pair d.1).toCombMap
   let lift (a:{z // z∈F}):{z // z∈E}:=
     ⟨a.1,Finset.mem_of_mem_erase (Finset.mem_of_mem_erase a.2)⟩
   ∃ f:↥(orbitsOf M.phi)→↥(orbitsOf M'.phi),Function.Surjective f∧
     (∀ a,∀ A:↥(orbitsOf M.phi),
       A.1= orbitOf M.phi (lift a)→(f A).1= orbitOf M'.phi a)∧
     (∀ A B,f A= f B↔A= B ∨
       (A.1= orbitOf M.phi d∧B.1= orbitOf M.phi r) ∨
       (A.1= orbitOf M.phi r∧B.1= orbitOf M.phi d)):=by
 intro M r F M' lift
 obtain ⟨_,hsep,hmerge⟩:=geometric_deletion_sameCycle_iff hE d hV he hc
 apply orbit_surjection_of_merge M.phi M'.phi lift d r _ hmerge
 let survive (x:{z // z∈E}) (hd:x≠d) (hr:x≠r):{z // z∈F}:=
   ⟨x.1,Finset.mem_erase.mpr
     ⟨fun h => hr (Subtype.ext h),Finset.mem_erase.mpr ⟨fun h => hd (Subtype.ext h),x.2⟩⟩⟩
 have hstep (x:{z // z∈E}):M.phi.SameCycle x (M.phi x):=⟨1,by simp⟩
 intro x
 by_cases hd:x= d
 · subst x
   have hr:M.phi d≠r:=by
     intro h
     have hh:=hstep d
     rw [h] at hh
     exact hsep hh
   exact ⟨survive (M.phi d) (M.phi_ne_self d) hr,hstep d⟩
 by_cases hr:x= r
 · subst x
   have hd':M.phi r≠d:=by
     intro h
     have hh:=hstep r
     rw [h] at hh
     exact hsep hh.symm
   exact ⟨survive (M.phi r) hd' (M.phi_ne_self r),hstep r⟩
 · exact ⟨survive x hd hr,Equiv.Perm.SameCycle.rfl⟩
theorem sum_dart_weights_over_merge {α β:Type*} [Fintype α] [Fintype β]
   (φ:Equiv.Perm α) (ψ:Equiv.Perm β) (lift:β ↪ α) {d r:α} (hdr:d≠r)
   (hcover:∀ x,x∈Set.range lift↔x≠d∧x≠r)
   (f:↥(orbitsOf φ)→↥(orbitsOf ψ))
   (hf:∀ a,∀ A:↥(orbitsOf φ),A.1= orbitOf φ (lift a)→(f A).1= orbitOf ψ a)
   (hmerge:∀ A B:↥(orbitsOf φ),A.1= orbitOf φ d→B.1= orbitOf φ r→f A= f B)
   (w:α→ℝ) (hw:w r= -w d)
   (B:↥(orbitsOf ψ)):
   ∑ a∈B.1,w (lift a)=
     ∑ A∈(Finset.univ.filter fun A => f A= B),∑ x∈A.1,w x:=by
 classical
 let oldOrbit (x:α):↥(orbitsOf φ):=
   ⟨orbitOf φ x,(mem_orbitsOf_iff φ).mpr ⟨x,rfl⟩⟩
 let T:=Finset.univ.filter fun A => f A= B
 let U:=T.biUnion Subtype.val
 have hU (x:α):x∈U↔f (oldOrbit x)= B:=by
   change x∈T.biUnion Subtype.val↔_
   rw [Finset.mem_biUnion]
   constructor
   · rintro ⟨A,hA,hx⟩
     have hAx:oldOrbit x= A:=by
       obtain ⟨y,hy⟩:=(mem_orbitsOf_iff φ).mp A.2
       apply Subtype.ext
       have hxy:φ.SameCycle y x:=(mem_orbitOf_iff φ).mp (hy.symm ▸ hx)
       exact ((orbitOf_eq_iff φ).mpr hxy.symm).trans hy
     rw [hAx]
     exact (Finset.mem_filter.mp hA).2
   · intro hx
     exact ⟨oldOrbit x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,
       (mem_orbitOf_iff φ).mpr Equiv.Perm.SameCycle.rfl⟩
 have hdU:d∈U↔r∈U:=by
   rw [hU,hU,hmerge (oldOrbit d) (oldOrbit r) rfl rfl]
 have hmap:B.1.map lift=(U.erase d).erase r:=by
   ext x
   constructor
   · intro hx
     obtain ⟨a,ha,rfl⟩:=Finset.mem_map.mp hx
     obtain ⟨hd,hr⟩:=(hcover (lift a)).mp ⟨a,rfl⟩
     refine Finset.mem_erase.mpr ⟨hr,Finset.mem_erase.mpr ⟨hd,(hU _).mpr ?_⟩⟩
     apply Subtype.ext
     exact (hf a (oldOrbit (lift a)) rfl).trans
       ((mem_orbitsOf_iff ψ).mp B.2 |>.elim fun b hb =>
         ((orbitOf_eq_iff ψ).mpr ((mem_orbitOf_iff ψ).mp (hb.symm ▸ ha)).symm).trans hb)
   · intro hx
     obtain ⟨hr,hd,hxU⟩:x≠r∧x≠d∧x∈U:=by
       simpa only [Finset.mem_erase,and_assoc] using hx
     obtain ⟨a,rfl⟩:=(hcover x).mpr ⟨hd,hr⟩
     have hab:=(hU (lift a)).mp hxU
     refine Finset.mem_map.mpr ⟨a,?_,rfl⟩
     rw [← congrArg Subtype.val hab,hf a _ rfl]
     exact (mem_orbitOf_iff ψ).mpr Equiv.Perm.SameCycle.rfl
 have hsum:∑ x∈U,w x=∑ A∈T,∑ x∈A.1,w x:=by
   apply Finset.sum_biUnion
   intro A _ B' _ hne
   exact orbitsOf_disjoint φ A.2 B'.2 (fun h => hne (Subtype.ext h))
 have herase:(∑ x∈(U.erase d).erase r,w x)=∑ x∈U,w x:=by
   by_cases hd:d∈U
   · have hr':r∈U.erase d:=Finset.mem_erase.mpr ⟨hdr.symm,hdU.mp hd⟩
     have h₁:=Finset.sum_erase_add (U.erase d) w hr'
     have h₂:=Finset.sum_erase_add U w hd
     linarith
   · rw [Finset.erase_eq_of_notMem hd,Finset.erase_eq_of_notMem (mt hdU.mpr hd)]
 rw [← Finset.sum_map,hmap,herase,hsum]
lemma ratio_mem_slitPlane_of_not_mem_segment {p u v:ℂ}
   (hp:p∉segment ℝ u v):(v - p)/(u - p)∈Complex.slitPlane:=by
 have hpu:u≠p:=fun h => hp (h ▸ left_mem_segment ℝ u v)
 by_contra hn
 rw [Complex.mem_slitPlane_iff] at hn
 push Not at hn
 obtain ⟨hl,him⟩:=hn
 let c:=((v - p)/(u - p)).re
 have hc:c≤0:=hl
 have hq:(v - p)/(u - p)=(c:ℂ):=by
   apply Complex.ext
   · simp [c]
   · simpa using him
 have he:v - p=(c:ℂ)*(u - p):=(div_eq_iff (sub_ne_zero.mpr hpu)).mp hq
 have hcpos:0 < 1 - c:=by linarith
 apply hp
 refine ⟨-c/(1 - c),1/(1 - c),div_nonneg (neg_nonneg.mpr hc) hcpos.le,by positivity,?_,?_⟩
 · field_simp
   ring
 · simp only [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_neg,
     Complex.ofReal_sub,Complex.ofReal_one]
   have hc':(1:ℂ) - (c:ℂ)≠0:=by
     exact_mod_cast hcpos.ne'
   field_simp
   linear_combination he
private noncomputable def edgeArgument (u v p:ℂ):ℝ:=
 Complex.arg ((v - p)/(u - p))
lemma edgeArgument_properties {p u v:ℂ} (hp:p∉segment ℝ u v):
   ContinuousAt (edgeArgument u v) p∧edgeArgument v u p= -edgeArgument u v p:=by
 have hslit:=ratio_mem_slitPlane_of_not_mem_segment hp
 have hpu:u≠p:=fun h => hp (h ▸ left_mem_segment ℝ u v)
 constructor
 · have hcont:ContinuousAt (fun x:ℂ => (v - x)/(u - x)) p:=
     (continuousAt_const.sub continuousAt_id).div
       (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr hpu)
   exact ContinuousAt.comp' (f:=fun x:ℂ => (v - x)/(u - x))
     (Complex.continuousAt_arg hslit) hcont
 · unfold edgeArgument
   rw [← inv_div,Complex.arg_inv,if_neg (Complex.mem_slitPlane_iff_arg.mp hslit).1]
theorem sum_edgeArgument_eq_int_mul {α:Type*} [Fintype α]
   (φ:Equiv.Perm α) (start finish:α→ℂ) (hφ:∀ a,start (φ a)= finish a)
   {O:Finset α} (hO:O∈orbitsOf φ) {p:ℂ}
   (hp:∀ a∈O,p≠start a∧p≠finish a):
   ∃ k:ℤ,(∑ a∈O,edgeArgument (start a) (finish a) p)=(2*π)*k:=by
 obtain ⟨d,rfl⟩:=(mem_orbitsOf_iff φ).mp hO
 let O:=orbitOf φ d
 let g (a:α):Real.Angle:=(Complex.arg (start a - p):Real.Angle)
 have hsum:(∑ a∈O,g (φ a))=∑ a∈O,g a:=by
   refine Finset.sum_equiv φ ?_ (fun _ _ => rfl)
   intro a
   have hs:φ.SameCycle a (φ a):=⟨1,by simp⟩
   change a∈orbitOf φ d↔φ a∈orbitOf φ d
   rw [mem_orbitOf_iff,mem_orbitOf_iff]
   exact ⟨fun h => h.trans hs,fun h => h.trans hs.symm⟩
 have hterm (a:α) (ha:a∈O):
     (edgeArgument (start a) (finish a) p:Real.Angle)= g (φ a) - g a:=by
   have h:=hp a ha
   unfold edgeArgument g
   rw [hφ]
   exact Complex.arg_div_coe_angle (sub_ne_zero.mpr h.2.symm) (sub_ne_zero.mpr h.1.symm)
 have hzero:(↑(∑ a∈O,edgeArgument (start a) (finish a) p):Real.Angle)=0:=by
   change Real.Angle.coeHom (∑ a∈O,edgeArgument (start a) (finish a) p)=0
   rw [map_sum]
   change (∑ a∈O,(edgeArgument (start a) (finish a) p:Real.Angle))=0
   rw [Finset.sum_congr rfl hterm,Finset.sum_sub_distrib,hsum,sub_self]
 obtain ⟨k,hk⟩:=Real.Angle.coe_eq_zero_iff.mp hzero
 refine ⟨k,?_⟩
 rw [← hk,zsmul_eq_mul,mul_comm]
theorem sum_edgeArgument_eq_of_isPreconnected {α:Type*} [Fintype α]
   (φ:Equiv.Perm α) (start finish:α→ℂ) (hφ:∀ a,start (φ a)= finish a)
   {O:Finset α} (hO:O∈orbitsOf φ) {S:Set ℂ} (hS:IsPreconnected S)
   (havoid:∀ p∈S,∀ a∈O,p∉segment ℝ (start a) (finish a))
   {p q:ℂ} (hp:p∈S) (hq:q∈S):
   (∑ a∈O,edgeArgument (start a) (finish a) p)=
     ∑ a∈O,edgeArgument (start a) (finish a) q:=by
 let f (z:ℂ):=∑ a∈O,edgeArgument (start a) (finish a) z
 have hcont:ContinuousOn f S:=by
   refine continuousOn_finsetSum _ (fun a ha z hz => ?_)
   exact (edgeArgument_properties (havoid z hz a ha)).1.continuousWithinAt
 have hint (z:ℂ) (hz:z∈S):∃ k:ℤ,f z=2*π*k:=
   sum_edgeArgument_eq_int_mul φ start finish hφ hO fun a ha =>
     ⟨fun h => havoid z hz a ha (h.symm ▸ left_mem_segment ℝ (start a) (finish a)),
      fun h => havoid z hz a ha (h.symm ▸ right_mem_segment ℝ (start a) (finish a))⟩
 have ht:0 < 2*π:=by positivity
 have hno (x y:ℂ) (hx:x∈S) (hy:y∈S):¬ f x < f y:=by
   intro hlt
   obtain ⟨k,hk⟩:=hint x hx
   obtain ⟨l,hl⟩:=hint y hy
   have hklreal:(k:ℝ) < l:=lt_of_mul_lt_mul_left (hk ▸ hl ▸ hlt) ht.le
   have hkl:k+1≤ l:=by
     have h:k < l:=by exact_mod_cast hklreal
     omega
   have hkle:(k:ℝ)+1≤ l:=by exact_mod_cast hkl
   have hmid:f x+π∈Set.Icc (f x) (f y):=by
     refine ⟨by linarith [Real.pi_pos],?_⟩
     have hle:=mul_le_mul_of_nonneg_left hkle ht.le
     linarith [Real.pi_pos]
   obtain ⟨z,hz,hzval⟩:=(hS.image f hcont).Icc_subset
     ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ hmid
   obtain ⟨m,hm⟩:=hint z hz
   have hmd:m≤ k∨k+1≤ m:=by omega
   rcases hmd with hmk | hkm
   · have hmk':(m:ℝ)≤ k:=by exact_mod_cast hmk
     have hle:=mul_le_mul_of_nonneg_left hmk' ht.le
     linarith [Real.pi_pos]
   · have hkm':(k:ℝ)+1≤ m:=by exact_mod_cast hkm
     have hle:=mul_le_mul_of_nonneg_left hkm' ht.le
     linarith [Real.pi_pos]
 exact le_antisymm (le_of_not_gt (hno q p hq hp)) (le_of_not_gt (hno p q hp hq))
theorem sum_edgeArgument_triangle_of_negative {α:Type*} [Fintype α]
   (φ:Equiv.Perm α) (start finish:α→ℂ) (hφ:∀ a,start (φ a)= finish a)
   {O:Finset α} (hO:O∈orbitsOf φ) (hcard:O.card=3) {p:ℂ}
   (hp:∀ a∈O,p≠start a∧p≠finish a)
   (hneg:∀ a∈O,edgeArgument (start a) (finish a) p < 0):
   (∑ a∈O,edgeArgument (start a) (finish a) p)= -(2*π):=by
 obtain ⟨k,hk⟩:=sum_edgeArgument_eq_int_mul φ start finish hφ hO hp
 have hn:O.Nonempty:=Finset.card_pos.mp (by omega)
 have hlo:(∑ _a∈O,-π) < ∑ a∈O,edgeArgument (start a) (finish a) p:=
   Finset.sum_lt_sum_of_nonempty hn fun a _ => Complex.neg_pi_lt_arg _
 have hhi:(∑ a∈O,edgeArgument (start a) (finish a) p) < ∑ _a∈O,(0:ℝ):=
   Finset.sum_lt_sum_of_nonempty hn hneg
 simp only [Finset.sum_const,nsmul_eq_mul,hcard,Nat.cast_ofNat] at hlo hhi
 rw [hk] at hlo hhi
 have hkneg:(k:ℝ) < 0:=by
   apply lt_of_mul_lt_mul_left _ (show (0:ℝ)≤2*π by positivity)
   simpa using hhi
 have hklower:(-2:ℝ) < k:=by
   apply lt_of_mul_lt_mul_left _ (show (0:ℝ)≤2*π by positivity)
   linarith [Real.pi_pos]
 have hkneg':k < 0:=by exact_mod_cast hkneg
 have hklower':-2 < k:=by exact_mod_cast hklower
 have hke:k= -1:=by omega
 rw [hk,hke]
 simp
theorem sum_edgeArgument_eq_zero_of_halfPlane {α:Type*} [Fintype α]
   (φ:Equiv.Perm α) (start finish:α→ℂ) (hφ:∀ a,start (φ a)= finish a)
   {O:Finset α} (hO:O∈orbitsOf φ) {p u:ℂ} (hu:u≠0)
   (hpos:∀ a∈O,0 < (u*(start a - p)).re):
   (∑ a∈O,edgeArgument (start a) (finish a) p)=0:=by
 obtain ⟨d,rfl⟩:=(mem_orbitsOf_iff φ).mp hO
 let O:=orbitOf φ d
 let z (a:α):=u*(start a - p)
 let g (a:α):=(z a).arg
 have hmem (a:α):a∈O↔φ a∈O:=by
   have hs:φ.SameCycle a (φ a):=⟨1,by simp⟩
   change a∈orbitOf φ d↔φ a∈orbitOf φ d
   rw [mem_orbitOf_iff,mem_orbitOf_iff]
   exact ⟨fun h => h.trans hs,fun h => h.trans hs.symm⟩
 have hbound (a:α) (ha:a∈O):|g a| < π/2:=
   Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hpos a ha))
 have hzne (a:α) (ha:a∈O):z a≠0:=by
   intro he
   have h:=hpos a ha
   change 0 < (z a).re at h
   simp [he] at h
 have hterm (a:α) (ha:a∈O):
     edgeArgument (start a) (finish a) p= g (φ a) - g a:=by
   have ha':=(hmem a).mp ha
   have h₀:=abs_lt.mp (hbound a ha)
   have h₁:=abs_lt.mp (hbound (φ a) ha')
   have hquot:z (φ a)/z a=(finish a - p)/(start a - p):=by
     dsimp [z]
     rw [hφ,mul_div_mul_left _ _ hu]
   have hangle:=Complex.arg_div_coe_angle (hzne (φ a) ha') (hzne a ha)
   have hangle':(edgeArgument (start a) (finish a) p:Real.Angle)=
       ((g (φ a) - g a:ℝ):Real.Angle):=by
     rw [Real.Angle.coe_sub,edgeArgument,← hquot]
     exact hangle
   have he₀:(edgeArgument (start a) (finish a) p:Real.Angle).toReal=
       edgeArgument (start a) (finish a) p:=
     Real.Angle.toReal_coe_eq_self_iff.mpr ⟨Complex.neg_pi_lt_arg _,Complex.arg_le_pi _⟩
   have he₁:((g (φ a) - g a:ℝ):Real.Angle).toReal= g (φ a) - g a:=
     Real.Angle.toReal_coe_eq_self_iff.mpr ⟨by linarith,by linarith⟩
   exact he₀.symm.trans ((congrArg Real.Angle.toReal hangle').trans he₁)
 have hsum:(∑ a∈O,g (φ a))=∑ a∈O,g a:=
   Finset.sum_equiv φ hmem (fun _ _ => rfl)
 rw [Finset.sum_congr rfl hterm,Finset.sum_sub_distrib,hsum,sub_self]
private noncomputable def dartArgument (p:ℂ) (z:P2×P2):ℝ:=
 edgeArgument (asComplex z.1) (asComplex z.2) p
theorem geometric_deletion_sum_dartArgument {V:Finset P2} {E:Finset (P2×P2)}
   (hE:NonCrossing V E) (d:{z // z∈E}) (hV:2≤ V.card)
   (he:2*V.card+2*orbitCount hE.toCombMap.phi= E.card+4)
   (hc:GraphConnected V ((E.erase d.1).erase (d.1.2,d.1.1))):
   let M:=hE.toCombMap
   let r:=M.alpha d
   let F:=(E.erase d.1).erase r.1
   let M':=(hE.erase_pair d.1).toCombMap
   let lift (a:{z // z∈F}):{z // z∈E}:=
     ⟨a.1,Finset.mem_of_mem_erase (Finset.mem_of_mem_erase a.2)⟩
   ∃ f:↥(orbitsOf M.phi)→↥(orbitsOf M'.phi),Function.Surjective f∧
     (∀ a,∀ A:↥(orbitsOf M.phi),
       A.1= orbitOf M.phi (lift a)→(f A).1= orbitOf M'.phi a)∧
     (∀ A B,f A= f B↔A= B ∨
       (A.1= orbitOf M.phi d∧B.1= orbitOf M.phi r) ∨
       (A.1= orbitOf M.phi r∧B.1= orbitOf M.phi d))∧
     ∀ p:ℂ,p∉segment ℝ (asComplex d.1.1) (asComplex d.1.2)→
       ∀ B:↥(orbitsOf M'.phi),
         ∑ a∈B.1,dartArgument p a.1=
           ∑ A∈(Finset.univ.filter fun A => f A= B),∑ a∈A.1,dartArgument p a.1:=by
 classical
 intro M r F M' lift
 let emb:{z // z∈F} ↪ {z // z∈E}:=
   ⟨fun a => ⟨a.1,Finset.mem_of_mem_erase (Finset.mem_of_mem_erase a.2)⟩,
     fun _ _ h => Subtype.ext (congrArg (fun z:{z // z∈E} => z.1) h)⟩
 have hcover (x:{z // z∈E}):x∈Set.range emb↔x≠d∧x≠r:=by
   constructor
   · rintro ⟨a,rfl⟩
     exact ⟨fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase a.2)).1
         (congrArg Subtype.val h),
       fun h => (Finset.mem_erase.mp a.2).1 (congrArg Subtype.val h)⟩
   · rintro ⟨hd,hr⟩
     exact ⟨⟨x.1,Finset.mem_erase.mpr
       ⟨fun h => hr (Subtype.ext h),Finset.mem_erase.mpr ⟨fun h => hd (Subtype.ext h),x.2⟩⟩⟩,
       Subtype.ext rfl⟩
 obtain ⟨f,hsurj,hf,heq⟩:=geometric_deletion_orbit_surjection hE d hV he hc
 refine ⟨f,hsurj,hf,heq,fun p hp B => ?_⟩
 have hmerge (A B:↥(orbitsOf M.phi)) (hA:A.1= orbitOf M.phi d)
     (hB:B.1= orbitOf M.phi r):f A= f B:=
   (heq A B).mpr (Or.inr (Or.inl ⟨hA,hB⟩))
 have hs:=
   sum_dart_weights_over_merge M.phi M'.phi emb (M.alpha_ne_self d).symm hcover
     f hf hmerge (fun a => dartArgument p a.1) (edgeArgument_properties hp).2 B
 convert hs using 1
 · exact Finset.sum_congr rfl fun _ _ => rfl
 · apply Finset.sum_congr
   · ext A
     simp
   · intro A _
     rfl
theorem nonpositive_sum_after_geometric_deletion {V:Finset P2} {E:Finset (P2×P2)}
   (hE:NonCrossing V E) (d:{z // z∈E}) (hV:2≤ V.card)
   (he:2*V.card+2*orbitCount hE.toCombMap.phi= E.card+4)
   (hc:GraphConnected V ((E.erase d.1).erase (d.1.2,d.1.1))) {p:ℂ}
   (hp:p∉segment ℝ (asComplex d.1.1) (asComplex d.1.2)):
   let M:=hE.toCombMap
   let F:=(E.erase d.1).erase (M.alpha d).1
   let M':=(hE.erase_pair d.1).toCombMap
   ∀ a b:{z // z∈F},
   let aE:{z // z∈E}:=⟨a.1,Finset.mem_of_mem_erase (Finset.mem_of_mem_erase a.2)⟩
   let bE:{z // z∈E}:=⟨b.1,Finset.mem_of_mem_erase (Finset.mem_of_mem_erase b.2)⟩
   (∀ O∈orbitsOf M.phi,O≠orbitOf M.phi aE→
     (∑ x∈O,dartArgument p x.1)≤0∧
     (O= orbitOf M.phi bE→(∑ x∈O,dartArgument p x.1) < 0))→
   ∀ O'∈orbitsOf M'.phi,O'≠orbitOf M'.phi a→
     (∑ x∈O',dartArgument p x.1)≤0∧
     (O'= orbitOf M'.phi b→(∑ x∈O',dartArgument p x.1) < 0):=by
 intro M F M' a b aE bE hn O' hO' hne
 obtain ⟨f,_,hf,_,hweights⟩:=geometric_deletion_sum_dartArgument hE d hV he hc
 let old:↥(orbitsOf M.phi):=
   ⟨orbitOf M.phi aE,(mem_orbitsOf_iff M.phi).mpr ⟨aE,rfl⟩⟩
 let new:↥(orbitsOf M'.phi):=⟨O',hO'⟩
 have hold:=hf a old rfl
 have outside (B:↥(orbitsOf M.phi)) (hB:f B= new):B.1≠orbitOf M.phi aE:=by
   intro h
   have hh:B= old:=Subtype.ext h
   rw [hh] at hB
   exact hne ((congrArg Subtype.val hB.symm).trans hold)
 have hn' (B:↥(orbitsOf M.phi)) (hB:B∈Finset.univ.filter fun A => f A= new):
     (∑ x∈B.1,dartArgument p x.1)≤0:=
   (hn B.1 B.2 (outside B (Finset.mem_filter.mp hB).2)).1
 have hw:(∑ x∈O',dartArgument p x.1)=_:=hweights p hp new
 rw [hw]
 refine ⟨Finset.sum_nonpos hn',fun hb => ?_⟩
 let B:↥(orbitsOf M.phi):=
   ⟨orbitOf M.phi bE,(mem_orbitsOf_iff M.phi).mpr ⟨bE,rfl⟩⟩
 have eq:f B= new:=Subtype.ext ((hf b B rfl).trans hb.symm)
 exact Finset.sum_neg' hn' ⟨B,Finset.mem_filter.mpr ⟨mem_univ _,eq⟩,
   (hn B.1 B.2 (outside B eq)).2 rfl⟩
theorem nonpositive_sum_after_geometric_restriction {V:Finset P2}
   {G T:Finset (P2×P2)} (hG:NonCrossing V G) (hV:2≤ V.card)
   (hc:GraphConnected V G) (a b:{z // z∈G}) (p:ℂ)
   (hT:NonCrossing V T) (hGT:G⊆T)
   (he:2*V.card+2*orbitCount hT.toCombMap.phi= T.card+4)
   (hp:∀ z∈T,p∉segment ℝ (asComplex z.1) (asComplex z.2))
   (hn:∀ O∈orbitsOf hT.toCombMap.phi,
     O≠orbitOf hT.toCombMap.phi (⟨a.1,hGT a.2⟩:{z // z∈T})→
     (∑ x∈O,dartArgument p x.1)≤0∧
     (O= orbitOf hT.toCombMap.phi ⟨b.1,hGT b.2⟩→(∑ x∈O,dartArgument p x.1) < 0)):
   ∀ O∈orbitsOf hG.toCombMap.phi,O≠orbitOf hG.toCombMap.phi a→
     (∑ x∈O,dartArgument p x.1)≤0∧
     (O= orbitOf hG.toCombMap.phi b→(∑ x∈O,dartArgument p x.1) < 0):=by
 classical
 revert hT hGT he hp hn
 refine Finset.strongInductionOn T ?_
 intro T ih hT hGT he hp hn
 by_cases hTG:T⊆G
 · obtain rfl:=Finset.Subset.antisymm hTG hGT
   exact hn
 obtain ⟨z,hz,hzG⟩:=Finset.not_subset.mp hTG
 let d:{z // z∈T}:=⟨z,hz⟩
 let F:=(T.erase z).erase (z.2,z.1)
 have hrG:(z.2,z.1)∉G:=fun h => hzG (hG.symm _ h)
 have hGF:G⊆F:=by
   intro w hw
   exact Finset.mem_erase.mpr ⟨fun h => hrG (h ▸ hw),
     Finset.mem_erase.mpr ⟨fun h => hzG (h ▸ hw),hGT hw⟩⟩
 have hFT:F⊆T:=(Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
 have hss:F⊂T:=hFT.ssubset_of_ne (by
   intro h
   have hzF:z∈F:=h.symm ▸ hz
   exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hzF)).1 rfl)
 let hF:=hT.erase_pair z
 have hcF:GraphConnected V F:=fun u hu v hv =>
   Relation.ReflTransGen.mono (fun _ _ h => hGF h) u v (hc u hu v hv)
 have heF:2*V.card+2*orbitCount hF.toCombMap.phi= F.card+4:=
   (geometric_deletion_sameCycle_iff hT d hV he hcF).1
 have hnF:=nonpositive_sum_after_geometric_deletion hT d hV he hcF (hp z hz)
   ⟨a.1,hGF a.2⟩ ⟨b.1,hGF b.2⟩ hn
 exact ih F hss hF hGF heF (fun w hw => hp w (hFT hw)) hnF
theorem existsUnique_negative_orbit {V:Finset P2} {E:Finset (P2×P2)}
   (M:CombMap V E) (p:ℂ)
   (hp:∀ z∈E,p∉segment ℝ (asComplex z.1) (asComplex z.2))
   {O:Finset {z // z∈E}} (hO:O∈orbitsOf M.phi)
   (hout:(∑ a∈O,dartArgument p a.1)=2*π)
   (hin:∀ F∈(orbitsOf M.phi).erase O,∑ a∈F,dartArgument p a.1≤0):
   ∃! F,F∈(orbitsOf M.phi).erase O∧
     (∑ a∈F,dartArgument p a.1)= -(2*π)∧
     ∀ B∈(orbitsOf M.phi).erase O,B≠F→(∑ a∈B,dartArgument p a.1)=0:=by
 classical
 let w (a:{z // z∈E}):=dartArgument p a.1
 let W (F:Finset {z // z∈E}):=∑ a∈F,w a
 let Fs:=(orbitsOf M.phi).erase O
 have hw (a:{z // z∈E}):w (M.alpha a)= -w a:=
   (edgeArgument_properties (hp a.1 a.2)).2
 have hsum:∑ a,w a=0:=by
   have he:(∑ a,w (M.alpha a))=∑ a,w a:=
     Finset.sum_equiv M.alpha (by simp) (fun _ _ => rfl)
   simp_rw [hw,Finset.sum_neg_distrib] at he
   linarith
 have htotal:∑ F∈Fs,W F= -(2*π):=by
   have he:=Finset.sum_erase_add (orbitsOf M.phi) W hO
   change (∑ F∈Fs,W F)+W O=∑ F∈orbitsOf M.phi,∑ a∈F,w a at he
   rw [sum_orbitsOf,hsum] at he
   change W O=2*π at hout
   linarith
 obtain ⟨F,hF,hneg⟩:∃ F∈Fs,W F < 0:=by
   by_contra! h
   linarith [Finset.sum_nonneg h,Real.pi_pos]
 have hmultiple:∃ k:ℤ,W F=2*π*k:=by
   apply sum_edgeArgument_eq_int_mul M.phi (fun a => asComplex a.1.1)
     (fun a => asComplex a.1.2) (fun a => congrArg asComplex (M.phi_fst a))
     (Finset.mem_of_mem_erase hF)
   intro a _
   have ha:=hp a.1 a.2
   exact ⟨fun h => ha (h.symm ▸ left_mem_segment ℝ (asComplex a.1.1) (asComplex a.1.2)),
     fun h => ha (h.symm ▸ right_mem_segment ℝ (asComplex a.1.1) (asComplex a.1.2))⟩
 obtain ⟨k,hk⟩:=hmultiple
 have ht:0 < 2*π:=by positivity
 have hkneg:(k:ℝ) < 0:=by
   apply lt_of_mul_lt_mul_left _ ht.le
   simpa [hk] using hneg
 have hkneg':k < 0:=by exact_mod_cast hkneg
 have hkone:(k:ℝ)≤ -1:=by exact_mod_cast (show k≤ -1 by omega)
 have hFlo:W F≤ -(2*π):=by
   rw [hk]
   linarith [mul_le_mul_of_nonneg_left hkone ht.le]
 have hrest:=Finset.sum_erase_add Fs W hF
 have hnon (B:Finset {z // z∈E}) (hB:B∈Fs.erase F):W B≤0:=
   hin B (Finset.mem_of_mem_erase hB)
 have hFe:W F= -(2*π):=by
   linarith [Finset.sum_nonpos hnon]
 have hrestzero:(∑ B∈Fs.erase F,W B)=0:=by linarith
 refine ⟨F,⟨hF,hFe,fun B hB hBF =>
   (Finset.sum_eq_zero_iff_of_nonpos hnon).mp hrestzero B
     (Finset.mem_erase.mpr ⟨hBF,hB⟩)⟩,?_⟩
 rintro B ⟨hB,hBe,_⟩
 by_contra hBF
 have hz:=(Finset.sum_eq_zero_iff_of_nonpos hnon).mp hrestzero B
   (Finset.mem_erase.mpr ⟨hBF,hB⟩)
 change W B= -(2*π) at hBe
 linarith [Real.pi_pos]
lemma dartRatio_im {p u v:ℂ}:
   ((v - p)/(u - p)).im=
     ((v - u).re*(p - u).im - (v - u).im*(p - u).re) /
       Complex.normSq (u - p):=by
 rw [Complex.div_im,← sub_div]
 congr 1
 simp only [Complex.sub_im,Complex.sub_re]
 ring
lemma edgeArgument_neg_of_clockwise_triangle {p u v w:ℂ} {a b c:ℝ}
   (hp:p= a•u+b•v+c•w) (hs:a+b+c=1) (hc:0 < c)
   (hside:(v - u).re*(w - u).im - (v - u).im*(w - u).re < 0):
   edgeArgument u v p < 0:=by
 let D:=(v - u).re*(p - u).im - (v - u).im*(p - u).re
 have he:D= c*((v - u).re*(w - u).im - (v - u).im*(w - u).re):=by
   dsimp [D]
   rw [hp,show a=1 - b - c by linarith]
   simp only [Complex.add_re,Complex.add_im,Complex.real_smul,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
   ring
 have hD:D < 0:=by rw [he]; exact mul_neg_of_pos_of_neg hc hside
 have hpu:u≠p:=by
   intro heq
   have hz:D=0:=by simp [D,← heq]
   linarith
 rw [edgeArgument,Complex.arg_neg_iff,dartRatio_im]
 exact div_neg_of_neg_of_pos hD (Complex.normSq_pos.mpr (sub_ne_zero.mpr hpu))
theorem sum_edgeArgument_eq_zero_of_not_mem_convexHull {α:Type*} [Fintype α]
   (φ:Equiv.Perm α) (start finish:α→ℂ) (hφ:∀ a,start (φ a)= finish a)
   {O:Finset α} (hO:O∈orbitsOf φ) {p:ℂ}
   (hp:p∉convexHull ℝ (start '' (O:Set α))):
   (∑ a∈O,edgeArgument (start a) (finish a) p)=0:=by
 let S:=start '' (O:Set α)
 have hc:IsClosed (convexHull ℝ S):=(O.finite_toSet.image start).isClosed_convexHull ℝ
 obtain ⟨f,c,hp',hs⟩:=
   RCLike.geometric_hahn_banach_point_closed (𝕜:=ℂ) (convex_convexHull ℝ S) hc hp
 have hmul (z:ℂ):f z= f 1*z:=by
   calc
     f z= f (z•(1:ℂ)):=by simp
     _= f 1*z:=by rw [map_smul]; simp [smul_eq_mul,mul_comm]
 have hpos (a:α) (ha:a∈O):0 < (f 1*(start a - p)).re:=by
   have hh:=hs (start a) (subset_convexHull ℝ S ⟨a,ha,rfl⟩)
   rw [← hmul,map_sub,Complex.sub_re]
   exact sub_pos.mpr (hp'.trans hh)
 have hne:f 1≠0:=by
   obtain ⟨a,ha⟩:=(mem_orbitsOf_iff φ).mp hO
   have ham:a∈O:=ha ▸ (mem_orbitOf_iff φ).mpr Equiv.Perm.SameCycle.rfl
   intro he
   have hh:=hpos a ham
   simp [he] at hh
 exact sum_edgeArgument_eq_zero_of_halfPlane φ start finish hφ hO hne hpos
lemma positive_triangle_coefficients {p u v w:ℂ}
   (hp:p∈convexHull ℝ ({u,v,w}:Set ℂ))
   (huv:p∉segment ℝ u v) (huw:p∉segment ℝ u w)
   (hvw:p∉segment ℝ v w):
   ∃ a b c:ℝ,0 < a∧0 < b∧0 < c∧
     a+b+c=1∧p= a•u+b•v+c•w:=by
 rw [convexHull_insert (show ({v,w}:Set ℂ).Nonempty by simp),convexHull_pair,
   mem_convexJoin] at hp
 obtain ⟨x,hx,y,hy,hxyp⟩:=hp
 have hxu:x= u:=Set.mem_singleton_iff.mp hx
 subst x
 obtain ⟨s,t,hs,ht,hst,hxy⟩:=hxyp
 obtain ⟨b,c,hb,hc,hbc,hy⟩:=hy
 have he:p= s•u+(t*b)•v+(t*c)•w:=by
   rw [← hxy,← hy,smul_add,smul_smul,smul_smul,add_assoc]
 have hsum:s+t*b+t*c=1:=by linarith [congrArg (fun x => t*x) hbc]
 have hbt:0≤ t*b:=mul_nonneg ht hb
 have hct:0≤ t*c:=mul_nonneg ht hc
 refine ⟨s,t*b,t*c,?_,?_,?_,hsum,he⟩
 · by_contra! h
   have hz:s=0:=le_antisymm h hs
   exact hvw ⟨t*b,t*c,hbt,hct,by linarith,by simpa [hz] using he.symm⟩
 · by_contra! h
   have hz:t*b=0:=le_antisymm h hbt
   exact huw ⟨s,t*c,hs,hct,by linarith,by simpa [hz] using he.symm⟩
 · by_contra! h
   have hz:t*c=0:=le_antisymm h hct
   exact huv ⟨s,t*b,hs,hbt,by linarith,by simpa [hz] using he.symm⟩
lemma triangular_orbit_steps {V:Finset P2} {E:Finset (P2×P2)}
   (M:CombMap V E) (hV:3≤ V.card) (hc:GraphConnected V E)
   (a:{z // z∈E}) (hcard:(orbitOf M.phi a).card=3):
   let b:=M.phi a
   let c:=M.phi b
   orbitOf M.phi a={a,b,c}∧M.phi c= a:=by
 classical
 intro b c
 have hab:a≠b:=(M.phi_ne_self a).symm
 have hbc:b≠c:=(M.phi_ne_self b).symm
 have hac:a≠c:=(M.phi_two_ne hV hc a).symm
 have hstep (x:{z // z∈E}):M.phi.SameCycle x (M.phi x):=⟨1,by simp⟩
 have hsub:({a,b,c}:Finset {z // z∈E})⊆orbitOf M.phi a:=by
   simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,mem_orbitOf_iff]
   exact ⟨Equiv.Perm.SameCycle.rfl,hstep a,(hstep a).trans (hstep b)⟩
 have hc':({a,b,c}:Finset {z // z∈E}).card=3:=by simp [hab,hac,hbc]
 have heq:orbitOf M.phi a={a,b,c}:=
   (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
 refine ⟨heq,?_⟩
 have hnext:M.phi c∈orbitOf M.phi a:=
   (mem_orbitOf_iff M.phi).mpr ((hstep a).trans ((hstep b).trans (hstep c)))
 rw [heq] at hnext
 rcases (show M.phi c= a∨M.phi c= b∨M.phi c= c by simpa using hnext) with h | h | h
 · exact h
 · exact (hac (M.phi.injective h).symm).elim
 · exact (M.phi_ne_self c h).elim
theorem sum_dartArgument_nonpos_of_clockwise_triangle {V:Finset P2}
   {E:Finset (P2×P2)} (hE:NonCrossing V E) (hV:3≤ V.card)
   (hc:GraphConnected V E) {O:Finset {z // z∈E}}
   (hO:O∈orbitsOf hE.toCombMap.phi) (hcard:O.card=3)
   (hclock:∀ a∈O,hE.toCombMap.cornerExcess a < 0) {p:ℂ}
   (hp:∀ a∈O,p∉segment ℝ (asComplex a.1.1) (asComplex a.1.2)):
   ∑ a∈O,dartArgument p a.1≤0:=by
 let M:=hE.toCombMap
 let start (a:{z // z∈E}):=asComplex a.1.1
 let finish (a:{z // z∈E}):=asComplex a.1.2
 have hnxt (a:{z // z∈E}):start (M.phi a)= finish a:=
   congrArg asComplex (M.phi_fst a)
 change (∑ a∈O,edgeArgument (start a) (finish a) p)≤0
 by_cases hpin:p∈convexHull ℝ (start '' (O:Set {z // z∈E}))
 · have havo (a:{z // z∈E}) (ha:a∈O):p≠start a∧p≠finish a:=by
     exact ⟨fun h => hp a ha (h.symm ▸ left_mem_segment ℝ (start a) (finish a)),
       fun h => hp a ha (h.symm ▸ right_mem_segment ℝ (start a) (finish a))⟩
   have hneg (a:{z // z∈E}) (ha:a∈O):edgeArgument (start a) (finish a) p < 0:=by
     have hOr:O= orbitOf M.phi a:=by
       obtain ⟨x,hx⟩:=(mem_orbitsOf_iff M.phi).mp hO
       have hxa:M.phi.SameCycle x a:=(mem_orbitOf_iff M.phi).mp (hx.symm ▸ ha)
       exact hx.symm.trans ((orbitOf_eq_iff M.phi).mpr hxa)
     let b:=M.phi a
     let c:=M.phi b
     have hcs:(orbitOf M.phi a).card=3:=hOr ▸ hcard
     obtain ⟨htrip,hret⟩:=triangular_orbit_steps M hV hc a hcs
     have hlist:O={a,b,c}:=hOr.trans htrip
     have hverts:start '' (O:Set {z // z∈E})={start a,start b,start c}:=by
       rw [hlist]
       simp only [Finset.coe_insert,Finset.coe_singleton,Set.image_insert_eq,Set.image_singleton]
     have hin:p∈convexHull ℝ ({start a,start b,start c}:Set ℂ):=hverts ▸ hpin
     have hb:b∈O:=by simp [hlist]
     have hcc:c∈O:=by simp [hlist]
     have hab:p∉segment ℝ (start a) (start b):=by
       rw [hnxt a]
       exact hp a ha
     have hbc:p∉segment ℝ (start b) (start c):=by
       rw [hnxt b]
       exact hp b hb
     have hac:p∉segment ℝ (start a) (start c):=by
       rw [segment_symm,← hret,hnxt c]
       exact hp c hcc
     obtain ⟨s,t,u,_,_,hu,hs,hp'⟩:=positive_triangle_coefficients hin hab hac hbc
     have hdet:=(hE.cornerExcess_neg_iff_det a).mp (hclock a ha)
     have hba:b.1.1= a.1.2:=M.phi_fst a
     have hcb:c.1.1= b.1.2:=M.phi_fst b
     have hd:(start b - start a).re*(start c - start a).im -
         (start b - start a).im*(start c - start a).re < 0:=by
       change 0 < det2 (a.1.1 - a.1.2) (b.1.2 - a.1.2) at hdet
       simp only [det2,PiLp.sub_apply] at hdet
       simp only [start,asComplex,Complex.sub_re,Complex.sub_im,hba,hcb]
       nlinarith only [hdet]
     rw [← hnxt a]
     exact edgeArgument_neg_of_clockwise_triangle hp' hs hu hd
   rw [sum_edgeArgument_triangle_of_negative M.phi start finish hnxt hO hcard havo hneg]
   linarith [Real.pi_pos]
 · exact (sum_edgeArgument_eq_zero_of_not_mem_convexHull M.phi start finish hnxt hO hpin).le
theorem maximal_drawing_clockwise_triangles {V:Finset P2} {T:Finset (P2×P2)}
   (hT:NonCrossing V T) (hV:3≤ V.card) (hc:GraphConnected V T)
   (hmax:∀ T',NonCrossing V T'→T⊆T'→T'= T):
   let M:=hT.toCombMap
   ∃ O∈orbitsOf M.phi,
     (2*V.card+2*orbitCount M.phi= T.card+4)∧
     (∀ a,0 < M.cornerExcess a→a∈O)∧
     (∀ F∈(orbitsOf M.phi).erase O,F.card=3∧∀ a∈F,M.cornerExcess a < 0):=by
 classical
 intro M
 have hsmall (F:Finset {z // z∈T}) (hF:F∈orbitsOf M.phi)
     (hneg:∃ a∈F,M.cornerExcess a < 0):F.card=3:=by
   obtain ⟨a,ha,hna⟩:=hneg
   obtain ⟨d,rfl⟩:=(mem_orbitsOf_iff M.phi).mp hF
   rw [(orbitOf_eq_iff M.phi).mpr ((mem_orbitOf_iff M.phi).mp ha)]
   exact hT.small_corner_triangle hV hc hmax a hna
 obtain ⟨O,hO,hout,hcard,_,hpos⟩:=hT.faces_of_small_corners hV hc hsmall
 have he:=hT.euler_eq_of_triangular_faces (by omega) hc O hO hout hcard
 let Fs:=(orbitsOf M.phi).erase O
 let w (F:Finset {z // z∈T}):ℤ:=M.faceTurn F+1
 have hnon (F:Finset {z // z∈T}) (hF:F∈Fs):0≤ w F:=by
   have hh:=hT.faceTurn_ge_neg_one_of_card_le_three (Finset.mem_of_mem_erase hF) (hcard F hF)
   change -1≤ M.faceTurn F at hh
   dsimp [w]
   omega
 have hFc:(Fs.card:ℤ)+1= orbitCount M.phi:=by
   exact_mod_cast (show Fs.card+1= orbitCount M.phi by
     rw [orbitCount_eq_card_orbitsOf]
     exact Finset.card_erase_add_one hO)
 have htot:=hT.sum_faceTurn (by omega) hc
 change 2*(∑ F∈orbitsOf M.phi,M.faceTurn F)=2*(V.card:ℤ) - T.card at htot
 rw [← Finset.sum_erase_add _ _ hO] at htot
 have htot':2*((∑ F∈Fs,M.faceTurn F)+M.faceTurn O)=
     2*(V.card:ℤ) - T.card:=htot
 have huw:∑ F∈Fs,w F≤0:=by
   simp only [w,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one]
   change 1≤ M.faceTurn O at hout
   change 2*V.card+2*orbitCount M.phi= T.card+4 at he
   omega
 refine ⟨O,hO,he,hpos,fun F hF => ?_⟩
 have hturn:M.faceTurn F= -1:=by
   have hle:w F≤0:=(Finset.single_le_sum hnon hF).trans huw
   have hl:=hnon F hF
   dsimp [w] at hle hl
   omega
 have hF':=Finset.mem_of_mem_erase hF
 have hex:∃ a∈F,M.cornerExcess a < 0:=by
   by_contra! h
   have hsum:=Finset.sum_nonneg h
   rw [M.sum_cornerExcess hF',hturn] at hsum
   norm_num at hsum
   linarith [Real.pi_pos]
 obtain ⟨a,ha,hneg⟩:=hex
 have hcard3:=hsmall F hF' ⟨a,ha,hneg⟩
 exact ⟨hcard3,fun b hb => hT.triangle_corners_neg hV hc hF' hcard3 ha hneg b hb⟩
theorem existsUnique_negative_orbit_of_maximal_extension {V:Finset P2}
   {G T:Finset (P2×P2)} (hG:NonCrossing V G) (hV:3≤ V.card)
   (hc:GraphConnected V G) (a:{z // z∈G}) (p:ℂ)
   (hT:NonCrossing V T) (hGT:G⊆T)
   (hmax:∀ T',NonCrossing V T'→T⊆T'→T'= T)
   (hp:∀ z∈T,p∉segment ℝ (asComplex z.1) (asComplex z.2))
   (ha:0 < hT.toCombMap.cornerExcess (⟨a.1,hGT a.2⟩:{z // z∈T}))
   (hout:(∑ e∈orbitOf hG.toCombMap.phi a,dartArgument p e.1)=2*π):
   ∃! F,F∈(orbitsOf hG.toCombMap.phi).erase (orbitOf hG.toCombMap.phi a)∧
     (∑ e∈F,dartArgument p e.1)= -(2*π)∧
     ∀ B∈(orbitsOf hG.toCombMap.phi).erase (orbitOf hG.toCombMap.phi a),B≠F→
       (∑ e∈B,dartArgument p e.1)=0:=by
 let aT:{z // z∈T}:=⟨a.1,hGT a.2⟩
 have hcT:GraphConnected V T:=fun u hu v hv =>
   Relation.ReflTransGen.mono (fun _ _ h => hGT h) u v (hc u hu v hv)
 obtain ⟨O,hO,he,hpos,hfaces⟩:=maximal_drawing_clockwise_triangles hT hV hcT hmax
 have hOr:O= orbitOf hT.toCombMap.phi aT:=by
   obtain ⟨b,hb⟩:=(mem_orbitsOf_iff hT.toCombMap.phi).mp hO
   have hab:=(mem_orbitOf_iff hT.toCombMap.phi).mp (hb.symm ▸ hpos aT ha)
   exact hb.symm.trans ((orbitOf_eq_iff hT.toCombMap.phi).mpr hab)
 have hnT (F:Finset {z // z∈T}) (hF:F∈orbitsOf hT.toCombMap.phi)
     (hne:F≠orbitOf hT.toCombMap.phi aT):∑ e∈F,dartArgument p e.1≤0:=by
   obtain ⟨hcard,hclock⟩:=hfaces F (Finset.mem_erase.mpr ⟨hOr ▸ hne,hF⟩)
   exact sum_dartArgument_nonpos_of_clockwise_triangle hT hV hcT hF hcard hclock
     (fun e _ => hp e.1 e.2)
 have hnG:=nonpositive_sum_after_geometric_restriction hG (by omega) hc a a p hT hGT he hp
   (fun F hF hn => ⟨hnT F hF hn,fun e => (hn e).elim⟩)
 exact existsUnique_negative_orbit hG.toCombMap p (fun z hz => hp z (hGT hz))
   ((mem_orbitsOf_iff _).mpr ⟨a,rfl⟩) hout
   (fun F hF => (hnG F (Finset.mem_of_mem_erase hF) (Finset.mem_erase.mp hF).1).1)
open Filter in
open scoped Topology in
open Filter in
open scoped Topology in
lemma asComplex_mem_segments (p u v:P2):
   (asComplex p∈segment ℝ (asComplex u) (asComplex v)↔p∈segment ℝ u v)∧
   (asComplex p∈openSegment ℝ (asComplex u) (asComplex v)↔p∈openSegment ℝ u v):=by
 have hinj:Function.Injective asComplex:=by
   intro x y he
   ext i
   fin_cases i
   · exact congrArg Complex.re he
   · exact congrArg Complex.im he
 have hmap (a b:ℝ):
     asComplex (a•u+b•v)= a•asComplex u+b•asComplex v:=by
   apply Complex.ext <;> simp [asComplex,PiLp.add_apply,PiLp.smul_apply]
 constructor <;> constructor
 all_goals
   rintro ⟨a,b,ha,hb,hs,h⟩
   refine ⟨a,b,ha,hb,hs,?_⟩
 · exact hinj ((hmap a b).trans h)
 · exact (hmap a b).symm.trans (congrArg asComplex h)
 · exact hinj ((hmap a b).trans h)
 · exact (hmap a b).symm.trans (congrArg asComplex h)
open Filter in
open scoped Topology in
theorem geometric_dartArgument_eq_of_isPreconnected {V:Finset P2}
   {E:Finset (P2×P2)} (M:CombMap V E)
   {O:Finset {z // z∈E}} (hO:O∈orbitsOf M.phi)
   {S:Set P2} (hS:IsPreconnected S)
   (havoid:∀ p∈S,∀ a∈O,p∉segment ℝ a.1.1 a.1.2)
   {p q:P2} (hp:p∈S) (hq:q∈S):
   (∑ a∈O,dartArgument (asComplex p) a.1)=
     ∑ a∈O,dartArgument (asComplex q) a.1:=by
 have hcoord:Continuous (fun x:P2 => (x 0,x 1)):=
   (PiLp.continuous_apply 2 (fun _:Fin 2 => ℝ) 0).prodMk
     (PiLp.continuous_apply 2 (fun _:Fin 2 => ℝ) 1)
 have heq:asComplex= fun x:P2 => Complex.equivRealProdCLM.symm (x 0,x 1):=by
   funext x
   apply Complex.ext <;> simp [asComplex,Complex.equivRealProdCLM_symm_apply]
 have hcont:Continuous asComplex:=by
   rw [heq]
   exact Complex.equivRealProdCLM.symm.continuous.comp hcoord
 refine sum_edgeArgument_eq_of_isPreconnected M.phi (fun a => asComplex a.1.1)
   (fun a => asComplex a.1.2) (fun a => congrArg asComplex (M.phi_fst a)) hO
   (hS.image asComplex hcont.continuousOn) ?_ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
 rintro _ ⟨x,hx,rfl⟩ a ha hseg
 exact havoid x hx a ha ((asComplex_mem_segments x _ _).1.mp hseg)
private def deepCore {ι:Type*} (q ν:ι→P2):Set P2:=
 {p | ∀ i,(5:ℝ)/2 < ⟪p - q i,ν i⟫_ℝ}
lemma convex_deepCore {ι:Type*} (q ν:ι→P2):Convex ℝ (deepCore q ν):=by
 intro x hx y hy a b ha hb hab i
 have he:a•x+b•y - q i= a•(x - q i)+b•(y - q i):=by
   calc
     _= a•x+b•y - (a+b)•q i:=by rw [hab,one_smul]
     _=_:=by rw [add_smul,smul_sub,smul_sub]; abel
 rw [he,inner_add_left,real_inner_smul_left,real_inner_smul_left]
 have hx':=hx i
 have hy':=hy i
 rcases ha.eq_or_lt with h | h
 · have hb':b=1:=by linarith
   simp [← h,hb',hy']
 · have h₁:=mul_lt_mul_of_pos_left hx' h
   have h₂:=mul_le_mul_of_nonneg_left hy'.le hb
   linarith
lemma deepCore_avoids_unit_segment {ι:Type*} (q ν:ι→P2)
   (hν:∀ i,‖ν i‖=1) {x y p:P2} (hunit:dist x y=1)
   (hx:∃ i,⟪x - q i,ν i⟫_ℝ≤2) (hy:∃ i,⟪y - q i,ν i⟫_ℝ≤2)
   (hp:p∈deepCore q ν):p∉segment ℝ x y:=by
 intro hseg
 have hfar (z:P2) (hz:∃ i,⟪z - q i,ν i⟫_ℝ≤2):1/2 < dist p z:=by
   obtain ⟨i,hi⟩:=hz
   have hh:=(abs_le.mp (abs_real_inner_le_norm (p - z) (ν i))).2
   rw [hν,mul_one,← dist_eq_norm] at hh
   have he:⟪p - q i,ν i⟫_ℝ= ⟪z - q i,ν i⟫_ℝ+⟪p - z,ν i⟫_ℝ:=by
     rw [show p - q i=(z - q i)+(p - z) by abel,inner_add_left]
   linarith [hp i]
 rw [segment_eq_image_lineMap] at hseg
 obtain ⟨t,ht,rfl⟩:=hseg
 have hdx:dist (AffineMap.lineMap x y t) x= t:=by
   rw [dist_lineMap_left,hunit,mul_one,Real.norm_eq_abs,abs_of_nonneg ht.1]
 have hdy:dist (AffineMap.lineMap x y t) y=1 - t:=by
   rw [dist_lineMap_right,hunit,mul_one,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2)]
 linarith [hfar x hx,hfar y hy]
theorem existsUnique_deepCore_orbit {ι:Type*} (q ν:ι→P2) (hν:∀ i,‖ν i‖=1)
   {V:Finset P2} {G T:Finset (P2×P2)} (hG:NonCrossing V G) (hV:3≤ V.card)
   (hc:GraphConnected V G) (a:{z // z∈G})
   (hunit:∀ z∈G,dist z.1 z.2=1)
   (hshallow:∀ x∈V,∃ i,⟪x - q i,ν i⟫_ℝ≤2)
   (hT:NonCrossing V T) (hGT:G⊆T)
   (hmax:∀ T',NonCrossing V T'→T⊆T'→T'= T)
   {p:P2} (hp:p∈deepCore q ν)
   (hgen:∀ z∈T,p∉segment ℝ z.1 z.2)
   (ha:0 < hT.toCombMap.cornerExcess (⟨a.1,hGT a.2⟩:{z // z∈T}))
   (hout:(∑ e∈orbitOf hG.toCombMap.phi a,dartArgument (asComplex p) e.1)=2*π):
   ∃! F,F∈(orbitsOf hG.toCombMap.phi).erase (orbitOf hG.toCombMap.phi a)∧
     (∀ x∈deepCore q ν,(∑ e∈F,dartArgument (asComplex x) e.1)= -(2*π))∧
     ∀ B∈(orbitsOf hG.toCombMap.phi).erase (orbitOf hG.toCombMap.phi a),B≠F→
       ∀ x∈deepCore q ν,(∑ e∈B,dartArgument (asComplex x) e.1)=0:=by
 have hav (z:P2×P2) (hz:z∈T):
     asComplex p∉segment ℝ (asComplex z.1) (asComplex z.2):=
   fun h => hgen z hz ((asComplex_mem_segments p _ _).1.mp h)
 obtain ⟨F,⟨hF,hwind,hzero⟩,huniq⟩:=existsUnique_negative_orbit_of_maximal_extension
   hG hV hc a (asComplex p) hT hGT hmax hav ha hout
 have hconst (B:Finset {z // z∈G}) (hB:B∈orbitsOf hG.toCombMap.phi)
     (x:P2) (hx:x∈deepCore q ν):
     (∑ e∈B,dartArgument (asComplex x) e.1)=∑ e∈B,dartArgument (asComplex p) e.1:=by
   have hclear (y:P2) (hy:y∈deepCore q ν) (e:{z // z∈G}) (_:e∈B):
       y∉segment ℝ e.1.1 e.1.2:=by
     obtain ⟨h₁,h₂,_⟩:=hG.mem_V _ e.2
     exact deepCore_avoids_unit_segment q ν hν (hunit _ e.2)
       (hshallow _ h₁) (hshallow _ h₂) hy
   exact geometric_dartArgument_eq_of_isPreconnected hG.toCombMap
     hB (convex_deepCore q ν).isPreconnected hclear hx hp
 refine ⟨F,⟨hF,fun x hx => (hconst F (Finset.mem_of_mem_erase hF) x hx).trans hwind,
   fun B hB hne x hx => (hconst B (Finset.mem_of_mem_erase hB) x hx).trans (hzero B hB hne)⟩,?_⟩
 rintro B ⟨hB,h,hz⟩
 exact huniq B ⟨hB,h p hp,fun D hD hne => hz D hD hne p hp⟩
theorem exterior_successor_of_wedge {V:Finset P2} {E:Finset (P2×P2)}
   (hE:NonCrossing V E) (a b:{z // z∈E}) (hsrc:b.1.1= a.1.2):
   let M:=hE.toCombMap
   let r:=M.alpha a
   0 < det2 (b.1.2 - b.1.1) (r.1.2 - r.1.1)→
   (∀ c:{z // z∈E},c.1.1= b.1.1→c≠b→c≠r→
     0 < det2 (b.1.2 - b.1.1) (c.1.2 - c.1.1)∧
     0 < det2 (c.1.2 - c.1.1) (r.1.2 - r.1.1))→
   M.phi a= b∧0 < M.cornerExcess a:=by
 intro M r hdet hwedge
 have hdistinct (e:{z // z∈E}):e.1.1≠e.1.2:=(hE.mem_V _ e.2).2.2
 have hlt:dartGap b.1 r.1 < π:=
   (dartGap_lt_pi_iff_det _ _ (hdistinct b) (hdistinct r)).mpr hdet
 have hneArg {u v:P2×P2} (h:dartGap u v < π):dartArg u≠dartArg v:=by
   intro he
   have hh:dartGap u v=2*π:=by simp [dartGap,he]
   linarith [Real.pi_pos]
 have hrev:=dartGap_add_reverse (hneArg hlt)
 let c:=M.sigma r
 have hcr:c.1.1= r.1.1:=M.sigma_fst r
 have hcb:c.1.1= b.1.1:=hcr.trans hsrc.symm
 have hmin:dartGap r.1 c.1≤ dartGap r.1 b.1:=
   hE.sigma_minimizes_dartGap r b hsrc
 have hφ:M.phi a= b:=by
   change c= b
   by_contra hcb'
   by_cases hcr':c= r
   · rw [hcr',show dartGap r.1 r.1=2*π by simp [dartGap]] at hmin
     linarith [(dartGap_bounds b.1 r.1).1]
   · obtain ⟨hb,hr⟩:=hwedge c hcb hcb' hcr'
     have hbc:dartGap b.1 c.1 < π:=
       (dartGap_lt_pi_iff_det _ _ (hdistinct b) (hdistinct c)).mpr hb
     have hcrlt:dartGap c.1 r.1 < π:=
       (dartGap_lt_pi_iff_det _ _ (hdistinct c) (hdistinct r)).mpr hr
     have hadd:=dartGap_add b.1 c.1 r.1 (by linarith)
     have hrev':=dartGap_add_reverse (hneArg hcrlt)
     linarith [(dartGap_bounds b.1 c.1).1]
 refine ⟨hφ,?_⟩
 have he:=hE.cornerExcess_eq_gap a
 change M.cornerExcess a= dartGap r.1 (M.phi a).1 - π at he
 rw [he,hφ]
 linarith
theorem exterior_successor_of_supporting_sides {V:Finset P2} {E:Finset (P2×P2)}
   (hE:NonCrossing V E) (a b:{z // z∈E}) (hsrc:b.1.1= a.1.2)
   (hno:a.1.1≠b.1.2)
   (hs:∀ e∈({a,b}:Finset {z // z∈E}),∀ x∈V,
     x≠e.1.1→x≠e.1.2→0 < det2 (e.1.2 - e.1.1) (x - e.1.1)):
   hE.toCombMap.phi a= b∧0 < hE.toCombMap.cornerExcess a:=by
 classical
 let r:=hE.toCombMap.alpha a
 obtain ⟨haV,_,ha⟩:=hE.mem_V _ a.2
 have hsidea:=hs a (by simp)
 have hsideb:=hs b (by simp)
 apply exterior_successor_of_wedge hE a b hsrc
 · change 0 < det2 (b.1.2 - b.1.1) (a.1.1 - a.1.2)
   rw [← hsrc]
   exact hsideb _ haV (ha.trans_eq hsrc.symm) hno
 · intro c hcb hne hnr
   obtain ⟨_,hcV,hc⟩:=hE.mem_V _ c.2
   have hcne:c.1.2≠b.1.2:=fun h => hne (Subtype.ext (Prod.ext hcb h))
   have hcna:c.1.2≠a.1.1:=by
     intro h
     exact hnr (Subtype.ext (Prod.ext (hcb.trans hsrc) h))
   have hcb':c.1.2≠b.1.1:=hc.symm.trans_eq hcb
   have hca:c.1.2≠a.1.2:=hcb'.trans_eq hsrc
   constructor
   · rw [hcb]
     exact hsideb _ hcV hcb' hcne
   · have hdet:=hsidea _ hcV hcna hca
     change 0 < det2 (c.1.2 - c.1.1) (a.1.1 - a.1.2)
     rw [hcb,hsrc]
     simp only [det2,PiLp.sub_apply] at *
     nlinarith only [hdet]
lemma orbitOf_eq_image_of_finRotate {α:Type*} [Fintype α] {m:ℕ} [NeZero m]
   (φ:Equiv.Perm α) (d:Fin m→α)
   (hs:∀ i,φ (d i)= d (finRotate m i)) (i:Fin m):
   orbitOf φ (d i)= Finset.univ.image d:=by
 classical
 have hpow (k:ℕ):(φ^k) (d i)= d ((finRotate m)^[k] i):=by
   induction k with
   | zero => rfl
   | succ k ih =>
     rw [pow_succ',Equiv.Perm.mul_apply,ih,Function.iterate_succ',Function.comp_apply,hs]
 ext x
 rw [mem_orbitOf_iff]
 constructor
 · intro hx
   obtain ⟨k,hk⟩:=hx.exists_nat_pow_eq
   exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,(hpow k).symm.trans hk⟩
 · intro hx
   obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hx
   let k:=j - i
   have hrot:(finRotate m)^[k.1] i= j:=by
     rw [← finCycle_eq_finRotate_iterate,finCycle_apply,show i+k= j by
       dsimp [k]; rw [add_comm,sub_add_cancel]]
   exact ⟨(k.1:ℤ),by rw [zpow_natCast,hpow,hrot]⟩
theorem exterior_orbit_of_supporting_cycle {V:Finset P2} {E:Finset (P2×P2)}
   (hE:NonCrossing V E) {m:ℕ} [NeZero m] (d:Fin m→{z // z∈E})
   (hnext:∀ i,(d (finRotate m i)).1.1=(d i).1.2)
   (hno:∀ i,(d i).1.1≠(d (finRotate m i)).1.2)
   (hs:∀ i,∀ x∈V,x≠(d i).1.1→x≠(d i).1.2→
     0 < det2 ((d i).1.2 - (d i).1.1) (x - (d i).1.1)) (i:Fin m):
   let M:=hE.toCombMap
   orbitOf M.phi (d i)= Finset.univ.image d∧∀ j,0 < M.cornerExcess (d j):=by
 classical
 intro M
 have he (j:Fin m):M.phi (d j)= d (finRotate m j)∧0 < M.cornerExcess (d j):=by
   refine exterior_successor_of_supporting_sides hE (d j) (d (finRotate m j))
     (hnext j) (hno j) ?_
   intro e he
   simp only [Finset.mem_insert,Finset.mem_singleton] at he
   rcases he with rfl | rfl
   · exact hs j
   · exact hs (finRotate m j)
 refine ⟨(orbitOf_eq_image_of_finRotate M.phi d (fun j => (he j).1) i).trans ?_,
   fun j => (he j).2⟩
 ext a
 simp only [Finset.mem_image]
lemma edgeArgument_eq_sub_add_of_pos {u v p:ℂ} (hu:u≠p) (hv:v≠p)
   (hpos:0 < edgeArgument u v p):
   let s:=(u - p).arg
   let t:=(v - p).arg
   edgeArgument u v p= t - s+if t < s then 2*π else 0:=by
 intro s t
 have hc:(edgeArgument u v p:Real.Angle)=((t - s:ℝ):Real.Angle):=by
   rw [Real.Angle.coe_sub,edgeArgument]
   exact Complex.arg_div_coe_angle (sub_ne_zero.mpr hv) (sub_ne_zero.mpr hu)
 obtain ⟨k,hk⟩:=Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hc
 have hπ:=Real.pi_pos
 have hlt:t - s < 2*π:=
   by linarith [Complex.arg_le_pi (v - p),Complex.neg_pi_lt_arg (u - p)]
 have hgt:-2*π < t - s:=
   by linarith [Complex.arg_le_pi (u - p),Complex.neg_pi_lt_arg (v - p)]
 have hu':edgeArgument u v p≤π:=Complex.arg_le_pi _
 have hkl:(-1:ℝ) < k:=by
   apply lt_of_mul_lt_mul_left _ (show (0:ℝ)≤2*π by positivity)
   linarith
 have hku:(k:ℝ) < 2:=by
   apply lt_of_mul_lt_mul_left _ (show (0:ℝ)≤2*π by positivity)
   linarith
 have hkl':-1 < k:=by exact_mod_cast hkl
 have hku':k < 2:=by exact_mod_cast hku
 interval_cases k
 · norm_num at hk
   rw [if_neg (by linarith)]
   linarith
 · norm_num at hk
   rw [if_pos (by linarith)]
   linarith
theorem sum_edgeArgument_eq_mul_card_descents {m:ℕ} (q:Fin m→ℂ) (p:ℂ)
   (hne:∀ i,q i≠p) (hpos:∀ i,0 < edgeArgument (q i) (q (finRotate m i)) p):
   let s (i:Fin m):=(q i - p).arg
   (∑ i,edgeArgument (q i) (q (finRotate m i)) p)=
     2*π*((Finset.univ.filter fun i => s (finRotate m i) < s i).card:ℝ):=by
 intro s
 have hperm:(∑ i,s (finRotate m i))=∑ i,s i:=
   Finset.sum_equiv (finRotate m) (by simp) (fun _ _ => rfl)
 have he (i:Fin m):
     edgeArgument (q i) (q (finRotate m i)) p=
       s (finRotate m i) - s i+if s (finRotate m i) < s i then 2*π else 0:=
   edgeArgument_eq_sub_add_of_pos (hne i) (hne (finRotate m i)) (hpos i)
 simp_rw [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,hperm,sub_self,zero_add]
 rw [← Finset.sum_filter]
 simp [mul_comm]
lemma descent_crosses_negative_ray {u v p:ℂ}
   (hoff:p∉segment ℝ u v) (hgen:(u - p).im≠0)
   (hpos:0 < edgeArgument u v p) (hdesc:(v - p).arg < (u - p).arg):
   ∃ t:ℝ,t < 0∧p+(t:ℂ)∈openSegment ℝ u v:=by
 let x:=u - p
 let y:=v - p
 have hu:u≠p:=fun h => hoff (h ▸ left_mem_segment ℝ u v)
 have hv:v≠p:=fun h => hoff (h ▸ right_mem_segment ℝ u v)
 have he:=edgeArgument_eq_sub_add_of_pos hu hv hpos
 dsimp only at he
 rw [if_pos hdesc] at he
 have hw:edgeArgument u v p < π:=lt_of_le_of_ne (Complex.arg_le_pi _)
   (Complex.mem_slitPlane_iff_arg.mp (ratio_mem_slitPlane_of_not_mem_segment hoff)).1
 have hxarg:0 < x.arg:=by
   change 0 < (u - p).arg
   linarith [Complex.neg_pi_lt_arg (v - p)]
 have hyarg:y.arg < 0:=by
   change (v - p).arg < 0
   linarith [Complex.arg_le_pi (u - p)]
 have hxi:0 < x.im:=lt_of_le_of_ne (Complex.arg_nonneg_iff.mp hxarg.le) (Ne.symm hgen)
 have hyi:y.im < 0:=Complex.arg_neg_iff.mp hyarg
 have hi:0 < (y/x).im:=by
   change 0 < (y/x).arg at hpos
   refine lt_of_le_of_ne (Complex.arg_nonneg_iff.mp hpos.le) ?_
   intro hzero
   have hz:(y/x).im=0:=hzero.symm
   have h_slit:=Complex.mem_slitPlane_iff.mp (ratio_mem_slitPlane_of_not_mem_segment hoff)
   have hre:0 < (y/x).re:=h_slit.resolve_right (not_not_intro hz)
   exact hpos.ne' (Complex.arg_eq_zero_iff.mpr ⟨hre.le,hz⟩)
 have hnx:0 < Complex.normSq x:=Complex.normSq_pos.mpr (sub_ne_zero.mpr hu)
 have hdet:0 < x.re*y.im - x.im*y.re:=by
   rw [Complex.div_im,← sub_div,lt_div_iff₀ hnx,zero_mul] at hi
   nlinarith only [hi]
 let den:=x.im - y.im
 have hd:0 < den:=sub_pos.mpr (hyi.trans hxi)
 let a:=-y.im/den
 let b:=x.im/den
 have ha:0 < a:=div_pos (neg_pos.mpr hyi) hd
 have hb:0 < b:=div_pos hxi hd
 have hab:a+b=1:=by
   dsimp [a,b]
   rw [← add_div,show -y.im+x.im= den by dsimp [den]; ring,div_self hd.ne']
 let z:=a•u+b•v
 have hz:z - p= a•x+b•y:=by
   change (a:ℂ)*u+(b:ℂ)*v - p=
     (a:ℂ)*(u - p)+(b:ℂ)*(v - p)
   have hab':(a:ℂ)+(b:ℂ)=1:=by exact_mod_cast hab
   linear_combination p*hab'
 have hz_im:(z - p).im=0:=by
   rw [hz]
   simp only [Complex.add_im,Complex.real_smul,Complex.mul_im,Complex.ofReal_re,
     Complex.ofReal_im,zero_mul,add_zero]
   dsimp [a,b]
   field_simp
   ring
 have hz_re:(z - p).re < 0:=by
   rw [hz]
   simp only [Complex.add_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
     Complex.ofReal_im,zero_mul,sub_zero]
   have heq:a*x.re+b*y.re= -(x.re*y.im - x.im*y.re)/den:=by
     dsimp [a,b]
     field_simp
     ring
   rw [heq]
   exact div_neg_of_neg_of_pos (neg_neg_of_pos hdet) hd
 refine ⟨(z - p).re,hz_re,⟨a,b,ha,hb,hab,?_⟩⟩
 change z= p+((z - p).re:ℂ)
 apply Complex.ext
 · simp
 · simp only [Complex.sub_im] at hz_im
   simpa using sub_eq_zero.mp hz_im
private def sideDet (u v p:ℂ):ℝ:=
 (v - u).re*(p - u).im - (v - u).im*(p - u).re
lemma sideDet_combo (u v x y:ℂ) {a b:ℝ} (hab:a+b=1):
   sideDet u v (a•x+b•y)= a*sideDet u v x+b*sideDet u v y:=by
 unfold sideDet
 rw [show a=1 - b by linarith]
 simp only [Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
   Complex.real_smul,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
 ring
lemma sideDet_nonneg_on_segment {u v x y z:ℂ}
   (hx:0≤ sideDet u v x) (hy:0≤ sideDet u v y) (hz:z∈segment ℝ x y):
   0≤ sideDet u v z:=by
 obtain ⟨a,b,ha,hb,hab,rfl⟩:=hz
 rw [sideDet_combo _ _ _ _ hab]
 exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
lemma sideDet_eq_zero_on_segment {u v z:ℂ} (hz:z∈segment ℝ u v):
   sideDet u v z=0:=by
 obtain ⟨a,b,_,_,hab,rfl⟩:=hz
 rw [sideDet_combo _ _ _ _ hab]
 simp [sideDet,mul_comm]
lemma edgeArgument_pos_of_sideDet_pos {u v p:ℂ} (hp:0 < sideDet u v p):
   0 < edgeArgument u v p:=by
 have hn:u≠p:=by
   intro he
   simp [he,sideDet] at hp
 have hi:0 < ((v - p)/(u - p)).im:=by
   rw [dartRatio_im]
   exact div_pos hp (Complex.normSq_pos.mpr (sub_ne_zero.mpr hn))
 unfold edgeArgument
 exact lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hi.le)
   (fun h => hi.ne' (Complex.arg_eq_zero_iff.mp h.symm).2)
lemma supporting_ray_parameter_le {u v p:ℂ} {s t:ℝ}
   (hp:0 < sideDet u v p) (ht:t < 0)
   (hzero:sideDet u v (p+(t:ℂ))=0)
   (hs:0≤ sideDet u v (p+(s:ℂ))):
   t≤ s:=by
 have ha (r:ℝ):
     sideDet u v (p+(r:ℂ))= sideDet u v p - (v - u).im*r:=by
   simp only [sideDet,Complex.sub_im,Complex.sub_re,Complex.add_im,Complex.add_re,
     Complex.ofReal_im,Complex.ofReal_re,add_zero]
   ring
 rw [ha] at hzero hs
 have hcoef:0 < -(v - u).im:=by
   by_contra! h
   have hh:=mul_nonneg_of_nonpos_of_nonpos h ht.le
   linarith
 by_contra! h
 have hh:=mul_neg_of_pos_of_neg hcoef (sub_neg.mpr h)
 linarith
theorem sum_edgeArgument_eq_two_pi_of_supporting_cycle {m:ℕ} [NeZero m]
   (q:Fin m→ℂ) (p:ℂ)
   (hin:∀ i,0 < sideDet (q i) (q (finRotate m i)) p)
   (hs:∀ i j,0≤ sideDet (q i) (q (finRotate m i)) (q j))
   (hgen:∀ i,(q i - p).im≠0)
   (hdisj:∀ i j,i≠j→
     Disjoint (openSegment ℝ (q i) (q (finRotate m i)))
       (openSegment ℝ (q j) (q (finRotate m j)))):
   (∑ i,edgeArgument (q i) (q (finRotate m i)) p)=2*π:=by
 let S:=Finset.univ.filter fun i:Fin m => (q (finRotate m i) - p).arg < (q i - p).arg
 have hoff (i:Fin m):p∉segment ℝ (q i) (q (finRotate m i)):=by
   intro h
   exact (hin i).ne' (sideDet_eq_zero_on_segment h)
 have hpos (i:Fin m):0 < edgeArgument (q i) (q (finRotate m i)) p:=
   edgeArgument_pos_of_sideDet_pos (hin i)
 have hcross (i:Fin m) (hi:i∈S):
     ∃ t:ℝ,t < 0∧p+(t:ℂ)∈openSegment ℝ (q i) (q (finRotate m i)):=
   descent_crosses_negative_ray (hoff i) (hgen i) (hpos i) (Finset.mem_filter.mp hi).2
 have hcard:S.card≤1:=by
   apply Finset.card_le_one.mpr
   intro i hi j hj
   obtain ⟨t,ht,hti⟩:=hcross i hi
   obtain ⟨s,hz,hsj⟩:=hcross j hj
   have h₁:=openSegment_subset_segment ℝ _ _ hti
   have h₂:=openSegment_subset_segment ℝ _ _ hsj
   have hts:t≤ s:=
     supporting_ray_parameter_le (hin i) ht (sideDet_eq_zero_on_segment h₁)
       (sideDet_nonneg_on_segment (hs i j) (hs i (finRotate m j)) h₂)
   have hst:s≤ t:=
     supporting_ray_parameter_le (hin j) hz (sideDet_eq_zero_on_segment h₂)
       (sideDet_nonneg_on_segment (hs j i) (hs j (finRotate m i)) h₁)
   by_contra hij
   exact Set.disjoint_left.mp (hdisj i j hij) hti (by simpa [le_antisymm hts hst] using hsj)
 have hsum:(∑ i,edgeArgument (q i) (q (finRotate m i)) p)=2*π*(S.card:ℝ):=
   sum_edgeArgument_eq_mul_card_descents q p
     (fun i h => hoff i (h ▸ left_mem_segment ℝ (q i) (q (finRotate m i)))) hpos
 have hsumpos:0 < ∑ i,edgeArgument (q i) (q (finRotate m i)) p:=
   Finset.sum_pos (fun i _ => hpos i) ⟨(0:Fin m),Finset.mem_univ _⟩
 have hcard':S.card=1:=by
   by_contra h
   have hzero:S.card=0:=by omega
   rw [hsum,hzero] at hsumpos
   simp at hsumpos
 simpa [hcard'] using hsum
lemma sideDet_asComplex (u v p:P2):
   sideDet (asComplex u) (asComplex v) (asComplex p)= det2 (v - u) (p - u):=by
 simp [sideDet,asComplex,det2,PiLp.sub_apply]
theorem exterior_dartArgument_eq_two_pi_of_supporting_cycle {V:Finset P2}
   {E:Finset (P2×P2)} (hE:NonCrossing V E) {m:ℕ} [NeZero m]
   (d:Fin m→{z // z∈E}) (hd:Function.Injective d)
   (hnext:∀ i,(d (finRotate m i)).1.1=(d i).1.2)
   (hno:∀ i,(d i).1.1≠(d (finRotate m i)).1.2)
   (hs:∀ i,∀ x∈V,x≠(d i).1.1→x≠(d i).1.2→
     0 < det2 ((d i).1.2 - (d i).1.1) (x - (d i).1.1))
   (p:P2) (hin:∀ i,0 < det2 ((d i).1.2 - (d i).1.1) (p - (d i).1.1))
   (hgen:∀ i,(d i).1.1 1≠p 1) (i:Fin m):
   (∑ e∈orbitOf hE.toCombMap.phi (d i),dartArgument (asComplex p) e.1)=2*π:=by
 let q (j:Fin m):=asComplex (d j).1.1
 have hend (j:Fin m):q (finRotate m j)= asComplex (d j).1.2:=
   congrArg asComplex (hnext j)
 have hinside (j:Fin m):0 < sideDet (q j) (q (finRotate m j)) (asComplex p):=by
   rw [hend]
   exact (sideDet_asComplex _ _ _).symm ▸ hin j
 have hsupport (j k:Fin m):0≤ sideDet (q j) (q (finRotate m j)) (q k):=by
   rw [hend]
   change 0≤ sideDet (asComplex _) (asComplex _) (asComplex _)
   rw [sideDet_asComplex]
   by_cases h₁:(d k).1.1=(d j).1.1
   · simp [h₁,det2]
   by_cases h₂:(d k).1.1=(d j).1.2
   · rw [h₂,det2_self]
   exact (hs j _ (hE.mem_V _ (d k).2).1 h₁ h₂).le
 have hgeneric (j:Fin m):(q j - asComplex p).im≠0:=by
   simpa [q,asComplex] using sub_ne_zero.mpr (hgen j)
 have hdisj (j k:Fin m) (hjk:j≠k):
     Disjoint (openSegment ℝ (q j) (q (finRotate m j)))
       (openSegment ℝ (q k) (q (finRotate m k))):=by
   have hne:(d k).1≠(d j).1:=fun h => hjk (hd (Subtype.ext h.symm))
   have hr:(d k).1≠((d j).1.2,(d j).1.1):=by
     intro h
     have h₁:=hin j
     have h₂:=hin k
     rw [congrArg Prod.fst h,congrArg Prod.snd h] at h₂
     simp only [det2,PiLp.sub_apply] at h₁ h₂
     nlinarith only [h₁,h₂]
   rw [hend,hend]
   apply Set.disjoint_left.mpr
   intro z hzj hzk
   let x:P2:=WithLp.toLp 2 ![z.re,z.im]
   have hx:asComplex x= z:=by apply Complex.ext <;> simp [asComplex,x]
   rw [← hx] at hzj hzk
   exact Set.disjoint_left.mp (hE.edge_clear _ (d j).2 _ (d k).2 hne hr)
     ((asComplex_mem_segments x _ _).2.mp hzj) ((asComplex_mem_segments x _ _).2.mp hzk)
 have hsum:=sum_edgeArgument_eq_two_pi_of_supporting_cycle q (asComplex p)
   hinside hsupport hgeneric hdisj
 have he:=(exterior_orbit_of_supporting_cycle hE d hnext hno hs i).1
 rw [he,Finset.sum_image hd.injOn]
 simpa only [hend,q,dartArgument] using hsum
lemma dense_avoid_affine_equation (f:P2 →L[ℝ] ℝ) (hf:f≠0) (t:ℝ):
   Dense {p | f p≠t}:=by
 rw [Metric.dense_iff]
 intro x r hr
 by_cases hx:f x= t
 · obtain ⟨v,hv⟩:∃ v,f v≠0:=by
     by_contra! h
     exact hf (ContinuousLinearMap.ext fun v => by simpa using h v)
   let s:=r/(‖v‖+1)
   have hden:0 < ‖v‖+1:=by positivity
   have hs:0 < s:=div_pos hr hden
   have hsmall:s*‖v‖ < r:=by
     dsimp [s]
     rw [div_mul_eq_mul_div,div_lt_iff₀ hden]
     exact mul_lt_mul_of_pos_left (by linarith) hr
   refine ⟨x+s•v,?_,?_⟩
   · rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
       abs_of_pos hs]
     exact hsmall
   · change f (x+s•v)≠t
     rw [map_add,map_smul,hx]
     simp [smul_eq_mul,hs.ne',hv]
 · exact ⟨x,Metric.mem_ball_self hr,hx⟩
theorem exists_in_open_avoiding_affine_equations {ι:Type*} [Fintype ι]
   (f:ι→P2 →L[ℝ] ℝ) (t:ι→ℝ) (hf:∀ i,f i≠0)
   {S:Set P2} (hS:IsOpen S) (hne:S.Nonempty):
   ∃ p∈S,∀ i,f i p≠t i:=by
 classical
 have hd (A:Finset ι):
     Dense {p | ∀ i∈A,f i p≠t i}∧IsOpen {p | ∀ i∈A,f i p≠t i}:=by
   induction A using Finset.induction_on with
   | empty => simp
   | insert i A hi ih =>
     have he:{p | ∀ j∈insert i A,f j p≠t j}=
         {p | f i p≠t i}∩{p | ∀ j∈A,f j p≠t j}:=by
       ext p
       simp
     rw [he]
     have ho:IsOpen {p | f i p≠t i}:=
       isOpen_ne_fun (f i).continuous continuous_const
     exact ⟨(dense_avoid_affine_equation (f i) (hf i) (t i)).inter_of_isOpen_left ih.1 ho,
       ho.inter ih.2⟩
 obtain ⟨p,hp,hall⟩:=(hd Finset.univ).1.inter_open_nonempty S hS hne
 exact ⟨p,hp,fun i => hall i (Finset.mem_univ i)⟩
theorem exists_in_open_avoiding_edges_and_heights (T:Finset (P2×P2)) (B:Finset P2)
   (hT:∀ z∈T,z.1≠z.2)
   {S:Set P2} (hS:IsOpen S) (hne:S.Nonempty):
   ∃ p∈S,(∀ z∈T,p∉segment ℝ z.1 z.2)∧(∀ b∈B,b 1≠p 1):=by
 let proj (i:Fin 2):P2 →L[ℝ] ℝ:=PiLp.proj 2 (fun _:Fin 2 => ℝ) i
 let edge (z:{x // x∈T}):P2 →L[ℝ] ℝ:=
   (z.1.2 - z.1.1) 0•proj 1 - (z.1.2 - z.1.1) 1•proj 0
 have he (z:{x // x∈T}) (p:P2):
     edge z p=(z.1.2 - z.1.1) 0*p 1 - (z.1.2 - z.1.1) 1*p 0:=rfl
 have hedge (z:{x // x∈T}):edge z≠0:=by
   intro hz
   let x:P2:=WithLp.toLp 2 ![0,1]
   let y:P2:=WithLp.toLp 2 ![1,0]
   have hx:=congrArg (fun L:P2 →L[ℝ] ℝ => L x) hz
   have hy:=congrArg (fun L:P2 →L[ℝ] ℝ => L y) hz
   change edge z x=0 at hx
   change edge z y=0 at hy
   rw [he] at hx hy
   have hx':(z.1.2 - z.1.1) 0=0:=by simpa [x] using hx
   have hy':(z.1.2 - z.1.1) 1=0:=by
     have hy₀:z.1.1 1 - z.1.2 1=0:=by simpa [y] using hy
     simp only [PiLp.sub_apply]
     linarith
   have hd:z.1.2 - z.1.1=0:=by
     ext i
     fin_cases i
     · exact hx'
     · exact hy'
   exact hT _ z.2 (sub_eq_zero.mp hd).symm
 have hproj:proj 1≠0:=by
   intro h
   let x:P2:=WithLp.toLp 2 ![0,1]
   have hx:=congrArg (fun L:P2 →L[ℝ] ℝ => L x) h
   change (1:ℝ)=0 at hx
   norm_num at hx
 let f:{z // z∈T} ⊕ {b // b∈B}→P2 →L[ℝ] ℝ:=Sum.elim edge (fun _ => proj 1)
 let t:{z // z∈T} ⊕ {b // b∈B}→ℝ:=
   Sum.elim (fun z => edge z z.1.1) (fun b => b.1 1)
 have hf (i:{z // z∈T} ⊕ {b // b∈B}):f i≠0:=by
   rcases i with z | b
   · exact hedge z
   · exact hproj
 obtain ⟨p,hp,hall⟩:=exists_in_open_avoiding_affine_equations f t hf hS hne
 refine ⟨p,hp,?_,?_⟩
 · intro z hz hseg
   let e:{z // z∈T}:=⟨z,hz⟩
   have hav:=hall (Sum.inl e)
   change edge e p≠edge e z.1 at hav
   apply hav
   have hdet:det2 (z.2 - z.1) (p - z.1)=0:=by
     rw [← sideDet_asComplex]
     exact sideDet_eq_zero_on_segment ((asComplex_mem_segments p _ _).1.mpr hseg)
   rw [he,he]
   simp only [det2,PiLp.sub_apply] at hdet
   simp only [e,PiLp.sub_apply]
   nlinarith only [hdet]
 · intro b hb
   exact (hall (Sum.inr ⟨b,hb⟩)).symm
lemma isOpen_deepCore {ι:Type*} [Finite ι] (q ν:ι→P2):
   IsOpen (deepCore q ν):=by
 have he:deepCore q ν=⋂ i,{p:P2 | (5:ℝ)/2 < ⟪p - q i,ν i⟫_ℝ}:=by
   ext p
   simp [deepCore]
 rw [he]
 apply isOpen_iInter_of_finite
 intro i
 exact isOpen_lt continuous_const (by fun_prop)
theorem existsUnique_deepCore_orbit_of_supporting_cycle {ι:Type*} [Finite ι]
   (q ν:ι→P2) (hν:∀ i,‖ν i‖=1)
   {V:Finset P2} {G:Finset (P2×P2)} (hG:NonCrossing V G) (hV:3≤ V.card)
   (hc:GraphConnected V G)
   (hunit:∀ z∈G,dist z.1 z.2=1)
   (hshallow:∀ x∈V,∃ i,⟪x - q i,ν i⟫_ℝ≤2)
   {m:ℕ} [NeZero m] (d:Fin m→{z // z∈G}) (hd:Function.Injective d)
   (hnext:∀ i,(d (finRotate m i)).1.1=(d i).1.2)
   (hno:∀ i,(d i).1.1≠(d (finRotate m i)).1.2)
   (hs:∀ i,∀ x∈V,x≠(d i).1.1→x≠(d i).1.2→
     0 < det2 ((d i).1.2 - (d i).1.1) (x - (d i).1.1))
   (hcore:(deepCore q ν).Nonempty)
   (hin:∀ p∈deepCore q ν,∀ i,0 < det2 ((d i).1.2 - (d i).1.1) (p - (d i).1.1))
   (i:Fin m):
   ∃! F,F∈(orbitsOf hG.toCombMap.phi).erase (orbitOf hG.toCombMap.phi (d i))∧
     (∀ p∈deepCore q ν,(∑ e∈F,dartArgument (asComplex p) e.1)= -(2*π))∧
     ∀ B∈(orbitsOf hG.toCombMap.phi).erase (orbitOf hG.toCombMap.phi (d i)),B≠F→
       ∀ x∈deepCore q ν,(∑ e∈B,dartArgument (asComplex x) e.1)=0:=by
 obtain ⟨T,hT,hGT,hmax⟩:=hG.exists_maximal_extension
 let dT (j:Fin m):{z // z∈T}:=⟨(d j).1,hGT (d j).2⟩
 let B:=Finset.univ.image (fun j => (d j).1.1)
 obtain ⟨p,hp,hgen,hheight⟩:=exists_in_open_avoiding_edges_and_heights T B
   (fun z hz => (hT.mem_V z hz).2.2) (isOpen_deepCore q ν) hcore
 have hh (j:Fin m):(d j).1.1 1≠p 1:=
   hheight _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
 have hpos:=(exterior_orbit_of_supporting_cycle hT dT hnext hno hs i).2 i
 have hout:=exterior_dartArgument_eq_two_pi_of_supporting_cycle hG d hd hnext hno hs
   p (hin p hp) hh i
 exact existsUnique_deepCore_orbit q ν hν hG hV hc (d i) hunit hshallow
   hT hGT hmax hp hgen hpos hout
theorem closedRimBalanceData_of_supporting_cycle {V:Finset P2}
   {E:Finset (P2×P2)} (hE:NonCrossing V E) {m:ℕ} [NeZero m]
   (d:Fin m→{z // z∈E}) (hd:Function.Injective (fun i => (d i).1.1))
   (hnext:∀ i,(d (finRotate m i)).1.1=(d i).1.2)
   (hno:∀ i,(d i).1.1≠(d (finRotate m i)).1.2)
   (hs:∀ i,∀ x∈V,x≠(d i).1.1→x≠(d i).1.2→
     0 < det2 ((d i).1.2 - (d i).1.1) (x - (d i).1.1))
   (p:P2) (hin:∀ i,0 < det2 ((d i).1.2 - (d i).1.1) (p - (d i).1.1))
   (i:Fin m):
   let M:=hE.toCombMap
   let P:=Finset.univ.image (fun i => (d i).1.1)
   (∀ a:{z // z∈E},a.1.1∈P→a.1.2∈P→∃ j,a= d j∨a= M.alpha (d j))→
   ∃ rim:ClosedRimBalanceData M P,rim.outer= orbitOf M.phi (d i):=by
 classical
 intro M P hcomplete
 let O:=orbitOf M.phi (d i)
 have he:O= Finset.univ.image d:=
   (exterior_orbit_of_supporting_cycle hE d hnext hno hs i).1
 have hd':Function.Injective d:=fun _ _ h => hd (congrArg (fun z:{z // z∈E} => z.1.1) h)
 have hP:P⊆V:=by
   intro x hx
   obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hx
   exact (hE.mem_V _ (d j).2).1
 have hside (j:Fin m):(d j).1.1∈P∧(d j).1.2∈P:=by
   refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),?_⟩
   rw [← hnext j]
   exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
 have hmem (j:Fin m):d j∈O:=by
   rw [he]
   exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
 have hrepr (a:{z // z∈E}) (ha:a∈O):∃ j,a= d j:=by
   rw [he] at ha
   obtain ⟨j,_,hj⟩:=Finset.mem_image.mp ha
   exact ⟨j,hj.symm⟩
 refine ⟨⟨hP,O,(mem_orbitsOf_iff _).mpr ⟨d i,rfl⟩,?_,?_,?_⟩,rfl⟩
 · rw [he,Finset.card_image_of_injective _ hd',Finset.card_univ,Fintype.card_fin]
   change m=(Finset.univ.image (fun j => (d j).1.1)).card
   rw [Finset.card_image_of_injective _ hd,Finset.card_univ,Fintype.card_fin]
 · apply Finset.disjoint_left.mpr
   intro a ha hα
   obtain ⟨b,hb,hba⟩:=Finset.mem_image.mp hα
   obtain ⟨j,rfl⟩:=hrepr a ha
   obtain ⟨k,rfl⟩:=hrepr b hb
   have h₁:=hin j
   have h₂:=hin k
   have hfst:(d k).1.2=(d j).1.1:=congrArg (fun z:{z // z∈E} => z.1.1) hba
   have hsnd:(d k).1.1=(d j).1.2:=congrArg (fun z:{z // z∈E} => z.1.2) hba
   rw [hfst,hsnd] at h₂
   simp only [det2,PiLp.sub_apply] at h₁ h₂
   nlinarith only [h₁,h₂]
 · intro a
   constructor
   · intro ha
     rcases Finset.mem_union.mp ha with h | h
     · obtain ⟨j,rfl⟩:=hrepr a h
       exact hside j
     · obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp h
       obtain ⟨j,rfl⟩:=hrepr b hb
       exact ⟨(hside j).2,(hside j).1⟩
   · rintro ⟨h₁,h₂⟩
     obtain ⟨j,h | h⟩:=hcomplete a h₁ h₂
     · exact Finset.mem_union.mpr (Or.inl (h.symm ▸ hmem j))
     · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨d j,hmem j,h.symm⟩))
theorem phi_restriction_eq_of_retained_successor {V:Finset P2}
   {G T:Finset (P2×P2)} (hG:NonCrossing V G) (a:{z // z∈G})
   (hT:NonCrossing V T) (hGT:G⊆T):
   let aT:{z // z∈T}:=⟨a.1,hGT a.2⟩
   (hT.toCombMap.phi aT).1∈G→(hG.toCombMap.phi a).1=(hT.toCombMap.phi aT).1:=by
 classical
 revert hT hGT
 refine Finset.strongInductionOn T ?_
 intro T ih hT hGT aT haT
 by_cases hTG:T⊆G
 · obtain rfl:=Finset.Subset.antisymm hTG hGT
   rfl
 obtain ⟨z,hz,hzG⟩:=Finset.not_subset.mp hTG
 let M:=hT.toCombMap
 change (M.phi aT).1∈G at haT
 let d:{z // z∈T}:=⟨z,hz⟩
 let r:=M.alpha d
 let F:=(T.erase z).erase (z.2,z.1)
 have hrG:(z.2,z.1)∉G:=fun h => hzG (hG.symm _ h)
 have hGF:G⊆F:=by
   intro w hw
   exact Finset.mem_erase.mpr ⟨fun h => hrG (h ▸ hw),
     Finset.mem_erase.mpr ⟨fun h => hzG (h ▸ hw),hGT hw⟩⟩
 have hFT:F⊆T:=(Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
 have hss:F⊂T:=hFT.ssubset_of_ne (by
   intro he
   have hzF:z∈F:=he.symm ▸ hz
   exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hzF)).1 rfl)
 let hF:=hT.erase_pair z
 let aF:{z // z∈F}:=⟨a.1,hGF a.2⟩
 let b:=hF.toCombMap.alpha aF
 have hb:(⟨b.1,hFT b.2⟩:{z // z∈T})= M.alpha aT:=Subtype.ext rfl
 have hσ:=hT.erase_pair_sigma d b
 change (hF.toCombMap.sigma b).1=
     (if M.sigma ⟨b.1,hFT b.2⟩= d then (M.sigma d).1 else
       if M.sigma ⟨b.1,hFT b.2⟩= r then (M.sigma r).1
       else (M.sigma ⟨b.1,hFT b.2⟩).1) at hσ
 rw [hb] at hσ
 have hn₁:M.phi aT≠d:=by
   intro h
   have he:(M.phi aT).1= z:=congrArg Subtype.val h
   exact hzG (he ▸ haT)
 have hn₂:M.phi aT≠r:=by
   intro h
   have he:(M.phi aT).1=(z.2,z.1):=congrArg Subtype.val h
   exact hrG (he ▸ haT)
 have hstep:(hF.toCombMap.phi aF).1=(M.phi aT).1:=by
   change (hF.toCombMap.sigma b).1=_
   change M.sigma (M.alpha aT)≠d at hn₁
   change M.sigma (M.alpha aT)≠r at hn₂
   rw [if_neg hn₁,if_neg hn₂] at hσ
   exact hσ
 exact (ih F hss hF hGF (hstep.symm ▸ haT)).trans hstep
theorem exists_sparse_connected_spanning {V:Finset P2} {E:Finset (P2×P2)}
   (hE:NonCrossing V E) (hc:GraphConnected V E) (hV:V.Nonempty):
   ∃ T:Finset (P2×P2),NonCrossing V T∧T⊆E∧
     GraphConnected V T∧T.card+2=2*V.card:=by
 classical
 let Good (W:Finset P2):=∃ F:Finset (P2×P2),
   NonCrossing W F∧F⊆E∧GraphConnected W F∧F.card+2=2*W.card
 let L:=V.powerset.filter Good
 obtain ⟨root,hr⟩:=hV
 have hroot:({root}:Finset P2)∈L:=by
   refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hr),?_⟩
   refine ⟨∅,⟨by simp,by simp,by simp,by simp⟩,Finset.empty_subset _,?_,by simp⟩
   intro x hx y hy
   simp only [Finset.mem_singleton] at hx hy
   subst x
   subst y
   exact Relation.ReflTransGen.refl
 obtain ⟨W,hWL,hmax⟩:=Finset.exists_max_image L Finset.card ⟨_,hroot⟩
 have hWV:W⊆V:=Finset.mem_powerset.mp (Finset.mem_filter.mp hWL).1
 obtain ⟨F,hF,hFE,hconn,hcard⟩:=(Finset.mem_filter.mp hWL).2
 have hWV':V⊆W:=by
   by_contra hn
   obtain ⟨y,hy,hyW⟩:=Finset.not_subset.mp hn
   obtain ⟨x,hx⟩:=Finset.card_pos.mp (show 0 < W.card by omega)
   have hcross:∃ v∈W,∃ w∉W,(v,w)∈E:=by
     have hpath:=hc x (hWV hx) y hy
     suffices hh:∀ z,Relation.ReflTransGen (fun u v => (u,v)∈E) x z→
         z∉W→∃ v∈W,∃ w∉W,(v,w)∈E from hh y hpath hyW
     intro z hz
     induction hz with
     | refl => exact fun hh => (hh hx).elim
     | @tail a b _ hab ih =>
       intro hb
       by_cases ha:a∈W
       · exact ⟨a,ha,b,hb,hab⟩
       · exact ih ha
   obtain ⟨v,hv,w,hw,hvw⟩:=hcross
   have hwV:=(hE.mem_V _ hvw).2.1
   have hne:=(hE.mem_V _ hvw).2.2
   let W':=insert w W
   let F':=insert (v,w) (insert (w,v) F)
   have hW'V:W'⊆V:=Finset.insert_subset_iff.mpr ⟨hwV,hWV⟩
   have hvW':v∈W':=Finset.mem_insert_of_mem hv
   have hwW':w∈W':=Finset.mem_insert_self _ _
   have hFF':F⊆F':=fun _ hz => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
   have hF'E:F'⊆E:=
     Finset.insert_subset_iff.mpr ⟨hvw,Finset.insert_subset_iff.mpr ⟨hE.symm _ hvw,hFE⟩⟩
   have hmemF' (z:P2×P2) (hz:z∈F'):
       z=(v,w)∨z=(w,v)∨z∈F:=by
     simpa only [F',Finset.mem_insert] using hz
   have hc':NonCrossing W' F':=by
     refine ⟨?_,?_,fun z hz p hp => hE.vertex_clear _ (hF'E hz) _ (hW'V hp),
       fun z hz u hu => hE.edge_clear _ (hF'E hz) _ (hF'E hu)⟩
     · intro z hz
       rcases hmemF' z hz with rfl | rfl | hz
       · exact ⟨hvW',hwW',hne⟩
       · exact ⟨hwW',hvW',hne.symm⟩
       · obtain ⟨h₁,h₂,h₃⟩:=hF.mem_V _ hz
         exact ⟨Finset.mem_insert_of_mem h₁,Finset.mem_insert_of_mem h₂,h₃⟩
     · intro z hz
       rcases hmemF' z hz with rfl | rfl | hz
       · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
       · exact Finset.mem_insert_self _ _
       · exact hFF' (hF.symm _ hz)
   have hconn':GraphConnected W' F':=by
     have hold (a:P2) (ha:a∈W) (b:P2) (hb:b∈W):
         Relation.ReflTransGen (fun a b => (a,b)∈F') a b:=
       Relation.ReflTransGen.mono (fun _ _ h => hFF' h) _ _ (hconn a ha b hb)
     have hout (a:P2) (ha:a∈W'):
         Relation.ReflTransGen (fun a b => (a,b)∈F') v a:=by
       rcases Finset.mem_insert.mp ha with rfl | ha
       · exact Relation.ReflTransGen.single (Finset.mem_insert_self _ _)
       · exact hold v hv a ha
     have hin (a:P2) (ha:a∈W'):
         Relation.ReflTransGen (fun a b => (a,b)∈F') a v:=by
       rcases Finset.mem_insert.mp ha with rfl | ha
       · exact Relation.ReflTransGen.single (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
       · exact hold a ha v hv
     exact fun a ha b hb => (hin a ha).trans (hout b hb)
   have hnot₁:(v,w)∉F:=fun h => hw (hF.mem_V _ h).2.1
   have hnot₂:(w,v)∉F:=fun h => hw (hF.mem_V _ h).1
   have hneq:(v,w)≠(w,v):=fun h => hne (congrArg Prod.fst h)
   have hFcard:F'.card= F.card+2:=by
     dsimp [F']
     rw [Finset.card_insert_of_notMem (by simp [hneq,hnot₁]),Finset.card_insert_of_notMem hnot₂]
   have hWcard:W'.card= W.card+1:=Finset.card_insert_of_notMem hw
   have hLW':W'∈L:=
     Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hW'V,⟨F',hc',hF'E,hconn',by omega⟩⟩
   have hh:=hmax W' hLW'
   omega
 have hWVeq:W= V:=Finset.Subset.antisymm hWV hWV'
 exact ⟨F,hWVeq ▸ hF,hFE,hWVeq ▸ hconn,hWVeq ▸ hcard⟩
theorem sameCycle_of_sparse_connected {V:Finset P2} {E:Finset (P2×P2)}
   (M:CombMap V E) (hV:2≤ V.card) (hc:GraphConnected V E)
   (he:E.card+2=2*V.card) (a b:{z // z∈E}):M.phi.SameCycle a b:=by
 have h:=M.euler_le_two hV hc
 have hf:(orbitsOf M.phi).card≤1:=by rw [← orbitCount_eq_card_orbitsOf]; omega
 have hmem (d:{z // z∈E}):orbitOf M.phi d∈orbitsOf M.phi:=
   (mem_orbitsOf_iff _).mpr ⟨d,rfl⟩
 exact (orbitOf_eq_iff M.phi).mp ((Finset.card_le_one.mp hf) _ (hmem a) _ (hmem b))
theorem phi_sameCycle_restriction_of_orbit_retained {V W:Finset P2}
   {G T:Finset (P2×P2)} (hG:NonCrossing W G) (hT:NonCrossing V T)
   (hWV:W⊆V) (hGT:G⊆T) (a:{z // z∈G}):
   let M:=hT.toCombMap.phi
   let N:=hG.toCombMap.phi
   let lift (b:{z // z∈G}):{z // z∈T}:=⟨b.1,hGT b.2⟩
   (∀ d,M.SameCycle (lift a) d→d.1∈G)→
   ∀ b,N.SameCycle a b↔M.SameCycle (lift a) (lift b):=by
 intro M N lift hs b
 let hG':NonCrossing V G:=
   ⟨fun z hz => ⟨hWV (hG.mem_V z hz).1,hWV (hG.mem_V z hz).2.1,(hG.mem_V z hz).2.2⟩,
     hG.symm,fun z hz p hp => hT.vertex_clear z (hGT hz) p hp,
     fun z hz d hd => hT.edge_clear z (hGT hz) d (hGT hd)⟩
 have hn:N= hG'.toCombMap.phi:=rfl
 have hpow (k:ℕ):lift ((N^k) a)=(M^k) (lift a):=by
   induction k with
   | zero => rfl
   | succ k ih =>
     let x:=(N^k) a
     have hx:lift x=(M^k) (lift a):=ih
     have hret:(M (lift x)).1∈G:=by
       rw [hx,← Equiv.Perm.mul_apply,← pow_succ']
       exact hs _ ⟨((k+1:ℕ):ℤ),by rw [zpow_natCast]⟩
     have he:=phi_restriction_eq_of_retained_successor hG' x hT hGT hret
     change ((hG'.toCombMap.phi) x).1=(M (lift x)).1 at he
     rw [← hn] at he
     rw [pow_succ',Equiv.Perm.mul_apply,pow_succ',Equiv.Perm.mul_apply]
     apply Subtype.ext
     exact he.trans (congrArg (fun z:{z // z∈T} => (M z).1) hx)
 constructor
 · intro h
   obtain ⟨k,hk⟩:=h.exists_nat_pow_eq
   refine ⟨(k:ℤ),?_⟩
   rw [zpow_natCast,← hpow,hk]
 · intro h
   obtain ⟨k,hk⟩:=h.exists_nat_pow_eq
   refine ⟨(k:ℤ),?_⟩
   rw [zpow_natCast]
   have he:=(hpow k).trans hk
   exact Subtype.ext (congrArg (fun z:{z // z∈T} => z.1) he)
lemma sigma_next_of_two_darts {V:Finset P2} {E:Finset (P2×P2)}
   (M:CombMap V E) {r b:{z // z∈E}} (hne:r≠b)
   (hnext:M.sigma r= b)
   (hstar:∀ c:{z // z∈E},c.1.1= b.1.1→c= r∨c= b):
   M.sigma b= r:=by
 rcases hstar (M.sigma b) (M.sigma_fst b) with h | h
 · exact h
 · exact (hne (M.sigma.injective (hnext.trans h.symm))).elim
lemma sigma_next_of_three_darts {V:Finset P2} {E:Finset (P2×P2)}
   (M:CombMap V E) {r b s:{z // z∈E}}
   (hrb:r≠b) (hrs:r≠s) (hbs:b≠s)
   (hs:s.1.1= b.1.1) (hnext:M.sigma r= b)
   (hstar:∀ c:{z // z∈E},c.1.1= b.1.1→c= r∨c= b∨c= s):
   M.sigma b= s∧M.sigma s= r:=by
 have hr_src:r.1.1= b.1.1:=(M.sigma_fst r).symm.trans (congrArg (fun z => z.1.1) hnext)
 have hnot:M.sigma b≠r:=by
   intro hback
   have hpow (k:ℕ):(M.sigma^k) r= r∨(M.sigma^k) r= b:=by
     induction k with
     | zero => exact Or.inl rfl
     | succ k ih =>
       rw [pow_succ',Equiv.Perm.mul_apply]
       rcases ih with h | h
       · exact Or.inr ((congrArg M.sigma h).trans hnext)
       · exact Or.inl ((congrArg M.sigma h).trans hback)
   obtain ⟨k,hk⟩:=(M.sigma_trans r s (hr_src.trans hs.symm)).exists_nat_pow_eq
   rcases hpow k with h | h
   · exact hrs (h.symm.trans hk)
   · exact hbs (h.symm.trans hk)
 have hb:M.sigma b= s:=by
   rcases hstar (M.sigma b) (M.sigma_fst b) with h | h | h
   · exact (hnot h).elim
   · exact (hrb (M.sigma.injective (hnext.trans h.symm))).elim
   · exact h
 refine ⟨hb,?_⟩
 rcases hstar (M.sigma s) ((M.sigma_fst s).trans hs) with h | h | h
 · exact h
 · exact (hrs (M.sigma.injective (hnext.trans h.symm))).elim
 · exact (hbs (M.sigma.injective (hb.trans h.symm))).elim
theorem orbit_meets_deleted_darts_of_sparse_restriction {V W:Finset P2}
   {G T:Finset (P2×P2)} (hG:NonCrossing W G) (hT:NonCrossing V T)
   (hWV:W⊆V) (hGT:G⊆T) (hW:2≤ W.card)
   (hc:GraphConnected W G) (he:G.card+2=2*W.card)
   (b:{z // z∈G})
   (hb:(hT.toCombMap.phi (⟨b.1,hGT b.2⟩:{z // z∈T})).1∉G)
   {O:Finset {z // z∈T}} (hO:O∈orbitsOf hT.toCombMap.phi):
   ∃ a∈O,a.1∉G:=by
 obtain ⟨a,rfl⟩:=(mem_orbitsOf_iff hT.toCombMap.phi).mp hO
 by_contra! hstay
 let M:=hT.toCombMap.phi
 let lift (u:{z // z∈G}):{z // z∈T}:=⟨u.1,hGT u.2⟩
 have hh (u:{z // z∈T}) (hu:M.SameCycle a u):u.1∈G:=
   hstay u ((mem_orbitOf_iff M).mpr hu)
 let aG:{z // z∈G}:=⟨a.1,hh a Equiv.Perm.SameCycle.rfl⟩
 have heq:lift aG= a:=Subtype.ext rfl
 have hemb (u:{z // z∈T}) (hu:M.SameCycle (lift aG) u):u.1∈G:=
   hh u (heq ▸ hu)
 have hc':hG.toCombMap.phi.SameCycle aG b:=
   sameCycle_of_sparse_connected hG.toCombMap hW hc he aG b
 have hsc:M.SameCycle (lift aG) (lift b):=
   (phi_sameCycle_restriction_of_orbit_retained hG hT hWV hGT aG hemb b).mp hc'
 have hstep:M.SameCycle (lift b) (M (lift b)):=⟨1,by simp⟩
 exact hb (hemb _ (hsc.trans hstep))
theorem sameCycle_of_connected_restriction {V:Finset P2}
   {G T:Finset (P2×P2)} (hG:NonCrossing V G) (hV:2≤ V.card)
   (hc:GraphConnected V G) (a b:{z // z∈G})
   (hT:NonCrossing V T) (hGT:G⊆T)
   (he:2*V.card+2*orbitCount hT.toCombMap.phi= T.card+4)
   (hsc:hT.toCombMap.phi.SameCycle
     ⟨a.1,hGT a.2⟩ ⟨b.1,hGT b.2⟩):
   hG.toCombMap.phi.SameCycle a b:=by
 classical
 revert hT hGT he hsc
 refine Finset.strongInductionOn T ?_
 intro T ih hT hGT he hsc
 by_cases hTG:T⊆G
 · obtain rfl:=Finset.Subset.antisymm hTG hGT
   exact hsc
 obtain ⟨z,hz,hzG⟩:=Finset.not_subset.mp hTG
 let d:{z // z∈T}:=⟨z,hz⟩
 let F:=(T.erase z).erase (z.2,z.1)
 have hrG:(z.2,z.1)∉G:=fun h => hzG (hG.symm _ h)
 have hGF:G⊆F:=by
   intro w hw
   exact Finset.mem_erase.mpr ⟨fun h => hrG (h ▸ hw),
     Finset.mem_erase.mpr ⟨fun h => hzG (h ▸ hw),hGT hw⟩⟩
 have hFT:F⊆T:=(Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
 have hss:F⊂T:=hFT.ssubset_of_ne (by
   intro h
   have hzF:z∈F:=h.symm ▸ hz
   exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hzF)).1 rfl)
 let hF:=hT.erase_pair z
 have hcF:GraphConnected V F:=fun u hu v hv =>
   Relation.ReflTransGen.mono (fun _ _ h => hGF h) u v (hc u hu v hv)
 obtain ⟨heF,_,hmerge⟩:=geometric_deletion_sameCycle_iff hT d hV he hcF
 have hscF:=(hmerge ⟨a.1,hGF a.2⟩ ⟨b.1,hGF b.2⟩).mpr (Or.inl hsc)
 exact ih F hss hF hGF heF hscF
lemma sameCycle_reaches_marked_index {α β:Type*} [Fintype β]
   (φ:Equiv.Perm α) (ρ:Equiv.Perm β) (d:β→α) (S:Set β)
   (hcyc:∀ i j,ρ.SameCycle i j) (hne:S.Nonempty)
   (hstep:∀ i∉S,φ (d i)= d (ρ i)) (i:β):
   ∃ j∈S,φ.SameCycle (d i) (d j):=by
 by_contra! h
 have hp (k:ℕ):φ.SameCycle (d i) (d ((ρ^k) i)):=by
   induction k with
   | zero => exact Equiv.Perm.SameCycle.rfl
   | succ k ih =>
     let j:=(ρ^k) i
     have hj:j∉S:=fun hs => h j hs ih
     rw [pow_succ',Equiv.Perm.mul_apply]
     have hnext:φ.SameCycle (d j) (φ (d j)):=⟨1,by simp⟩
     exact ih.trans ((hstep j hj) ▸ hnext)
 obtain ⟨j,hj⟩:=hne
 obtain ⟨k,hk⟩:=(hcyc i j).exists_nat_pow_eq
 exact h j hj (hk ▸ hp k)
theorem marked_orbits_injective_of_sparse_restriction {V W:Finset P2}
   {G T:Finset (P2×P2)} (hG:NonCrossing W G) (hT:NonCrossing V T)
   (hWV:W⊆V) (hGT:G⊆T) (hW:2≤ W.card)
   (hc:GraphConnected W G) (he:G.card+2=2*W.card)
   (b:{z // z∈G})
   (hb:(hT.toCombMap.phi (⟨b.1,hGT b.2⟩:{z // z∈T})).1∉G)
   {O:Finset {z // z∈T}} (hO:O∈orbitsOf hT.toCombMap.phi)
   {β:Type*} [Fintype β] [DecidableEq β] (ρ:Equiv.Perm β)
   (hcyc:∀ i j,ρ.SameCycle i j)
   (f:β→{z // z∈T}) (S:Finset β) (hS:S.Nonempty)
   (hfo:∀ i,f i∉O)
   (hdeleted:∀ a:{z // z∈T},a.1∉G→a∈O∨∃ i,a= f i)
   (hstep:∀ i∉S,hT.toCombMap.phi (f i)= f (ρ i))
   (hcard:((orbitsOf hT.toCombMap.phi).erase O).card= S.card):
   Set.InjOn (fun i => orbitOf hT.toCombMap.phi (f i)) (S:Set β):=by
 classical
 let M:=hT.toCombMap.phi
 let Fs:=(orbitsOf M).erase O
 let label (i:β):=orbitOf M (f i)
 have horbit {F:Finset {z // z∈T}} (hF:F∈orbitsOf M)
     {a:{z // z∈T}} (ha:a∈F):orbitOf M a= F:=by
   obtain ⟨x,hx⟩:=(mem_orbitsOf_iff M).mp hF
   have hh:=(mem_orbitOf_iff M).mp (hx.symm ▸ ha)
   exact ((orbitOf_eq_iff M).mpr hh.symm).trans hx
 have hoff (i:β):label i∈Fs:=by
   refine Finset.mem_erase.mpr ⟨?_,(mem_orbitsOf_iff M).mpr ⟨f i,rfl⟩⟩
   intro h
   exact hfo i (h ▸ (mem_orbitOf_iff M).mpr Equiv.Perm.SameCycle.rfl)
 have hcover (F:Finset {z // z∈T}) (hF:F∈Fs):∃ i∈S,label i= F:=by
   have hFo:=Finset.mem_of_mem_erase hF
   obtain ⟨a,ha,had⟩:=orbit_meets_deleted_darts_of_sparse_restriction
     hG hT hWV hGT hW hc he b hb hFo
   rcases hdeleted a had with haO | ⟨i,rfl⟩
   · exact ((Finset.mem_erase.mp hF).1 ((horbit hFo ha).symm.trans (horbit hO haO))).elim
   · obtain ⟨j,hj,hij⟩:=sameCycle_reaches_marked_index M ρ f (S:Set β)
       hcyc (by simpa using hS) hstep i
     exact ⟨j,hj,((orbitOf_eq_iff M).mpr hij.symm).trans (horbit hFo ha)⟩
 have himg:S.image label= Fs:=by
   ext F
   exact ⟨fun h => by obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h; exact hoff i,
     fun h => Finset.mem_image.mpr (hcover F h)⟩
 apply Finset.card_image_iff.mp
 rw [himg]
 exact hcard
theorem equal_spoke_counts_on_orbit {V:Finset P2} {E:Finset (P2×P2)}
   (M:CombMap V E) (P:Finset P2)
   {O:Finset {z // z∈E}} (hO:O∈orbitsOf M.phi):
   (O.filter (fun a => a.1.1∈P∧a.1.2∉P)).card=
     (O.filter (fun a => a.1.1∉P∧a.1.2∈P)).card:=by
 classical
 obtain ⟨d,rfl⟩:=(mem_orbitsOf_iff M.phi).mp hO
 let O:=orbitOf M.phi d
 let w (a:{z // z∈E}):ℤ:=if a.1.1∈P then 1 else 0
 have hperm:(∑ a∈O,w (M.phi a))=∑ a∈O,w a:=by
   refine Finset.sum_equiv M.phi ?_ (fun _ _ => rfl)
   intro a
   have hs:M.phi.SameCycle a (M.phi a):=⟨1,by simp⟩
   change a∈orbitOf M.phi d↔M.phi a∈orbitOf M.phi d
   rw [mem_orbitOf_iff,mem_orbitOf_iff]
   exact ⟨fun h => h.trans hs,fun h => h.trans hs.symm⟩
 have hdiff:
     (∑ a∈O,if a.1.1∈P∧a.1.2∉P then (1:ℤ) else 0) -
       (∑ a∈O,if a.1.1∉P∧a.1.2∈P then (1:ℤ) else 0)=
     (∑ a∈O,(w a - w (M.phi a))):=by
   rw [← Finset.sum_sub_distrib]
   apply Finset.sum_congr rfl
   intro a _
   by_cases h₁:a.1.1∈P <;> by_cases h₂:a.1.2∈P <;>
     simp [w,M.phi_fst,h₁,h₂]
 rw [Finset.sum_sub_distrib,hperm,sub_self] at hdiff
 have hcard:((O.filter (fun a => a.1.1∈P∧a.1.2∉P)).card:ℤ) -
     ((O.filter (fun a => a.1.1∉P∧a.1.2∈P)).card:ℤ)=0:=by
   simpa only [Finset.sum_boole] using hdiff
 exact_mod_cast sub_eq_zero.mp hcard
theorem two_spokes_of_one_outgoing_spoke {V:Finset P2} {E:Finset (P2×P2)}
   (M:CombMap V E) (P:Finset P2)
   {O:Finset {z // z∈E}} (hO:O∈orbitsOf M.phi)
   (h:(O.filter (fun a => a.1.1∈P∧a.1.2∉P)).card=1):
   (O.filter (fun a => (a.1.1∈P∧a.1.2∉P)∨(a.1.1∉P∧a.1.2∈P))).card=2:=by
 classical
 let A:=O.filter (fun a => a.1.1∈P∧a.1.2∉P)
 let B:=O.filter (fun a => a.1.1∉P∧a.1.2∈P)
 have he:O.filter (fun a => (a.1.1∈P∧a.1.2∉P) ∨
     (a.1.1∉P∧a.1.2∈P))= A∪B:=by
   ext a
   simp only [A,B,Finset.mem_filter,Finset.mem_union,and_or_left]
 have hd:Disjoint A B:=Finset.disjoint_left.mpr fun _ hA hB =>
   (Finset.mem_filter.mp hB).2.1 (Finset.mem_filter.mp hA).2.1
 have hB:B.card=1:=(equal_spoke_counts_on_orbit M P hO).symm.trans h
 rw [he,Finset.card_union_of_disjoint hd,h,hB]
theorem two_spokes_on_sector_of_marked_orbits {V:Finset P2} {E:Finset (P2×P2)}
   (M:CombMap V E) (P:Finset P2) {F:Finset {z // z∈E}}
   (hF:F∈orbitsOf M.phi)
   {β:Type*} [Fintype β] [DecidableEq β] (ρ:Equiv.Perm β)
   (hcyc:∀ i j,ρ.SameCycle i j)
   (rim spoke:β→{z // z∈E}) (S:Finset β) (hS:S.Nonempty)
   (hstep:∀ i∉S,M.phi (rim i)= rim (ρ i))
   (hmark:∀ i∈S,M.phi (rim i)= spoke i)
   (hspoke:∀ a:{z // z∈E},(a.1.1∈P∧a.1.2∉P)↔∃ i∈S,a= spoke i)
   (hinj:Set.InjOn (fun i => orbitOf M.phi (rim i)) (S:Set β))
   (hsector:∃ i,rim i∈F):
   (F.filter (fun a => (a.1.1∈P∧a.1.2∉P)∨(a.1.1∉P∧a.1.2∈P))).card=2:=by
 classical
 have hw (a:{z // z∈E}) (ha:a∈F):orbitOf M.phi a= F:=by
   obtain ⟨d,hd⟩:=(mem_orbitsOf_iff M.phi).mp hF
   have hda:=(mem_orbitOf_iff M.phi).mp (hd.symm ▸ ha)
   exact ((orbitOf_eq_iff M.phi).mpr hda.symm).trans hd
 have hstep' (a:{z // z∈E}):M.phi.SameCycle a (M.phi a):=⟨1,by simp⟩
 have hclosure {a b:{z // z∈E}} (ha:a∈F) (hab:M.phi.SameCycle a b):b∈F:=
   hw a ha ▸ (mem_orbitOf_iff M.phi).mpr hab
 obtain ⟨i,hi⟩:=hsector
 obtain ⟨j,hj,hij⟩:=sameCycle_reaches_marked_index M.phi ρ rim (S:Set β)
   hcyc (by simpa using hS) hstep i
 have hrim:rim j∈F:=hclosure hi hij
 have hmark' (k:β) (hk:k∈S):M.phi.SameCycle (rim k) (spoke k):=by
   rw [← hmark k hk]
   exact hstep' _
 have hone:F.filter (fun a => a.1.1∈P∧a.1.2∉P)={spoke j}:=by
   ext a
   rw [Finset.mem_filter,Finset.mem_singleton]
   constructor
   · rintro ⟨hF',hsp⟩
     obtain ⟨k,hk,rfl⟩:=(hspoke a).mp hsp
     have hrk:=hclosure hF' (hmark' k hk).symm
     have hkj:=hinj hk hj ((hw _ hrk).trans (hw _ hrim).symm)
     rw [hkj]
   · rintro rfl
     exact ⟨hclosure hrim (hmark' j hj),(hspoke _).mpr ⟨j,hj,rfl⟩⟩
 apply two_spokes_of_one_outgoing_spoke M P hF
 rw [hone,Finset.card_singleton]
lemma dartGap_ge_pi_div_three_of_unit_rays (p q r:P2)
   (hu:dist p q=1) (hv:dist p r=1) (hsep:1≤ dist q r)
   (hgap:dartGap (p,q) (p,r)≤π):
   π/3≤ dartGap (p,q) (p,r):=by
 let s:=q+(r - p)
 have he:s - q= r - p:=by dsimp [s]; abel
 have ha:dartArg (q,s)= dartArg (p,r):=by
   change (asComplex (s - q)).arg=(asComplex (r - p)).arg
   rw [he]
 have hgap':dartGap (p,q) (q,s)= dartGap (p,q) (p,r):=by
   simp only [dartGap,ha]
 have hnu:‖q - p‖=1:=by rw [← dist_eq_norm,dist_comm]; exact hu
 have hnv:‖r - p‖=1:=by rw [← dist_eq_norm,dist_comm]; exact hv
 have hd:1≤‖(q - p) - (r - p)‖:=by
   rw [show (q - p) - (r - p)= q - r by abel,← dist_eq_norm]
   exact hsep
 have hsq:1≤‖(q - p) - (r - p)‖^2:=by nlinarith
 have hcs:=(chord_gap_trig p q s (hgap'.symm ▸ hgap)).2
 rw [hgap',he,hnu,hnv,mul_one,mul_one] at hcs
 rw [norm_sub_sq_real,hnu,hnv,hcs] at hsq
 by_contra! h
 have hcos:=Real.cos_lt_cos_of_nonneg_of_le_pi
   (dartGap_bounds (p,q) (p,r)).1.le (by linarith [Real.pi_pos]) h
 rw [Real.cos_pi_div_three] at hcos
 linarith
theorem eq_of_unit_darts_in_open_wedge {V:Finset P2} {E:Finset (P2×P2)}
   (hE:NonCrossing V E)
   (hu:∀ z∈E,dist z.1 z.2=1)
   (hsep:∀ p∈V,∀ q∈V,p≠q→1≤ dist p q)
   {a b c d:{z // z∈E}} (hb:b.1.1= a.1.1)
   (hc:c.1.1= a.1.1) (hd:d.1.1= a.1.1)
   (hab:dartGap a.1 b.1 < π)
   (hac:dartGap a.1 c.1 < π) (hcb:dartGap c.1 b.1 < π)
   (had:dartGap a.1 d.1 < π) (hdb:dartGap d.1 b.1 < π):
   c= d:=by
 have hfloor (x y:{z // z∈E}) (hsrc:y.1.1= x.1.1) (hxy:x≠y)
     (hg:dartGap x.1 y.1≤π):π/3≤ dartGap x.1 y.1:=by
   have hne:x.1.2≠y.1.2:=fun h => hxy (Subtype.ext (Prod.ext hsrc.symm h))
   have hUy:=hu _ y.2
   rw [hsrc] at hUy
   have hdist:=hsep _ (hE.mem_V _ x.2).2.1 _ (hE.mem_V _ y.2).2.1 hne
   change dartGap (x.1.1,x.1.2) (y.1.1,y.1.2)≤π at hg
   change π/3≤ dartGap (x.1.1,x.1.2) (y.1.1,y.1.2)
   rw [hsrc] at hg ⊢
   exact dartGap_ge_pi_div_three_of_unit_rays x.1.1 x.1.2 y.1.2
     (hu _ x.2) hUy hdist hg
 have hshort {x y:{z // z∈E}} (h:dartGap x.1 y.1 < π):x≠y:=by
   intro he
   subst y
   simp [dartGap] at h
   linarith [Real.pi_pos]
 have himpossible (x y:{z // z∈E}) (hx:x.1.1= a.1.1) (hy:y.1.1= a.1.1)
     (hne:x≠y) (hax:dartGap a.1 x.1 < π) (hay:dartGap a.1 y.1 < π)
     (hyb:dartGap y.1 b.1 < π) (hlt:dartGap a.1 x.1 < dartGap a.1 y.1):False:=by
   have hxy:=dartGap_sub a.1 x.1 y.1 hlt
   have hxy':dartGap x.1 y.1≤π:=by linarith [(dartGap_bounds a.1 x.1).1]
   have hsum:=dartGap_add a.1 y.1 b.1 (by linarith)
   have h₁:=hfloor a x hx (hshort hax) hax.le
   have h₂:=hfloor x y (hy.trans hx.symm) hne hxy'
   have h₃:=hfloor y b (hb.trans hy.symm) (hshort hyb) hyb.le
   linarith
 by_contra hne
 have hs:dartGap a.1 c.1≠dartGap a.1 d.1:=by
   intro h
   have harg:=dartArg_eq_of_gap_eq h
   have hc':(a.1.1,c.1.2)∈E:=by rw [← hc]; exact c.2
   have hd':(a.1.1,d.1.2)∈E:=by rw [← hd]; exact d.2
   have harg':dartArg (a.1.1,c.1.2)= dartArg (a.1.1,d.1.2):=by
     change dartArg (c.1.1,c.1.2)= dartArg (d.1.1,d.1.2) at harg
     simpa only [hc,hd] using harg
   exact hne (Subtype.ext (Prod.ext (hc.trans hd.symm) (hE.dartArg_inj hc' hd' harg')))
 rcases lt_or_gt_of_ne hs with h | h
 · exact himpossible c d hc hd hne hac had hdb h
 · exact himpossible d c hd hc (Ne.symm hne) had hac hcb h
theorem eq_of_nonrim_darts_at_supporting_pin {V:Finset P2} {E:Finset (P2×P2)}
   (hE:NonCrossing V E)
   (hu:∀ z∈E,dist z.1 z.2=1)
   (hsep:∀ p∈V,∀ q∈V,p≠q→1≤ dist p q)
   (a b:{z // z∈E}) (hsrc:b.1.1= a.1.2) (hno:a.1.1≠b.1.2)
   (hs:∀ e∈({a,b}:Finset {z // z∈E}),∀ x∈V,
     x≠e.1.1→x≠e.1.2→0 < det2 (e.1.2 - e.1.1) (x - e.1.1))
   (c d:{z // z∈E}) (hc:c.1.1= b.1.1) (hd:d.1.1= b.1.1)
   (hcb:c≠b) (hdb:d≠b)
   (hca:c≠hE.toCombMap.alpha a) (hda:d≠hE.toCombMap.alpha a):
   c= d:=by
 classical
 let r:=hE.toCombMap.alpha a
 have hn (z:{z // z∈E}):z.1.1≠z.1.2:=(hE.mem_V _ z.2).2.2
 have hsidea:=hs a (by simp)
 have hsideb:=hs b (by simp)
 have hbr:dartGap b.1 r.1 < π:=by
   apply (dartGap_lt_pi_iff_det _ _ (hn b) (hn r)).mpr
   change 0 < det2 (b.1.2 - b.1.1) (a.1.1 - a.1.2)
   rw [← hsrc]
   exact hsideb _ (hE.mem_V _ a.2).1 ((hn a).trans_eq hsrc.symm) hno
 have hgap (x:{z // z∈E}) (hx:x.1.1= b.1.1) (hxb:x≠b) (hxr:x≠r):
     dartGap b.1 x.1 < π∧dartGap x.1 r.1 < π:=by
   obtain ⟨_,hxV,hne⟩:=hE.mem_V _ x.2
   have hneB:x.1.2≠b.1.2:=fun h => hxb (Subtype.ext (Prod.ext hx h))
   have hneA:x.1.2≠a.1.1:=
     fun h => hxr (Subtype.ext (Prod.ext (hx.trans hsrc) h))
   have hneMid:x.1.2≠b.1.1:=hne.symm.trans_eq hx
   constructor
   · apply (dartGap_lt_pi_iff_det _ _ (hn b) (hn x)).mpr
     rw [hx]
     exact hsideb _ hxV hneMid hneB
   · apply (dartGap_lt_pi_iff_det _ _ (hn x) (hn r)).mpr
     have hdet:=hsidea _ hxV hneA (hneMid.trans_eq hsrc)
     change 0 < det2 (x.1.2 - x.1.1) (a.1.1 - a.1.2)
     rw [hx,hsrc]
     simp only [det2,PiLp.sub_apply] at *
     nlinarith only [hdet]
 obtain ⟨hc₁,hc₂⟩:=hgap c hc hcb hca
 obtain ⟨hd₁,hd₂⟩:=hgap d hd hdb hda
 exact eq_of_unit_darts_in_open_wedge hE hu hsep hsrc.symm hc hd hbr hc₁ hc₂ hd₁ hd₂
lemma graphConnected_of_cyclic_darts {m:ℕ} [NeZero m]
   (q:Fin m→P2) (R:Finset (P2×P2))
   (hR:∀ i,(q i,q (finRotate m i))∈R):
   GraphConnected (Finset.univ.image q) R:=by
 intro x hx y hy
 obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hx
 obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hy
 have hp (k:ℕ):
     Relation.ReflTransGen (fun u v => (u,v)∈R) (q i) (q ((finRotate m)^[k] i)):=by
   induction k with
   | zero => exact Relation.ReflTransGen.refl
   | succ k ih =>
     rw [Function.iterate_succ',Function.comp_apply]
     exact ih.tail (hR _)
 let k:=j - i
 have hrot:(finRotate m)^[k.1] i= j:=by
   rw [← finCycle_eq_finRotate_iterate,finCycle_apply,show i+k= j by
     dsimp [k]; rw [add_comm,sub_add_cancel]]
 exact hrot ▸ hp k
lemma graphConnected_union_of_common_vertex {V W:Finset P2}
   {E F:Finset (P2×P2)} (hE:GraphConnected V E) (hF:GraphConnected W F)
   {p:P2} (hpV:p∈V) (hpW:p∈W):
   GraphConnected (V∪W) (E∪F):=by
 have hin (x:P2) (hx:x∈V∪W):
     Relation.ReflTransGen (fun u v => (u,v)∈E∪F) x p:=by
   rcases Finset.mem_union.mp hx with hx | hx
   · exact Relation.ReflTransGen.mono (fun _ _ h => Finset.mem_union.mpr (Or.inl h))
       _ _ (hE x hx p hpV)
   · exact Relation.ReflTransGen.mono (fun _ _ h => Finset.mem_union.mpr (Or.inr h))
       _ _ (hF x hx p hpW)
 have hout (x:P2) (hx:x∈V∪W):
     Relation.ReflTransGen (fun u v => (u,v)∈E∪F) p x:=by
   rcases Finset.mem_union.mp hx with hx | hx
   · exact Relation.ReflTransGen.mono (fun _ _ h => Finset.mem_union.mpr (Or.inl h))
       _ _ (hE p hpV x hx)
   · exact Relation.ReflTransGen.mono (fun _ _ h => Finset.mem_union.mpr (Or.inr h))
       _ _ (hF p hpW x hx)
 exact fun x hx y hy => (hin x hx).trans (hout y hy)
theorem attach_spokes_to_sparse_drawing {V C P:Finset P2}
   {E F:Finset (P2×P2)} (hE:NonCrossing V E) (hC:C⊆V) (hP:P⊆V)
   (hCP:Disjoint C P) (hF:NonCrossing C F) (hFE:F⊆E)
   (hc:GraphConnected C F) (he:F.card+2=2*C.card)
   (foot:{p // p∈P}→P2) (hfoot:∀ p,foot p∈C)
   (hbar:∀ p,(p.1,foot p)∈E):
   let A:=Finset.univ.image (fun p => (p.1,foot p))
   let B:=Finset.univ.image (fun p => (foot p,p.1))
   let G:=F∪(A∪B)
   NonCrossing (C∪P) G∧G⊆E∧
     GraphConnected (C∪P) G∧G.card+2=2*(C∪P).card:=by
 classical
 intro A B G
 have ha (z:P2×P2) (hz:z∈A):z.1∈P∧z.2∈C:=by
   obtain ⟨p,_,rfl⟩:=Finset.mem_image.mp hz
   exact ⟨p.2,hfoot p⟩
 have hb (z:P2×P2) (hz:z∈B):z.1∈C∧z.2∈P:=by
   obtain ⟨p,_,rfl⟩:=Finset.mem_image.mp hz
   exact ⟨hfoot p,p.2⟩
 have hW:C∪P⊆V:=Finset.union_subset hC hP
 have hFG:F⊆G:=Finset.subset_union_left
 have hAG:A⊆G:=fun _ h => Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl h)))
 have hBG:B⊆G:=fun _ h => Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr h)))
 have hGE:G⊆E:=by
   intro z hz
   rcases Finset.mem_union.mp hz with hz | hz
   · exact hFE hz
   rcases Finset.mem_union.mp hz with hz | hz
   · obtain ⟨p,_,rfl⟩:=Finset.mem_image.mp hz
     exact hbar p
   · obtain ⟨p,_,rfl⟩:=Finset.mem_image.mp hz
     exact hE.symm _ (hbar p)
 refine ⟨⟨?_,?_,fun z hz p hp => hE.vertex_clear _ (hGE hz) _ (hW hp),
   fun z hz w hw => hE.edge_clear _ (hGE hz) _ (hGE hw)⟩,hGE,?_,?_⟩
 · intro z hz
   refine ⟨?_,?_,(hE.mem_V _ (hGE hz)).2.2⟩
   all_goals
     rcases Finset.mem_union.mp hz with hz | hz
     · first | exact Finset.mem_union.mpr (Or.inl (hF.mem_V _ hz).1) |
         exact Finset.mem_union.mpr (Or.inl (hF.mem_V _ hz).2.1)
     rcases Finset.mem_union.mp hz with hz | hz
     · first | exact Finset.mem_union.mpr (Or.inr (ha _ hz).1) |
         exact Finset.mem_union.mpr (Or.inl (ha _ hz).2)
     · first | exact Finset.mem_union.mpr (Or.inl (hb _ hz).1) |
         exact Finset.mem_union.mpr (Or.inr (hb _ hz).2)
 · intro z hz
   rcases Finset.mem_union.mp hz with hz | hz
   · exact hFG (hF.symm _ hz)
   rcases Finset.mem_union.mp hz with hz | hz
   · obtain ⟨p,_,rfl⟩:=Finset.mem_image.mp hz
     exact hBG (Finset.mem_image_of_mem _ (Finset.mem_univ _))
   · obtain ⟨p,_,rfl⟩:=Finset.mem_image.mp hz
     exact hAG (Finset.mem_image_of_mem _ (Finset.mem_univ _))
 · have hreach (x:P2) (hx:x∈C∪P):∃ y∈C,
       Relation.ReflTransGen (fun u v => (u,v)∈G) x y∧
       Relation.ReflTransGen (fun u v => (u,v)∈G) y x:=by
     rcases Finset.mem_union.mp hx with hx | hx
     · exact ⟨x,hx,Relation.ReflTransGen.refl,Relation.ReflTransGen.refl⟩
     · let p:{p // p∈P}:=⟨x,hx⟩
       exact ⟨foot p,hfoot p,
         Relation.ReflTransGen.single (hAG (Finset.mem_image_of_mem _ (Finset.mem_univ p))),
         Relation.ReflTransGen.single (hBG (Finset.mem_image_of_mem _ (Finset.mem_univ p)))⟩
   intro x hx y hy
   obtain ⟨u,hu,hxu,_⟩:=hreach x hx
   obtain ⟨v,hv,_,hvy⟩:=hreach y hy
   exact hxu.trans ((Relation.ReflTransGen.mono (fun _ _ h => hFG h) _ _ (hc u hu v hv)).trans hvy)
 · have hAB:Disjoint A B:=Finset.disjoint_left.mpr fun z hz hw =>
     (Finset.disjoint_left.mp hCP) (hb z hw).1 (ha z hz).1
   have hFcross:Disjoint F (A∪B):=by
     apply Finset.disjoint_left.mpr
     intro z hz hcross
     rcases Finset.mem_union.mp hcross with h | h
     · exact (Finset.disjoint_left.mp hCP) (hF.mem_V _ hz).1 (ha z h).1
     · exact (Finset.disjoint_left.mp hCP) (hF.mem_V _ hz).2.1 (hb z h).2
   have hAcard:A.card= P.card:=by
     dsimp [A]
     rw [Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Prod.fst h)),
       Finset.card_attach]
   have hBcard:B.card= P.card:=by
     dsimp [B]
     rw [Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Prod.snd h)),
       Finset.card_attach]
   change (F∪(A∪B)).card+2=_
   rw [Finset.card_union_of_disjoint hFcross,Finset.card_union_of_disjoint hAB,
     hAcard,hBcard,Finset.card_union_of_disjoint hCP]
   omega
theorem rim_union_bounded_orbits_card {V C P S:Finset P2}
   {E G R:Finset (P2×P2)} (hE:NonCrossing V E) (hV:2≤ V.card)
   (hVC:V= C∪P) (hCP:Disjoint C P) (hSP:S⊆P) (hS:S.Nonempty)
   (hG:NonCrossing (C∪S) G) (hGE:G⊆E) (hcG:GraphConnected (C∪S) G)
   (hR:NonCrossing P R) (hRE:R⊆E) (hcR:GraphConnected P R)
   (htouch:∀ z∈G,z.1∈C∨z.2∈C)
   (hGc:G.card+2=2*(C∪S).card) (hRc:R.card=2*P.card)
   (he:2*V.card+2*orbitCount hE.toCombMap.phi= E.card+4):
   ∃ hU:NonCrossing V (G∪R),GraphConnected V (G∪R)∧
     ∀ O∈orbitsOf hU.toCombMap.phi,((orbitsOf hU.toCombMap.phi).erase O).card= S.card:=by
 classical
 have hUE:G∪R⊆E:=Finset.union_subset hGE hRE
 have hU:NonCrossing V (G∪R):=by
   refine ⟨fun z hz => hE.mem_V _ (hUE hz),?_,
     fun z hz p hp => hE.vertex_clear _ (hUE hz) _ hp,
     fun z hz w hw => hE.edge_clear _ (hUE hz) _ (hUE hw)⟩
   intro z hz
   rcases Finset.mem_union.mp hz with hz | hz
   · exact Finset.mem_union.mpr (Or.inl (hG.symm _ hz))
   · exact Finset.mem_union.mpr (Or.inr (hR.symm _ hz))
 obtain ⟨s,hs⟩:=hS
 have hcu:=graphConnected_union_of_common_vertex hcG hcR
   (Finset.mem_union.mpr (Or.inr hs)) (hSP hs)
 rw [Finset.union_assoc,Finset.union_eq_right.mpr hSP,← hVC] at hcu
 have hdis:Disjoint G R:=by
   apply Finset.disjoint_left.mpr
   intro z hzg hzr
   obtain ⟨h₁,h₂,_⟩:=hR.mem_V _ hzr
   rcases htouch z hzg with h | h
   · exact (Finset.disjoint_left.mp hCP) h h₁
   · exact (Finset.disjoint_left.mp hCP) h h₂
 have hvCard:V.card= C.card+P.card:=by rw [hVC,Finset.card_union_of_disjoint hCP]
 have hCs:(C∪S).card= C.card+S.card:=Finset.card_union_of_disjoint (hCP.mono_right hSP)
 have heU:=NonCrossing.restrict_euler_eq hU hE hUE hV hcu he
 rw [Finset.card_union_of_disjoint hdis,hRc,hvCard] at heU
 have ho:orbitCount hU.toCombMap.phi= S.card+1:=by omega
 refine ⟨hU,hcu,fun O hO => ?_⟩
 have hh:=Finset.card_erase_add_one hO
 rw [← orbitCount_eq_card_orbitsOf,ho] at hh
 omega
set_option maxHeartbeats 700000 in
theorem rim_spoke_labels_of_supporting_cycle {V:Finset P2}
   {E:Finset (P2×P2)} (hE:NonCrossing V E)
   (hu:∀ z∈E,dist z.1 z.2=1)
   (hsep:∀ p∈V,∀ q∈V,p≠q→1≤ dist p q)
   {m:ℕ} [NeZero m] (d:Fin m→{z // z∈E})
   (hd:Function.Injective (fun i => (d i).1.1))
   (hnext:∀ i,(d (finRotate m i)).1.1=(d i).1.2)
   (hno:∀ i,(d i).1.1≠(d (finRotate m i)).1.2)
   (hs:∀ i,∀ x∈V,x≠(d i).1.1→x≠(d i).1.2→
     0 < det2 ((d i).1.2 - (d i).1.1) (x - (d i).1.1)):
   let M:=hE.toCombMap
   let P:=Finset.univ.image (fun i => (d i).1.1)
   let prev:=(finRotate m).symm
   (∀ a:{z // z∈E},a.1.1∈P→a.1.2∈P→∃ j,a= d j∨a= M.alpha (d j))→
   ∃ (S:Finset (Fin m)) (spoke:Fin m→{z // z∈E}),
     (∀ a,(a.1.1∈P∧a.1.2∉P)↔∃ i∈S,a= spoke i)∧
     (∀ i∈S,(spoke i).1.1=(d i).1.1)∧
     (∀ i∈S,M.phi (M.alpha (d i))= spoke i∧
       M.phi (M.alpha (spoke i))= M.alpha (d (prev i)))∧
     (∀ i∉S,M.phi (M.alpha (d i))= M.alpha (d (prev i))):=by
 classical
 intro M P prev hcomplete
 let At (i:Fin m) (a:{z // z∈E}):=
   a.1.1=(d i).1.1∧a.1.2∉P
 let S:=Finset.univ.filter fun i => ∃ a,At i a
 let spoke (i:Fin m):{z // z∈E}:=
   if h:∃ a,At i a then Classical.choose h else d i
 have hmarked (i:Fin m) (hi:i∈S):At i (spoke i):=by
   have h:=(Finset.mem_filter.mp hi).2
   dsimp [spoke]
   rw [dif_pos h]
   exact Classical.choose_spec h
 have hpin (i:Fin m):(d i).1.1∈P:=
   Finset.mem_image_of_mem _ (Finset.mem_univ _)
 have hhead (i:Fin m):(d i).1.2∈P:=hnext i ▸ hpin (finRotate m i)
 have hprev (i:Fin m):finRotate m (prev i)= i:=(finRotate m).apply_symm_apply i
 have hprevsrc (i:Fin m):(d i).1.1=(d (prev i)).1.2:=by
   simpa only [hprev] using hnext (prev i)
 have hprevne (i:Fin m):(d (prev i)).1.1≠(d i).1.2:=by
   simpa only [hprev] using hno (prev i)
 have hpair (i:Fin m) (e:{z // z∈E}) (he:e∈({d (prev i),d i}:Finset {z // z∈E})):
     ∀ x∈V,x≠e.1.1→x≠e.1.2→
       0 < det2 (e.1.2 - e.1.1) (x - e.1.1):=by
   simp only [Finset.mem_insert,Finset.mem_singleton] at he
   rcases he with rfl | rfl
   · exact hs (prev i)
   · exact hs i
 have hback (i:Fin m):M.alpha (d (prev i))≠d i:=by
   intro he
   exact hprevne i (congrArg (fun z:{z // z∈E} => z.1.2) he)
 have hnextσ (i:Fin m):M.sigma (M.alpha (d (prev i)))= d i:=
   (exterior_successor_of_supporting_sides hE (d (prev i)) (d i)
     (hprevsrc i) (hprevne i) (hpair i)).1
 have hpincase (i:Fin m) (a:{z // z∈E}) (ha:a.1.1=(d i).1.1) (hb:a.1.2∈P):
     a= M.alpha (d (prev i))∨a= d i:=by
   obtain ⟨j,hj | hj⟩:=hcomplete a (ha.symm ▸ hpin i) hb
   · right
     have hh:=congrArg (fun z:{z // z∈E} => z.1.1) hj
     have hji:=hd (hh.symm.trans ha)
     simpa only [hji] using hj
   · left
     have hh:a.1.1=(d j).1.2:=congrArg (fun z:{z // z∈E} => z.1.1) hj
     have hji:finRotate m j= i:=hd ((hnext j).trans (hh.symm.trans ha))
     have hj':j= prev i:=(finRotate m).injective (hji.trans (hprev i).symm)
     simpa only [hj'] using hj
 have hunique (i:Fin m) (a b:{z // z∈E}) (ha:At i a) (hb:At i b):a= b:=by
   have hn (z:{z // z∈E}) (hz:At i z):z≠d i∧z≠M.alpha (d (prev i)):=by
     refine ⟨fun he => hz.2 (he.symm ▸ hhead i),?_⟩
     intro he
     have hh:z.1.2=(d (prev i)).1.1:=congrArg (fun z:{z // z∈E} => z.1.2) he
     exact hz.2 (hh.symm ▸ hpin (prev i))
   exact eq_of_nonrim_darts_at_supporting_pin hE hu hsep (d (prev i)) (d i)
     (hprevsrc i) (hprevne i) (hpair i) a b ha.1 hb.1
     (hn a ha).1 (hn b hb).1 (hn a ha).2 (hn b hb).2
 refine ⟨S,spoke,?_,fun i hi => (hmarked i hi).1,?_,?_⟩
 · intro a
   constructor
   · rintro ⟨ha,hb⟩
     obtain ⟨i,_,hi⟩:=Finset.mem_image.mp ha
     have hAt:At i a:=⟨hi.symm,hb⟩
     have hS:i∈S:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨a,hAt⟩⟩
     exact ⟨i,hS,hunique i a (spoke i) hAt (hmarked i hS)⟩
   · rintro ⟨i,hi,rfl⟩
     exact ⟨(hmarked i hi).1.symm ▸ hpin i,(hmarked i hi).2⟩
 · intro i hi
   have hA:=hmarked i hi
   have hs₁:M.alpha (d (prev i))≠spoke i:=by
     intro he
     have h:(d (prev i)).1.1=(spoke i).1.2:=
       congrArg (fun z:{z // z∈E} => z.1.2) he
     exact hA.2 (h ▸ hpin (prev i))
   have hs₂:d i≠spoke i:=by
     intro he
     exact hA.2 (he ▸ hhead i)
   have hstar (a:{z // z∈E}) (ha:a.1.1=(d i).1.1):
       a= M.alpha (d (prev i))∨a= d i∨a= spoke i:=by
     by_cases hh:a.1.2∈P
     · rcases hpincase i a ha hh with h | h
       · exact Or.inl h
       · exact Or.inr (Or.inl h)
     · exact Or.inr (Or.inr (hunique i a (spoke i) ⟨ha,hh⟩ hA))
   change M.sigma (d i)= spoke i∧M.sigma (spoke i)= M.alpha (d (prev i))
   exact sigma_next_of_three_darts M (hback i) hs₁ hs₂
     (show (spoke i).1.1=(d i).1.1 from hA.1) (hnextσ i) hstar
 · intro i hi
   have hstar (a:{z // z∈E}) (ha:a.1.1=(d i).1.1):
       a= M.alpha (d (prev i))∨a= d i:=by
     by_cases hh:a.1.2∈P
     · exact hpincase i a ha hh
     · exact (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨a,ha,hh⟩⟩)).elim
   change M.sigma (d i)= M.alpha (d (prev i))
   exact sigma_next_of_two_darts M (hback i) (hnextσ i) hstar
lemma nonCrossing_induced_darts {V P:Finset P2} {E:Finset (P2×P2)}
   (hE:NonCrossing V E) (hP:P⊆V):
   NonCrossing P (E.filter fun z => z.1∈P∧z.2∈P):=by
 refine ⟨?_,?_,fun z hz p hp => hE.vertex_clear _ (Finset.mem_filter.mp hz).1 _ (hP hp),
   fun z hz w hw => hE.edge_clear _ (Finset.mem_filter.mp hz).1 _ (Finset.mem_filter.mp hw).1⟩
 · intro z hz
   obtain ⟨he,h₁,h₂⟩:=Finset.mem_filter.mp hz
   exact ⟨h₁,h₂,(hE.mem_V _ he).2.2⟩
 · intro z hz
   obtain ⟨he,h₁,h₂⟩:=Finset.mem_filter.mp hz
   exact Finset.mem_filter.mpr ⟨hE.symm _ he,h₂,h₁⟩
theorem connected_pin_darts_card {V P:Finset P2} {E:Finset (P2×P2)}
   (hE:NonCrossing V E) (rim:ClosedRimBalanceData hE.toCombMap P)
   {m:ℕ} [NeZero m] (d:Fin m→{z // z∈E})
   (hP:P= Finset.univ.image (fun i => (d i).1.1))
   (hnext:∀ i,(d (finRotate m i)).1.1=(d i).1.2):
   let R:=E.filter fun z => z.1∈P∧z.2∈P
   GraphConnected P R∧R.card=2*P.card:=by
 classical
 intro R
 let M:=hE.toCombMap
 let U:=rim.outer∪rim.outer.image M.alpha
 have he:R= U.image (fun a => a.1):=by
   ext z
   constructor
   · intro hz
     obtain ⟨he,h₁,h₂⟩:=Finset.mem_filter.mp hz
     let a:{z // z∈E}:=⟨z,he⟩
     exact Finset.mem_image.mpr ⟨a,(rim.pin_darts a).mpr ⟨h₁,h₂⟩,rfl⟩
   · intro hz
     obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hz
     exact Finset.mem_filter.mpr ⟨a.2,(rim.pin_darts a).mp ha⟩
 constructor
 · rw [hP]
   apply graphConnected_of_cyclic_darts
   intro i
   rw [hnext]
   refine Finset.mem_filter.mpr ⟨(d i).2,?_,?_⟩
   · rw [hP]
     exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
   · rw [← hnext i,hP]
     exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
 · rw [he,Finset.card_image_of_injective _ Subtype.val_injective]
   change (rim.outer∪rim.outer.image M.alpha).card=_
   rw [Finset.card_union_of_disjoint rim.opposite_disjoint,
     Finset.card_image_of_injective _ M.alpha.injective,rim.outer_length]
   omega
theorem exists_sparse_spoke_drawing {V C:Finset P2}
   {E:Finset (P2×P2)} (hE:NonCrossing V E)
   (hC:C⊆V) (hne:C.Nonempty)
   (hc:GraphConnected C (E.filter fun z => z.1∈C∧z.2∈C))
   {β:Type*} [Fintype β] [DecidableEq β] (q:β→P2) (hq:Function.Injective q)
   (S:Finset β) (spoke:β→{z // z∈E})
   (hpin:∀ i∈S,q i∈V∧q i∉C)
   (hspoke:∀ i∈S,(spoke i).1.1= q i∧(spoke i).1.2∈C):
   let P₁:=S.image q
   ∃ (G:Finset (P2×P2)),NonCrossing (C∪P₁) G∧G⊆E∧
     GraphConnected (C∪P₁) G∧G.card+2=2*(C∪P₁).card∧
     (∀ z∈G,z.1∈C∨z.2∈C)∧
     ∀ i∈S,(spoke i).1∈G∧((spoke i).1.2,(spoke i).1.1)∈G:=by
 classical
 intro P₁
 obtain ⟨F,hF,hFEc,hcF,hFc⟩:=
   exists_sparse_connected_spanning (nonCrossing_induced_darts hE hC) hc hne
 have hPV:P₁⊆V:=by
   intro x h
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h
   exact (hpin i hi).1
 have hCP:Disjoint C P₁:=by
   apply Finset.disjoint_left.mpr
   intro x hx h
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h
   exact (hpin i hi).2 hx
 let idx (p:{x // x∈P₁}):=Classical.choose (Finset.mem_image.mp p.2)
 have hidx (p:{x // x∈P₁}):idx p∈S∧q (idx p)= p.1:=
   Classical.choose_spec (Finset.mem_image.mp p.2)
 let foot (p:{x // x∈P₁}):=(spoke (idx p)).1.2
 have hfoot (p:{x // x∈P₁}):foot p∈C:=(hspoke (idx p) (hidx p).1).2
 have hbar (p:{x // x∈P₁}):(p.1,foot p)∈E:=by
   rw [← (hidx p).2,← (hspoke (idx p) (hidx p).1).1]
   exact (spoke (idx p)).2
 let A:=Finset.univ.image (fun p => (p.1,foot p))
 let B:=Finset.univ.image (fun p => (foot p,p.1))
 let G:=F∪(A∪B)
 obtain ⟨hG,hGE,hcG,hGc⟩:=
   attach_spokes_to_sparse_drawing hE hC hPV hCP hF
     (hFEc.trans (Finset.filter_subset _ _)) hcF hFc foot hfoot hbar
 refine ⟨G,hG,hGE,hcG,hGc,?_,?_⟩
 · intro z hz
   rcases Finset.mem_union.mp hz with hz | hz
   · exact Or.inl (hF.mem_V _ hz).1
   rcases Finset.mem_union.mp hz with hz | hz
   · obtain ⟨p,_,rfl⟩:=Finset.mem_image.mp hz
     exact Or.inr (hfoot p)
   · obtain ⟨p,_,rfl⟩:=Finset.mem_image.mp hz
     exact Or.inl (hfoot p)
 · intro i hi
   let p:{x // x∈P₁}:=⟨q i,Finset.mem_image_of_mem q hi⟩
   have hpi:idx p= i:=hq (hidx p).2
   have hf:foot p=(spoke i).1.2:=by dsimp [foot]; rw [hpi]
   have hp:p.1=(spoke i).1.1:=(hspoke i hi).1.symm
   refine ⟨Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl ?_))),
     Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr ?_)))⟩
   · exact Finset.mem_image.mpr ⟨p,Finset.mem_univ _,Prod.ext hp hf⟩
   · exact Finset.mem_image.mpr ⟨p,Finset.mem_univ _,Prod.ext hf hp⟩
set_option maxHeartbeats 1400000 in
theorem marked_rim_orbits_injective {V P:Finset P2}
   {E:Finset (P2×P2)} (hE:NonCrossing V E) (hV:2≤ V.card)
   (he:2*V.card+2*orbitCount hE.toCombMap.phi= E.card+4)
   {m:ℕ} [NeZero m] (d:Fin m→{z // z∈E})
   (hd:Function.Injective (fun i => (d i).1.1))
   (hP:P= Finset.univ.image (fun i => (d i).1.1))
   (hnext:∀ i,(d (finRotate m i)).1.1=(d i).1.2)
   (hno:∀ i,(d i).1.1≠(d (finRotate m i)).1.2)
   (hs:∀ i,∀ x∈V,x≠(d i).1.1→x≠(d i).1.2→
     0 < det2 ((d i).1.2 - (d i).1.1) (x - (d i).1.1))
   (i₀:Fin m) (rim:ClosedRimBalanceData hE.toCombMap P)
   (houter:rim.outer= orbitOf hE.toCombMap.phi (d i₀))
   (hcomplete:∀ a:{z // z∈E},a.1.1∈P→a.1.2∈P→
     ∃ j,a= d j∨a= hE.toCombMap.alpha (d j))
   (hCne:(V \ P).Nonempty)
   (hcC:GraphConnected (V \ P) (E.filter fun z => z.1∈V \ P∧z.2∈V \ P))
   (S:Finset (Fin m)) (hS:S.Nonempty) (spoke:Fin m→{z // z∈E})
   (hspoke:∀ i∈S,(spoke i).1.1=(d i).1.1∧(spoke i).1.2∉P)
   (hmark:∀ i∈S,hE.toCombMap.phi (hE.toCombMap.alpha (spoke i))=
     hE.toCombMap.alpha (d ((finRotate m).symm i)))
   (hstep:∀ i∉S,hE.toCombMap.phi (hE.toCombMap.alpha (d i))=
     hE.toCombMap.alpha (d ((finRotate m).symm i))):
   Set.InjOn (fun i => orbitOf hE.toCombMap.phi (hE.toCombMap.alpha (d i))) (S:Set (Fin m)):=by
 classical
 let M:=hE.toCombMap
 let C:=V \ P
 let q (j:Fin m):=(d j).1.1
 let P₁:=S.image q
 let R:=E.filter fun z => z.1∈P∧z.2∈P
 let prev:Equiv.Perm (Fin m):=(finRotate m).symm
 have hpin (j:Fin m):q j∈P:=hP.symm ▸ Finset.mem_image_of_mem q (Finset.mem_univ _)
 have hhead (j:Fin m):(d j).1.2∈P:=hnext j ▸ hpin (finRotate m j)
 have hP₁:P₁⊆P:=by
   intro x hx
   obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hx
   exact hpin j
 have hCP:Disjoint C P:=Finset.disjoint_left.mpr fun _ hc hp => (Finset.mem_sdiff.mp hc).2 hp
 have hVC:V= C∪P:=(Finset.sdiff_union_of_subset rim.pins_subset).symm
 obtain ⟨G,hG,hGE,hcG,hGc,htouch,hkept⟩:=
   exists_sparse_spoke_drawing hE Finset.sdiff_subset hCne hcC q hd S spoke
     (fun j _ => ⟨rim.pins_subset (hpin j),fun h => (Finset.mem_sdiff.mp h).2 (hpin j)⟩)
     (fun j hj => ⟨(hspoke j hj).1,
       Finset.mem_sdiff.mpr ⟨(hE.mem_V _ (spoke j).2).2.1,(hspoke j hj).2⟩⟩)
 obtain ⟨hcR,hRc⟩:=connected_pin_darts_card hE rim d hP hnext
 have hP₁ne:P₁.Nonempty:=hS.image q
 obtain ⟨hU,hcU,hcount⟩:=rim_union_bounded_orbits_card hE hV hVC hCP hP₁ hP₁ne
   hG hGE hcG (nonCrossing_induced_darts hE rim.pins_subset) (Finset.filter_subset _ _)
   hcR htouch hGc hRc he
 let U:=G∪R
 let N:=hU.toCombMap
 have hUE:U⊆E:=Finset.union_subset hGE (Finset.filter_subset _ _)
 let lift (a:{z // z∈U}):{z // z∈E}:=⟨a.1,hUE a.2⟩
 let du (j:Fin m):{z // z∈U}:=⟨(d j).1,
   Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨(d j).2,hpin j,hhead j⟩))⟩
 let f (j:Fin m):=N.alpha (du j)
 let O:=orbitOf N.phi (du i₀)
 have ho:O∈orbitsOf N.phi:=(mem_orbitsOf_iff _).mpr ⟨du i₀,rfl⟩
 have hoU:O= Finset.univ.image du:=
   (exterior_orbit_of_supporting_cycle hU du hnext hno hs i₀).1
 have hoE:rim.outer= Finset.univ.image d:=
   houter.trans (exterior_orbit_of_supporting_cycle hE d hnext hno hs i₀).1
 have hlift (a b:{z // z∈U}) (h:M.phi (lift a)= lift b):N.phi a= b:=by
   have hh:(M.phi (lift a)).1= b.1:=congrArg Subtype.val h
   have hret:(M.phi (lift a)).1∈U:=hh.symm ▸ b.2
   exact Subtype.ext ((phi_restriction_eq_of_retained_successor hU a hE hUE hret).trans hh)
 have hstepU (j:Fin m) (hj:j∉S):N.phi (f j)= f (prev j):=
   hlift _ _ (hstep j hj)
 have hfo (j:Fin m):f j∉O:=by
   intro h
   rw [hoU] at h
   obtain ⟨k,_,hk⟩:=Finset.mem_image.mp h
   have heq:d k= M.alpha (d j):=
     Subtype.ext (congrArg (fun z:{z // z∈U} => z.1) hk)
   have hkd:d k∈rim.outer:=by rw [hoE]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
   have hjd:d j∈rim.outer:=by rw [hoE]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
   exact (Finset.disjoint_left.mp rim.opposite_disjoint) hkd
     (heq.symm ▸ Finset.mem_image_of_mem M.alpha hjd)
 have hdeleted (a:{z // z∈U}) (ha:a.1∉G):a∈O∨∃ j,a= f j:=by
   have har:a.1∈R:=(Finset.mem_union.mp a.2).resolve_left ha
   obtain ⟨_,h₁,h₂⟩:=Finset.mem_filter.mp har
   obtain ⟨j,hj | hj⟩:=hcomplete (lift a) h₁ h₂
   · left
     rw [hoU]
     exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,Subtype.ext (congrArg (fun z:{z // z∈E} => z.1) hj).symm⟩
   · exact Or.inr ⟨j,Subtype.ext (congrArg (fun z:{z // z∈E} => z.1) hj)⟩
 obtain ⟨j,hj⟩:=hS
 let b:{z // z∈G}:=⟨((spoke j).1.2,(spoke j).1.1),(hkept j hj).2⟩
 have hb:(N.phi (⟨b.1,Finset.mem_union.mpr (Or.inl b.2)⟩:{z // z∈U})).1∉G:=by
   have hh:=hlift (⟨b.1,Finset.mem_union.mpr (Or.inl b.2)⟩:{z // z∈U}) (f (prev j))
     (hmark j hj)
   rw [hh]
   intro h
   rcases htouch _ h with h | h
   · exact (Finset.disjoint_left.mp hCP) h (hhead (prev j))
   · exact (Finset.disjoint_left.mp hCP) h (hpin (prev j))
 have hW:2≤(C∪P₁).card:=by
   obtain ⟨h₁,h₂,hn⟩:=hG.mem_V _ b.2
   have hsub:({b.1.1,b.1.2}:Finset P2)⊆C∪P₁:=by
     simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
     exact ⟨h₁,h₂⟩
   simpa [hn] using Finset.card_le_card hsub
 have hcyc (i j:Fin m):prev.SameCycle i j:=by
   change (finRotate m)⁻¹.SameCycle i j
   apply Equiv.Perm.SameCycle.inv
   apply (mem_orbitOf_iff _).mp
   have hh:=orbitOf_eq_image_of_finRotate (finRotate m) id (fun _ => rfl) i
   have hj:j∈orbitOf (finRotate m) (id i):=by
     rw [hh]
     simp
   exact hj
 have hcnt:((orbitsOf N.phi).erase O).card= S.card:=
   (hcount O ho).trans (Finset.card_image_of_injective _ hd)
 have hlabel:=marked_orbits_injective_of_sparse_restriction hG hU
   (Finset.union_subset Finset.sdiff_subset (hP₁.trans rim.pins_subset))
   Finset.subset_union_left hW hcG hGc b hb ho prev hcyc f S ⟨j,hj⟩ hfo hdeleted hstepU hcnt
 intro i hi k hk hEq
 apply hlabel hi hk
 apply (orbitOf_eq_iff _).mpr
 exact sameCycle_of_connected_restriction hU hV hcU (f i) (f k) hE hUE he
   ((orbitOf_eq_iff M.phi).mp hEq)
private def FirstMark {m:ℕ} (S:Finset (Fin m)) (i j:Fin m):Prop:=
 ∃ n:ℕ,((finRotate m)⁻¹^n) i= j∧j∈S∧
   ∀ k:ℕ,k < n→((finRotate m)⁻¹^k) i∉S
theorem interval_labels {m:ℕ} {α:Type*} [Fintype α]
   (φ:Equiv.Perm α) (r:Fin m→α) (S:Finset (Fin m)) (hS:S.Nonempty)
   (hcyc:∀ i j,(finRotate m)⁻¹.SameCycle i j)
   (hstep:∀ i∉S,φ (r i)= r ((finRotate m).symm i))
   (hinj:Set.InjOn (fun i => orbitOf φ (r i)) (S:Set (Fin m))):
   (∀ i,∃ j,FirstMark S i j)∧
   (∀ i j,j∈S→(orbitOf φ (r i)= orbitOf φ (r j)↔FirstMark S i j)):=by
 let ρ:Equiv.Perm (Fin m):=(finRotate m)⁻¹
 have hex (i:Fin m):∃ n:ℕ,(ρ^n) i∈S:=by
   obtain ⟨j,hj⟩:=hS
   obtain ⟨n,hn⟩:=(hcyc i j).exists_nat_pow_eq
   exact ⟨n,by change ((finRotate m)⁻¹^n) i∈S; rwa [hn]⟩
 have first (i:Fin m):∃ j,FirstMark S i j:=
   ⟨_,Nat.find (hex i),rfl,Nat.find_spec (hex i),fun _ h => Nat.find_min (hex i) h⟩
 have same (i j:Fin m) (hj:FirstMark S i j):orbitOf φ (r i)= orbitOf φ (r j):=by
   obtain ⟨n,rfl,_,hprev⟩:=hj
   have e (k:ℕ) (hk:k≤ n):φ.SameCycle (r i) (r ((ρ^k) i)):=by
     induction k with
     | zero => exact Equiv.Perm.SameCycle.rfl
     | succ k ih =>
       have hs:φ (r ((ρ^k) i))= r (ρ ((ρ^k) i)):=hstep _ (hprev k hk)
       rw [pow_succ',Equiv.Perm.mul_apply,← hs]
       exact (ih (by omega)).trans ⟨1,by simp⟩
   exact (orbitOf_eq_iff φ).mpr (e n le_rfl)
 refine ⟨first,fun i j hj => ⟨fun h => ?_,same i j⟩⟩
 obtain ⟨k,hk⟩:=first i
 have hks:k∈S:=by obtain ⟨_,_,h,_⟩:=hk; exact h
 have he:k= j:=hinj hks hj ((same i k hk).symm.trans h)
 exact he ▸ hk
set_option maxHeartbeats 900000 in
theorem closedRim_sectors_of_supporting_cycle {V:Finset P2}
   {E:Finset (P2×P2)} (hE:NonCrossing V E) (hV:2≤ V.card)
   (he:2*V.card+2*orbitCount hE.toCombMap.phi= E.card+4)
   (hu:∀ z∈E,dist z.1 z.2=1)
   (hsep:∀ p∈V,∀ q∈V,p≠q→1≤ dist p q)
   {m:ℕ} [NeZero m] (d:Fin m→{z // z∈E})
   (hd:Function.Injective (fun i => (d i).1.1))
   (hnext:∀ i,(d (finRotate m i)).1.1=(d i).1.2)
   (hno:∀ i,(d i).1.1≠(d (finRotate m i)).1.2)
   (hs:∀ i,∀ x∈V,x≠(d i).1.1→x≠(d i).1.2→
     0 < det2 ((d i).1.2 - (d i).1.1) (x - (d i).1.1)) (i₀:Fin m):
   let M:=hE.toCombMap
   let P:=Finset.univ.image (fun i => (d i).1.1)
   let C:=V \ P
   (∀ a:{z // z∈E},a.1.1∈P→a.1.2∈P→∃ j,a= d j∨a= M.alpha (d j))→
   GraphConnected C (E.filter fun z => z.1∈C∧z.2∈C)→
   (∃ a:{z // z∈E},a.1.1∈P∧a.1.2∉P)→
   ∃ rim:ClosedRimBalanceData M P,rim.outer= orbitOf M.phi (d i₀)∧
     (∃ S:Finset (Fin m),
       (∀ i,i∈S↔∃ a:{z // z∈E},a.1.1=(d i).1.1∧a.1.2∉P)∧
       (∀ i,∃ j,FirstMark S i j)∧
       (∀ i j,j∈S→(orbitOf M.phi (M.alpha (d i))=
         orbitOf M.phi (M.alpha (d j))↔FirstMark S i j)))∧
     ∀ F∈(orbitsOf M.phi).erase rim.outer,
       (F.filter (fun a => a∈rim.outer.image M.alpha)).Nonempty→
       (F.filter (fun a =>
         (a.1.1∈P∧a.1.2∉P)∨(a.1.1∉P∧a.1.2∈P))).card=2:=by
 classical
 intro M P C hcomplete hcC hcross
 have hpin (i:Fin m):(d i).1.1∈P:=
   Finset.mem_image_of_mem _ (Finset.mem_univ _)
 have hhead (i:Fin m):(d i).1.2∈P:=hnext i ▸ hpin (finRotate m i)
 obtain ⟨c,hc⟩:=hcross
 have hpC:c.1.2∈C:=Finset.mem_sdiff.mpr ⟨(hE.mem_V _ c.2).2.1,hc.2⟩
 have hin (i:Fin m):0 < det2 ((d i).1.2 - (d i).1.1) (c.1.2 - (d i).1.1):=
   hs i _ (hE.mem_V _ c.2).2.1 (fun h => hc.2 (h.symm ▸ hpin i)) (fun h => hc.2 (h.symm ▸ hhead i))
 obtain ⟨rim,horim⟩:=closedRimBalanceData_of_supporting_cycle
   hE d hd hnext hno hs c.1.2 hin i₀ hcomplete
 obtain ⟨S,spoke,hspec,hspoke,hmark,hstep⟩:=
   rim_spoke_labels_of_supporting_cycle hE hu hsep d hd hnext hno hs hcomplete
 obtain ⟨k,hk,_⟩:=(hspec c).mp hc
 have hS:S.Nonempty:=⟨k,hk⟩
 have hlabel:=marked_rim_orbits_injective hE hV he d hd rfl hnext hno hs i₀ rim horim
   hcomplete ⟨c.1.2,hpC⟩ hcC S hS spoke
   (fun j hj => ⟨hspoke j hj,((hspec _).mpr ⟨j,hj,rfl⟩).2⟩)
   (fun j hj => (hmark j hj).2) hstep
 let prev:Equiv.Perm (Fin m):=(finRotate m).symm
 have hcyc (i j:Fin m):prev.SameCycle i j:=by
   change (finRotate m)⁻¹.SameCycle i j
   apply Equiv.Perm.SameCycle.inv
   apply (mem_orbitOf_iff _).mp
   have hh:=orbitOf_eq_image_of_finRotate (finRotate m) id (fun _ => rfl) i
   have hj:j∈orbitOf (finRotate m) (id i):=by
     rw [hh]
     simp
   exact hj
 have hmarks (i:Fin m):i∈S↔∃ a:{z // z∈E},a.1.1=(d i).1.1∧a.1.2∉P:=by
   refine ⟨fun h => ⟨spoke i,hspoke i h,((hspec _).mpr ⟨i,h,rfl⟩).2⟩,?_⟩
   rintro ⟨a,ha,hout⟩
   obtain ⟨j,hj,rfl⟩:=(hspec a).mp ⟨ha.symm ▸ hpin i,hout⟩
   have e:j= i:=hd ((hspoke j hj).symm.trans ha)
   exact e ▸ hj
 refine ⟨rim,horim,⟨S,hmarks,interval_labels M.phi (fun j => M.alpha (d j)) S hS
   hcyc hstep hlabel⟩,fun F hF hsF => ?_⟩
 apply two_spokes_on_sector_of_marked_orbits M P (Finset.mem_of_mem_erase hF)
   prev hcyc (fun j => M.alpha (d j)) spoke S hS hstep (fun j hj => (hmark j hj).1)
   hspec hlabel
 obtain ⟨a,ha⟩:=hsF
 obtain ⟨haF,haO⟩:=Finset.mem_filter.mp ha
 obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp haO
 rw [horim,(exterior_orbit_of_supporting_cycle hE d hnext hno hs i₀).1] at hb
 obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hb
 exact ⟨j,haF⟩
lemma chainSideDistance_eq_tangent_projection (θ:ℕ→ℝ) (t h:ℝ) (j:ℕ):
   chainSideDistance θ t h j=
     (h - ∑ i∈Finset.range j,sin (θ i))*cos (θ j) -
       (t - ∑ i∈Finset.range j,cos (θ i))*sin (θ j):=by
 have he:
     (∑ i∈Finset.range j,sin (θ j - θ i))=
       sin (θ j)*(∑ i∈Finset.range j,cos (θ i)) -
         cos (θ j)*(∑ i∈Finset.range j,sin (θ i)):=by
   simp only [Real.sin_sub,Finset.sum_sub_distrib,Finset.mul_sum]
 rw [chainSideDistance,he]
 ring
private noncomputable def angleVector (θ:ℝ):P2:=
 WithLp.toLp 2 ![cos θ,sin θ]
lemma inner_angleVector (θ ψ:ℝ):
   ⟪angleVector θ,angleVector ψ⟫_ℝ= cos (θ - ψ):=by
 rw [PiLp.inner_apply,Fin.sum_univ_two,Real.cos_sub]
 simp [angleVector,RCLike.inner_apply,mul_comm]
lemma norm_angleVector (θ:ℝ):‖angleVector θ‖=1:=by
 have hh:=inner_angleVector θ θ
 rw [sub_self,Real.cos_zero,real_inner_self_eq_norm_sq] at hh
 exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hh)
lemma sum_angleVector_eq_chord (q:ℕ→P2) (θ:ℕ→ℝ) (α:ℝ) (n:ℕ)
   (hdir:∀ i < n,q (i+1) - q i= angleVector (α+θ i)):
   (∑ i∈Finset.range n,angleVector (α+θ i))= q n - q 0:=by
 calc
   _=∑ i∈Finset.range n,(q (i+1) - q i):=
     Finset.sum_congr rfl fun i hi => (hdir i (Finset.mem_range.mp hi)).symm
   _=_:=Finset.sum_range_sub q n
lemma angleVector_normal_rotate (α θ:ℝ):
   angleVector (α+θ+π/2)=
     cos θ•angleVector (α+π/2) - sin θ•angleVector α:=by
 ext i
 fin_cases i
 · change cos (α+θ+π/2)= cos θ*cos (α+π/2) - sin θ*cos α
   rw [Real.cos_add_pi_div_two,Real.cos_add_pi_div_two,Real.sin_add]
   ring
 · change sin (α+θ+π/2)= cos θ*sin (α+π/2) - sin θ*sin α
   rw [Real.sin_add_pi_div_two,Real.sin_add_pi_div_two,Real.cos_add]
   ring
theorem chainSideDistance_eq_inner (q:ℕ→P2) (θ:ℕ→ℝ) (α:ℝ)
   (j:ℕ) (p:P2) (hdir:∀ i < j,q (i+1) - q i= angleVector (α+θ i)):
   chainSideDistance θ ⟪p - q 0,angleVector α⟫_ℝ ⟪p - q 0,angleVector (α+π/2)⟫_ℝ j=
     ⟪p - q j,angleVector (α+θ j+π/2)⟫_ℝ:=by
 have hx:⟪q j - q 0,angleVector α⟫_ℝ=∑ i∈Finset.range j,cos (θ i):=by
   rw [← sum_angleVector_eq_chord q θ α j hdir,sum_inner]
   exact Finset.sum_congr rfl fun i _ => by
     rw [inner_angleVector,add_sub_cancel_left]
 have hy:⟪q j - q 0,angleVector (α+π/2)⟫_ℝ=∑ i∈Finset.range j,sin (θ i):=by
   rw [← sum_angleVector_eq_chord q θ α j hdir,sum_inner]
   exact Finset.sum_congr rfl fun i _ => by
     rw [inner_angleVector,show α+θ i - (α+π/2)=θ i - π/2 by ring,
       Real.cos_sub_pi_div_two]
 have hd (v:P2):⟪p - q j,v⟫_ℝ= ⟪p - q 0,v⟫_ℝ - ⟪q j - q 0,v⟫_ℝ:=by
   rw [← inner_sub_left]
   congr 1
   abel
 rw [chainSideDistance_eq_tangent_projection,← hx,← hy,← hd,← hd,
   angleVector_normal_rotate,inner_sub_right,real_inner_smul_right,real_inner_smul_right]
 ring
private def reflectX (x:P2):P2:=WithLp.toLp 2 ![x 0,-x 1]
lemma reflectX_sub (x y:P2):reflectX (x - y)= reflectX x - reflectX y:=by
 ext i
 fin_cases i <;> simp [reflectX,PiLp.sub_apply]; ring
lemma inner_reflectX (x y:P2):⟪reflectX x,reflectX y⟫_ℝ= ⟪x,y⟫_ℝ:=by
 rw [PiLp.inner_apply,PiLp.inner_apply,Fin.sum_univ_two,Fin.sum_univ_two]
 simp [reflectX,RCLike.inner_apply]
lemma reflectX_angleVector (θ:ℝ):reflectX (angleVector θ)= angleVector (-θ):=by
 ext i
 fin_cases i <;> simp [reflectX,angleVector]
lemma angleVector_add_pi (θ:ℝ):angleVector (θ+π)= -angleVector θ:=by
 ext i
 fin_cases i <;> simp [angleVector,Real.cos_add_pi,Real.sin_add_pi,PiLp.neg_apply]

/- Unit rim, strip charts and weights -/
private structure UnitRim (m:ℕ) [NeZero m] where
 q:Fin m→P2
 injective_q:Function.Injective q
 angle:Fin m→Real.Angle
 turn:Fin m→ℝ
 turn_pos:∀ i,0 < turn i
 turn_le:∀ i,turn i≤1/100
 sum_turn:∑ i,turn i=2*π
 side:∀ i,q (finRotate m i) - q i= angleVector (angle i).toReal
 next_angle:∀ i,angle (finRotate m i)= angle i+(turn (finRotate m i):Real.Angle)
 support:∀ i j,0≤ ⟪q j - q i,angleVector ((angle i).toReal+π/2)⟫_ℝ
namespace UnitRim
open Fin.NatCast
variable {m:ℕ} [NeZero m] (R:UnitRim m)
private noncomputable def tangent (i:Fin m):P2:=angleVector (R.angle i).toReal
private noncomputable def normal (i:Fin m):P2:=
 angleVector ((R.angle i).toReal+π/2)
private noncomputable def coord (i:Fin m) (p:P2):ℝ:=⟪p - R.q i,R.tangent i⟫_ℝ
private noncomputable def offset (i:Fin m) (p:P2):ℝ:=⟪p - R.q i,R.normal i⟫_ℝ
lemma norm_normal (i:Fin m):‖R.normal i‖=1:=norm_angleVector _
lemma dist_side (i:Fin m):dist (R.q (finRotate m i)) (R.q i)=1:=by
 rw [dist_eq_norm,R.side,norm_angleVector]
private lemma angleVector_of_angle_eq {a b:ℝ} (h:(a:Real.Angle)=(b:Real.Angle)):
   angleVector a= angleVector b:=by
 ext i
 fin_cases i
 · exact congrArg Real.Angle.cos h
 · exact congrArg Real.Angle.sin h
private noncomputable def forwardTurn (i:Fin m) (n:ℕ):ℝ:=
 ∑ k∈Finset.range n,R.turn (i+((k+1:ℕ):Fin m))
private noncomputable def backwardTurn (i:Fin m) (n:ℕ):ℝ:=
 ∑ k∈Finset.range n,R.turn (i - (k:Fin m))
private lemma forward_angle (i:Fin m) (n:ℕ):
   R.angle (i+(n:Fin m))= R.angle i+(R.forwardTurn i n:Real.Angle):=by
 induction n with
 | zero => simp [forwardTurn,← Real.Angle.coe_zero]
 | succ n ih =>
   rw [show i+((n+1:ℕ):Fin m)= finRotate m (i+(n:Fin m)) by
     simp [Nat.cast_add,add_assoc]]
   rw [R.next_angle,ih]
   unfold forwardTurn
   rw [Finset.sum_range_succ,Real.Angle.coe_add,add_assoc]
   simp [add_assoc]
private lemma backward_angle (i:Fin m) (n:ℕ):
   R.angle (i - (n:Fin m))= R.angle i - (R.backwardTurn i n:Real.Angle):=by
 induction n with
 | zero => simp [backwardTurn]
 | succ n ih =>
   have hnext:finRotate m (i - ((n+1:ℕ):Fin m))= i - (n:Fin m):=by
     simp only [finRotate_apply,Nat.cast_add,Nat.cast_one]
     abel
   have h:=R.next_angle (i - ((n+1:ℕ):Fin m))
   rw [hnext,ih] at h
   rw [backwardTurn,Finset.sum_range_succ,Real.Angle.coe_add]
   apply eq_sub_iff_add_eq.mpr
   calc
     _=(R.angle (i - ((n+1:ℕ):Fin m))+(R.turn (i - (n:Fin m)):Real.Angle)) +
         (R.backwardTurn i n:Real.Angle):=by unfold backwardTurn; abel
     _=_:=by rw [← h,sub_add_cancel]
lemma forwardTurn_strictMono (i:Fin m):StrictMono (R.forwardTurn i):=
 strictMono_nat_of_lt_succ fun n => by
   unfold forwardTurn
   rw [Finset.sum_range_succ]
   exact lt_add_of_pos_right _ (R.turn_pos _)
lemma backwardTurn_strictMono (i:Fin m):StrictMono (R.backwardTurn i):=
 strictMono_nat_of_lt_succ fun n => by
   unfold backwardTurn
   rw [Finset.sum_range_succ]
   exact lt_add_of_pos_right _ (R.turn_pos _)
lemma forwardTurn_step (i:Fin m) (n:ℕ):R.forwardTurn i (n+1) ≤
   R.forwardTurn i n+1/100:=by
 unfold forwardTurn
 rw [Finset.sum_range_succ]
 exact add_le_add_right (R.turn_le _) _
lemma backwardTurn_step (i:Fin m) (n:ℕ):R.backwardTurn i (n+1) ≤
   R.backwardTurn i n+1/100:=by
 unfold backwardTurn
 rw [Finset.sum_range_succ]
 exact add_le_add_right (R.turn_le _) _
lemma forward_offset (i:Fin m) (n:ℕ) (p:P2):
   chainSideDistance (R.forwardTurn i) (R.coord i p) (R.offset i p) n=
     R.offset (i+(n:Fin m)) p:=by
 let α:=(R.angle i).toReal
 let q (j:ℕ):=R.q (i+(j:Fin m))
 have ha (j:ℕ):
     ((α+R.forwardTurn i j:ℝ):Real.Angle)= R.angle (i+(j:Fin m)):=by
   rw [Real.Angle.coe_add,Real.Angle.coe_toReal,R.forward_angle]
 have hdir (j:ℕ) (_:j < n):
     q (j+1) - q j= angleVector (α+R.forwardTurn i j):=by
   change R.q (i+((j+1:ℕ):Fin m)) - R.q (i+(j:Fin m))=_
   rw [show i+((j+1:ℕ):Fin m)= finRotate m (i+(j:Fin m)) by
     simp [Nat.cast_add,add_assoc],R.side]
   exact angleVector_of_angle_eq (by rw [Real.Angle.coe_toReal,ha])
 have hnormal:=angleVector_of_angle_eq (a:=α+R.forwardTurn i n+π/2)
   (b:=(R.angle (i+(n:Fin m))).toReal+π/2)
   (by rw [Real.Angle.coe_add,ha,Real.Angle.coe_add,Real.Angle.coe_toReal])
 simpa [q,α,coord,tangent,offset,normal,hnormal] using
   chainSideDistance_eq_inner q (R.forwardTurn i) α n p hdir
lemma backward_offset (i:Fin m) (n:ℕ) (p:P2):
   chainSideDistance (R.backwardTurn i) (1 - R.coord i p) (R.offset i p) n=
     R.offset (i - (n:Fin m)) p:=by
 let a:=(R.angle i).toReal
 let q (j:ℕ):=reflectX (R.q (finRotate m (i - (j:Fin m))))
 have htan (j:ℕ):
     R.tangent (i - (j:Fin m))= angleVector (a - R.backwardTurn i j):=by
   apply angleVector_of_angle_eq
   rw [Real.Angle.coe_toReal,Real.Angle.coe_sub,Real.Angle.coe_toReal,R.backward_angle]
 have hnorm (j:ℕ):
     R.normal (i - (j:Fin m))= angleVector (a - R.backwardTurn i j+π/2):=by
   apply angleVector_of_angle_eq
   rw [Real.Angle.coe_add,Real.Angle.coe_toReal,Real.Angle.coe_add,Real.Angle.coe_sub,
     Real.Angle.coe_toReal,R.backward_angle]
 have hr (j:ℕ):finRotate m (i - ((j+1:ℕ):Fin m))= i - (j:Fin m):=by
   simp only [finRotate_apply,Nat.cast_add,Nat.cast_one]
   abel
 have hdir (j:ℕ) (_:j < n):
     q (j+1) - q j= angleVector (-(a+π)+R.backwardTurn i j):=by
   dsimp [q]
   rw [hr,← reflectX_sub,← neg_sub,R.side,← show
     R.tangent (i - (j:Fin m))= angleVector (R.angle (i - (j:Fin m))).toReal from rfl,
     htan,← angleVector_add_pi,reflectX_angleVector]
   congr 1
   ring
 have hτ (j:ℕ):angleVector (-(a+π)+R.backwardTurn i j)=
     reflectX (- R.tangent (i - (j:Fin m))):=by
   rw [htan,← angleVector_add_pi,reflectX_angleVector]
   congr 1
   ring
 have hν (j:ℕ):angleVector (-(a+π)+R.backwardTurn i j+π/2)=
     reflectX (R.normal (i - (j:Fin m))):=by
   rw [hnorm,reflectX_angleVector]
   congr 1
   ring
 have hτ0:=hτ 0
 have hν0:=hν 0
 simp only [backwardTurn,Finset.range_zero,Finset.sum_empty,add_zero,Fin.natCast_zero,
   sub_zero] at hτ0 hν0
 have hshift (k:Fin m):
     p - R.q (finRotate m k)=(p - R.q k) - R.tangent k:=by
   rw [show R.tangent k= R.q (finRotate m k) - R.q k from (R.side k).symm]
   abel
 have hortho (k:Fin m):⟪R.tangent k,R.normal k⟫_ℝ=0:=by
   simp [tangent,normal,inner_angleVector,show ∀ a:ℝ,a - (a+π/2)= -(π/2) by
     intro; ring,Real.cos_pi_div_two]
 have hself:⟪R.tangent i,R.tangent i⟫_ℝ=1:=by
   rw [tangent,inner_angleVector,sub_self,Real.cos_zero]
 have ht:⟪p - R.q (finRotate m i),-R.tangent i⟫_ℝ=1 - R.coord i p:=by
   rw [hshift,inner_neg_right,inner_sub_left,hself,coord]
   ring
 have hn (k:Fin m):⟪p - R.q (finRotate m k),R.normal k⟫_ℝ= R.offset k p:=by
   rw [hshift,inner_sub_left,hortho,sub_zero,offset]
 simpa only [q,Nat.cast_zero,sub_zero,hτ0,hν0,hν,← reflectX_sub,inner_reflectX,ht,hn] using
   chainSideDistance_eq_inner q (R.backwardTurn i) (-(a+π)) n (reflectX p) hdir
private lemma forwardTurn_period (i:Fin m):R.forwardTurn i m=2*π:=by
 calc
   _=∑ j:Fin m,R.turn (finCycle (i+1) j):=by
     unfold forwardTurn
     rw [← Fin.sum_univ_eq_sum_range (fun k:ℕ => R.turn (i+((k+1:ℕ):Fin m)))]
     apply Finset.sum_congr rfl
     intro k _
     simp [finCycle_apply]
     congr 1
     abel
   _=∑ j,R.turn j:=Equiv.sum_comp (finCycle (i+1)) R.turn
   _=_:=R.sum_turn
lemma sum_forward_backward (i:Fin m) {n:ℕ} (hn:n≤ m):
   R.forwardTurn i n+R.backwardTurn i (m - n)=2*π:=by
 have he:R.backwardTurn i (m - n)=
     ∑ k∈Finset.range (m - n),R.turn (i+((n+k+1:ℕ):Fin m)):=by
   unfold backwardTurn
   rw [← Finset.sum_range_reflect (fun k:ℕ => R.turn (i - (k:Fin m)))]
   apply Finset.sum_congr rfl
   intro k hk
   have hm:(m - n - 1 - k)+(n+k+1)= m:=by
     have:=Finset.mem_range.mp hk
     omega
   have hc:((m - n - 1 - k:ℕ):Fin m)+((n+k+1:ℕ):Fin m)=0:=by
     rw [← Nat.cast_add,hm,Fin.natCast_self]
   congr 1
   rw [sub_eq_add_neg,← eq_neg_of_add_eq_zero_right hc]
 rw [he,← R.forwardTurn_period i]
 unfold forwardTurn
 rw [← Finset.sum_range_add (fun k:ℕ => R.turn (i+((k+1:ℕ):Fin m))) n (m - n),
   Nat.add_sub_of_le hn]
lemma le_next_offset_iff (i:Fin m) (p:P2):
   R.offset i p≤ R.offset (finRotate m i) p ↔
     R.coord i p≤1 - R.offset i p*tan (R.turn (finRotate m i)/2):=by
 have h₁:R.forwardTurn i 1= R.turn (finRotate m i):=by simp [forwardTurn]
 have hc:=R.forward_offset i 1 p
 simp only [Nat.cast_one,← finRotate_apply] at hc
 rw [← hc]
 simpa only [h₁] using (neighbor_coordinate (R.forwardTurn i)
   (t:=R.coord i p) (h:=R.offset i p)
   (by simp [forwardTurn]) (h₁ ▸ R.turn_pos _) (h₁ ▸ R.turn_le _))
lemma le_prev_offset_iff (i:Fin m) (p:P2):
   R.offset i p≤ R.offset ((finRotate m).symm i) p ↔
     R.offset i p*tan (R.turn i/2)≤ R.coord i p:=by
 have h₁:R.backwardTurn i 1= R.turn i:=by simp [backwardTurn]
 have hc:=R.backward_offset i 1 p
 simp only [Nat.cast_one,← finRotate_symm_apply] at hc
 rw [← hc]
 convert neighbor_coordinate (R.backwardTurn i)
   (t:=1 - R.coord i p) (h:=R.offset i p)
   (by simp [backwardTurn]) (h₁ ▸ R.turn_pos _) (h₁ ▸ R.turn_le _) using 1
 rw [h₁]
 constructor <;> intro h <;> linarith
lemma tan_half_turn_nonneg (i:Fin m):0≤ tan (R.turn i/2):=by
 rw [Real.tan_eq_sin_div_cos]
 have hpos:=R.turn_pos i
 have hle:=R.turn_le i
 have hpi:=Real.pi_gt_three
 exact div_nonneg
   (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
   (Real.cos_nonneg_of_mem_Icc ⟨by linarith,by linarith⟩)
lemma tan_half_turn_lt (i:Fin m):tan (R.turn i/2) < 41/8000:=by
 have hpos:=R.turn_pos i
 have hle:=R.turn_le i
 have hsq:(R.turn i/2)^2≤1/40000:=by nlinarith
 have hc:79999/80000≤ cos (R.turn i/2):=by
   linarith [Real.one_sub_sq_div_two_le_cos (x:=R.turn i/2)]
 have hs:sin (R.turn i/2)≤1/200:=
   (Real.sin_le (by linarith:0≤ R.turn i/2)).trans (by linarith)
 rw [Real.tan_eq_sin_div_cos,div_lt_iff₀ (by linarith:0 < cos (R.turn i/2))]
 linarith
theorem offset_lt_of_not_neighbor (i j:Fin m) (p:P2)
   (h₀:0≤ R.offset i p) (h₄:R.offset i p≤4)
   (hnext:R.offset i p≤ R.offset (finRotate m i) p)
   (hprev:R.offset i p≤ R.offset ((finRotate m).symm i) p)
   (hji:j≠i) (hjn:j≠finRotate m i) (hjp:j≠(finRotate m).symm i):
   R.offset i p < R.offset j p:=by
 let n:=(j - i).val
 have hn:n < m:=(j - i).isLt
 have hto:i+(n:Fin m)= j:=by simp [n]
 have hback:i - ((m - n:ℕ):Fin m)= j:=by
   have hc:((m - n:ℕ):Fin m)+(n:Fin m)=0:=by
     rw [← Nat.cast_add,Nat.sub_add_cancel hn.le,Fin.natCast_self]
   rw [← hto,sub_eq_add_neg,← eq_neg_of_add_eq_zero_right hc]
 have htwo:2≤ n:=by
   by_contra! h
   interval_cases n
   · exact hji (by simpa using hto.symm)
   · exact hjn (by simpa only [Nat.cast_one,← finRotate_apply] using hto.symm)
 have htwo':2≤ m - n:=by
   by_contra! h
   have he:m - n=1:=by omega
   rw [he,Nat.cast_one,← finRotate_symm_apply] at hback
   exact hjp hback.symm
 have hleft:=(R.le_prev_offset_iff i p).mp hprev
 have hright:=(R.le_next_offset_iff i p).mp hnext
 have ht₀:=(mul_nonneg h₀ (R.tan_half_turn_nonneg i)).trans hleft
 have ht₁:=hright.trans (sub_le_self _ (mul_nonneg h₀ (R.tan_half_turn_nonneg _)))
 by_cases hπ:R.forwardTurn i n≤π
 · have hadj:=R.forward_offset i 1 p
   rw [Nat.cast_one,← finRotate_apply] at hadj
   have h:=nearestSide_forward (R.forwardTurn i) (by simp [forwardTurn])
     (R.forwardTurn_strictMono i) (fun k _ => R.forwardTurn_step i k)
     htwo hπ ht₁ h₀ h₄ (hadj ▸ hnext)
   rwa [R.forward_offset,hto] at h
 · have hπ':R.backwardTurn i (m - n)≤π:=by
     linarith [R.sum_forward_backward i hn.le]
   have hadj:=R.backward_offset i 1 p
   rw [Nat.cast_one,← finRotate_symm_apply] at hadj
   have h:=nearestSide_forward (R.backwardTurn i) (by simp [backwardTurn])
     (R.backwardTurn_strictMono i) (fun k _ => R.backwardTurn_step i k)
     htwo' hπ' (by linarith) h₀ h₄ (hadj ▸ hprev)
   rwa [R.backward_offset,hback] at h
theorem exists_center (i:Fin m):∃ c:P2,∀ j,7/2≤ R.offset j c:=by
 let c:=R.q i+(1/2:ℝ)•R.tangent i+(7/2:ℝ)•R.normal i
 have htn:⟪R.tangent i,R.normal i⟫_ℝ=0:=by
   unfold tangent normal
   rw [inner_angleVector,show (R.angle i).toReal - ((R.angle i).toReal+π/2)=
     -(π/2) by ring,Real.cos_neg,Real.cos_pi_div_two]
 have hnt:⟪R.normal i,R.tangent i⟫_ℝ=0:=by
   rw [real_inner_comm,htn]
 have hc:c - R.q i=(1/2:ℝ)•R.tangent i+(7/2:ℝ)•R.normal i:=by
   dsimp [c]
   abel
 have ht:R.coord i c=1/2:=by
   rw [coord,hc,inner_add_left,real_inner_smul_left,real_inner_smul_left,hnt]
   unfold tangent
   rw [inner_angleVector,sub_self,Real.cos_zero]
   ring
 have hh:R.offset i c=7/2:=by
   rw [offset,hc,inner_add_left,real_inner_smul_left,real_inner_smul_left,htn]
   unfold normal
   rw [inner_angleVector,sub_self,Real.cos_zero]
   ring
 have hn:R.offset i c≤ R.offset (finRotate m i) c:=by
   rw [R.le_next_offset_iff,ht,hh]
   linarith [R.tan_half_turn_lt (finRotate m i)]
 have hp:R.offset i c≤ R.offset ((finRotate m).symm i) c:=by
   rw [R.le_prev_offset_iff,ht,hh]
   linarith [R.tan_half_turn_lt i]
 have hmin (j:Fin m):7/2≤ R.offset j c:=by
   rw [← hh]
   by_cases h₁:j= i
   · rw [h₁]
   by_cases h₂:j= finRotate m i
   · exact h₂ ▸ hn
   by_cases h₃:j=(finRotate m).symm i
   · exact h₃ ▸ hp
   exact (R.offset_lt_of_not_neighbor i j c (by rw [hh]; norm_num)
     (by rw [hh]; norm_num) hn hp h₁ h₂ h₃).le
 exact ⟨c,hmin⟩
theorem nearest_iff (i:Fin m) (p:P2)
   (h₀:0≤ R.offset i p) (h₄:R.offset i p≤4):
   (∀ j,R.offset i p≤ R.offset j p) ↔
     R.offset i p*tan (R.turn i/2)≤ R.coord i p∧
     R.coord i p≤1 - R.offset i p*tan (R.turn (finRotate m i)/2):=by
 rw [← R.le_prev_offset_iff,← R.le_next_offset_iff]
 refine ⟨fun h => ⟨h _,h _⟩,?_⟩
 rintro ⟨hp,hn⟩ j
 by_cases h:j= i
 · rw [h]
 by_cases h':j= finRotate m i
 · exact h' ▸ hn
 by_cases h'':j=(finRotate m).symm i
 · exact h'' ▸ hp
 exact (R.offset_lt_of_not_neighbor i j p h₀ h₄ hn hp h h' h'').le
private def cell (i:Fin m):Set P2:=
 {p | 0≤ R.offset i p∧R.offset i p≤4∧∀ j,R.offset i p≤ R.offset j p}
lemma cell_closed (i:Fin m):IsClosed (R.cell i):=by
 have hc (j:Fin m):Continuous (R.offset j):=by unfold offset; fun_prop
 unfold cell
 simp only [Set.ofPred_and,Set.ofPred_forall]
 exact (isClosed_le continuous_const (hc i)).inter
   ((isClosed_le (hc i) continuous_const).inter
     (isClosed_iInter fun j => isClosed_le (hc i) (hc j)))
lemma exists_cell_iff (p:P2):
   (∃ i,p∈R.cell i)↔(∀ i,0≤ R.offset i p)∧∃ j,R.offset j p≤4:=by
 constructor
 · rintro ⟨i,h,h',hm⟩
   exact ⟨fun j => h.trans (hm j),i,h'⟩
 rintro ⟨h,j,hj⟩
 obtain ⟨i,_,hi⟩:=Finset.exists_min_image Finset.univ
   (fun k => R.offset k p) Finset.univ_nonempty
 exact ⟨i,h i,(hi j (mem_univ _)).trans hj,fun k => hi k (mem_univ _)⟩
lemma adjacent_of_mem {i j:Fin m} {p:P2} (hi:p∈R.cell i) (hj:p∈R.cell j):
   j= i∨j= finRotate m i∨j=(finRotate m).symm i:=by
 by_contra! h
 exact (R.offset_lt_of_not_neighbor i j p hi.1 hi.2.1 (hi.2.2 _) (hi.2.2 _)
   h.1 h.2.1 h.2.2).not_ge (hj.2.2 _)
private lemma axis_eq (θ:ℕ→ℝ) {t h:ℝ} (hz:θ 0=0)
   (hp:0 < θ 1) (hu:θ 1≤1/100) (he:chainSideDistance θ t h 1= h):
   t=1 - h*tan (θ 1/2):=by
 have hs:=Real.sin_pos_of_pos_of_lt_pi (show 0 < θ 1/2 by linarith)
   (by linarith [Real.pi_gt_three])
 have hc:0 < cos (θ 1/2):=
   Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith [Real.pi_gt_three]⟩
 have hbase:chainSideDistance θ t h 0= h:=by simp [chainSideDistance,hz]
 have e:=chainSideDistance_step θ t h 0
 simp [hz,hbase,he] at e
 rw [Real.tan_eq_sin_div_cos,← mul_div_assoc]
 have hdiv:=(eq_div_iff hc.ne').mpr (sub_eq_zero.mp (e.resolve_left hs.ne'))
 linarith
lemma right_axis {i:Fin m} {p:P2} (hi:p∈R.cell i)
   (hj:p∈R.cell (finRotate m i)):
   R.coord i p=1 - R.offset i p*tan (R.turn (finRotate m i)/2):=by
 have he:=R.forward_offset i 1 p
 rw [Nat.cast_one,← finRotate_apply,le_antisymm (hj.2.2 i) (hi.2.2 _)] at he
 have ht:R.forwardTurn i 1= R.turn (finRotate m i):=by simp [forwardTurn]
 rw [← ht]
 exact axis_eq _ (by simp [forwardTurn]) (ht ▸ R.turn_pos _) (ht ▸ R.turn_le _) he
lemma left_axis {i:Fin m} {p:P2} (hi:p∈R.cell i)
   (hj:p∈R.cell ((finRotate m).symm i)):
   R.coord i p= R.offset i p*tan (R.turn i/2):=by
 have he:=R.backward_offset i 1 p
 rw [Nat.cast_one,← finRotate_symm_apply,le_antisymm (hj.2.2 i) (hi.2.2 _)] at he
 have ht:R.backwardTurn i 1= R.turn i:=by simp [backwardTurn]
 have h:=axis_eq _ (by simp [backwardTurn]) (ht ▸ R.turn_pos _) (ht ▸ R.turn_le _) he
 rw [ht] at h
 linarith
lemma coord_lipschitz (i:Fin m) (p q:P2):
   |R.coord i q - R.coord i p|≤ dist p q:=by
 rw [coord,coord,← inner_sub_left,sub_sub_sub_cancel_right,dist_comm,dist_eq_norm]
 simpa [tangent,norm_angleVector] using abs_real_inner_le_norm (q - p) (R.tangent i)
lemma width {i:Fin m} {p q:P2} (hp:p∈R.cell i)
   (hl:p∈R.cell ((finRotate m).symm i)) (hq:q∈R.cell i)
   (hr:q∈R.cell (finRotate m i)):959/1000 < dist p q:=by
 have h (k:Fin m) {x:P2} (hx:x∈R.cell i):
     R.offset i x*tan (R.turn k/2) < 41/2000:=by
   linarith [mul_le_mul_of_nonneg_right hx.2.1 (R.tan_half_turn_nonneg k),R.tan_half_turn_lt k]
 have hd:=(abs_le.mp (R.coord_lipschitz i p q)).2
 rw [R.right_axis hq hr,R.left_axis hp hl] at hd
 linarith [h i hp,h (finRotate m i) hq]
theorem short_piece {S:Set P2} (hc:IsPreconnected S)
   (hcover:∀ x∈S,∃ k,x∈R.cell k)
   (hd:∀ x∈S,∀ y∈S,dist x y≤959/1000)
   {i j:Fin m} {p q:P2} (hp:p∈S) (hi:p∈R.cell i)
   (hq:q∈S) (hj:q∈R.cell j):
   ∃ x∈S,x∈R.cell i∧x∈R.cell j:=by
 let A (k:Fin m):=∃ x∈S,x∈R.cell i∧x∈R.cell k
 have hai:A i:=⟨p,hp,hi,hi⟩
 change A j
 by_contra haj
 let U (B:Fin m→Prop):=⋃ k:{k // B k},R.cell k.val
 have hcl (B:Fin m→Prop):IsClosed (U B):=
   isClosed_iUnion_of_finite fun k => R.cell_closed k.val
 have hsub:S⊆U A∪U (fun k => ¬ A k):=by
   intro x hx
   obtain ⟨k,hk⟩:=hcover x hx
   by_cases h:A k
   · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨k,h⟩,hk⟩)
   · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨k,h⟩,hk⟩)
 obtain ⟨y,hy,h₁,h₂⟩:=isPreconnected_closed_iff.mp hc _ _ (hcl A)
   (hcl (fun k => ¬ A k)) hsub
   ⟨p,hp,Set.mem_iUnion.mpr ⟨⟨i,hai⟩,hi⟩⟩ ⟨q,hq,Set.mem_iUnion.mpr ⟨⟨j,haj⟩,hj⟩⟩
 obtain ⟨⟨k,hk⟩,hyk⟩:=Set.mem_iUnion.mp h₁
 obtain ⟨⟨l,hl⟩,hyl⟩:=Set.mem_iUnion.mp h₂
 change y∈R.cell k at hyk
 change y∈R.cell l at hyl
 change ¬ A l at hl
 have hli:l≠i:=fun e => hl (e.symm ▸ hai)
 have hlk:l≠k:=fun e => hl (e.symm ▸ hk)
 obtain ⟨x,hx,hxi,hxk⟩:=hk
 have hik:i≠k:=fun e => hl ⟨y,hy,e.symm ▸ hyk,hyl⟩
 rcases (R.adjacent_of_mem hxk hxi).resolve_left hik with h | h <;>
   rcases (R.adjacent_of_mem hyk hyl).resolve_left hlk with g | g
 · exact hli (g.trans h.symm)
 · exact (R.width hyk (g ▸ hyl) hxk (h ▸ hxi)).not_ge (hd y hy x hx)
 · exact (R.width hxk (h ▸ hxi) hyk (g ▸ hyl)).not_ge (hd x hx y hy)
 · exact hli (g.trans h.symm)
lemma short_segment {p q:P2} {i j:Fin m}
   (hi:p∈R.cell i) (hj:q∈R.cell j)
   (hcover:∀ x∈segment ℝ p q,∃ k,x∈R.cell k)
   (hd:dist p q≤959/1000):
   ∃ x∈segment ℝ p q,x∈R.cell i∧x∈R.cell j:=by
 refine R.short_piece (convex_segment p q).isPreconnected hcover ?_
   (left_mem_segment ℝ p q) hi (right_mem_segment ℝ p q) hj
 intro x hx y hy
 have hpx:dist p x≤959/1000:=by
   rw [dist_comm]
   exact (Metric.mem_closedBall.mp (segment_subset_closedBall_left p q hx)).trans hd
 have hqx:dist q x≤959/1000:=by
   rw [dist_comm]
   exact (Metric.mem_closedBall.mp (segment_subset_closedBall_right p q hx)).trans hd
 rw [dist_comm]
 exact Metric.mem_closedBall.mp ((convex_closedBall x _).segment_subset
   (Metric.mem_closedBall.mpr hpx) (Metric.mem_closedBall.mpr hqx) hy)
lemma normal_step (i:Fin m):
   ‖R.normal (finRotate m i) - R.normal i‖≤ R.turn (finRotate m i):=by
 let a:=(R.angle i).toReal+π/2
 let t:=R.turn (finRotate m i)
 have he:R.normal (finRotate m i)= angleVector (a+t):=by
   apply angleVector_of_angle_eq
   dsimp [a,t]
   simp only [Real.Angle.coe_toReal,R.next_angle]
   abel
 rw [he]
 change ‖angleVector (a+t) - angleVector a‖≤ t
 apply le_of_sq_le_sq _ (R.turn_pos _).le
 rw [norm_sub_sq_real,norm_angleVector,norm_angleVector,inner_angleVector,add_sub_cancel_left]
 linarith [Real.one_sub_sq_div_two_le_cos (x:=t)]
lemma normal_shared {p:P2} {i j:Fin m} {ε:ℝ} (hε:∀ k,R.turn k≤ε)
   (hi:p∈R.cell i) (hj:p∈R.cell j):‖R.normal j - R.normal i‖≤ε:=by
 rcases R.adjacent_of_mem hi hj with h | h | h
 · rw [h,sub_self,norm_zero]
   exact (R.turn_pos i).le.trans (hε i)
 · rw [h]
   exact (R.normal_step _).trans (hε _)
 · have he:finRotate m j= i:=by rw [h,Equiv.apply_symm_apply]
   rw [norm_sub_rev,← he]
   exact (R.normal_step _).trans (hε _)
lemma two_pieces {p q:P2} {i j:Fin m}
   (hi:p∈R.cell i) (hj:q∈R.cell j)
   (hcover:∀ x∈segment ℝ p q,∃ k,x∈R.cell k)
   (hd:dist p q≤37/20):
   ∃ k,midpoint ℝ p q∈R.cell k∧
     (∃ x∈segment ℝ p (midpoint ℝ p q),x∈R.cell i∧x∈R.cell k)∧
     (∃ y∈segment ℝ (midpoint ℝ p q) q,y∈R.cell k∧y∈R.cell j):=by
 have hm:midpoint ℝ p q∈segment ℝ p q:=midpoint_mem_segment p q
 obtain ⟨k,hk⟩:=hcover _ hm
 have hl:=(convex_segment p q).segment_subset (left_mem_segment ℝ p q) hm
 have hr:=(convex_segment p q).segment_subset hm (right_mem_segment ℝ p q)
 refine ⟨k,hk,R.short_segment hi hk (fun x hx => hcover x (hl hx)) ?_,
   R.short_segment hk hj (fun x hx => hcover x (hr hx)) ?_⟩
 · rw [dist_left_midpoint]
   norm_num
   linarith
 · rw [dist_midpoint_right]
   norm_num
   linarith
theorem depth_change {p v:P2} {i:Fin m} {ε:ℝ}
   (hε:∀ k,R.turn k≤ε) (hi:p∈R.cell i)
   (hcover:∀ x∈segment ℝ p (p+v),∃ k,x∈R.cell k)
   (hv:‖v‖≤37/20) {j:Fin m} (hj:p+v∈R.cell j):
   R.offset i p+⟪v,R.normal i⟫_ℝ - 2*ε*‖v‖≤ R.offset j (p+v)∧
   R.offset j (p+v)≤ R.offset i p+⟪v,R.normal i⟫_ℝ:=by
 have hd:dist p (p+v)≤37/20:=by
   rwa [dist_comm,dist_eq_norm,add_sub_cancel_left]
 obtain ⟨k,_,xh,yh⟩:=R.two_pieces hi hj hcover hd
 obtain ⟨x,_,hxi,hxk⟩:=xh
 obtain ⟨y,_,hyk,hyj⟩:=yh
 refine depth_change_of_attaining_sides R.q R.normal (i:=i) (j:=j) rfl rfl
   (hi.2.2 _) (hj.2.2 _) ?_
 linarith [norm_sub_le_norm_sub_add_norm_sub (R.normal j) (R.normal k) (R.normal i),
   R.normal_shared hε hxi hxk,R.normal_shared hε hyk hyj]
private def Step (i j:Fin m) (d:ℤ):Prop:=
 (j= i∧d=0)∨(j= finRotate m i∧d=1)∨(i= finRotate m j∧d= -1)
lemma step_exists {i j:Fin m} {x:P2} (hi:x∈R.cell i) (hj:x∈R.cell j):
   ∃ d,Step i j d:=by
 rcases R.adjacent_of_mem hi hj with h | h | h
 · exact ⟨0,Or.inl ⟨h,rfl⟩⟩
 · exact ⟨1,Or.inr (Or.inl ⟨h,rfl⟩)⟩
 · exact ⟨-1,Or.inr (Or.inr ⟨by rw [h,Equiv.apply_symm_apply],rfl⟩)⟩
private noncomputable def delta (i j:Fin m) (d:ℤ) (p q:P2):ℝ:=
 d+R.coord j q - R.coord i p
lemma delta_add (i k j:Fin m) (a b:ℤ) (p x q:P2):
   R.delta i k a p x+R.delta k j b x q= R.delta i j (a+b) p q:=by
 simp only [delta,Int.cast_add]
 ring
lemma axis_jump {i:Fin m} {x:P2} (hi:x∈R.cell i)
   (hj:x∈R.cell (finRotate m i)):
   R.delta i (finRotate m i) 1 x x=
     2*R.offset i x*tan (R.turn (finRotate m i)/2):=by
 have hl:=R.left_axis hj (by simpa only [Equiv.symm_apply_apply] using hi)
 rw [delta,Int.cast_one,R.right_axis hi hj,hl,le_antisymm (hj.2.2 i) (hi.2.2 _)]
 ring
lemma tan_half_turn_bound (i:Fin m):tan (R.turn i/2)≤501/1000*R.turn i:=by
 have hp:=R.turn_pos i
 have hu:=R.turn_le i
 have hc:79999/80000≤ cos (R.turn i/2):=by
   nlinarith [Real.one_sub_sq_div_two_le_cos (x:=R.turn i/2)]
 rw [Real.tan_eq_sin_div_cos,div_le_iff₀ (by linarith:0 < cos (R.turn i/2))]
 nlinarith [Real.sin_le (by linarith:0≤ R.turn i/2)]
lemma axis_jump_bounds {i:Fin m} {x:P2} {ε:ℝ}
   (hi:x∈R.cell i) (hj:x∈R.cell (finRotate m i))
   (hε:∀ k,R.turn k≤ε) (hh:R.offset i x≤5/2):
   0≤ R.delta i (finRotate m i) 1 x x∧
     R.delta i (finRotate m i) 1 x x≤501/200*ε:=by
 rw [R.axis_jump hi hj]
 have ht:=R.tan_half_turn_nonneg (finRotate m i)
 refine ⟨mul_nonneg (mul_nonneg (by norm_num) hi.1) ht,?_⟩
 linarith [mul_le_mul_of_nonneg_right hh ht,R.tan_half_turn_bound (finRotate m i),
   hε (finRotate m i)]
lemma segment_dist {p x q:P2} (hx:x∈segment ℝ p q):
   dist p x+dist x q= dist p q:=by
 obtain ⟨a,b,ha,hb,hab,rfl⟩:=hx
 have he:a•p+b•q= p+b•(q - p):=by
   conv => rhs; lhs; rw [← one_smul ℝ p,← hab,add_smul]
   rw [smul_sub]
   abel
 have hf:a•p+b•q= q+a•(p - q):=by
   conv => rhs; lhs; rw [← one_smul ℝ q,← hab,add_smul]
   rw [smul_sub]
   abel
 rw [dist_comm p,dist_eq_norm,dist_eq_norm,he,add_sub_cancel_left,
   ← he,hf,add_sub_cancel_left,norm_smul,norm_smul,Real.norm_of_nonneg ha,
   Real.norm_of_nonneg hb,norm_sub_rev q p,dist_eq_norm,← add_mul,add_comm b,hab,one_mul]
lemma jump_abs {i j:Fin m} {x:P2} {ε:ℝ} {d:ℤ}
   (hi:x∈R.cell i) (hj:x∈R.cell j) (hs:Step i j d)
   (hε:∀ k,R.turn k≤ε) (hh:R.offset i x≤5/2):
   |R.delta i j d x x|≤501/200*ε:=by
 rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
 · have:=(R.turn_pos j).trans_le (hε j)
   simp only [delta,Int.cast_zero,zero_add,sub_self,abs_zero]
   positivity
 · obtain ⟨h,h'⟩:=R.axis_jump_bounds hi hj hε hh
   rwa [abs_of_nonneg h]
 · obtain ⟨h,h'⟩:=R.axis_jump_bounds hj hi hε ((hj.2.2 _).trans hh)
   rw [show R.delta (finRotate m j) j (-1) x x= -R.delta j (finRotate m j) 1 x x by
     simp only [delta,Int.cast_neg,Int.cast_one]; ring,abs_neg,abs_of_nonneg h]
   exact h'
lemma piece_abs {i j:Fin m} {p q x:P2} {ε:ℝ} {d:ℤ}
   (hx:x∈segment ℝ p q) (hi:x∈R.cell i) (hj:x∈R.cell j)
   (hs:Step i j d) (hε:∀ k,R.turn k≤ε) (hh:R.offset i x≤5/2):
   |R.delta i j d p q|≤ dist p q+501/200*ε:=by
 have h:=abs_le.mp (R.jump_abs hi hj hs hε hh)
 have hl:=abs_le.mp (R.coord_lipschitz i p x)
 have hr:=abs_le.mp (R.coord_lipschitz j x q)
 unfold delta at *
 apply abs_le.mpr
 constructor <;> linarith [segment_dist hx]
private def Lift (i j:Fin m) (d:ℤ) (p q:P2):Prop:=
 ∃ (k:Fin m) (a b:ℤ),d= a+b∧Step i k a∧Step k j b∧
   midpoint ℝ p q∈R.cell k∧
   (∃ x∈segment ℝ p (midpoint ℝ p q),x∈R.cell i∧x∈R.cell k)∧
   (∃ y∈segment ℝ (midpoint ℝ p q) q,y∈R.cell k∧y∈R.cell j)
lemma lift_exists {p q:P2} {i j:Fin m}
   (hi:p∈R.cell i) (hj:q∈R.cell j)
   (hcover:∀ x∈segment ℝ p q,∃ k,x∈R.cell k)
   (hd:dist p q≤37/20):∃ d,R.Lift i j d p q:=by
 obtain ⟨k,hk,⟨x,hx,hxi,hxk⟩,y,hy,hyk,hyj⟩:=R.two_pieces hi hj hcover hd
 obtain ⟨a,ha⟩:=R.step_exists hxi hxk
 obtain ⟨b,hb⟩:=R.step_exists hyk hyj
 exact ⟨a+b,k,a,b,rfl,ha,hb,hk,⟨x,hx,hxi,hxk⟩,y,hy,hyk,hyj⟩
theorem lift_abs {p q:P2} {i j:Fin m} {d:ℤ} {ε:ℝ}
   (hl:R.Lift i j d p q) (hε:∀ k,R.turn k≤ε)
   (hh:∀ x∈segment ℝ p q,∀ k,x∈R.cell k→R.offset k x≤5/2):
   |R.delta i j d p q|≤ dist p q+501/100*ε:=by
 obtain ⟨k,a,b,rfl,ha,hb,_,⟨x,hx,hxi,hxk⟩,y,hy,hyk,hyj⟩:=hl
 have hm:midpoint ℝ p q∈segment ℝ p q:=midpoint_mem_segment p q
 have hx':=(convex_segment p q).segment_subset (left_mem_segment ℝ p q) hm hx
 have hy':=(convex_segment p q).segment_subset hm (right_mem_segment ℝ p q) hy
 rw [← R.delta_add i k j a b p (midpoint ℝ p q) q]
 apply (abs_add_le _ _).trans
 linarith [R.piece_abs hx hxi hxk ha hε (hh x hx' i hxi),
   R.piece_abs hy hyk hyj hb hε (hh y hy' k hyk),segment_dist hm]
lemma offset_lipschitz (i:Fin m) (p q:P2):
   |R.offset i q - R.offset i p|≤ dist p q:=by
 rw [offset,offset,← inner_sub_left,sub_sub_sub_cancel_right,dist_comm,dist_eq_norm]
 simpa only [R.norm_normal,mul_one] using abs_real_inner_le_norm (q - p) (R.normal i)
lemma offset_segment_upper {p q x:P2} {i j k:Fin m} {H:ℝ}
   (hp:R.offset i p≤ H) (hq:R.offset j q≤ H)
   (hx:x∈segment ℝ p q) (hk:x∈R.cell k):
   R.offset k x≤ H+dist p q/2:=by
 have hl:=(abs_le.mp (R.offset_lipschitz i p x)).2
 have hr:=(abs_le.mp (R.offset_lipschitz j x q)).1
 linarith [hk.2.2 i,hk.2.2 j,segment_dist hx]
lemma cover_segment {p q:P2} {i j:Fin m} {H:ℝ}
   (hi:p∈R.cell i) (hj:q∈R.cell j)
   (hp:R.offset i p≤ H) (hq:R.offset j q≤ H)
   (hd:H+dist p q/2≤4):
   ∀ x∈segment ℝ p q,∃ k,x∈R.cell k:=by
 intro x hx
 rw [R.exists_cell_iff]
 constructor
 · intro k
   obtain ⟨a,b,ha,hb,hab,rfl⟩:=hx
   have hl:=hi.1.trans (hi.2.2 k)
   have hr:=hj.1.trans (hj.2.2 k)
   rw [offset,show a•p+b•q - R.q k= a•(p - R.q k)+b•(q - R.q k) by
       rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul],
     inner_add_left,real_inner_smul_left,real_inner_smul_left]
   exact add_nonneg (mul_nonneg ha hl) (mul_nonneg hb hr)
 · by_cases h:dist p x≤ dist p q/2
   · exact ⟨i,by linarith [(abs_le.mp (R.offset_lipschitz i p x)).2]⟩
   · exact ⟨j,by linarith [(abs_le.mp (R.offset_lipschitz j x q)).1,segment_dist hx]⟩
theorem unit_bar {p q:P2} {i j:Fin m} {ε:ℝ}
   (hi:p∈R.cell i) (hj:q∈R.cell j)
   (hp:R.offset i p≤2) (hq:R.offset j q≤2)
   (hd:dist p q=1) (hε:∀ k,R.turn k≤ε):
   (∃ d,R.Lift i j d p q)∧
   ∀ d,R.Lift i j d p q→|R.delta i j d p q|≤1+501/100*ε:=by
 refine ⟨R.lift_exists hi hj (R.cover_segment hi hj hp hq (by linarith)) (by linarith),?_⟩
 intro d h
 rw [← hd]
 apply R.lift_abs h hε
 intro x hx k hk
 linarith [R.offset_segment_upper hp hq hx hk]
include R in
lemma size:5≤ m:=by
 have h:=Finset.sum_le_sum (s:=Finset.univ) (fun k _ => R.turn_le k)
 rw [R.sum_turn,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at h
 by_contra! hsmall
 have h':(m:ℝ) < 5:=by exact_mod_cast hsmall
 linarith [Real.pi_gt_three]
lemma step_index {i j:Fin m} {d:ℤ} (h:Step i j d):
   -1≤ d∧d≤1∧i+((d+1).toNat:Fin m)= j+1:=by
 rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
 · norm_num
 · norm_num [finRotate_apply]
   rw [show (2:ℤ).toNat=1+1 by rfl,Nat.cast_add,Nat.cast_one,add_assoc]
 · norm_num [finRotate_apply]
lemma lift_index {i j:Fin m} {p q:P2} {d:ℤ} (h:R.Lift i j d p q):
   -2≤ d∧d≤2∧i+((d+2).toNat:Fin m)= j+1+1:=by
 obtain ⟨k,a,b,rfl,ha,hb,_⟩:=h
 obtain ⟨ha₀,ha₁,ea⟩:=step_index ha
 obtain ⟨hb₀,hb₁,eb⟩:=step_index hb
 refine ⟨by omega,by omega,?_⟩
 rw [show (a+b+2).toNat=(a+1).toNat+(b+1).toNat by omega,Nat.cast_add,
   ← add_assoc,ea,add_right_comm,eb]
lemma vertex_start (i:Fin m):R.q i∈R.cell i∧R.coord i (R.q i)=0:=by
 have h:R.offset i (R.q i)=0:=by simp [offset]
 refine ⟨⟨h.ge,by rw [h]; norm_num,fun j => ?_⟩,by simp [coord]⟩
 rw [h]
 exact R.support j i
lemma vertex_end (i:Fin m):R.q (finRotate m i)∈R.cell i∧
   R.coord i (R.q (finRotate m i))=1:=by
 have h:R.offset i (R.q (finRotate m i))=0:=by
   rw [offset,R.side,normal,inner_angleVector,
     show (R.angle i).toReal - ((R.angle i).toReal+π/2)= -(π/2) by ring,
     Real.cos_neg,Real.cos_pi_div_two]
 refine ⟨⟨h.ge,by rw [h]; norm_num,fun j => ?_⟩,?_⟩
 · rw [h]
   exact R.support j _
 · rw [coord,R.side,tangent,inner_angleVector,sub_self,Real.cos_zero]
lemma same_cell_lift {p q:P2} {i:Fin m} (hp:p∈R.cell i) (hq:q∈R.cell i):
   R.Lift i i 0 p q:=by
 have hm:midpoint ℝ p q∈segment ℝ p q:=midpoint_mem_segment p q
 have hc:midpoint ℝ p q∈R.cell i:=by
   suffices segment ℝ p q⊆R.cell i from this hm
   rintro _ ⟨a,b,ha,hb,hab,rfl⟩
   have e (k:Fin m):R.offset k (a•p+b•q)= a*R.offset k p+b*R.offset k q:=by
     rw [offset,show a•p+b•q - R.q k= a•(p - R.q k)+b•(q - R.q k) by
       rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul],
       inner_add_left,real_inner_smul_left,real_inner_smul_left]
     rfl
   refine ⟨?_,?_,fun k => ?_⟩
   · rw [e]
     exact add_nonneg (mul_nonneg ha hp.1) (mul_nonneg hb hq.1)
   · rw [e]
     nlinarith [mul_le_mul_of_nonneg_left hp.2.1 ha,mul_le_mul_of_nonneg_left hq.2.1 hb]
   · rw [e,e]
     exact add_le_add (mul_le_mul_of_nonneg_left (hp.2.2 k) ha)
       (mul_le_mul_of_nonneg_left (hq.2.2 k) hb)
 have hs:Step i i 0:=Or.inl ⟨rfl,rfl⟩
 exact ⟨i,0,0,rfl,hs,hs,hc,⟨p,left_mem_segment ℝ _ _,hp,hp⟩,q,right_mem_segment ℝ _ _,hq,hq⟩
theorem rim_delta (i:Fin m):
   R.Lift i i 0 (R.q i) (R.q (finRotate m i))∧
   R.delta i i 0 (R.q i) (R.q (finRotate m i))=1:=by
 refine ⟨R.same_cell_lift (R.vertex_start i).1 (R.vertex_end i).1,?_⟩
 rw [delta,(R.vertex_start i).2,(R.vertex_end i).2]
 norm_num
private lemma half_projection {p a b:P2}
   (hu:dist p a=1) (hs:1≤ dist p b) (he:dist b a=1):
   ⟪p - a,b - a⟫_ℝ≤1/2:=by
 rw [dist_eq_norm] at hu he hs
 have h:=pow_le_pow_left₀ (by norm_num:(0:ℝ)≤1) hs 2
 rw [show p - b=(p - a) - (b - a) by abel,norm_sub_sq_real,hu,he] at h
 linarith
lemma cell_coord {i:Fin m} {p:P2} (hi:p∈R.cell i):
   0≤ R.coord i p∧R.coord i p≤1:=by
 obtain ⟨hl,hr⟩:=(R.nearest_iff i p hi.1 hi.2.1).mp hi.2.2
 exact ⟨(mul_nonneg hi.1 (R.tan_half_turn_nonneg _)).trans hl,
   hr.trans (sub_le_self _ (mul_nonneg hi.1 (R.tan_half_turn_nonneg _)))⟩
theorem spoke_delta (i:Fin m) {p:P2} (hu:dist p (R.q i)=1)
   (hs:1≤ dist p (R.q (finRotate m i)))
   (hs':1≤ dist p (R.q ((finRotate m).symm i))) (hp:∀ k,0≤ R.offset k p):
   ∃ k,(k= i∨k=(finRotate m).symm i)∧R.q i∈R.cell k∧p∈R.cell k∧
     R.Lift k k 0 (R.q i) p∧|R.delta k k 0 (R.q i) p|≤1/2:=by
 let j:=(finRotate m).symm i
 have e:finRotate m j= i:=Equiv.apply_symm_apply _ _
 have hv:=R.vertex_end j
 rw [e] at hv
 have ht:=half_projection hu hs (R.dist_side i)
 rw [R.side] at ht
 change R.coord i p≤1/2 at ht
 have ht':=half_projection hu hs' (by rw [dist_comm,← e,Equiv.symm_apply_apply]; exact R.dist_side j)
 have he:R.q j - R.q i= -R.tangent j:=by
   rw [← neg_sub,← e,R.side]
   rfl
 rw [he,inner_neg_right,show p - R.q i=(p - R.q j) - R.tangent j by
   rw [← e,show R.tangent j= R.q (finRotate m j) - R.q j from (R.side j).symm]; abel,
   inner_sub_left,show ⟪R.tangent j,R.tangent j⟫_ℝ=1 by
     rw [tangent,inner_angleVector,sub_self,Real.cos_zero]] at ht'
 change -(R.coord j p - 1)≤1/2 at ht'
 have hh:R.offset i p≤1:=by
   have h:=(abs_le.mp (R.offset_lipschitz i p (R.q i))).1
   rw [hu,show R.offset i (R.q i)=0 by simp [offset]] at h
   linarith
 by_cases h:R.offset i p≤ R.offset j p
 · have hc:p∈R.cell i:=by
     refine ⟨hp i,by linarith,(R.nearest_iff i p (hp i) (by linarith)).mpr
       ⟨(R.le_prev_offset_iff i p).mp h,?_⟩⟩
     linarith [mul_le_mul_of_nonneg_right hh (R.tan_half_turn_nonneg (finRotate m i)),
       R.tan_half_turn_lt (finRotate m i)]
   refine ⟨i,Or.inl rfl,(R.vertex_start i).1,hc,R.same_cell_lift (R.vertex_start i).1 hc,?_⟩
   rw [delta,Int.cast_zero,zero_add,(R.vertex_start i).2,sub_zero,
     abs_of_nonneg (R.cell_coord hc).1]
   exact ht
 · have hj:=(le_of_not_ge h).trans hh
   have hc:p∈R.cell j:=by
     refine ⟨hp j,by linarith,(R.nearest_iff j p (hp j) (by linarith)).mpr
       ⟨?_,(R.le_next_offset_iff j p).mp (by rw [e]; exact le_of_not_ge h)⟩⟩
     linarith [mul_le_mul_of_nonneg_right hj (R.tan_half_turn_nonneg j),R.tan_half_turn_lt j]
   refine ⟨j,Or.inr rfl,hv.1,hc,R.same_cell_lift hv.1 hc,?_⟩
   rw [delta,Int.cast_zero,zero_add,hv.2,abs_of_nonpos (sub_nonpos.mpr (R.cell_coord hc).2)]
   exact ht'
lemma coord_diff (i:Fin m) (p q:P2):
   R.coord i q - R.coord i p= ⟪q - p,R.tangent i⟫_ℝ:=by
 rw [coord,coord,← inner_sub_left,sub_sub_sub_cancel_right]
lemma projection_split {p x q:P2} {c:ℝ} {i:Fin m}
   (hx:x∈segment ℝ p q)
   (h:c*dist p q≤ R.coord i q - R.coord i p):
   c*dist p x≤ R.coord i x - R.coord i p∧
   c*dist x q≤ R.coord i q - R.coord i x:=by
 obtain ⟨a,b,ha,hb,hab,rfl⟩:=hx
 have he:a•p+b•q - p= b•(q - p):=by
   conv => lhs; rhs; rw [← one_smul ℝ p,← hab,add_smul]
   rw [smul_sub]
   abel
 have hf:q - (a•p+b•q)= a•(q - p):=by
   conv => lhs; lhs; rw [← one_smul ℝ q,← hab,add_smul]
   rw [smul_sub]
   abel
 rw [R.coord_diff,dist_comm,dist_eq_norm] at h
 constructor
 · rw [R.coord_diff,dist_comm,dist_eq_norm,he,norm_smul,Real.norm_of_nonneg hb,
     real_inner_smul_left,mul_left_comm]
   exact mul_le_mul_of_nonneg_left h hb
 · rw [R.coord_diff,dist_comm,dist_eq_norm,hf,norm_smul,Real.norm_of_nonneg ha,
     real_inner_smul_left,mul_left_comm]
   exact mul_le_mul_of_nonneg_left h ha
lemma no_reverse {p q:P2} {i:Fin m} {c:ℝ}
   (hp:p∈R.cell (finRotate m i)) (hq:q∈R.cell i)
   (hd:0 < dist p q) (hc:tan (R.turn (finRotate m i)/2) < c)
   (h:c*dist p q≤ R.coord i q - R.coord i p):False:=by
 have hr:=(R.le_next_offset_iff i q).mp (hq.2.2 _)
 have hl:1 - R.offset i p*tan (R.turn (finRotate m i)/2)≤ R.coord i p:=by
   rcases (hp.2.2 i).eq_or_lt with he | he
   · have hpi:p∈R.cell i:=by
       refine ⟨he ▸ hp.1,he ▸ hp.2.1,fun k => he.ge.trans (hp.2.2 k)⟩
     exact (R.right_axis hpi hp).ge
   · exact le_of_not_ge (fun e => he.not_ge ((R.le_next_offset_iff i p).mpr e))
 have hb:=(abs_le.mp (R.offset_lipschitz i p q)).1
 nlinarith [mul_le_mul_of_nonneg_right hb (R.tan_half_turn_nonneg (finRotate m i)),
   mul_lt_mul_of_pos_right hc hd]
lemma piece_lower {p q x:P2} {c:ℝ} {i j:Fin m} {d:ℤ}
   (hp:p∈R.cell i) (hq:q∈R.cell j)
   (hx:x∈segment ℝ p q) (hi:x∈R.cell i) (hj:x∈R.cell j)
   (hs:Step i j d) (hd:0 < dist p q) (hc:∀ k,tan (R.turn k/2) < c)
   (h₁:c*dist p q≤ R.coord i q - R.coord i p)
   (h₂:c*dist p q≤ R.coord j q - R.coord j p):
   c*dist p q≤ R.delta i j d p q:=by
 rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
 · simpa only [delta,Int.cast_zero,zero_add] using h₁
 · have h₃:0≤ R.delta i (finRotate m i) 1 x x:=by
     rw [R.axis_jump hi hj]
     exact mul_nonneg (mul_nonneg (by norm_num) hi.1) (R.tan_half_turn_nonneg _)
   have hl:=(R.projection_split hx h₁).1
   have hr:=(R.projection_split hx h₂).2
   rw [← segment_dist hx,mul_add]
   unfold delta at *
   linarith
 · exact (R.no_reverse hp hq hd (hc _) h₂).elim
theorem lift_lower {p q:P2} {i j:Fin m} {d:ℤ} {c:ℝ}
   (hp:p∈R.cell i) (hq:q∈R.cell j) (hl:R.Lift i j d p q)
   (hd:0 < dist p q) (hc:∀ k,tan (R.turn k/2) < c)
   (h:∀ k,∀ x∈segment ℝ p q,x∈R.cell k→
     c*dist p q≤ ⟪q - p,R.tangent k⟫_ℝ):
   c*dist p q≤ R.delta i j d p q:=by
 obtain ⟨k,a,b,rfl,ha,hb,hk,⟨x,hx,hxi,hxk⟩,y,hy,hyk,hyj⟩:=hl
 have hm:midpoint ℝ p q∈segment ℝ p q:=midpoint_mem_segment p q
 have hi:=h i p (left_mem_segment ℝ p q) hp
 have hj:=h j q (right_mem_segment ℝ p q) hq
 have ht:=h k _ hm hk
 rw [← R.coord_diff] at hi hj ht
 have h₁:=R.piece_lower hp hk hx hxi hxk ha
   (by rw [dist_left_midpoint]; norm_num; exact dist_pos.mp hd) hc
   (R.projection_split hm hi).1 (R.projection_split hm ht).1
 have h₂:=R.piece_lower hk hq hy hyk hyj hb
   (by rw [dist_midpoint_right]; norm_num; exact dist_pos.mp hd) hc
   (R.projection_split hm ht).2 (R.projection_split hm hj).2
 rw [← R.delta_add i k j a b p (midpoint ℝ p q) q,← segment_dist hm,mul_add]
 exact add_le_add h₁ h₂
private noncomputable def phase (c:P2) (i:Fin m) (p:P2):=
 Complex.arg (asComplex (c - p)/asComplex (R.normal i))
lemma phase_data {p c:P2} {i:Fin m} (hp:R.offset i p < R.offset i c):
   |R.phase c i p| < π/2∧asComplex (c - p)≠0∧
   (R.phase c i p:Real.Angle)=(Complex.arg (asComplex (c - p)):Real.Angle) -
     (R.angle i+((π/2:ℝ):Real.Angle)):=by
 have hn:asComplex (R.normal i)≠0:=by
   apply asComplex_ne_zero
   intro h
   have:=R.norm_normal i
   rw [h,norm_zero] at this
   norm_num at this
 have hpos:0 < (asComplex (c - p)/asComplex (R.normal i)).re:=by
   rw [asComplex_div_re,R.norm_normal,one_pow,div_one,real_inner_comm,
     show c - p=(c - R.q i) - (p - R.q i) by abel,inner_sub_left]
   exact sub_pos.mpr hp
 have hz:asComplex (c - p)≠0:=by
   intro h
   simp [h] at hpos
 refine ⟨Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hpos),hz,?_⟩
 rw [phase,Complex.arg_div_coe_angle hz hn]
 congr 1
 let t:=(R.angle i).toReal+π/2
 have he:asComplex (R.normal i)=(cos t:ℂ)+(sin t:ℂ)*Complex.I:=by
   apply Complex.ext <;> simp [asComplex,normal,angleVector,t,-Complex.ofReal_cos,-Complex.ofReal_sin]
 rw [he]
 have h:=Complex.arg_cos_add_sin_mul_I_coe_angle (t:Real.Angle)
 change (Complex.arg ((cos t:ℂ)+(sin t:ℂ)*Complex.I):Real.Angle)=(t:Real.Angle) at h
 rw [h]
 dsimp [t]
 rw [Real.Angle.coe_toReal]
lemma phase_next {p c:P2} {i:Fin m}
   (hi:R.offset i p < R.offset i c)
   (hj:R.offset (finRotate m i) p < R.offset (finRotate m i) c):
   R.phase c i p - R.phase c (finRotate m i) p= R.turn (finRotate m i):=by
 obtain ⟨hl,_,el⟩:=R.phase_data hi
 obtain ⟨hr,_,er⟩:=R.phase_data hj
 have e:((R.phase c i p - R.phase c (finRotate m i) p:ℝ):Real.Angle)=
     (R.turn (finRotate m i):Real.Angle):=by
   rw [Real.Angle.coe_sub,el,er,R.next_angle]
   abel
 have he:=congrArg Real.Angle.toReal e
 have hl':=abs_lt.mp hl
 have hr':=abs_lt.mp hr
 have hu:=R.turn_le (finRotate m i)
 have hp:=R.turn_pos (finRotate m i)
 rwa [Real.Angle.toReal_coe_eq_self_iff.mpr ⟨by linarith,by linarith⟩,
   Real.Angle.toReal_coe_eq_self_iff.mpr ⟨by linarith [Real.pi_pos],by linarith [Real.pi_gt_three]⟩] at he
lemma phase_dart {p q c:P2} {i:Fin m}
   (hp:R.offset i p < R.offset i c) (hq:R.offset i q < R.offset i c):
   dartArgument (asComplex c) (p,q)= R.phase c i q - R.phase c i p:=by
 obtain ⟨hl,zl,el⟩:=R.phase_data hp
 obtain ⟨hr,zr,er⟩:=R.phase_data hq
 have h (x:P2):asComplex x - asComplex c= -asComplex (c - x):=by
   apply Complex.ext <;> simp [asComplex,PiLp.sub_apply]
 change Complex.arg ((asComplex q - asComplex c)/(asComplex p - asComplex c))=_
 rw [h,h,neg_div_neg_eq]
 have e:(Complex.arg (asComplex (c - q)/asComplex (c - p)):Real.Angle)=
     ((R.phase c i q - R.phase c i p:ℝ):Real.Angle):=by
   rw [Complex.arg_div_coe_angle zr zl,Real.Angle.coe_sub,el,er]
   abel
 have hl':=abs_lt.mp hl
 have hr':=abs_lt.mp hr
 exact (Complex.arg_coe_angle_toReal_eq_arg _).symm.trans ((congrArg Real.Angle.toReal e).trans
   (Real.Angle.toReal_coe_eq_self_iff.mpr ⟨by linarith,by linarith⟩))
private noncomputable def correction (i:Fin m):ℝ:=
 R.forwardTurn 0 i.val - (2*π/m)*i.val
lemma correction_next (i:Fin m):
   R.correction (finRotate m i) - R.correction i=
     R.turn (finRotate m i) - 2*π/m:=by
 have hm:=R.size
 have hv:=finRotate_val (by omega:2≤ m) i
 have hs:R.forwardTurn 0 (i.val+1)= R.forwardTurn 0 i.val+R.turn (finRotate m i):=by
   unfold forwardTurn
   rw [Finset.sum_range_succ]
   simp
 unfold correction
 rw [hv]
 by_cases h:i.val+1 < m
 · rw [Nat.mod_eq_of_lt h,hs,Nat.cast_add,Nat.cast_one]
   ring
 · have he:i.val+1= m:=by omega
   rw [he,R.forwardTurn_period] at hs
   have hr:(i.val:ℝ)+1= m:=by exact_mod_cast he
   have hz:R.forwardTurn 0 0=0:=by simp [forwardTurn]
   rw [he,Nat.mod_self,hz,Nat.cast_zero]
   have hn:(m:ℝ)≠0:=by positivity
   have ht:=div_mul_cancel₀ (2*π) hn
   rw [← hr] at ht
   rw [← hr]
   linarith
private noncomputable def potential (c:P2) (i:Fin m) (p:P2):ℝ:=
 R.phase c i p+R.correction i - (2*π/m)*R.coord i p
lemma phase_step {p c:P2} {i j:Fin m} {d:ℤ} (hs:Step i j d)
   (hi:R.offset i p < R.offset i c) (hj:R.offset j p < R.offset j c):
   R.phase c i p+R.correction i=
     R.phase c j p+R.correction j+(2*π/m)*d:=by
 rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
 · simp
 · rw [Int.cast_one,mul_one]
   linarith [R.phase_next hi hj,R.correction_next i]
 · rw [Int.cast_neg,Int.cast_one,mul_neg,mul_one]
   linarith [R.phase_next hj hi,R.correction_next j]
theorem dart_of_lift {p q c:P2} {i j:Fin m} {d:ℤ}
   (hc:∀ k,7/2≤ R.offset k c)
   (hp:R.offset i p≤2) (hq:R.offset j q≤2)
   (hd:dist p q≤1) (hl:R.Lift i j d p q):
   dartArgument (asComplex c) (p,q)=
     R.potential c j q - R.potential c i p+(2*π/m)*R.delta i j d p q:=by
 obtain ⟨k,a,b,rfl,ha,hb,hk,_⟩:=hl
 have hm:=R.offset_segment_upper hp hq
   (show midpoint ℝ p q∈segment ℝ p q from midpoint_mem_segment p q) hk
 have h₁:dist p (midpoint ℝ p q)≤1/2:=by
   rw [dist_left_midpoint]
   norm_num
   linarith
 have h₂:dist (midpoint ℝ p q) q≤1/2:=by
   rw [dist_midpoint_right]
   norm_num
   linarith
 have hpk:R.offset k p < R.offset k c:=by
   linarith [hc k,(abs_le.mp (R.offset_lipschitz k p (midpoint ℝ p q))).1]
 have hqk:R.offset k q < R.offset k c:=by
   linarith [hc k,(abs_le.mp (R.offset_lipschitz k (midpoint ℝ p q) q)).2]
 have el:=R.phase_step ha (by linarith [hc i]:R.offset i p < R.offset i c) hpk
 have er:=R.phase_step hb hqk (by linarith [hc j]:R.offset j q < R.offset j c)
 rw [R.phase_dart hpk hqk,potential,potential,delta,Int.cast_add]
 linarith
lemma offset_det (i:Fin m) (p:P2):
   R.offset i p= det2 (R.q (finRotate m i) - R.q i) (p - R.q i):=by
 rw [offset,R.side,EuclideanSpace.inner_eq_star_dotProduct]
 simp [normal,angleVector,det2,dotProduct,Fin.sum_univ_two,
   Real.cos_add_pi_div_two,Real.sin_add_pi_div_two]
 ring
lemma pythagoras (i:Fin m) (p:P2):
   R.coord i p^2+R.offset i p^2= dist p (R.q i)^2:=by
 have he:=det2_mul_det2 (R.tangent i) (p - R.q i) (R.tangent i) (p - R.q i)
 rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,tangent,norm_angleVector,
   real_inner_comm (p - R.q i) (angleVector _)] at he
 rw [R.offset_det,R.side,dist_eq_norm,coord,tangent]
 nlinarith
lemma strict_support (i:Fin m) {p:P2} (hp:∀ k,0≤ R.offset k p)
   (hl:1≤ dist p (R.q i)) (hr:1≤ dist p (R.q (finRotate m i))):
   0 < det2 (R.q (finRotate m i) - R.q i) (p - R.q i):=by
 rw [← R.offset_det]
 refine (hp i).lt_of_ne ?_
 intro h
 have hi:p∈R.cell i:=⟨hp i,by linarith,fun k => h ▸ hp k⟩
 obtain ⟨ht,ht'⟩:=R.cell_coord hi
 have he:=R.pythagoras i p
 have hc:R.coord i p=1:=by nlinarith
 have hn:=pow_le_pow_left₀ (by norm_num:(0:ℝ)≤1) hr 2
 rw [dist_eq_norm,show p - R.q (finRotate m i)=
   (p - R.q i) - (R.q (finRotate m i) - R.q i) by abel,
   norm_sub_sq_real,R.side,norm_angleVector,← dist_eq_norm] at hn
 unfold coord tangent at hc
 nlinarith
theorem pin_contact {i j:Fin m} (hu:dist (R.q j) (R.q i)=1)
   (hsep:∀ k,j≠k→1≤ dist (R.q j) (R.q k)):
   j= finRotate m i∨i= finRotate m j:=by
 by_contra! h
 have hprev:j≠(finRotate m).symm i:=by
   intro e
   exact h.2 (by rw [e,Equiv.apply_symm_apply])
 obtain ⟨k,hk,_,hc,_⟩:=R.spoke_delta i hu (hsep _ h.1) (hsep _ hprev)
   (fun l => R.support l j)
 have hne:j≠i:=by intro e; rw [e,dist_self] at hu; norm_num at hu
 have hjk:j≠k:=by rcases hk with rfl | rfl <;> assumption
 have hjk':j≠finRotate m k:=by
   rcases hk with rfl | rfl
   · exact h.1
   · rwa [Equiv.apply_symm_apply]
 have hs:=R.strict_support k (fun l => R.support l j) (hsep _ hjk) (hsep _ hjk')
 rw [← R.offset_det] at hs
 have hz:=hc.2.2 j
 rw [show R.offset j (R.q j)=0 by simp [offset]] at hz
 exact hs.not_ge hz
theorem spoke_endpoint {p:P2} {i j:Fin m} (hu:dist p (R.q i)=1)
   (hs:∀ k,1≤ dist p (R.q k)) (hj:p∈R.cell j):
   i= j∨i= finRotate m j:=by
 obtain ⟨k,hk,_,hc,_,hb⟩:=R.spoke_delta i hu (hs _) (hs _) (fun l => hj.1.trans (hj.2.2 l))
 rw [delta,Int.cast_zero,zero_add] at hb
 have he (l:Fin m):R.offset k p*tan (R.turn l/2) < 1/2:=by
   linarith [mul_le_mul_of_nonneg_right hc.2.1 (R.tan_half_turn_nonneg l),R.tan_half_turn_lt l]
 rcases R.adjacent_of_mem hc hj with h | h | h
 · rw [h]
   rcases hk with h' | h'
   · exact Or.inl h'.symm
   · exact Or.inr (by rw [h',Equiv.apply_symm_apply])
 · rcases hk with h' | h'
   · have hax:=R.right_axis hc (h ▸ hj)
     rw [← h',(R.vertex_start k).2] at hb
     linarith [(abs_le.mp hb).2,he (finRotate m k)]
   · exact Or.inl (by rw [h,h',Equiv.apply_symm_apply])
 · rcases hk with h' | h'
   · exact Or.inr (by rw [h,Equiv.apply_symm_apply,h'])
   · have hax:=R.left_axis hc (h ▸ hj)
     have e:finRotate m k= i:=by rw [h',Equiv.apply_symm_apply]
     have ht:=(R.vertex_end k).2
     rw [e] at ht
     linarith [(abs_le.mp hb).1,he k]
theorem unique_spoke {p:P2} {i j:Fin m} (hi:dist p (R.q i)=1)
   (hj:dist p (R.q j)=1) (hs:∀ k,1≤ dist p (R.q k))
   (hp:∀ k,0≤ R.offset k p)
   (htri:∀ a b,dist p (R.q a)=1→dist p (R.q b)=1→dist (R.q a) (R.q b)≠1):
   i= j:=by
 obtain ⟨k,_,_,hc,_⟩:=R.spoke_delta i hi (hs _) (hs _) hp
 rcases R.spoke_endpoint hi hs hc with h | h <;> rcases R.spoke_endpoint hj hs hc with g | g
 · exact h.trans g.symm
 · exact (htri j i hj hi (by rw [g,h,R.dist_side])).elim
 · exact (htri i j hi hj (by rw [h,g,R.dist_side])).elim
 · exact h.trans g.symm
private noncomputable def pins:Finset P2:=Finset.univ.image R.q
lemma pin_mem (i:Fin m):R.q i∈R.pins:=Finset.mem_image_of_mem _ (mem_univ i)
lemma pin_card:R.pins.card= m:=by
 rw [pins,Finset.card_image_of_injective _ R.injective_q,Finset.card_univ,Fintype.card_fin]
lemma no_backtrack (i:Fin m):R.q i≠R.q (finRotate m (finRotate m i)):=by
 intro h
 have hm:=R.size
 have he:=congrArg Fin.val (R.injective_q h)
 have hv:=finRotate_val (by omega:2≤ m)
 rw [hv,hv] at he
 by_cases h₁:i.val+1 < m
 · rw [Nat.mod_eq_of_lt h₁] at he
   by_cases h₂:i.val+1+1 < m
   · rw [Nat.mod_eq_of_lt h₂] at he
     omega
   · rw [show i.val+1+1= m by omega,Nat.mod_self] at he
     omega
 · rw [show i.val+1= m by omega,Nat.mod_self,Nat.mod_eq_of_lt (by omega:0+1 < m)] at he
   omega
lemma contact_connected {V:Finset P2} (hv:R.pins⊆V)
   (hc:GraphConnected (V \ R.pins) (contactDarts (V \ R.pins)))
   {u v:P2} (hu:u∈R.pins) (hw:v∈V \ R.pins) (hd:dist u v=1):
   GraphConnected V (contactDarts V):=by
 have hr:GraphConnected R.pins (contactDarts V):=by
   apply graphConnected_of_cyclic_darts
   exact fun i => mem_contactDarts.mpr ⟨hv (R.pin_mem _),hv (R.pin_mem _),
     by rw [dist_comm,R.dist_side]⟩
 have hi:GraphConnected (V \ R.pins) (contactDarts V):=by
   intro x hx y hy
   refine Relation.ReflTransGen.mono ?_ _ _ (hc x hx y hy)
   intro a b hab
   obtain ⟨ha,hb,e⟩:=mem_contactDarts.mp hab
   exact mem_contactDarts.mpr ⟨(mem_sdiff.mp ha).1,(mem_sdiff.mp hb).1,e⟩
 have h₁:=mem_contactDarts.mpr ⟨hv hu,(mem_sdiff.mp hw).1,hd⟩
 have h₂:=mem_contactDarts.mpr ⟨(mem_sdiff.mp hw).1,hv hu,(dist_comm _ _).trans hd⟩
 intro x hx y hy
 by_cases h:x∈R.pins
 · by_cases g:y∈R.pins
   · exact hr _ h _ g
   · exact ((hr _ h _ hu).tail h₁).trans (hi _ hw _ (mem_sdiff.mpr ⟨hy,g⟩))
 · have hx':=mem_sdiff.mpr ⟨hx,h⟩
   by_cases g:y∈R.pins
   · exact ((hi _ hx' _ hw).tail h₂).trans (hr _ hu _ g)
   · exact hi _ hx' _ (mem_sdiff.mpr ⟨hy,g⟩)

/- Contact components and their sectors -/
theorem contact_sectors {V:Finset P2} (hv:R.pins⊆V)
   (hsep:∀ p∈V,∀ q∈V,p≠q→1≤ dist p q)
   (hside:∀ p∈V,∀ k,0≤ R.offset k p)
   (hdepth:∀ p∈V,∃ k,R.offset k p≤2)
   (hc:GraphConnected (V \ R.pins) (contactDarts (V \ R.pins)))
   {u v:P2} (hu:u∈R.pins) (hw:v∈V \ R.pins) (hd:dist u v=1):
   let M:=(contactDarts_nonCrossing hsep).toCombMap
   ∃ rim:ClosedRimBalanceData M R.pins,
     (∃ d:Fin m→{z // z∈contactDarts V},
       (∀ i,(d i).1=(R.q i,R.q (finRotate m i)))∧
       rim.outer= orbitOf M.phi (d 0)∧
       (∀ a:{z // z∈contactDarts V},a.1.1∈R.pins→a.1.2∉R.pins→
         ∃ j,M.phi (M.alpha (d j))= a))∧
     (∃ (d:Fin m→{z // z∈contactDarts V}) (S:Finset (Fin m)),
       (∀ i,(d i).1=(R.q (finRotate m i),R.q i))∧
       (∀ i,i∈S↔∃ a:{z // z∈contactDarts V},a.1.1= R.q i∧a.1.2∉R.pins)∧
       (∀ i,∃ j,FirstMark S i j)∧
       (∀ i j,j∈S→(orbitOf M.phi (d i)= orbitOf M.phi (d j)↔FirstMark S i j)))∧
     (∀ F∈(orbitsOf M.phi).erase rim.outer,
       (F.filter (fun a => a∈rim.outer.image M.alpha)).Nonempty→
       (F.filter (fun a => (a.1.1∈R.pins∧a.1.2∉R.pins) ∨
         (a.1.1∉R.pins∧a.1.2∈R.pins))).card=2)∧
     ∃! F,F∈(orbitsOf M.phi).erase rim.outer∧
       (∀ p∈deepCore R.q R.normal,(∑ e∈F,dartArgument (asComplex p) e.1)= -(2*π))∧
       ∀ B∈(orbitsOf M.phi).erase rim.outer,B≠F→
         ∀ p∈deepCore R.q R.normal,(∑ e∈B,dartArgument (asComplex p) e.1)=0:=by
 intro M
 have hV:3≤ V.card:=by
   have:=Finset.card_le_card hv
   rw [R.pin_card] at this
   have:=R.size
   omega
 have hG:=contactDarts_nonCrossing hsep
 have hconn:=R.contact_connected hv hc hu hw hd
 have he:=contact_euler_input V hsep (by omega) hconn
 have hunit:∀ z∈contactDarts V,dist z.1 z.2=1:=
   fun _ hz => (Finset.mem_filter.mp hz).2
 let d (i:Fin m):{z // z∈contactDarts V}:=
   ⟨(R.q i,R.q (finRotate m i)),mem_contactDarts.mpr
     ⟨hv (R.pin_mem _),hv (R.pin_mem _),by rw [dist_comm,R.dist_side]⟩⟩
 have hs:∀ i,∀ x∈V,x≠R.q i→x≠R.q (finRotate m i)→
     0 < det2 (R.q (finRotate m i) - R.q i) (x - R.q i):=
   fun i x hx hl hr => R.strict_support i (hside x hx)
     (hsep x hx _ (hv (R.pin_mem _)) hl) (hsep x hx _ (hv (R.pin_mem _)) hr)
 have hcomplete (a:{z // z∈contactDarts V}) (ha:a.1.1∈R.pins)
     (hb:a.1.2∈R.pins):∃ j,a= d j∨a= M.alpha (d j):=by
   obtain ⟨i,_,ei⟩:=Finset.mem_image.mp ha
   obtain ⟨j,_,ej⟩:=Finset.mem_image.mp hb
   have hj:dist (R.q j) (R.q i)=1:=by rw [ei,ej,dist_comm]; exact hunit _ a.2
   rcases R.pin_contact hj (fun k h => hsep _ (hv (R.pin_mem _)) _ (hv (R.pin_mem _))
     (R.injective_q.ne h)) with g | g
   · exact ⟨i,Or.inl (Subtype.ext (Prod.ext ei.symm (ej.symm.trans (congrArg R.q g))))⟩
   · exact ⟨j,Or.inr (Subtype.ext (Prod.ext (ei.symm.trans (congrArg R.q g)) ej.symm))⟩
 have hinner:GraphConnected (V \ R.pins) ((contactDarts V).filter
     fun z => z.1∈V \ R.pins∧z.2∈V \ R.pins):=by
   intro x hx y hy
   refine Relation.ReflTransGen.mono ?_ _ _ (hc x hx y hy)
   intro a b hab
   obtain ⟨ha,hb,e⟩:=mem_contactDarts.mp hab
   exact Finset.mem_filter.mpr ⟨mem_contactDarts.mpr
     ⟨(mem_sdiff.mp ha).1,(mem_sdiff.mp hb).1,e⟩,ha,hb⟩
 obtain ⟨rim,ho,⟨S,hS⟩,hsp⟩:=closedRim_sectors_of_supporting_cycle hG (by omega) he hunit hsep
   d R.injective_q (fun _ => rfl) R.no_backtrack hs 0 hcomplete hinner
   ⟨⟨(u,v),mem_contactDarts.mpr ⟨hv hu,(mem_sdiff.mp hw).1,hd⟩⟩,hu,(mem_sdiff.mp hw).2⟩
 refine ⟨rim,⟨d,fun _ => rfl,ho,?_⟩,⟨fun i => M.alpha (d i),S,fun _ => rfl,hS⟩,hsp,?_⟩
 · obtain ⟨_,_,hlabels,_,hmarked,_⟩:=rim_spoke_labels_of_supporting_cycle hG hunit
     hsep d R.injective_q (fun _ => rfl) R.no_backtrack hs hcomplete
   intro a ha hb
   obtain ⟨j,hj,e⟩:=(hlabels a).mp ⟨ha,hb⟩
   exact ⟨j,(hmarked j hj).1.trans e.symm⟩
 rw [ho]
 obtain ⟨c,hc'⟩:=R.exists_center 0
 have hin (p:P2) (hp:p∈deepCore R.q R.normal) (i:Fin m):
     0 < det2 (R.q (finRotate m i) - R.q i) (p - R.q i):=by
   rw [← R.offset_det]
   exact lt_trans (by norm_num:(0:ℝ) < 5/2) (hp i)
 exact existsUnique_deepCore_orbit_of_supporting_cycle R.q R.normal R.norm_normal
   hG hV hconn hunit hdepth d (fun _ _ h => R.injective_q (congrArg (fun z => z.val.1) h))
   (fun _ => rfl) R.no_backtrack hs
   ⟨c,fun i => lt_of_lt_of_le (by norm_num:(5:ℝ)/2 < 7/2) (hc' i)⟩ hin 0
private noncomputable def spokes (C:Finset P2):Finset (P2×P2):=
 (R.pins ×ˢ C).filter fun z => dist z.1 z.2=1
lemma spoke_count {C:Finset P2}
   (hs:∀ p∈C,∀ k,1≤ dist p (R.q k))
   (hp:∀ p∈C,∀ k,0≤ R.offset k p)
   (ht:∀ p∈C,∀ a b,dist p (R.q a)=1→dist p (R.q b)=1→
     dist (R.q a) (R.q b)≠1):(R.spokes C).card≤ C.card:=by
 apply Finset.card_le_card_of_injOn Prod.snd
 · intro z hz
   exact (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).2
 rintro ⟨x,p⟩ hx ⟨y,q⟩ hy he
 change p= q at he
 subst q
 obtain ⟨hx,h₁⟩:=Finset.mem_filter.mp hx
 obtain ⟨hy,h₂⟩:=Finset.mem_filter.mp hy
 obtain ⟨hx,hp'⟩:=Finset.mem_product.mp hx
 obtain ⟨hy,_⟩:=Finset.mem_product.mp hy
 obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hx
 obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hy
 have e:=R.unique_spoke (i:=i) (j:=j) ((dist_comm _ _).trans h₁)
   ((dist_comm _ _).trans h₂) (hs p hp') (hp p hp') (ht p hp')
 rw [e]
private noncomputable def bars (C:Finset P2):Finset (P2×P2):=
 (contactDarts (R.pins∪C)).filter fun z => z.1∉R.pins∨z.2∉R.pins
lemma bars_card_le (C:Finset P2):
   (R.bars C).card≤(contactDarts C).card+2*(R.spokes C).card:=by
 have hsub:R.bars C⊆contactDarts C ∪
     (R.spokes C∪(R.spokes C).image Prod.swap):=by
   rintro ⟨x,y⟩ h
   obtain ⟨h,hout⟩:=Finset.mem_filter.mp h
   obtain ⟨hx,hy,hd⟩:=mem_contactDarts.mp h
   change x∉R.pins∨y∉R.pins at hout
   rcases Finset.mem_union.mp hx with hx | hx <;>
     rcases Finset.mem_union.mp hy with hy | hy
   · exact (hout.elim (fun h => h hx) (fun h => h hy)).elim
   · exact Finset.mem_union_right _ (Finset.mem_union_left _
       (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hd⟩))
   · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr
       ⟨(y,x),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy,hx⟩,
         (dist_comm _ _).trans hd⟩,rfl⟩))
   · exact Finset.mem_union_left _ (mem_contactDarts.mpr ⟨hx,hy,hd⟩)
 apply (Finset.card_le_card hsub).trans
 apply (Finset.card_union_le _ _).trans
 rw [two_mul]
 exact add_le_add le_rfl ((Finset.card_union_le _ _).trans
   (add_le_add le_rfl Finset.card_image_le))
theorem four_spokes_bound (C:Finset P2)
   (hsep:∀ p∈C,∀ q∈C,p≠q→1≤ dist p q)
   (hc:GraphConnected C (contactDarts C))
   (htri:¬ ∃ p∈C,∃ q∈C,∃ r∈C,
     dist p q=1∧dist q r=1∧dist p r=1)
   (hs:∀ p∈C,∀ k,1≤ dist p (R.q k))
   (hp:∀ p∈C,∀ k,0≤ R.offset k p)
   (ht:∀ p∈C,∀ a b,dist p (R.q a)=1→dist p (R.q b)=1→
     dist (R.q a) (R.q b)≠1)
   (hf:(R.spokes C).card≤4):(R.bars C).card≤4*C.card:=by
 have hb:=R.bars_card_le C
 by_cases h:3≤ C.card
 · have:=internal_darts_bound C h hsep hc htri
   omega
 have hsub:contactDarts C⊆C.offDiag:=by
   rintro ⟨x,y⟩ hxy
   obtain ⟨hx,hy,e⟩:=mem_contactDarts.mp hxy
   exact Finset.mem_offDiag.mpr ⟨hx,hy,fun g => by change x= y at g; rw [g,dist_self] at e; norm_num at e⟩
 have hcard:=Finset.card_le_card hsub
 rw [Finset.offDiag_card] at hcard
 have hsp:=R.spoke_count hs hp ht
 have hsq:C.card*C.card≤2*C.card:=Nat.mul_le_mul_right _ (by omega)
 omega
private noncomputable def chart (p:P2):Fin m:=
 Classical.choose (Finset.exists_min_image Finset.univ
   (fun k => R.offset k p) Finset.univ_nonempty)
lemma chart_min (p:P2) (i:Fin m):R.offset (R.chart p) p≤ R.offset i p:=
 (Classical.choose_spec (Finset.exists_min_image Finset.univ
   (fun k => R.offset k p) Finset.univ_nonempty)).2 i (mem_univ i)
lemma chart_mem {p:P2} {i:Fin m} (hp:p∈R.cell i):p∈R.cell (R.chart p):=
 ⟨hp.1.trans (hp.2.2 _),(R.chart_min p i).trans hp.2.1,R.chart_min p⟩
private noncomputable def weight (c p q:P2):ℝ:=
 (dartArgument (asComplex c) (p,q) - R.potential c (R.chart q) q +
   R.potential c (R.chart p) p)/(2*π/m)
lemma weight_eq {c p q:P2} {i j:Fin m} {d:ℤ}
   (hc:∀ k,7/2≤ R.offset k c)
   (hp:R.offset i p≤2) (hq:R.offset j q≤2) (hd:dist p q≤1)
   (hl:R.Lift i j d p q)
   (hi:R.potential c (R.chart p) p= R.potential c i p)
   (hj:R.potential c (R.chart q) q= R.potential c j q):
   R.weight c p q= R.delta i j d p q:=by
 have hm:=NeZero.pos m
 rw [weight,R.dart_of_lift hc hp hq hd hl,hi,hj,div_eq_iff (by positivity)]
 ring
lemma weight_reverse {c p q:P2} (hc:∀ k,7/2≤ R.offset k c)
   (hp:R.offset (R.chart p) p≤2) (hd:dist p q≤1):
   R.weight c q p= -R.weight c p q:=by
 have h₁:R.offset (R.chart p) p < R.offset (R.chart p) c:=by linarith [hc (R.chart p)]
 have h₂:R.offset (R.chart p) q < R.offset (R.chart p) c:=by
   linarith [hc (R.chart p),(abs_le.mp (R.offset_lipschitz (R.chart p) p q)).2]
 rw [weight,weight,R.phase_dart h₁ h₂,R.phase_dart h₂ h₁]
 ring
lemma pin_potential {c:P2} (hc:∀ k,7/2≤ R.offset k c) (i:Fin m)
   {j:Fin m} (hj:R.q i∈R.cell j):
   R.potential c j (R.q i)= R.potential c i (R.q i):=by
 have hi:=(R.vertex_start i).1
 have hz:R.offset i (R.q i)=0:=by simp [offset]
 have hz':=le_antisymm (hj.2.2 i) (hi.2.2 j)
 rcases R.adjacent_of_mem hi hj with h | h | h
 · rw [h]
 · have he:=R.right_axis hi (h ▸ hj)
   rw [hz,(R.vertex_start i).2] at he
   norm_num at he
 · have e:finRotate m j= i:=by rw [h,Equiv.apply_symm_apply]
   have ht:=(R.vertex_end j).2
   rw [e] at ht
   have hs:=R.phase_step (i:=j) (j:=i) (d:=1) (Or.inr (Or.inl ⟨e.symm,rfl⟩))
     (show R.offset j (R.q i) < R.offset j c by linarith [hc j])
     (show R.offset i (R.q i) < R.offset i c by linarith [hc i])
   rw [potential,potential,ht,(R.vertex_start i).2]
   rw [Int.cast_one] at hs
   linarith
lemma weight_rim {c:P2} (hc:∀ k,7/2≤ R.offset k c) (i:Fin m):
   R.weight c (R.q i) (R.q (finRotate m i))=1:=by
 have hs:=(R.vertex_start i).1
 have he:=(R.vertex_end i).1
 have hz:R.offset i (R.q (finRotate m i))≤2:=by
   have:=he.2.2 (finRotate m i)
   have hzero:R.offset (finRotate m i) (R.q (finRotate m i))=0:=by simp [offset]
   linarith
 exact (R.weight_eq hc (by simp [offset]) hz
   (by rw [dist_comm,R.dist_side]) (R.rim_delta i).1
   (R.pin_potential hc i (R.chart_mem hs))
   ((R.pin_potential hc _ (R.chart_mem he)).trans (R.pin_potential hc _ he).symm)).trans
   (R.rim_delta i).2
lemma weight_spoke {c p:P2} (hc:∀ k,7/2≤ R.offset k c) (i:Fin m)
   (hu:dist p (R.q i)=1) (hs:∀ k,1≤ dist p (R.q k))
   (hp:∀ k,0≤ R.offset k p):
   |R.weight c (R.q i) p|≤1/2:=by
 obtain ⟨l,_,_,hl,_⟩:=R.spoke_delta i hu (hs _) (hs _) hp
 let k:=R.chart p
 have hk:p∈R.cell k:=R.chart_mem hl
 have hend:=R.spoke_endpoint hu hs hk
 have hi:R.q i∈R.cell k:=by
   rcases hend with h | h
   · rw [h]; exact (R.vertex_start k).1
   · rw [h]; exact (R.vertex_end k).1
 have hz:R.offset k (R.q i)≤0:=by
   simpa [offset] using hi.2.2 i
 have hh:R.offset k p≤2:=by
   linarith [(abs_le.mp (R.offset_lipschitz k p (R.q i))).1]
 rw [R.weight_eq hc (hz.trans (by norm_num)) hh (by rw [dist_comm,hu])
   (R.same_cell_lift hi hk) ((R.pin_potential hc _ (R.chart_mem hi)).trans
     (R.pin_potential hc _ hi).symm) rfl,delta,Int.cast_zero,zero_add]
 obtain ⟨ht,ht'⟩:=R.cell_coord hk
 rcases hend with h | h
 · rw [h,(R.vertex_start k).2,sub_zero,abs_of_nonneg ht]
   rw [h] at hu
   have hproj:=half_projection hu (hs _) (R.dist_side k)
   rw [R.side] at hproj
   exact hproj
 · rw [h,(R.vertex_end k).2,abs_of_nonpos (sub_nonpos.mpr ht')]
   rw [h] at hu
   have hproj:=half_projection hu (hs k) ((dist_comm _ _).trans (R.dist_side k))
   rw [← neg_sub (R.q (finRotate m k)) (R.q k),R.side,inner_neg_right,
     show p - R.q (finRotate m k)=(p - R.q k) - R.tangent k by
       rw [show R.tangent k= R.q (finRotate m k) - R.q k from (R.side k).symm]; abel,
     inner_sub_left,tangent,inner_angleVector,sub_self,Real.cos_zero] at hproj
   exact hproj
lemma weight_bar {c p q:P2} {ε:ℝ} (hc:∀ k,7/2≤ R.offset k c)
   (hp:p∈R.cell (R.chart p)) (hq:q∈R.cell (R.chart q))
   (h₁:R.offset (R.chart p) p≤2) (h₂:R.offset (R.chart q) q≤2)
   (hd:dist p q=1) (hε:∀ k,R.turn k≤ε):
   |R.weight c p q|≤1+501/100*ε∧
   ∀ t:ℝ,(∀ k,tan (R.turn k/2) < t)→
     (∀ k,∀ x∈segment ℝ p q,x∈R.cell k→t≤ ⟪q - p,R.tangent k⟫_ℝ)→
     t≤ R.weight c p q:=by
 obtain ⟨⟨d,h⟩,hb⟩:=R.unit_bar hp hq h₁ h₂ hd hε
 rw [R.weight_eq hc h₁ h₂ hd.le h rfl rfl]
 refine ⟨hb d h,fun t ht hproj => ?_⟩
 have he:=R.lift_lower hp hq h (by linarith) ht
   (fun k x hx hk => by rw [hd,mul_one]; exact hproj k x hx hk)
 rwa [hd,mul_one] at he
theorem orbit_weight {V:Finset P2} {E:Finset (P2×P2)} (M:CombMap V E)
   {F:Finset {z // z∈E}} (hF:F∈orbitsOf M.phi) (c:P2):
   (∑ e∈F,R.weight c e.1.1 e.1.2)=
     (∑ e∈F,dartArgument (asComplex c) e.1)/(2*π/m):=by
 let f (a:{z // z∈E}):=R.potential c (R.chart a.1.1) a.1.1
 have hmem (a:{z // z∈E}):a∈F↔M.phi a∈F:=by
   obtain ⟨b,rfl⟩:=(mem_orbitsOf_iff M.phi).mp hF
   have hs:M.phi.SameCycle a (M.phi a):=⟨1,by simp⟩
   rw [mem_orbitOf_iff,mem_orbitOf_iff]
   exact ⟨fun h => h.trans hs,fun h => h.trans hs.symm⟩
 have hsum:(∑ a∈F,R.potential c (R.chart a.1.2) a.1.2)=∑ a∈F,f a:=by
   symm
   exact Finset.sum_equiv M.phi.symm (fun a => by simpa using (hmem (M.phi.symm a)).symm)
     (fun a _ => by
       have h:=M.phi_fst (M.phi.symm a)
       rw [Equiv.apply_symm_apply] at h
       rw [← h])
 unfold weight
 rw [← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_sub_distrib,hsum]
 simp only [f,sub_add_cancel]
lemma foot_chart {p:P2} {i:Fin m}
   (hu:dist p (R.q i)=1) (hs:∀ k,1≤ dist p (R.q k))
   (hp:∀ k,0≤ R.offset k p):
   ∃ (k:Fin m) (x:ℕ),x≤1∧i= k+(x:Fin m)∧p∈R.cell k∧
     R.offset k p≤1∧|R.coord k p - (x:ℝ)|≤1/2:=by
 obtain ⟨k,hk,hi,hc,_,hb⟩:=R.spoke_delta i hu (hs _) (hs _) hp
 rw [delta,Int.cast_zero,zero_add] at hb
 have hz:R.offset k (R.q i)≤0:=by simpa [offset] using hi.2.2 i
 have hh:R.offset k p≤1:=by linarith [(abs_le.mp (R.offset_lipschitz k p (R.q i))).1]
 rcases hk with h | h
 · refine ⟨k,0,by norm_num,by simp [h],hc,hh,?_⟩
   rw [← h,(R.vertex_start k).2] at hb
   simpa using hb
 · have e:finRotate m k= i:=by rw [h,Equiv.apply_symm_apply]
   refine ⟨k,1,le_rfl,by rw [Nat.cast_one,← finRotate_apply,e],hc,hh,?_⟩
   have ht:=(R.vertex_end k).2
   rw [e] at ht
   simpa only [ht,Nat.cast_one] using hb
lemma depth_lower {p:P2} {i:Fin m} (hi:p∈R.cell i)
   (hs:∀ j,1≤ dist p (R.q j)):
   Real.sqrt 3/2≤ R.offset i p:=by
 obtain ⟨hl,hr⟩:=R.cell_coord hi
 have h:=R.pythagoras i p
 have h₁:=hs i
 have h₂:=pow_le_pow_left₀ (by norm_num:(0:ℝ)≤1) (hs (finRotate m i)) 2
 rw [dist_eq_norm,show p - R.q (finRotate m i)=
   (p - R.q i) - (R.q (finRotate m i) - R.q i) by abel,
   norm_sub_sq_real,R.side,norm_angleVector,← dist_eq_norm] at h₂
 change 1^2≤ dist p (R.q i)^2 - 2*R.coord i p+1^2 at h₂
 have hb:3/4≤ R.offset i p^2:=by
   rcases le_total (R.coord i p) (1/2) with h' | h' <;> nlinarith
 nlinarith [Real.sq_sqrt (by norm_num:(0:ℝ)≤3),hi.1]
theorem foot_edge_indices {p q:P2} {i j:Fin m} (hne:i≠j)
   (hu:dist p (R.q i)=1) (hv:dist q (R.q j)=1) (hd:dist p q=1)
   (hs:∀ k,1≤ dist p (R.q k)) (ht:∀ k,1≤ dist q (R.q k))
   (hp:∀ k,0≤ R.offset k p) (hq:∀ k,0≤ R.offset k q):
   j= i+1∨j= i+1+1∨i= j+1∨i= j+1+1:=by
 obtain ⟨k,x,hx,ei,hk,h₁,hp'⟩:=R.foot_chart hu hs hp
 obtain ⟨l,y,hy,ej,hl,h₂,hq'⟩:=R.foot_chart hv ht hq
 obtain ⟨⟨d,h⟩,hb⟩:=R.unit_bar hk hl (by linarith) (by linarith) hd R.turn_le
 have hb':=abs_le.mp (hb d h)
 unfold delta at hb'
 obtain ⟨hd₁,hd₂,he⟩:=R.lift_index h
 let z:ℤ:=d+y - x
 have hbound:-3 < z∧z < 3:=by
   have hreal:(-3:ℝ) < (d:ℝ)+y - x∧(d:ℝ)+y - x < 3:=by
     constructor <;> linarith [abs_le.mp hp',abs_le.mp hq']
   unfold z
   exact_mod_cast hreal
 have e:i+((z+3).toNat:Fin m)= j+1+1+1:=by
   have en:x+(z+3).toNat=(d+2).toNat+y+1:=by unfold z at *; omega
   rw [ei,ej,add_assoc,← Nat.cast_add,en,Nat.cast_add,Nat.cast_one,
     Nat.cast_add,← add_assoc,← add_assoc,he]
   abel
 have heq:z= -2∨z= -1∨z=0∨z=1∨z=2:=by omega
 rcases heq with heq | heq | heq | heq | heq
 · rw [heq,show ((-2:ℤ)+3).toNat=1 by rfl,Nat.cast_one] at e
   exact Or.inr (Or.inr (Or.inr (add_right_cancel e)))
 · rw [heq,show ((-1:ℤ)+3).toNat=1+1 by rfl,Nat.cast_add,Nat.cast_one,
     ← add_assoc] at e
   exact Or.inr (Or.inr (Or.inl (add_right_cancel (add_right_cancel e))))
 · rw [heq,show ((0:ℤ)+3).toNat=1+1+1 by rfl] at e
   simp only [Nat.cast_add,Nat.cast_one,← add_assoc] at e
   exact (hne (add_right_cancel (add_right_cancel (add_right_cancel e)))).elim
 · rw [heq,show ((1:ℤ)+3).toNat=1+1+1+1 by rfl] at e
   simp only [Nat.cast_add,Nat.cast_one,← add_assoc] at e
   exact Or.inl (add_right_cancel (add_right_cancel (add_right_cancel e.symm)))
 · rw [heq,show ((2:ℤ)+3).toNat=1+1+1+1+1 by rfl] at e
   simp only [Nat.cast_add,Nat.cast_one,← add_assoc] at e
   exact Or.inr (Or.inl (add_right_cancel (add_right_cancel (add_right_cancel e.symm))))
lemma chord_spoke_projection {x y ε:ℝ} (he:0≤ε) (hu:ε≤1/100)
   (hn:x^2+y^2=1)
   (hp:x*cos (ε/2) - y*sin (ε/2)≤1/2):
   x≤1/2+4342/10000*ε:=by
 by_cases hx:x≤1/2
 · linarith
 have hy:y≤867/1000:=by nlinarith
 have hs:0≤ sin (ε/2):=
   Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three])
 have hc:1 - ε/800≤ cos (ε/2):=by
   nlinarith [Real.one_sub_sq_div_two_le_cos (x:=ε/2)]
 have hc':0 < cos (ε/2):=by linarith
 apply le_of_mul_le_mul_right _ hc'
 have hb:=mul_le_mul_of_nonneg_left hc
   (by linarith:0≤1/2+4342/10000*ε)
 nlinarith [mul_le_mul_of_nonneg_right hy hs,Real.sin_le (by linarith:0≤ε/2)]
lemma chord_height_lower {x y:ℝ} (hx:0≤ x) (hu:x≤505/1000)
   (hy:0≤ y) (hn:x^2+y^2=1):863/1000≤ y:=by nlinarith
theorem pentagon_projection {x y x' y' ε:ℝ} (he:0≤ε) (hu:ε≤1/100)
   (hn:x^2+y^2=1) (hn':x'^2+y'^2=1)
   (hy:0≤ y) (hy':0≤ y')
   (hp:x*cos (ε/2) - y*sin (ε/2)≤1/2)
   (hq:x'*cos (ε/2) - y'*sin (ε/2)≤1/2)
   (hunit:(2*cos (ε/2) - x - x')^2+(y' - y)^2=1):
   cos (51/100*ε)≤2*cos (ε/2) - x - x':=by
 have hx:=chord_spoke_projection he hu hn hp
 have hx':=chord_spoke_projection he hu hn' hq
 have hc:1 - ε/800≤ cos (ε/2):=by
   nlinarith [Real.one_sub_sq_div_two_le_cos (x:=ε/2)]
 have hlong:2*cos (ε/2) - x - x'≤1:=by nlinarith [sq_nonneg (y'-y)]
 have hd:|x - x'|≤871/1000*ε:=abs_le.mpr ⟨by linarith,by linarith⟩
 have h₁:=chord_height_lower (by linarith:0≤ x) (by linarith) hy hn
 have h₂:=chord_height_lower (by linarith:0≤ x') (by linarith) hy' hn'
 have hsum:x+x'≤585/1000*(y+y'):=by linarith
 have hdiff:|y' - y|≤585/1000* |x - x'|:=by
   apply le_of_mul_le_mul_right _ (by linarith:0 < y+y')
   have hmul:|y' - y| * (y+y')=|x - x'| * (x+x'):=by
     conv => lhs; rhs; rw [← abs_of_nonneg (by linarith:0≤ y+y')]
     conv => rhs; rhs; rw [← abs_of_nonneg (by linarith:0≤ x+x')]
     rw [← abs_mul,← abs_mul,show (y'-y)*(y+y')=(x-x')*(x+x') by nlinarith]
   rw [hmul]
   linarith [mul_le_mul_of_nonneg_left hsum (abs_nonneg (x-x'))]
 have hsin:|y' - y|≤ sin (51/100*ε):=by
   have hcub:(51/100*ε)^3≤1/10000*ε:=by
     have hh:(51/100*ε)^2≤1/10000:=by nlinarith
     rw [pow_succ]
     linarith [mul_le_mul_of_nonneg_right hh he]
   linarith [Real.sin_ge_sub_cube (by linarith:0≤51/100*ε)]
 have hsq:=pow_le_pow_left₀ (abs_nonneg _) hsin 2
 rw [sq_abs] at hsq
 apply le_of_sq_le_sq _ (by linarith)
 linarith [Real.sin_sq_add_cos_sq (51/100*ε)]
lemma frame_sq (a:ℝ) (v:P2):
   ⟪v,angleVector a⟫_ℝ^2+⟪v,angleVector (a+π/2)⟫_ℝ^2=‖v‖^2:=by
 have h:=Real.sin_sq_add_cos_sq a
 simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_two,
   EuclideanSpace.norm_sq_eq,angleVector,Real.cos_add_pi_div_two,Real.sin_add_pi_div_two,
   Real.norm_eq_abs]
 ring_nf
 nlinarith [congrArg (fun t:ℝ => t*(v 0)^2) h,congrArg (fun t:ℝ => t*(v 1)^2) h]
lemma frame_projection (a t:ℝ) (v:P2):
   ⟪v,angleVector (a+t)⟫_ℝ=
     ⟪v,angleVector a⟫_ℝ * cos t+⟪v,angleVector (a+π/2)⟫_ℝ * sin t:=by
 simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_two,
   angleVector,Real.cos_add,Real.sin_add]
 ring
lemma frame_height (a t:ℝ) (v:P2) (hv:‖v‖=1)
   (ht:|t|≤1/100) (hh:4/5≤ ⟪v,angleVector (a+t+π/2)⟫_ℝ):
   0≤ ⟪v,angleVector (a+π/2)⟫_ℝ:=by
 rw [angleVector_normal_rotate,inner_sub_right,real_inner_smul_right,
   real_inner_smul_right] at hh
 have hb:=abs_real_inner_le_norm v (angleVector a)
 rw [hv,norm_angleVector,one_mul] at hb
 have hs:|sin t|≤1/100:=Real.abs_sin_le_abs.trans ht
 have hc:0≤ cos t:=Real.cos_nonneg_of_mem_Icc
   ⟨by linarith [abs_le.mp ht,Real.pi_gt_three],by linarith [abs_le.mp ht,Real.pi_gt_three]⟩
 have hl:=(abs_le.mp (abs_mul (sin t) ⟪v,angleVector a⟫_ℝ ▸
   (show |sin t| * |⟪v,angleVector a⟫_ℝ|≤1/100 by
     simpa using mul_le_mul hs hb (abs_nonneg _) (by norm_num)):
     |sin t*⟪v,angleVector a⟫_ℝ|≤1/100)).1
 by_contra! h
 linarith [mul_nonpos_of_nonneg_of_nonpos hc h.le]
lemma foot_offset {p:P2} (hs:∀ k,1≤ dist p (R.q k))
   (hp:∀ k,0≤ R.offset k p) (j:Fin m):4/5≤ R.offset j p:=by
 by_cases h:R.offset j p≤4
 · obtain ⟨k,hk⟩:=(R.exists_cell_iff p).mpr ⟨hp,j,h⟩
   have:=(R.depth_lower hk hs).trans (hk.2.2 j)
   nlinarith [Real.sq_sqrt (by norm_num:(0:ℝ)≤3),Real.sqrt_nonneg 3]
 · linarith
lemma pentagon_in_frame (a ε:ℝ) (u v w:P2) (he:0≤ε) (hu:ε≤1/100)
   (hu₁:‖u‖=1) (hv₁:‖v‖=1) (hw₁:‖w‖=1)
   (h₁:⟪u,angleVector (a+-(ε/2))⟫_ℝ≤1/2)
   (h₂:-⟪v,angleVector (a+ε/2)⟫_ℝ≤1/2)
   (h₃:4/5≤ ⟪u,angleVector (a+-(ε/2)+π/2)⟫_ℝ)
   (h₄:4/5≤ ⟪v,angleVector (a+ε/2+π/2)⟫_ℝ)
   (hw:w= angleVector (a+-(ε/2))+angleVector (a+ε/2)+v - u):
   cos (51/100*ε)≤ ⟪w,angleVector a⟫_ℝ:=by
 let X (z:P2):=⟪z,angleVector a⟫_ℝ
 let Y (z:P2):=⟪z,angleVector (a+π/2)⟫_ℝ
 have hx:X w=2*cos (ε/2) - X u - (-X v):=by
   unfold X
   rw [hw,inner_sub_left,inner_add_left,inner_add_left,inner_angleVector,
     inner_angleVector,add_sub_cancel_left,add_sub_cancel_left,Real.cos_neg]
   ring
 have hy:Y w= Y v - Y u:=by
   unfold Y
   rw [hw,inner_sub_left,inner_add_left,inner_add_left,inner_angleVector,
     inner_angleVector,add_sub_add_left_eq_sub,add_sub_add_left_eq_sub,
     Real.cos_sub_pi_div_two,Real.cos_sub_pi_div_two,Real.sin_neg]
   ring
 have hsq (z:P2) (hz:‖z‖=1):X z^2+Y z^2=1:=by
   rw [show X z^2+Y z^2=‖z‖^2 from frame_sq a z,hz,one_pow]
 have hw':=hsq w hw₁
 rw [hx,hy] at hw'
 rw [frame_projection,Real.cos_neg,Real.sin_neg] at h₁
 rw [frame_projection] at h₂
 change cos _≤ X w
 rw [hx]
 exact pentagon_projection he hu (hsq u hu₁) (by rw [neg_sq]; exact hsq v hv₁)
   (frame_height a _ u hu₁ (abs_le.mpr ⟨by linarith,by linarith⟩) h₃)
   (frame_height a _ v hv₁ (abs_le.mpr ⟨by linarith,by linarith⟩) h₄)
   (by unfold X; linarith) (by unfold X; linarith) hw'
lemma next_frame (i:Fin m):
   R.tangent (finRotate m i)= angleVector ((R.angle i).toReal+R.turn (finRotate m i))∧
   R.normal (finRotate m i)= angleVector ((R.angle i).toReal+R.turn (finRotate m i)+π/2):=by
 constructor <;> apply angleVector_of_angle_eq <;>
   simp only [Real.Angle.coe_add,Real.Angle.coe_toReal,R.next_angle]
theorem pentagon_alignment (i:Fin m) {p q:P2}
   (hu:dist p (R.q i)=1) (hv:dist q (R.q (finRotate m (finRotate m i)))=1)
   (hd:dist p q=1) (hs:∀ k,1≤ dist p (R.q k)) (ht:∀ k,1≤ dist q (R.q k))
   (hp:∀ k,0≤ R.offset k p) (hq:∀ k,0≤ R.offset k q):
   let ε:=R.turn (finRotate m i)
   cos (51/100*ε)≤ ⟪q - p,angleVector ((R.angle i).toReal+ε/2)⟫_ℝ:=by
 intro ε
 let j:=finRotate m i
 let k:=finRotate m j
 let a:=(R.angle i).toReal+ε/2
 have e₁:a+-(ε/2)=(R.angle i).toReal:=by unfold a; ring
 have e₂:a+ε/2=(R.angle i).toReal+R.turn j:=by unfold a ε j; ring
 have h₁:=half_projection hu (hs _) (R.dist_side i)
 have h₂:=half_projection hv (ht j) ((dist_comm _ _).trans (R.dist_side j))
 rw [R.side] at h₁
 rw [← neg_sub (R.q k) (R.q j),inner_neg_right] at h₂
 have he:R.q k - R.q j= R.tangent j:=R.side j
 have he':R.tangent j= angleVector ((R.angle i).toReal+R.turn j):=(R.next_frame i).1
 have hn:R.normal j= angleVector ((R.angle i).toReal+R.turn j+π/2):=(R.next_frame i).2
 apply pentagon_in_frame a ε (p - R.q i) (q - R.q k) (q - p)
   (R.turn_pos j).le (R.turn_le j) (by rwa [← dist_eq_norm])
   (by rwa [← dist_eq_norm]) (by rwa [← dist_eq_norm,dist_comm])
 · rw [e₁]; exact h₁
 · rw [e₂,← he',← he]; exact h₂
 · rw [e₁]; exact R.foot_offset hs hp i
 · rw [e₂,← hn,show q - R.q k=(q - R.q j) - R.tangent j by rw [← he]; abel,
     inner_sub_left,show ⟪R.tangent j,R.normal j⟫_ℝ=0 by
       rw [tangent,normal,inner_angleVector,show (R.angle j).toReal -
         ((R.angle j).toReal+π/2)= -(π/2) by ring,Real.cos_neg,Real.cos_pi_div_two],
     sub_zero]
   exact R.foot_offset ht hq j
 · rw [e₁,e₂,← he',← he,← R.side]
   unfold j k
   abel
lemma rhombus_scalar {x y u v:ℝ} (h₁:x^2+y^2=1) (h₂:u^2+v^2=1)
   (hy:4/5≤ y) (hv:4/5≤ v) (hx:x≤1/2) (hu:-u≤1/2)
   (he:(1+u - x)^2+(v - y)^2=1):x= u:=by
 have hd:0≤ x - u:=by nlinarith [sq_nonneg (v-y)]
 have hs:|x+u|≤ y+v:=abs_le.mpr ⟨by linarith,by linarith⟩
 have eq:|v - y| * (y+v)=(x-u)* |x+u|:=by
   conv => lhs; rhs; rw [← abs_of_nonneg (by linarith:0≤ y+v)]
   conv => rhs; lhs; rw [← abs_of_nonneg hd]
   rw [← abs_mul,← abs_mul,show (v-y)*(y+v)=(x-u)*(x+u) by nlinarith]
 have hsmall:|v - y|≤ x - u:=by
   apply le_of_mul_le_mul_right _ (by linarith:0 < y+v)
   rw [eq]
   exact mul_le_mul_of_nonneg_left hs hd
 have hsq:=pow_le_pow_left₀ (abs_nonneg _) hsmall 2
 rw [sq_abs] at hsq
 have hne:x - u≠1:=by
   intro h
   have e:x+u=0:=by linarith
   rw [e,abs_zero,mul_zero] at eq
   have hz:=(mul_eq_zero.mp eq).resolve_right (by linarith)
   rw [abs_eq_zero] at hz
   nlinarith
 have hlt:x - u < 1:=lt_of_le_of_ne (by linarith) hne
 nlinarith
theorem rhombus_alignment (i:Fin m) {p q:P2}
   (hu:dist p (R.q i)=1) (hv:dist q (R.q (finRotate m i))=1)
   (hd:dist p q=1) (hs:∀ k,1≤ dist p (R.q k)) (ht:∀ k,1≤ dist q (R.q k))
   (hp:∀ k,0≤ R.offset k p) (hq:∀ k,0≤ R.offset k q):
   q - p= R.tangent i:=by
 let j:=finRotate m i
 have he:R.q j - R.q i= R.tangent i:=R.side i
 have hn:⟪R.tangent i,R.normal i⟫_ℝ=0:=by
   rw [tangent,normal,inner_angleVector,show (R.angle i).toReal -
     ((R.angle i).toReal+π/2)= -(π/2) by ring,Real.cos_neg,Real.cos_pi_div_two]
 have hh:⟪R.tangent i,R.tangent i⟫_ℝ=1:=by
   rw [tangent,inner_angleVector,sub_self,Real.cos_zero]
 have h₁:=half_projection hu (hs _) (R.dist_side i)
 have h₂:=half_projection hv (ht i) ((dist_comm _ _).trans (R.dist_side i))
 rw [← neg_sub (R.q j) (R.q i),inner_neg_right] at h₂
 have hy:4/5≤ ⟪q - R.q j,R.normal i⟫_ℝ:=by
   rw [show q - R.q j=(q - R.q i) - R.tangent i by rw [← he]; abel,
     inner_sub_left,hn,sub_zero]
   exact R.foot_offset ht hq i
 have sq (v:P2) (h:‖v‖=1):
     ⟪v,R.tangent i⟫_ℝ^2+⟪v,R.normal i⟫_ℝ^2=1:=
   (frame_sq _ _).trans (by rw [h,one_pow])
 have hw:=sq (q-p) (by rwa [← dist_eq_norm,dist_comm])
 have ew:q-p= R.tangent i+(q - R.q j) - (p - R.q i):=by rw [← he]; abel
 rw [ew,inner_sub_left,inner_add_left,hh] at hw
 conv at hw => lhs; rhs; rw [inner_sub_left,inner_add_left,hn,zero_add]
 rw [he] at h₂
 have hx:=rhombus_scalar (sq (p-R.q i) (by rwa [← dist_eq_norm]))
   (sq (q-R.q j) (by rwa [← dist_eq_norm])) (R.foot_offset hs hp i) hy
   (by rw [← he]; exact h₁) h₂ hw
 have htau:⟪q-p,R.tangent i⟫_ℝ=1:=by
   rw [ew,inner_sub_left,inner_add_left,hh,hx]; ring
 apply sub_eq_zero.mp
 apply norm_eq_zero.mp
 have hs₁:‖q - p‖=1:=by rwa [← dist_eq_norm,dist_comm]
 have hsq:=norm_sub_sq_real (q-p) (R.tangent i)
 rw [hs₁,htau,tangent,norm_angleVector] at hsq
 unfold tangent
 nlinarith
lemma rotate_projection (v:P2) {a t δ:ℝ} (hv:‖v‖=1)
   (ht:|t|≤1/100) (hδ:0≤δ) (hu:δ≤1/10)
   (h:cos δ≤ ⟪v,angleVector a⟫_ℝ):
   cos (δ+|t|)≤ ⟪v,angleVector (a+t)⟫_ℝ:=by
 have hc:0≤ cos δ:=Real.cos_nonneg_of_mem_Icc
   ⟨by linarith [Real.pi_pos],by linarith [Real.pi_gt_three]⟩
 have ht':0≤ cos t:=Real.cos_nonneg_of_mem_Icc
   ⟨by linarith [abs_le.mp ht,Real.pi_gt_three],by linarith [abs_le.mp ht,Real.pi_gt_three]⟩
 have hs:0≤ sin δ:=Real.sin_nonneg_of_nonneg_of_le_pi hδ (by linarith [Real.pi_gt_three])
 have hy:|⟪v,angleVector (a+π/2)⟫_ℝ|≤ sin δ:=by
   have hh:=frame_sq a v
   rw [hv] at hh
   apply le_of_sq_le_sq _ hs
   rw [sq_abs]
   linarith [Real.sin_sq_add_cos_sq δ,pow_le_pow_left₀ hc h 2]
 have hst:sin |t|=|sin t|:=by
   have hpos:=Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg t)
     (by linarith [Real.pi_gt_three])
   rcases le_total 0 t with e | e
   · rw [abs_of_nonneg e] at hpos ⊢
     rw [abs_of_nonneg hpos]
   · rw [abs_of_nonpos e,Real.sin_neg] at hpos ⊢
     rw [abs_of_nonpos (by linarith:sin t≤0)]
 have hb:=mul_le_mul_of_nonneg_right hy (abs_nonneg (sin t))
 rw [← abs_mul] at hb
 rw [frame_projection,Real.cos_add,Real.cos_abs,hst]
 linarith [mul_le_mul_of_nonneg_right h ht',(abs_le.mp hb).1]
lemma adjacent_projection {v:P2} {i j:Fin m} {δ ε:ℝ}
   (hv:‖v‖=1) (hδ:0≤δ) (hu:δ≤1/10)
   (ht:∀ k,R.turn k≤ε) (he:ε≤1/100)
   (h:cos δ≤ ⟪v,R.tangent i⟫_ℝ)
   (hadj:j= finRotate m i∨i= finRotate m j):
   cos (δ+ε)≤ ⟪v,R.tangent j⟫_ℝ:=by
 obtain ⟨t,ht',heq⟩:∃ t:ℝ,|t|≤ε∧
     R.tangent j= angleVector ((R.angle i).toReal+t):=by
   rcases hadj with e | e
   · rw [e]
     exact ⟨_,by rw [abs_of_pos (R.turn_pos _)]; exact ht _,(R.next_frame i).1⟩
   · refine ⟨-R.turn i,by rw [abs_neg,abs_of_pos (R.turn_pos _)]; exact ht _,?_⟩
     apply angleVector_of_angle_eq
     rw [Real.Angle.coe_toReal,Real.Angle.coe_add,Real.Angle.coe_toReal,
       Real.Angle.coe_neg,e,R.next_angle,add_neg_cancel_right]
 rw [heq]
 exact (Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
   (by linarith [Real.pi_gt_three]) (add_le_add le_rfl ht')).trans
   (rotate_projection v hv (ht'.trans he) hδ hu h)
lemma no_reverse_left {p q:P2} {i:Fin m} {c:ℝ}
   (hp:p∈R.cell i) (hq:q∈R.cell ((finRotate m).symm i))
   (hd:0 < dist p q) (hc:tan (R.turn i/2) < c)
   (h:c*dist p q≤ R.coord i q - R.coord i p):False:=by
 have hl:=(R.le_prev_offset_iff i p).mp (hp.2.2 _)
 have hr:R.coord i q≤ R.offset i q*tan (R.turn i/2):=by
   rcases (hq.2.2 i).eq_or_lt with he | he
   · have hqi:q∈R.cell i:=⟨he ▸ hq.1,he ▸ hq.2.1,fun k => he.ge.trans (hq.2.2 k)⟩
     exact (R.left_axis hqi hq).le
   · exact le_of_not_ge (fun e => he.not_ge ((R.le_prev_offset_iff i q).mpr e))
 have hb:=(abs_le.mp (R.offset_lipschitz i p q)).2
 nlinarith [mul_le_mul_of_nonneg_right hb (R.tan_half_turn_nonneg i),
   mul_lt_mul_of_pos_right hc hd]
theorem visited_projection {p q:P2} {i j:Fin m} {ε:ℝ}
   (hu:dist p (R.q i)=1) (hv:dist q (R.q (finRotate m j))=1)
   (hd:dist p q=1)
   (hs:∀ k,1≤ dist p (R.q k)) (ht:∀ k,1≤ dist q (R.q k))
   (hp:∀ k,0≤ R.offset k p) (hq:∀ k,0≤ R.offset k q)
   (he:∀ k,R.turn k≤ε) (he':ε≤1/100)
   (h₁:cos (101/100*ε)≤ ⟪q - p,R.tangent i⟫_ℝ)
   (h₂:cos (101/100*ε)≤ ⟪q - p,R.tangent j⟫_ℝ):
   ∀ k,∀ x∈segment ℝ p q,x∈R.cell k→
     cos (201/100*ε)≤ ⟪q - p,R.tangent k⟫_ℝ:=by
 let c:=cos (201/100*ε)
 have he₀:=(R.turn_pos i).trans_le (he i)
 have hn:‖q - p‖=1:=by rwa [← dist_eq_norm,dist_comm]
 have htan (l:Fin m):tan (R.turn l/2) < c:=by
   unfold c
   nlinarith [R.tan_half_turn_lt l,Real.one_sub_sq_div_two_le_cos (x:=201/100*ε)]
 have near (l k:Fin m) (h:cos (101/100*ε)≤ ⟪q - p,R.tangent l⟫_ℝ)
     (g:k= l∨k= finRotate m l∨l= finRotate m k):
     c≤ ⟪q - p,R.tangent k⟫_ℝ:=by
   unfold c
   rcases g with rfl | g
   · exact (Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
       (by linarith [Real.pi_gt_three]) (by linarith)).trans h
   · rw [show 201/100*ε=101/100*ε+ε by ring]
     exact R.adjacent_projection hn (by positivity) (by linarith) he he' h g
 have left (l:Fin m) (hl:p∈R.cell l):
     c≤ ⟪q - p,R.tangent l⟫_ℝ∧c≤ ⟪q - p,R.tangent (finRotate m l)⟫_ℝ:=by
   rcases R.spoke_endpoint hu hs hl with h | h
   · exact ⟨near i l h₁ (Or.inl h.symm),near i _ h₁ (Or.inr (Or.inl (by rw [h])))⟩
   · exact ⟨near i l h₁ (Or.inr (Or.inr h)),near i _ h₁ (Or.inl h.symm)⟩
 have right (l:Fin m) (hl:q∈R.cell l):
     c≤ ⟪q - p,R.tangent l⟫_ℝ∧c≤ ⟪q - p,R.tangent ((finRotate m).symm l)⟫_ℝ:=by
   rcases R.spoke_endpoint hv ht hl with h | h
   · subst l
     rw [Equiv.symm_apply_apply]
     exact ⟨near j _ h₂ (Or.inr (Or.inl rfl)),near j _ h₂ (Or.inl rfl)⟩
   · have e:=(finRotate m).injective h
     subst l
     exact ⟨near j _ h₂ (Or.inl rfl),near j _ h₂ (Or.inr (Or.inr (by simp)))⟩
 obtain ⟨a,_,_,_,ha,hpa,_⟩:=R.foot_chart hu hs hp
 obtain ⟨b,_,_,_,hb,hqb,_⟩:=R.foot_chart hv ht hq
 have hcover:=R.cover_segment ha hb hpa hqb (by linarith)
 intro k x hx hk
 by_cases hl:dist p x≤1/2
 · have hsub:=(convex_segment p q).segment_subset (left_mem_segment ℝ p q) hx
   obtain ⟨y,_,hya,hyk⟩:=R.short_segment ha hk (fun y hy => hcover y (hsub hy)) (by linarith)
   rcases R.adjacent_of_mem hya hyk with e | e | e
   · rw [e]; exact (left a ha).1
   · rw [e]; exact (left a ha).2
   · by_cases eq:p= x
     · exact (left k (eq.symm ▸ hk)).1
     have hproj:=(left a ha).1
     rw [← R.coord_diff] at hproj
     have hh:=(R.projection_split (i:=a) (c:=c) hx (by rwa [hd,mul_one])).1
     exact (R.no_reverse_left ha (e ▸ hk) (dist_pos.mpr eq) (htan a) hh).elim
 · have hsub:=(convex_segment p q).segment_subset hx (right_mem_segment ℝ p q)
   obtain ⟨y,_,hyb,hyk⟩:=R.short_segment hk hb (fun y hy => hcover y (hsub hy))
     (by linarith [segment_dist hx])
   rcases R.adjacent_of_mem hyk hyb with e | e | e
   · rw [e]; exact (right b hb).1
   · by_cases eq:x= q
     · exact (right k (eq ▸ hk)).1
     have hproj:=(right b hb).1
     rw [← R.coord_diff] at hproj
     have hh:=(R.projection_split (i:=b) (c:=c) hx (by rwa [hd,mul_one])).2
     exact (R.no_reverse (e ▸ hk) hb (dist_pos.mpr eq) (htan _) hh).elim
   · rw [e]; exact (right b hb).2
lemma run_ends {p q:P2} {i j:Fin m} {ε:ℝ}
   (hu:dist p (R.q i)=1) (hv:dist q (R.q (finRotate m j))=1)
   (hgap:j= i∨j= finRotate m i) (hd:dist p q=1)
   (hs:∀ k,1≤ dist p (R.q k)) (ht:∀ k,1≤ dist q (R.q k))
   (hp:∀ k,0≤ R.offset k p) (hq:∀ k,0≤ R.offset k q)
   (he:∀ k,R.turn k≤ε) (he':ε≤1/100):
   cos (101/100*ε)≤ ⟪q-p,R.tangent i⟫_ℝ∧
     cos (101/100*ε)≤ ⟪q-p,R.tangent j⟫_ℝ:=by
   have he₀:=(R.turn_pos i).trans_le (he i)
   have hn:‖q - p‖=1:=by rwa [← dist_eq_norm,dist_comm]
   rcases hgap with rfl | rfl
   · rw [R.rhombus_alignment j hu hv hd hs ht hp hq,tangent,inner_angleVector,
       sub_self,Real.cos_zero]
     exact ⟨Real.cos_le_one _,Real.cos_le_one _⟩
   · let t:=R.turn (finRotate m i)
     let a:=(R.angle i).toReal+t/2
     have h:=R.pentagon_alignment i hu hv hd hs ht hp hq
     have h₀:0 < t:=R.turn_pos _
     have h₁:t≤ε:=he _
     have hbound (b:ℝ) (hb:|b|= t/2):
         cos (101/100*ε)≤ ⟪q-p,angleVector (a+b)⟫_ℝ:=by
       apply le_trans _ (rotate_projection (a:=a) (δ:=51/100*t) _ hn
         (by linarith) (by positivity) (by linarith) h)
       exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
         (by linarith [Real.pi_gt_three]) (by linarith)
     have hl:=hbound (-(t/2)) (by rw [abs_neg,abs_of_pos (by positivity)])
     have hr:=hbound (t/2) (abs_of_pos (by positivity))
     rw [show a+-(t/2)=(R.angle i).toReal by unfold a; ring] at hl
     rw [show a+t/2=(R.angle i).toReal+t by unfold a; ring] at hr
     rw [(R.next_frame i).1]
     exact ⟨hl,hr⟩
theorem run_edge {p q c:P2} {i j:Fin m} {ε:ℝ} (hc:∀ k,7/2≤ R.offset k c)
   (hu:dist p (R.q i)=1) (hv:dist q (R.q (finRotate m j))=1)
   (hgap:j= i∨j= finRotate m i) (hd:dist p q=1)
   (hs:∀ k,1≤ dist p (R.q k)) (ht:∀ k,1≤ dist q (R.q k))
   (hp:∀ k,0≤ R.offset k p) (hq:∀ k,0≤ R.offset k q)
   (he:∀ k,R.turn k≤ε) (he':ε≤1/100):
   (∀ k,∀ x∈segment ℝ p q,x∈R.cell k→
     cos (201/100*ε)≤ ⟪q - p,R.tangent k⟫_ℝ)∧
   cos (201/100*ε)≤ R.weight c p q:=by
 have ends:=R.run_ends hu hv hgap hd hs ht hp hq he he'
 have hall:=R.visited_projection hu hv hd hs ht hp hq he he' ends.1 ends.2
 obtain ⟨a,_,_,_,ha,hpa,_⟩:=R.foot_chart hu hs hp
 obtain ⟨b,_,_,_,hb,hqb,_⟩:=R.foot_chart hv ht hq
 have hw:=R.weight_bar hc (R.chart_mem ha) (R.chart_mem hb)
   ((R.chart_min p a).trans (hpa.trans (by norm_num)))
   ((R.chart_min q b).trans (hqb.trans (by norm_num))) hd he
 refine ⟨hall,hw.2 _ (fun k => ?_) hall⟩
 nlinarith [(R.turn_pos i).trans_le (he i),R.tan_half_turn_lt k,Real.one_sub_sq_div_two_le_cos (x:=201/100*ε)]
lemma det_sq (u v:P2):
   det2 u v^2=‖u‖^2*‖v‖^2 - ⟪u,v⟫_ℝ^2:=by
 have h:=det2_mul_det2 u v u v
 rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_comm u v] at h
 nlinarith
lemma det_resolve (t e w:P2) (he:‖e‖=1):
   det2 t w= ⟪e,t⟫_ℝ * det2 e w+det2 t e*⟪w,e⟫_ℝ:=by
 have h:⟪e,e⟫_ℝ=1:=by rw [real_inner_self_eq_norm_sq,he,one_pow]
 calc
   _= ⟪e,e⟫_ℝ * det2 t w:=by rw [h,one_mul]
   _=_:=by
     rw [EuclideanSpace.inner_eq_star_dotProduct e e]
     simp [det2,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_two]
     ring
lemma normal_det (i:Fin m) (w:P2):
   ⟪w,R.normal i⟫_ℝ= det2 (R.tangent i) w:=by
 have h:=R.offset_det i (R.q i+w)
 rw [offset,add_sub_cancel_left,R.side] at h
 exact h
lemma transverse_small {t e:P2} {a:ℝ} (ht:‖t‖=1) (he:‖e‖=1)
   (ha:0≤ a) (hu:a≤1) (hp:cos a≤ ⟪e,t⟫_ℝ):
   |det2 t e|≤ a:=by
 have hc:0≤ cos a:=by nlinarith [Real.one_sub_sq_div_two_le_cos (x:=a)]
 have hs:|sin a|≤ a:=by simpa [abs_of_nonneg ha] using
   (Real.abs_sin_le_abs:|sin a|≤|a|)
 apply le_of_sq_le_sq _ ha
 rw [sq_abs,det_sq,ht,he,real_inner_comm e t]
 have h:=pow_le_pow_left₀ (abs_nonneg _) hs 2
 rw [sq_abs] at h
 linarith [pow_le_pow_left₀ hc hp 2,Real.sin_sq_add_cos_sq a]
lemma rhombus_rise {t e w:P2}
   (ht:‖t‖=1) (he:‖e‖=1) (hw:‖w‖=1)
   (hl:1≤‖w - e‖) (hr:1≤‖w+e‖)
   (hin:0≤ det2 e w) (hp:cos (201/10000)≤ ⟪e,t⟫_ℝ):
   8557/10000≤ det2 t w:=by
 have h₁:=pow_le_pow_left₀ (by norm_num:(0:ℝ)≤1) hl 2
 have h₂:=pow_le_pow_left₀ (by norm_num:(0:ℝ)≤1) hr 2
 rw [norm_sub_sq_real,hw,he] at h₁
 rw [norm_add_sq_real,hw,he] at h₂
 have hdot:|⟪w,e⟫_ℝ|≤1/2:=abs_le.mpr ⟨by linarith,by linarith⟩
 have hdet:=det_sq e w
 rw [he,hw,real_inner_comm w e] at hdet
 have h₃:866/1000≤ det2 e w:=by nlinarith
 have h₄:=mul_le_mul (transverse_small ht he (by norm_num) (by norm_num) hp)
   hdot (abs_nonneg _) (by norm_num)
 rw [← abs_mul] at h₄
 have h₅:1 - (201/10000)^2/2≤ ⟪e,t⟫_ℝ:=
   Real.one_sub_sq_div_two_le_cos.trans hp
 rw [det_resolve t e w he]
 linarith [mul_le_mul h₅ h₃ (by norm_num) (by linarith),(abs_le.mp h₄).1]
lemma unit_depth_change {p w:P2} {i j:Fin m}
   (hi:p∈R.cell i) (hj:p+w∈R.cell j)
   (hp:R.offset i p≤2) (hq:R.offset j (p+w)≤2) (hw:‖w‖=1):
   R.offset i p+det2 (R.tangent i) w - 1/50≤ R.offset j (p+w)∧
   R.offset j (p+w)≤ R.offset i p+det2 (R.tangent i) w:=by
 have hd:dist p (p+w)=1:=by rwa [dist_comm,dist_eq_norm,add_sub_cancel_left]
 have h:=R.depth_change R.turn_le hi (R.cover_segment hi hj hp hq (by linarith))
   (by linarith) hj
 rw [R.normal_det,hw] at h
 constructor <;> linarith
theorem rhombus_depth {p w e:P2} {i j:Fin m}
   (hi:p∈R.cell i) (hj:p+w∈R.cell j)
   (hp:R.offset i p≤2) (hq:R.offset j (p+w)≤2)
   (hs:∀ k,1≤ dist p (R.q k))
   (he:‖e‖=1) (hw:‖w‖=1)
   (hl:1≤‖w - e‖) (hr:1≤‖w+e‖)
   (hin:0≤ det2 e w) (hproj:cos (201/10000)≤ ⟪e,R.tangent i⟫_ℝ):
   17/10≤ R.offset j (p+w):=by
 have h:=rhombus_rise (norm_angleVector _) he hw hl hr hin hproj
 have hlow:866/1000≤ Real.sqrt 3/2:=by
   nlinarith [Real.sq_sqrt (by norm_num:(0:ℝ)≤3),Real.sqrt_nonneg 3]
 change 8557/10000≤ det2 (R.tangent i) w at h
 linarith [R.depth_lower hi hs,(R.unit_depth_change hi hj hp hq hw).1]
lemma upper_projection {t e w:P2} (ht:‖t‖=1) (he:‖e‖=1) (hw:‖w‖=1)
   (ha:cos (151/10000)≤ ⟪t,e⟫_ℝ) (hs:⟪w,e⟫_ℝ≤1/2):
   ⟪w,t⟫_ℝ≤5132/10000:=by
 by_cases h:⟪w,t⟫_ℝ≤1/2
 · linarith
 have hd:=det_sq w t
 rw [hw,ht] at hd
 have hdet:|det2 w t|≤867/1000:=by
   apply le_of_sq_le_sq _ (by norm_num)
   rw [sq_abs]
   nlinarith
 have he':=transverse_small he ht (by norm_num) (by norm_num) ha
 have hb:=mul_le_mul hdet he' (abs_nonneg _) (by norm_num)
 rw [← abs_mul] at hb
 have hprod:=det2_mul_det2 w t e t
 rw [real_inner_self_eq_norm_sq,ht,one_pow,mul_one] at hprod
 have hc:1 - (151/10000)^2/2≤ ⟪t,e⟫_ℝ:=Real.one_sub_sq_div_two_le_cos.trans ha
 by_contra! hbad
 linarith [mul_le_mul hbad.le hc (by norm_num) (by linarith),(abs_le.mp hb).1]
lemma upper_height {x y:ℝ} (hx:0≤ x) (hb:x≤5132/10000)
   (hn:x^2+y^2=1) (hy:-17/100≤ y):858/1000≤ y:=by nlinarith
lemma upper_pair {x x' y y':ℝ} (hx:x≤5132/10000) (hx':x'≤5132/10000)
   (hn:x^2+y^2=1) (hn':x'^2+y'^2=1)
   (hy:-17/100≤ y) (hy':-17/100≤ y') (hs:9997/10000≤ x+x'):
   858/1000≤ y∧858/1000≤ y'∧|y-y'|≤1599/100000:=by
 have h₁:=upper_height (by linarith) hx hn hy
 have h₂:=upper_height (by linarith) hx' hn' hy'
 refine ⟨h₁,h₂,?_⟩
 have hd:|x'-x|≤267/10000:=abs_le.mpr ⟨by linarith,by linarith⟩
 have hb:=mul_le_mul hd (by linarith:x'+x≤10264/10000)
   (by linarith) (by norm_num)
 have he:|y-y'| * (y+y')=|x'-x| * (x'+x):=by
   conv => lhs; rhs; rw [← abs_of_nonneg (by linarith:0≤ y+y')]
   conv => rhs; rhs; rw [← abs_of_nonneg (by linarith:0≤ x'+x)]
   rw [← abs_mul,← abs_mul,show (y-y')*(y+y')=(x'-x)*(x'+x) by nlinarith]
 apply le_of_mul_le_mul_right _ (by linarith:0 < y+y')
 linarith
lemma upper_branch {t w p:P2} {i j:Fin m}
   (hj:p+w∈R.cell j)
   (hp:R.offset i p≤1) (hq:∀ k,1≤ dist (p+w) (R.q k))
   (ht:‖t‖=1) (hw:‖w‖=1)
   (ha:cos (352/10000)≤ ⟪t,R.tangent i⟫_ℝ):
   -17/100≤ det2 t w:=by
 have hh:=hj.2.2 i
 have hl:=R.depth_lower hj hq
 have hs:866/1000≤ Real.sqrt 3/2:=by
   nlinarith [Real.sq_sqrt (by norm_num:(0:ℝ)≤3),Real.sqrt_nonneg 3]
 have hv:R.offset i (p+w)= R.offset i p+det2 (R.tangent i) w:=by
   rw [offset,show p+w-R.q i=(p-R.q i)+w by abel,inner_add_left,R.normal_det i w]
   rfl
 have hn:‖R.tangent i‖=1:=norm_angleVector _
 have hb:‖t - R.tangent i‖≤352/10000:=by
   apply le_of_sq_le_sq _ (by norm_num)
   rw [norm_sub_sq_real,ht,hn]
   linarith [Real.one_sub_sq_div_two_le_cos (x:=352/10000)]
 have he:=det_sq (t - R.tangent i) w
 rw [hw,show det2 (t - R.tangent i) w= det2 t w - det2 (R.tangent i) w by
   simp [det2,PiLp.sub_apply]; ring] at he
 have hd:-(352/10000)≤ det2 t w - det2 (R.tangent i) w:=by
   nlinarith [pow_le_pow_left₀ (norm_nonneg _) hb 2,sq_nonneg ⟪t - R.tangent i,w⟫_ℝ]
 linarith
lemma upper_depth {t w p:P2} {i j:Fin m}
   (hi:p∈R.cell i) (hj:p+w∈R.cell j)
   (hp:R.offset i p≤1) (hq:R.offset j (p+w)≤2)
   (hs:∀ k,1≤ dist p (R.q k)) (ht:‖t‖=1) (hw:‖w‖=1)
   (ha:cos (352/10000)≤ ⟪t,R.tangent i⟫_ℝ)
   (hx:|⟪w,t⟫_ℝ|≤5132/10000) (hy:858/1000≤ det2 t w):
   168/100≤ R.offset j (p+w):=by
 have hn:‖R.tangent i‖=1:=norm_angleVector _
 have hd:=transverse_small hn ht (by norm_num) (by norm_num) ha
 have he:=mul_le_mul hd hx (abs_nonneg _) (by norm_num)
 rw [← abs_mul] at he
 have hc:1 - (352/10000)^2/2≤ ⟪t,R.tangent i⟫_ℝ:=Real.one_sub_sq_div_two_le_cos.trans ha
 have hh:=mul_le_mul hc hy (by norm_num) (by linarith)
 have hl:=(R.unit_depth_change hi hj (by linarith) hq hw).1
 rw [det_resolve _ t w ht] at hl
 have hs':866/1000≤ Real.sqrt 3/2:=by
   nlinarith [Real.sq_sqrt (by norm_num:(0:ℝ)≤3),Real.sqrt_nonneg 3]
 linarith [(abs_le.mp he).1,R.depth_lower hi hs]
lemma top_alignment {e t:P2} (he:‖e‖=1) (ht:‖t‖=1)
   (hp:0≤ ⟪e,t⟫_ℝ) (hd:|det2 t e|≤1599/100000):
   cos (16/1000)≤ ⟪e,t⟫_ℝ:=by
 have hs:1599/100000≤ sin (16/1000):=by
   linarith [Real.sin_ge_sub_cube (by norm_num:(0:ℝ)≤16/1000)]
 have hh:=pow_le_pow_left₀ (abs_nonneg _) (hd.trans hs) 2
 rw [sq_abs,det_sq,ht,he,real_inner_comm e t] at hh
 apply le_of_sq_le_sq _ hp
 linarith [Real.sin_sq_add_cos_sq (16/1000)]
theorem pentagon_depth {p q t e f u v z:P2} {i j k l:Fin m}
   (hi:p∈R.cell i) (hj:q∈R.cell j)
   (hk:p+u∈R.cell k) (hl:q+v∈R.cell l)
   (hp:R.offset i p≤1) (hq:R.offset j q≤1)
   (hk':R.offset k (p+u)≤2) (hl':R.offset l (q+v)≤2)
   (hs:∀ a,1≤ dist p (R.q a)) (hs':∀ a,1≤ dist q (R.q a))
   (hu':∀ a,1≤ dist (p+u) (R.q a)) (hv':∀ a,1≤ dist (q+v) (R.q a))
   (ht:‖t‖=1) (he:‖e‖=1) (hf:‖f‖=1)
   (hu:‖u‖=1) (hv:‖v‖=1) (hz:‖z‖=1)
   (ha:cos (352/10000)≤ ⟪t,R.tangent i⟫_ℝ)
   (hb:cos (352/10000)≤ ⟪t,R.tangent j⟫_ℝ)
   (he':cos (151/10000)≤ ⟪t,e⟫_ℝ)
   (hf':cos (151/10000)≤ ⟪t,f⟫_ℝ)
   (hbase:q-p= e+f) (hdir:det2 t (q-p)=0)
   (htop:z=(q+v) - (p+u)) (hsep:1≤‖u-e‖) (hsep':1≤‖v+f‖):
   168/100≤ R.offset k (p+u)∧168/100≤ R.offset l (q+v)∧
     cos (16/1000)≤ ⟪z,t⟫_ℝ:=by
 have hx:⟪u,t⟫_ℝ≤5132/10000:=by
   have h:=pow_le_pow_left₀ (by norm_num:(0:ℝ)≤1) hsep 2
   rw [norm_sub_sq_real,hu,he] at h
   exact upper_projection ht he hu he' (by linarith)
 have hx':-⟪v,t⟫_ℝ≤5132/10000:=by
   have h:=pow_le_pow_left₀ (by norm_num:(0:ℝ)≤1) hsep' 2
   rw [norm_add_sq_real,hv,hf] at h
   rw [← inner_neg_left]
   exact upper_projection ht hf (by rwa [norm_neg]) hf' (by rw [inner_neg_left]; linarith)
 have hz':⟪z,t⟫_ℝ= ⟪t,e⟫_ℝ+⟪t,f⟫_ℝ+⟪v,t⟫_ℝ - ⟪u,t⟫_ℝ:=by
   rw [htop,show q+v-(p+u)=(q-p)+v-u by abel,hbase,inner_sub_left,
     inner_add_left,inner_add_left,real_inner_comm t e,real_inner_comm t f]
 have hbound:=(abs_le.mp (abs_real_inner_le_norm z t)).2
 rw [hz,ht] at hbound
 have hc:=Real.one_sub_sq_div_two_le_cos (x:=151/10000)
 have hsum:9997/10000≤ ⟪u,t⟫_ℝ+-⟪v,t⟫_ℝ:=by linarith
 have hunit (w:P2) (hw:‖w‖=1):⟪w,t⟫_ℝ^2+det2 t w ^2=1:=by
   rw [det_sq,ht,hw,real_inner_comm w t]
   ring
 obtain ⟨hy,hy',hd⟩:=upper_pair hx hx' (hunit u hu) (by rw [neg_sq]; exact hunit v hv)
   (R.upper_branch hk hp hu' ht hu ha) (R.upper_branch hl hq hv' ht hv hb) hsum
 refine ⟨R.upper_depth hi hk hp hk' hs ht hu ha (abs_le.mpr ⟨by linarith,hx⟩) hy,
   R.upper_depth hj hl hq hl' hs' ht hv hb (abs_le.mpr ⟨by linarith,by linarith⟩) hy',?_⟩
 apply top_alignment hz ht (by linarith)
 have ed:det2 t z= -(det2 t u - det2 t v):=by
   rw [htop]
   simp only [det2,PiLp.sub_apply,PiLp.add_apply] at hdir ⊢
   linarith
 rwa [ed,abs_neg]
lemma projection_trans {e t w:P2} {a b:ℝ} (he:‖e‖=1) (ht:‖t‖=1) (hw:‖w‖=1)
   (ha:0≤ a) (ha':a≤1) (hb:0≤ b) (hb':b≤1)
   (h₁:cos a≤ ⟪e,t⟫_ℝ) (h₂:cos b≤ ⟪t,w⟫_ℝ):
   cos (a+b)≤ ⟪e,w⟫_ℝ:=by
 have aux (x y:P2) (hx:‖x‖=1) (hy:‖y‖=1)
     (c:ℝ) (hc:0≤ c) (hu:c≤1) (h:cos c≤ ⟪x,y⟫_ℝ):
     0≤ cos c∧|det2 x y|≤ sin c:=by
   have hh:0≤ cos c:=by nlinarith [Real.one_sub_sq_div_two_le_cos (x:=c)]
   refine ⟨hh,le_of_sq_le_sq ?_ (Real.sin_nonneg_of_nonneg_of_le_pi hc
     (by linarith [Real.pi_gt_three]))⟩
   rw [sq_abs,det_sq,hx,hy]
   linarith [Real.sin_sq_add_cos_sq c,pow_le_pow_left₀ hh h 2]
 obtain ⟨hca,hda⟩:=aux e t he ht a ha ha' h₁
 obtain ⟨hcb,hdb⟩:=aux t w ht hw b hb hb' h₂
 have hd:=mul_le_mul hda hdb (abs_nonneg _) ((abs_nonneg _).trans hda)
 rw [← abs_mul] at hd
 have h:=det2_mul_det2 e t t w
 rw [real_inner_self_eq_norm_sq,ht,one_pow,mul_one] at h
 rw [Real.cos_add]
 linarith [(abs_le.mp hd).2,mul_le_mul h₁ h₂ hcb (hca.trans h₁)]
lemma bisect_edges {e f:P2} (he:‖e‖=1) (hf:‖f‖=1)
   (h:cos (302/10000)≤ ⟪e,f⟫_ℝ):
   ∃ t:P2,‖t‖=1∧det2 t (e+f)=0∧
     cos (151/10000)≤ ⟪t,e⟫_ℝ∧cos (151/10000)≤ ⟪t,f⟫_ℝ:=by
 have hs:=norm_add_sq_real e f
 rw [he,hf] at hs
 have hh:cos (151/10000)≤‖e+f‖/2:=by
   apply le_of_sq_le_sq _ (by positivity)
   rw [show (302:ℝ)/10000=2*(151/10000) by norm_num,Real.cos_two_mul] at h
   linarith
 have hn:0 < ‖e+f‖:=by linarith [Real.one_sub_sq_div_two_le_cos (x:=151/10000)]
 refine ⟨‖e+f‖⁻¹•(e+f),?_,?_,?_,?_⟩
 · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hn.ne']
 · simp only [det2,PiLp.smul_apply,smul_eq_mul]
   ring
 · rw [real_inner_smul_left,inner_add_left,real_inner_self_eq_norm_sq,he,
     real_inner_comm e f,inv_mul_eq_div,le_div_iff₀ hn]
   nlinarith
 · rw [real_inner_smul_left,inner_add_left,real_inner_self_eq_norm_sq,hf,
     inv_mul_eq_div,le_div_iff₀ hn]
   nlinarith
theorem base_direction {e f:P2} {i j k:Fin m}
   (he:‖e‖=1) (hf:‖f‖=1)
   (h₁:cos (101/10000)≤ ⟪e,R.tangent i⟫_ℝ)
   (h₂:cos (101/10000)≤ ⟪f,R.tangent (finRotate m i)⟫_ℝ)
   (h₃:cos (201/10000)≤ ⟪e,R.tangent j⟫_ℝ)
   (h₄:cos (201/10000)≤ ⟪f,R.tangent k⟫_ℝ):
   ∃ t:P2,‖t‖=1∧det2 t (e+f)=0∧
     cos (151/10000)≤ ⟪t,e⟫_ℝ∧cos (151/10000)≤ ⟪t,f⟫_ℝ∧
     cos (352/10000)≤ ⟪t,R.tangent j⟫_ℝ∧cos (352/10000)≤ ⟪t,R.tangent k⟫_ℝ:=by
 have hn (l:Fin m):‖R.tangent l‖=1:=norm_angleVector _
 have hx:=R.adjacent_projection he (by norm_num) (by norm_num) R.turn_le
   le_rfl h₁ (Or.inl (rfl:finRotate m i= finRotate m i))
 rw [real_inner_comm] at h₂
 have ha:=projection_trans he (hn _) hf (by norm_num) (by norm_num)
   (by norm_num) (by norm_num) hx h₂
 rw [show (101:ℝ)/10000+1/100+101/10000=302/10000 by norm_num] at ha
 obtain ⟨t,ht,hd,hl,hr⟩:=bisect_edges he hf ha
 refine ⟨t,ht,hd,hl,hr,?_,?_⟩ <;>
   rw [show (352:ℝ)/10000=151/10000+201/10000 by norm_num]
 · exact projection_trans ht he (hn j) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl h₃
 · exact projection_trans ht hf (hn k) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hr h₄
lemma angle_normal_close (a:ℝ) (i:Fin m)
   (h:cos (75/1000)≤ ⟪angleVector a,R.tangent i⟫_ℝ):
   ‖angleVector (a+π/2) - R.normal i‖≤75/1000:=by
 apply le_of_sq_le_sq _ (by norm_num)
 rw [norm_sub_sq_real,norm_angleVector,R.norm_normal,normal,inner_angleVector,
   add_sub_add_right_eq_sub]
 rw [tangent,inner_angleVector] at h
 linarith [Real.one_sub_sq_div_two_le_cos (x:=75/1000)]
lemma middle_alignment {p x:P2} {i j:Fin m} {t e:P2}
   (hi:p∈R.cell i) (hj:x∈R.cell j)
   (hp:R.offset i p≤2) (hx:R.offset j x≤5/2) (hd:dist p x≤3/2)
   (ht:‖t‖=1) (he:‖e‖=1)
   (hb:cos (352/10000)≤ ⟪t,R.tangent i⟫_ℝ)
   (ha:cos (16/1000)≤ ⟪e,t⟫_ℝ):
   cos (75/1000)≤ ⟪e,R.tangent j⟫_ℝ:=by
 have hcov:=R.cover_segment hi hj (hp.trans (by norm_num:(2:ℝ)≤5/2)) hx (by linarith)
 obtain ⟨k,_,⟨u,_,hui,huk⟩,v,_,hvk,hvj⟩:=R.two_pieces hi hj hcov (by linarith)
 have hn:=projection_trans he ht (show ‖R.tangent i‖=1 from norm_angleVector _)
   (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha hb
 have step {l r:Fin m} {y:P2} {δ:ℝ} (hl:y∈R.cell l) (hr:y∈R.cell r)
     (hδ:0≤δ) (hu:δ≤1/10) (h:cos δ≤ ⟪e,R.tangent l⟫_ℝ):
     cos (δ+1/100)≤ ⟪e,R.tangent r⟫_ℝ:=by
   rcases R.adjacent_of_mem hl hr with g | g | g
   · rw [g]
     exact (Real.cos_le_cos_of_nonneg_of_le_pi hδ (by linarith [Real.pi_gt_three])
       (by linarith)).trans h
   · exact R.adjacent_projection he hδ hu R.turn_le le_rfl h (Or.inl g)
   · exact R.adjacent_projection he hδ hu R.turn_le le_rfl h
       (Or.inr (by rw [g,Equiv.apply_symm_apply]))
 have h₁:=step hui huk (by norm_num) (by norm_num) hn
 have h₂:=step hvk hvj (by norm_num) (by norm_num) h₁
 exact (Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num)
   (by linarith [Real.pi_gt_three]) (by norm_num)).trans h₂
theorem ray_core {x:P2} {i:Fin m} {a:ℝ} (hi:x∈R.cell i)
   (hl:168/100≤ R.offset i x) (hu:R.offset i x≤5/2)
   (ha:cos (75/1000)≤ ⟪angleVector a,R.tangent i⟫_ℝ):
   x+(84/100:ℝ)•angleVector (a+π/2)∈deepCore R.q R.normal:=by
 let v:=(84/100:ℝ)•angleVector (a+π/2)
 have hn:‖v‖=84/100:=by
   unfold v
   rw [norm_smul,Real.norm_of_nonneg (by norm_num),norm_angleVector,mul_one]
 have hd:dist x (x+v)=84/100:=by rwa [dist_comm,dist_eq_norm,add_sub_cancel_left]
 have hp (k:Fin m):0≤ R.offset k (x+v):=by
   linarith [(abs_le.mp (R.offset_lipschitz k x (x+v))).1,hi.2.2 k]
 have ht:997/1000≤ ⟪angleVector (a+π/2),R.normal i⟫_ℝ:=by
   rw [normal,inner_angleVector,add_sub_add_right_eq_sub]
   rw [tangent,inner_angleVector] at ha
   linarith [Real.one_sub_sq_div_two_le_cos (x:=75/1000)]
 intro k
 change 5/2 < R.offset k (x+v)
 by_contra! h
 obtain ⟨j,hj⟩:=(R.exists_cell_iff _).mpr ⟨hp,k,by linarith⟩
 have hh:=(hj.2.2 k).trans h
 have hcov:=R.cover_segment hi hj hu hh (by linarith)
 have hdl:=(R.depth_change R.turn_le hi hcov (by linarith) hj).1
 rw [hn] at hdl
 unfold v at hdl
 rw [real_inner_smul_left] at hdl
 unfold v at hh
 linarith
lemma endpoint_height {x p:P2} {i j:Fin m} {a:ℝ} (hi:x∈R.cell i)
   (hj:p∈R.cell j) (hl:168/100≤ R.offset i x) (hu:R.offset i x≤5/2)
   (hp:R.offset j p≤2) (hd:dist x p≤184/100)
   (ha:cos (75/1000)≤ ⟪angleVector a,R.tangent i⟫_ℝ):
   ⟪p - x,angleVector (a+π/2)⟫_ℝ < 1/2:=by
 have hn:‖p-x‖≤184/100:=by rwa [← dist_eq_norm,dist_comm]
 have hcov:=R.cover_segment hi hj hu (hp.trans (by norm_num)) (by linarith)
 have he:x+(p-x)= p:=add_sub_cancel _ _
 have hdl:=(R.depth_change (v:=p-x) R.turn_le hi
   (by rw [he]; exact hcov) (by linarith) (j:=j) (by rwa [he])).1
 rw [he] at hdl
 have hc:=(abs_real_inner_le_norm (p-x) (angleVector (a+π/2) - R.normal i)).trans
   (mul_le_mul hn (R.angle_normal_close a i ha) (norm_nonneg _) (by norm_num))
 rw [inner_sub_right] at hc
 linarith [(abs_le.mp hc).2]
lemma endpoint_below {p x:P2} {a:ℝ}
   (hh:⟪p - x,angleVector (a+π/2)⟫_ℝ < 1/2)
   (hx:|⟪p-x,angleVector a⟫_ℝ|≤1)
   (hs:∀ s:ℝ,|s|=1/2→p≠x+s•angleVector a→
     1≤ dist p (x+s•angleVector a)):
   ⟪p - x,angleVector (a+π/2)⟫_ℝ≤0:=by
 by_contra! h
 obtain ⟨s,habs,hsign⟩:∃ s:ℝ,|s|=1/2∧
     |⟪p-x,angleVector a⟫_ℝ - s|≤1/2:=by
   rcases le_total 0 ⟪p-x,angleVector a⟫_ℝ with he | he
   · exact ⟨1/2,by norm_num,abs_le.mpr ⟨by linarith,by linarith [abs_le.mp hx]⟩⟩
   · exact ⟨-(1/2),by norm_num,abs_le.mpr ⟨by linarith [abs_le.mp hx],by linarith⟩⟩
 have horth:⟪angleVector a,angleVector (a+π/2)⟫_ℝ=0:=by
   rw [inner_angleVector,show a-(a+π/2)= -(π/2) by ring,Real.cos_neg,Real.cos_pi_div_two]
 have hne:p≠x+s•angleVector a:=by
   intro e
   rw [e,add_sub_cancel_left,real_inner_smul_left,horth,mul_zero] at h
   exact h.false
 have hd:=hs s habs hne
 rw [dist_eq_norm,← sub_sub] at hd
 have hf:=frame_sq a (p-x-s•angleVector a)
 rw [inner_sub_left,real_inner_smul_left,inner_angleVector,sub_self,Real.cos_zero,mul_one] at hf
 conv at hf => lhs; rhs; rw [inner_sub_left,real_inner_smul_left,horth,mul_zero,sub_zero]
 have hx':=pow_le_pow_left₀ (abs_nonneg _) hsign 2
 rw [sq_abs] at hx'
 nlinarith
theorem ray_clear {V:Finset P2} {x:P2} {i:Fin m} {a:ℝ} (hi:x∈R.cell i)
   (hl:168/100≤ R.offset i x) (hu:R.offset i x≤5/2)
   (ha:cos (75/1000)≤ ⟪angleVector a,R.tangent i⟫_ℝ)
   (hbase:∀ s:ℝ,|s|=1/2→x+s•angleVector a∈V)
   (hsep:∀ p∈V,∀ q∈V,p≠q→1≤ dist p q)
   (hdepth:∀ p∈V,∃ j,p∈R.cell j∧R.offset j p≤2)
   {t:ℝ} (ht:0 < t) (ht':t≤84/100)
   {p q:P2} (hp:p∈V) (hq:q∈V) (hd:dist p q=1):
   x+t•angleVector (a+π/2)∉segment ℝ p q:=by
 let n:=angleVector (a+π/2)
 let z:=x+t•n
 have he:z-x= t•n:=add_sub_cancel_left _ _
 have hz:dist x z= t:=by
   rw [dist_comm,dist_eq_norm,he,norm_smul,Real.norm_of_nonneg ht.le]
   simp [n,norm_angleVector]
 have hb (v:P2) (hv:v∈V) (h:dist z v≤1):⟪v-x,n⟫_ℝ≤0:=by
   obtain ⟨j,hj,hv'⟩:=hdepth v hv
   apply endpoint_below (R.endpoint_height hi hj hl hu hv'
     (by linarith [dist_triangle x z v]) ha) _ (fun s hs => hsep v hv _ (hbase s hs))
   have hc:=abs_real_inner_le_norm (v-z) (angleVector a)
   rw [norm_angleVector,mul_one,← dist_eq_norm,dist_comm] at hc
   have hn:⟪n,angleVector a⟫_ℝ=0:=by
     unfold n
     rw [inner_angleVector,add_sub_cancel_left,Real.cos_pi_div_two]
   rw [show v-x=(v-z)+(z-x) by abel,he,inner_add_left,real_inner_smul_left,hn,mul_zero,add_zero]
   exact hc.trans h
 intro h
 have hs:dist p z+dist z q= dist p q:=segment_dist h
 have h₁:=hb p hp (by rw [dist_comm]; linarith [dist_nonneg (x:=z) (y:=q)])
 have h₂:=hb q hq (by linarith [dist_nonneg (x:=p) (y:=z)])
 have hpos:0 < ⟪z-x,n⟫_ℝ:=by
   rw [he,real_inner_smul_left,real_inner_self_eq_norm_sq]
   simpa [n,norm_angleVector] using ht
 change z∈segment ℝ p q at h
 obtain ⟨u,v,hu',hv',huv,hz'⟩:=h
 rw [← hz',show u•p+v•q - x= u•(p-x)+v•(q-x) by
   rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,huv,one_smul],
   inner_add_left,real_inner_smul_left,real_inner_smul_left] at hpos
 exact hpos.not_ge (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hu' h₁)
   (mul_nonpos_of_nonneg_of_nonpos hv' h₂))
end UnitRim
lemma turns_of_one_exception {V:Finset P2} {E:Finset (P2×P2)}
   (hE:NonCrossing V E) (hv:2≤ V.card) (hc:GraphConnected V E)
   (he:2*V.card+2*orbitCount hE.toCombMap.phi= E.card+4)
   (a:{z // z∈E}):
   let M:=hE.toCombMap
   let expected (F:Finset {z // z∈E}):ℤ:=if F= orbitOf M.phi a then 1 else -1
   (∀ F∈orbitsOf M.phi,∀ B∈orbitsOf M.phi,
     M.faceTurn F≠expected F→M.faceTurn B≠expected B→F= B)→
   ∀ F∈orbitsOf M.phi,M.faceTurn F= expected F:=by
 intro M expected hu F hF
 by_contra hf
 let O:=orbitOf M.phi a
 let s:=orbitsOf M.phi
 have ho:O∈s:=(mem_orbitsOf_iff _).mpr ⟨a,rfl⟩
 have hsum:(∑ B∈s,expected B)=2 - (s.card:ℤ):=by
   rw [← Finset.sum_erase_add _ _ ho]
   have h:(∑ B∈s.erase O,expected B)=∑ _B∈s.erase O,(-1:ℤ):=
     Finset.sum_congr rfl fun _ hb => if_neg (Finset.mem_erase.mp hb).1
   rw [h,show expected O=1 from if_pos rfl,Finset.sum_const,nsmul_eq_mul]
   have:=Finset.card_erase_add_one ho
   omega
 have ht:=hE.sum_faceTurn hv hc
 change 2*(∑ B∈s,M.faceTurn B)=2*(V.card:ℤ) - E.card at ht
 change 2*V.card+2*orbitCount M.phi= E.card+4 at he
 rw [orbitCount_eq_card_orbitsOf] at he
 change 2*V.card+2*s.card= E.card+4 at he
 have heq:(∑ B∈s,M.faceTurn B)=∑ B∈s,expected B:=by omega
 have hr:(∑ B∈s.erase F,M.faceTurn B)=∑ B∈s.erase F,expected B:=by
   apply Finset.sum_congr rfl
   intro B hB
   by_contra hb
   exact (Finset.mem_erase.mp hB).1 (hu B (Finset.mem_of_mem_erase hB) F hF hb hf)
 rw [← Finset.sum_erase_add s _ hF,← Finset.sum_erase_add s expected hF,hr] at heq
 exact hf (add_left_cancel heq)
lemma retained_faceTurn {V:Finset P2} {G T:Finset (P2×P2)}
   (hG:NonCrossing V G) (hT:NonCrossing V T) (hGT:G⊆T)
   (a:{z // z∈G}):
   let M:=hT.toCombMap
   let N:=hG.toCombMap
   let lift (b:{z // z∈G}):{z // z∈T}:=⟨b.1,hGT b.2⟩
   (∀ d,M.phi.SameCycle (lift a) d→d.1∈G)→
   N.faceTurn (orbitOf N.phi a)= M.faceTurn (orbitOf M.phi (lift a)):=by
 intro M N lift hs
 have he:=phi_sameCycle_restriction_of_orbit_retained hG hT (Finset.Subset.refl V) hGT a hs
 unfold CombMap.faceTurn
 apply Finset.sum_bij (fun b _ => lift b)
 · intro b hb
   exact (mem_orbitOf_iff _).mpr ((he b).mp ((mem_orbitOf_iff _).mp hb))
 · intro b _ c _ e
   exact Subtype.ext (congrArg (fun x:{z // z∈T} => x.val) e)
 · intro d hd
   have hc:=(mem_orbitOf_iff _).mp hd
   let b:{z // z∈G}:=⟨d.1,hs d hc⟩
   exact ⟨b,(mem_orbitOf_iff _).mpr ((he b).mpr hc),rfl⟩
 · intro b hb
   have hc:M.phi.SameCycle (lift a) (lift b):=(he b).mp ((mem_orbitOf_iff _).mp hb)
   have hnext:=phi_restriction_eq_of_retained_successor hG b hT hGT
     (hs _ (hc.trans (show M.phi.SameCycle (lift b) (M.phi (lift b)) from ⟨1,by simp⟩)))
   change (N.phi b).1=(M.phi (lift b)).1 at hnext
   unfold CombMap.cornerIndex
   rw [hnext]
   rfl
theorem turns_after_deletion {V:Finset P2} {T:Finset (P2×P2)}
   (hT:NonCrossing V T) (d:{z // z∈T}) (hv:2≤ V.card)
   (he:2*V.card+2*orbitCount hT.toCombMap.phi= T.card+4)
   (hc:GraphConnected V ((T.erase d.1).erase (d.1.2,d.1.1))):
   let M:=hT.toCombMap
   let r:=M.alpha d
   let G:=(T.erase d.1).erase r.1
   let N:=(hT.erase_pair d.1).toCombMap
   let lift (b:{z // z∈G}):{z // z∈T}:=
     ⟨b.1,Finset.mem_of_mem_erase (Finset.mem_of_mem_erase b.2)⟩
   ∀ a:{z // z∈G},
   (∀ F∈orbitsOf M.phi,M.faceTurn F= if F= orbitOf M.phi (lift a) then 1 else -1)→
   ∀ F∈orbitsOf N.phi,N.faceTurn F= if F= orbitOf N.phi a then 1 else -1:=by
 intro M r G N lift a ht
 have hGT:G⊆T:=(Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
 obtain ⟨he',_,hmerge⟩:=geometric_deletion_sameCycle_iff hT d hv he hc
 apply turns_of_one_exception (hT.erase_pair d.1) hv hc he' a
 have bad (b:{z // z∈G})
     (hb:N.faceTurn (orbitOf N.phi b) ≠
       if orbitOf N.phi b= orbitOf N.phi a then 1 else -1):
     M.phi.SameCycle (lift b) d∨M.phi.SameCycle (lift b) r:=by
   by_contra! h
   have hs (x:{z // z∈T}) (hx:M.phi.SameCycle (lift b) x):x.1∈G:=by
     exact Finset.mem_erase.mpr ⟨fun e => h.2 ((Subtype.ext e:x= r) ▸ hx),
       Finset.mem_erase.mpr ⟨fun e => h.1 ((Subtype.ext e:x= d) ▸ hx),x.2⟩⟩
   have hiff:orbitOf N.phi b= orbitOf N.phi a ↔
       orbitOf M.phi (lift b)= orbitOf M.phi (lift a):=by
     exact (orbitOf_eq_iff N.phi).trans
       ((phi_sameCycle_restriction_of_orbit_retained (hT.erase_pair d.1) hT
         (Finset.Subset.refl V) hGT b hs a).trans (orbitOf_eq_iff M.phi).symm)
   apply hb
   exact (retained_faceTurn (hT.erase_pair d.1) hT hGT b hs).trans
     ((ht _ ((mem_orbitsOf_iff _).mpr ⟨lift b,rfl⟩)).trans (if_congr hiff.symm rfl rfl))
 intro F hF B hB hf hb
 obtain ⟨b,rfl⟩:=(mem_orbitsOf_iff _).mp hF
 obtain ⟨c,rfl⟩:=(mem_orbitsOf_iff _).mp hB
 apply (orbitOf_eq_iff _).mpr
 apply (hmerge b c).mpr
 rcases bad b hf with h | h <;> rcases bad c hb with g | g
 · exact Or.inl (h.trans g.symm)
 · exact Or.inr (Or.inl ⟨h,g⟩)
 · exact Or.inr (Or.inr ⟨h,g⟩)
 · exact Or.inl (h.trans g.symm)
theorem turns_after_restriction {V:Finset P2} {G T:Finset (P2×P2)}
   (hG:NonCrossing V G) (hV:2≤ V.card) (hc:GraphConnected V G)
   (a:{z // z∈G}) (hT:NonCrossing V T) (hGT:G⊆T)
   (he:2*V.card+2*orbitCount hT.toCombMap.phi= T.card+4)
   (hn:∀ F∈orbitsOf hT.toCombMap.phi,hT.toCombMap.faceTurn F=
     if F= orbitOf hT.toCombMap.phi ⟨a.1,hGT a.2⟩ then 1 else -1):
   ∀ F∈orbitsOf hG.toCombMap.phi,hG.toCombMap.faceTurn F=
     if F= orbitOf hG.toCombMap.phi a then 1 else -1:=by
 revert hT hGT he hn
 refine Finset.strongInductionOn T ?_
 intro T ih hT hGT he hn
 by_cases hTG:T⊆G
 · obtain rfl:=Finset.Subset.antisymm hTG hGT
   exact hn
 obtain ⟨z,hz,hzG⟩:=Finset.not_subset.mp hTG
 let d:{z // z∈T}:=⟨z,hz⟩
 let F:=(T.erase z).erase (z.2,z.1)
 have hrG:(z.2,z.1)∉G:=fun h => hzG (hG.symm _ h)
 have hGF:G⊆F:=by
   intro w hw
   exact Finset.mem_erase.mpr ⟨fun h => hrG (h ▸ hw),
     Finset.mem_erase.mpr ⟨fun h => hzG (h ▸ hw),hGT hw⟩⟩
 have hFT:F⊆T:=(Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
 have hss:F⊂T:=hFT.ssubset_of_ne (by
   intro h
   have hzF:z∈F:=h.symm ▸ hz
   exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hzF)).1 rfl)
 let hF:=hT.erase_pair z
 have hcF:GraphConnected V F:=fun u hu v hv =>
   Relation.ReflTransGen.mono (fun _ _ h => hGF h) u v (hc u hu v hv)
 have heF:2*V.card+2*orbitCount hF.toCombMap.phi= F.card+4:=
   (geometric_deletion_sameCycle_iff hT d hV he hcF).1
 have hnF:=turns_after_deletion hT d hV he hcF ⟨a.1,hGF a.2⟩ hn
 exact ih F hss hF hGF heF hnF
theorem turns_of_supporting_cycle {V:Finset P2} {G:Finset (P2×P2)}
   (hG:NonCrossing V G) (hV:3≤ V.card) (hc:GraphConnected V G)
   {m:ℕ} [NeZero m] (d:Fin m→{z // z∈G})
   (hnext:∀ i,(d (finRotate m i)).1.1=(d i).1.2)
   (hno:∀ i,(d i).1.1≠(d (finRotate m i)).1.2)
   (hs:∀ i,∀ x∈V,x≠(d i).1.1→x≠(d i).1.2→
     0 < det2 ((d i).1.2 - (d i).1.1) (x - (d i).1.1)) (i:Fin m):
   let M:=hG.toCombMap
   ∀ F∈orbitsOf M.phi,M.faceTurn F= if F= orbitOf M.phi (d i) then 1 else -1:=by
 obtain ⟨T,hT,hGT,hmax⟩:=hG.exists_maximal_extension
 let dT (j:Fin m):{z // z∈T}:=⟨(d j).1,hGT (d j).2⟩
 let M:=hT.toCombMap
 have hcT:GraphConnected V T:=fun u hu v hv =>
   Relation.ReflTransGen.mono (fun _ _ h => hGT h) u v (hc u hu v hv)
 have hp:=(exterior_orbit_of_supporting_cycle hT dT hnext hno hs i).2 i
 obtain ⟨O,hO,he,hpos,hfaces⟩:=maximal_drawing_clockwise_triangles hT hV hcT hmax
 have ho:O= orbitOf M.phi (dT i):=by
   obtain ⟨b,hb⟩:=(mem_orbitsOf_iff M.phi).mp hO
   have hab:=(mem_orbitOf_iff M.phi).mp (hb.symm ▸ hpos (dT i) hp)
   exact hb.symm.trans ((orbitOf_eq_iff M.phi).mpr hab)
 have hinner (F:Finset {z // z∈T}) (hf:F∈orbitsOf M.phi) (hne:F≠O):
     M.faceTurn F= -1:=by
   obtain ⟨hcard,hclock⟩:=hfaces F (Finset.mem_erase.mpr ⟨hne,hf⟩)
   have hl:=hT.faceTurn_ge_neg_one_of_card_le_three hf hcard.le
   have hneg:(∑ e∈F,M.cornerExcess e) < ∑ _e∈F,(0:ℝ):=
     Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega:0 < F.card)) hclock
   rw [Finset.sum_const_zero] at hneg
   rw [M.sum_cornerExcess hf] at hneg
   have hu:(M.faceTurn F:ℝ) < 0:=neg_of_mul_neg_right hneg (by positivity)
   have hu':M.faceTurn F < 0:=by exact_mod_cast hu
   change -1≤ M.faceTurn F at hl
   omega
 apply turns_after_restriction hG (by omega) hc (d i) hT hGT he
 apply turns_of_one_exception hT (by omega) hcT he (dT i)
 intro F hf B hb hF hB
 have heq (D:Finset {z // z∈T}) (hD:D∈orbitsOf M.phi)
     (h:M.faceTurn D≠if D= orbitOf M.phi (dT i) then 1 else -1):D= O:=by
   by_contra hn
   exact h ((hinner D hD hn).trans (if_neg (by rwa [← ho])).symm)
 exact (heq F hf hF).trans (heq B hb hB).symm
lemma crossing_band {α:Type*} (F:Finset α) (φ:Equiv.Perm α)
   (θ:α→ℝ) (k:α→ℤ) (η:ℝ)
   (hm:∀ a,a∈F↔φ a∈F) (hk:0 < ∑ a∈F,k a)
   (hs:∀ a∈F,θ (φ a) - θ a+k a*(2*π) < 2*π/3):
   ∃ a∈F,∃ t:ℝ,η < t∧t < η+2*π/3∧
     cos (θ a)= cos t∧sin (θ a)= sin t:=by
 let L:=η+2*π/3 - 2*π
 let t (a:α):=toIcoMod Real.two_pi_pos L (θ a)
 let n (a:α):=toIcoDiv Real.two_pi_pos L (θ a)
 have he (a:α):θ a= t a+(n a:ℝ)*(2*π):=by
   have h:=self_sub_toIcoMod Real.two_pi_pos L (θ a)
   rw [zsmul_eq_mul] at h
   exact (sub_eq_iff_eq_add'.mp h)
 have hsum:(∑ a∈F,n (φ a))=∑ a∈F,n a:=
   Finset.sum_equiv φ hm fun _ _ => rfl
 obtain ⟨a,ha,hpos⟩:∃ a∈F,0 < n (φ a) - n a+k a:=by
   by_contra! h
   have hle:=Finset.sum_nonpos h
   rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,hsum] at hle
   omega
 have hn:(1:ℝ)≤(n (φ a):ℝ) - n a+k a:=by
   exact_mod_cast (show 1≤ n (φ a) - n a+k a by omega)
 have ht:t a∈Set.Ico L (L+2*π):=toIcoMod_mem_Ico _ _ _
 have ht':L≤ t (φ a):=left_le_toIcoMod _ _ _
 refine ⟨a,ha,t a,?_,?_,?_,?_⟩
 · have h:=hs a ha
   rw [he (φ a),he a] at h
   unfold L at ht'
   linarith [mul_le_mul_of_nonneg_right hn Real.two_pi_pos.le]
 · have h:=ht.2
   unfold L at h
   linarith
 · rw [he a,Real.cos_add_int_mul_two_pi]
 · rw [he a,Real.sin_add_int_mul_two_pi]
lemma band_cost {η t:ℝ} (hη:0≤η) (hu:η≤π/3)
   (ht:η < t) (ht':t < η+2*π/3):
   0 < sin t∧cos t < cos η∧-1/2 - 87/100*η≤ cos t:=by
 have hp:t < π:=by linarith
 refine ⟨Real.sin_pos_of_pos_of_lt_pi (hη.trans_lt ht) hp,
   Real.cos_lt_cos_of_nonneg_of_le_pi hη hp.le ht,?_⟩
 apply le_trans _ (Real.cos_le_cos_of_nonneg_of_le_pi (hη.trans ht.le) (by linarith) ht'.le)
 rw [show 2*π/3=π - π/3 by ring,Real.cos_add,Real.cos_pi_sub,
   Real.sin_pi_sub,Real.cos_pi_div_three,Real.sin_pi_div_three]
 have hr:Real.sqrt 3≤87/50:=by nlinarith [Real.sq_sqrt (by norm_num:(0:ℝ)≤3)]
 linarith [Real.cos_le_one η,mul_le_mul_of_nonneg_right hr hη,
   mul_le_mul_of_nonneg_left (Real.sin_le hη) (Real.sqrt_nonneg 3)]
theorem closure_bound {α:Type*} [DecidableEq α] (F S:Finset α) (φ:Equiv.Perm α)
   (θ:α→ℝ) (k:α→ℤ) {η:ℝ} (hη:0≤η) (hu:η≤π/3)
   (hm:∀ a,a∈F↔φ a∈F) (hk:0 < ∑ a∈F,k a)
   (hs:∀ a∈F,θ (φ a) - θ a+k a*(2*π) < 2*π/3)
   (hz:∑ a∈F,cos (θ a)=0)
   (hS:S⊆F) (halign:∀ a∈S,cos η≤ cos (θ a)):
   S.card*cos η+1 - 174/100*η≤((F \ S).card:ℝ):=by
 obtain ⟨a,ha,t,ht,ht',hca,hsa⟩:=crossing_band F φ θ k η hm hk hs
 have hr (b:α):b∈F↔φ.symm b∈F:=by simpa using (hm (φ.symm b)).symm
 have hrk:0 < ∑ b∈F,k (φ.symm b):=by
   rwa [show (∑ b∈F,k (φ.symm b))=∑ b∈F,k b from
     Finset.sum_equiv φ.symm hr fun _ _ => rfl]
 obtain ⟨b,hb,u,hu₁,hu₂,hcb,hsb⟩:=
   crossing_band F φ.symm (fun b => -θ b) (fun b => k (φ.symm b)) η hr hrk
     (fun b h => by
       have h':=hs _ ((hr b).mp h)
       rw [Equiv.apply_symm_apply] at h'
       linarith)
 rw [Real.cos_neg] at hcb
 rw [Real.sin_neg] at hsb
 obtain ⟨hta,hta',h₁⟩:=band_cost hη hu ht ht'
 obtain ⟨htb,htb',h₂⟩:=band_cost hη hu hu₁ hu₂
 have hab:a≠b:=by intro e; rw [e] at hsa; linarith
 have ha':a∈F \ S:=Finset.mem_sdiff.mpr ⟨ha,fun h => by linarith [halign a h]⟩
 have hb':b∈F \ S:=Finset.mem_sdiff.mpr ⟨hb,fun h => by linarith [halign b h]⟩
 let U:=F \ S
 let B:=(U.erase a).erase b
 have hb'':b∈U.erase a:=Finset.mem_erase.mpr ⟨hab.symm,hb'⟩
 have hcard:(B.card:ℝ)+2= U.card:=by
   exact_mod_cast (show B.card+2= U.card by
     have:=Finset.card_erase_add_one hb''
     have h:=Finset.card_erase_add_one (s:=U) ha'
     unfold B
     omega)
 have hlo:(B.card:ℝ)*(-1)≤∑ e∈B,cos (θ e):=by
   simpa using Finset.sum_le_sum (s:=B) (fun e _ => Real.neg_one_le_cos (θ e))
 have hmark:S.card*cos η≤∑ e∈S,cos (θ e):=by
   simpa using Finset.sum_le_sum halign
 have hsplit:=Finset.sum_sdiff hS (f:=fun e => cos (θ e))
 have he:=Finset.sum_erase_add U (fun e => cos (θ e)) ha'
 have he':=Finset.sum_erase_add (U.erase a) (fun e => cos (θ e)) hb''
 unfold B U at *
 linarith
lemma unit_direction (z:P2×P2) (hz:dist z.1 z.2=1):
   angleVector (dartArg z)= z.2 - z.1:=by
 let v:=z.2 - z.1
 have hn:‖asComplex v‖=1:=by rw [norm_asComplex,← dist_eq_norm,dist_comm]; exact hz
 have hx:=Complex.norm_mul_cos_arg (asComplex v)
 have hy:=Complex.norm_mul_sin_arg (asComplex v)
 rw [hn,one_mul] at hx hy
 ext i
 fin_cases i
 · exact hx
 · exact hy
lemma corner_bounds {V:Finset P2} {E:Finset (P2×P2)} (hE:NonCrossing V E)
   (hu:∀ z∈E,dist z.1 z.2=1)
   (hs:∀ p∈V,∀ q∈V,p≠q→1≤ dist p q)
   (ht:¬ ∃ p∈V,∃ q∈V,∃ r∈V,dist p q=1∧dist q r=1∧dist p r=1)
   (a:{z // z∈E}):
   -π≤ -hE.toCombMap.cornerExcess a∧-hE.toCombMap.cornerExcess a < 2*π/3:=by
 let M:=hE.toCombMap
 let b:=M.alpha a
 let d:=M.phi a
 have he:=hE.cornerExcess_eq_gap a
 change M.cornerExcess a= dartGap b.1 d.1 - π at he
 rw [he]
 have hb:=dartGap_bounds b.1 d.1
 refine ⟨by linarith,?_⟩
 have hbase:d.1.1= b.1.1:=M.phi_fst a
 by_cases h:d.1.2= b.1.2
 · have eq:d= b:=Subtype.ext (Prod.ext hbase h)
   rw [eq,show dartGap b.1 b.1=2*π by simp [dartGap]]
   linarith [Real.pi_pos]
 obtain ⟨hp,hq,_⟩:=M.mem_V _ b.2
 have hr:=(M.mem_V _ d.2).2.1
 have hsep:1 < dist b.1.2 d.1.2:=by
   refine (hs _ hq _ hr (Ne.symm h)).lt_of_ne ?_
   intro e
   exact ht ⟨_,hp,_,hq,_,hr,hu _ b.2,e.symm,by rw [← hbase]; exact hu _ d.2⟩
 have hc:⟪d.1.2 - d.1.1,b.1.2 - b.1.1⟫_ℝ= cos (dartGap b.1 d.1):=by
   rw [← unit_direction d.1 (hu _ d.2),← unit_direction b.1 (hu _ b.2),inner_angleVector]
   unfold dartGap
   split <;> simp
 have hd:‖d.1.2 - d.1.1‖=1:=by rw [← dist_eq_norm,dist_comm]; exact hu _ d.2
 have hb':‖b.1.2 - b.1.1‖=1:=by rw [← dist_eq_norm,dist_comm]; exact hu _ b.2
 have hsq:1 < ‖(d.1.2 - d.1.1) - (b.1.2 - b.1.1)‖^2:=by
   rw [hbase,sub_sub_sub_cancel_right,← dist_eq_norm,dist_comm]
   nlinarith
 rw [norm_sub_sq_real,hd,hb',hc] at hsq
 by_contra! hbad
 have hcos:=Real.cos_le_cos_of_nonneg_of_le_pi hb.1.le
   (by linarith [Real.pi_pos]:π/3≤π) (by linarith)
 rw [Real.cos_pi_div_three] at hcos
 linarith

/- Closure on clockwise bounded faces -/
theorem closure_on_face {V:Finset P2} {E:Finset (P2×P2)} (hE:NonCrossing V E)
   (hu:∀ z∈E,dist z.1 z.2=1)
   (hs:∀ p∈V,∀ q∈V,p≠q→1≤ dist p q)
   (ht:¬ ∃ p∈V,∃ q∈V,∃ r∈V,dist p q=1∧dist q r=1∧dist p r=1)
   {F S:Finset {z // z∈E}} (hf:F∈orbitsOf hE.toCombMap.phi)
   (hturn:hE.toCombMap.faceTurn F= -1)
   {η:ℝ} (hη:0≤η) (hmax:η≤π/3) (τ:ℝ) (hS:S⊆F)
   (halign:∀ a∈S,cos η≤ ⟪a.1.2 - a.1.1,angleVector τ⟫_ℝ):
   S.card*cos η+1 - 174/100*η≤((F \ S).card:ℝ):=by
 let M:=hE.toCombMap
 have hm (a:{z // z∈E}):a∈F↔M.phi a∈F:=by
   obtain ⟨d,rfl⟩:=(mem_orbitsOf_iff M.phi).mp hf
   have h:M.phi.SameCycle a (M.phi a):=⟨1,by simp⟩
   rw [mem_orbitOf_iff,mem_orbitOf_iff]
   exact ⟨fun g => g.trans h,fun g => g.trans h.symm⟩
 have hproj (a:{z // z∈E}):
     cos (τ - dartArg a.1)= ⟪a.1.2 - a.1.1,angleVector τ⟫_ℝ:=by
   rw [← inner_angleVector,unit_direction a.1 (hu _ a.2),real_inner_comm]
 apply closure_bound F S M.phi (fun a => τ - dartArg a.1)
   (fun a => -M.cornerIndex a) hη hmax hm _ _ _ hS
 · intro a ha
   rw [hproj]
   exact halign a ha
 · rw [Finset.sum_neg_distrib]
   change 0 < -M.faceTurn F
   rw [show M.faceTurn F= -1 from hturn]
   norm_num
 · intro a _
   have h:=(corner_bounds hE hu hs ht a).2
   change -M.cornerExcess a < _ at h
   rw [CombMap.cornerExcess] at h
   rw [Int.cast_neg]
   linarith
 · have he:(∑ a∈F,⟪a.1.2,angleVector τ⟫_ℝ)=∑ a∈F,⟪a.1.1,angleVector τ⟫_ℝ:=
     Finset.sum_equiv M.phi hm (fun a _ => by rw [M.phi_fst])
   simp_rw [hproj,inner_sub_left]
   rw [Finset.sum_sub_distrib,he,sub_self]
lemma negative_dart_of_det {u v p:P2} (h:det2 (v-u) (p-u) < 0):
   dartArgument (asComplex p) (u,v) < 0:=by
 rw [← sideDet_asComplex] at h
 have hn:asComplex u≠asComplex p:=by
   intro he
   simp [he,sideDet] at h
 change edgeArgument (asComplex u) (asComplex v) (asComplex p) < 0
 rw [edgeArgument,Complex.arg_neg_iff,dartRatio_im]
 exact div_neg_of_neg_of_pos h (Complex.normSq_pos.mpr (sub_ne_zero.mpr hn))
lemma det_zero_on_segment {u v p:P2} (h:p∈segment ℝ u v):det2 (v-u) (p-u)=0:=by
 obtain ⟨a,b,_,_,hab,rfl⟩:=h
 rw [show a•u+b•v - u= b•(v-u) by
   conv => lhs; rhs; rw [← one_smul ℝ u,← hab,add_smul]
   rw [smul_sub]; abel]
 simp only [det2,PiLp.smul_apply,smul_eq_mul]
 ring
open Filter in
open scoped Topology in
lemma eventually_clear {V:Finset P2} {T:Finset (P2×P2)} (hT:NonCrossing V T)
   {u v:P2} (h:(u,v)∈T) (z:ℝ→P2) (hz:Continuous z)
   (hx:z 0∈openSegment ℝ u v)
   (hr:∀ t:ℝ,0 < t→det2 (v-u) (z t-u) < 0):
   ∀ᶠ t in 𝓝[>] (0:ℝ),∀ e∈T,z t∉segment ℝ e.1 e.2:=by
 have hz':Tendsto z (𝓝[>] (0:ℝ)) (𝓝 (z 0)):=(hz.tendsto 0).mono_left nhdsWithin_le_nhds
 have hav:∀ᶠ t in 𝓝[>] (0:ℝ),z t∉segment ℝ u v:=by
   filter_upwards [self_mem_nhdsWithin] with t ht he
   exact (hr t ht).ne (det_zero_on_segment he)
 apply (eventually_all_finset T).mpr
 intro e he
 by_cases h₁:e=(u,v)
 · subst e; exact hav
 by_cases h₂:e=(v,u)
 · subst e; simpa only [segment_symm ℝ v u] using hav
 have hne:z 0∉segment ℝ e.1 e.2:=by
   intro hs
   obtain ⟨ha,hb,_⟩:=hT.mem_V _ he
   have hl:e.1≠z 0:=fun g => hT.vertex_clear _ h _ ha (g.symm ▸ hx)
   have hr':e.2≠z 0:=fun g => hT.vertex_clear _ h _ hb (g.symm ▸ hx)
   exact Set.disjoint_left.mp (hT.edge_clear _ h _ he h₁ h₂) hx
     (mem_openSegment_of_ne_left_right hl hr' hs)
 have hclosed:IsClosed (segment ℝ e.1 e.2):=by
   rw [segment_eq_image]
   exact (isCompact_Icc.image (by fun_prop)).isClosed
 exact hz'.eventually (hclosed.isOpen_compl.eventually_mem hne)
open Filter in
open scoped Topology in
lemma triangle_near_dart {u v w:P2} (z:ℝ→P2) (hz:Continuous z)
   (hx:z 0∈openSegment ℝ u v) (hc:0 < det2 (u-v) (w-v))
   (hr:∀ t:ℝ,0 < t→det2 (v-u) (z t-u) < 0):
   ∀ᶠ t in 𝓝[>] (0:ℝ),dartArgument (asComplex (z t)) (u,v) < 0∧
     dartArgument (asComplex (z t)) (v,w) < 0∧dartArgument (asComplex (z t)) (w,u) < 0:=by
 obtain ⟨a,b,ha,hb,hab,he⟩:=hx
 have h₁:det2 (w-v) (z 0-v) < 0:=by
   rw [← he,show a•u+b•v - v= a•(u-v) by
     conv => lhs; rhs; rw [← one_smul ℝ v,← hab,add_smul]
     rw [smul_sub]; abel]
   simp only [det2,PiLp.smul_apply,smul_eq_mul] at hc ⊢
   linarith only [mul_pos ha hc]
 have h₂:det2 (u-w) (z 0-w) < 0:=by
   rw [← he,show a•u+b•v - w=(u-w)+b•(v-u) by
     conv => rhs; lhs; lhs; rw [← one_smul ℝ u,← hab,add_smul]
     rw [smul_sub]; abel]
   simp only [det2,PiLp.smul_apply,PiLp.add_apply,PiLp.sub_apply,smul_eq_mul] at hc ⊢
   linarith only [mul_pos hb hc]
 have hdet (r s:P2):Continuous (fun t => det2 (s-r) (z t-r)):=by
   unfold det2
   fun_prop
 filter_upwards [self_mem_nhdsWithin,
   ((hdet v w).continuousWithinAt.tendsto.eventually (gt_mem_nhds h₁)),
   ((hdet w u).continuousWithinAt.tendsto.eventually (gt_mem_nhds h₂))] with t ht ht₁ ht₂
 exact ⟨negative_dart_of_det (hr t ht),negative_dart_of_det ht₁,negative_dart_of_det ht₂⟩
open Filter in
open scoped Topology in
lemma triangle_orbit_near_dart {V:Finset P2} {T:Finset (P2×P2)}
   (hT:NonCrossing V T) (hV:3≤ V.card) (hc:GraphConnected V T)
   (b:{z // z∈T}) (z:ℝ→P2) (hz:Continuous z)
   (hx:z 0∈openSegment ℝ b.1.1 b.1.2)
   (hr:∀ t:ℝ,0 < t→det2 (b.1.2-b.1.1) (z t-b.1.1) < 0)
   (hcard:(orbitOf hT.toCombMap.phi b).card=3)
   (hclock:hT.toCombMap.cornerExcess b < 0):
   ∀ᶠ t in 𝓝[>] (0:ℝ),
     (∑ e∈orbitOf hT.toCombMap.phi b,dartArgument (asComplex (z t)) e.1) < 0:=by
 let M:=hT.toCombMap
 let d:=M.phi b
 let f:=M.phi d
 obtain ⟨htrip,hret⟩:=triangular_orbit_steps M hV hc b hcard
 have hc':=(hT.cornerExcess_neg_iff_det b).mp hclock
 have hd:d.1.1= b.1.2:=M.phi_fst b
 have hf:f.1.1= d.1.2:=M.phi_fst d
 have hf':f.1.2= b.1.1:=(M.phi_fst f).symm.trans (congrArg (fun e => e.val.1) hret)
 have he:d.1=(b.1.2,d.1.2):=Prod.ext hd rfl
 have he':f.1=(d.1.2,b.1.1):=Prod.ext hf hf'
 filter_upwards [triangle_near_dart z hz hx hc' hr] with t ht
 apply Finset.sum_neg' _ ⟨b,(mem_orbitOf_iff _).mpr Equiv.Perm.SameCycle.rfl,ht.1⟩
 intro e h
 change e∈orbitOf M.phi b at h
 change orbitOf M.phi b={b,d,f} at htrip
 rw [htrip] at h
 simp only [Finset.mem_insert,Finset.mem_singleton] at h
 rcases h with rfl | rfl | rfl
 · exact ht.1.le
 · rw [he]; exact ht.2.1.le
 · rw [he']; exact ht.2.2.le
open Filter in
open scoped Topology in

/- The normal ray and the core orbit -/
theorem right_orbit_negative {V:Finset P2} {G:Finset (P2×P2)}
   (hG:NonCrossing V G) (hV:3≤ V.card) (hc:GraphConnected V G)
   {m:ℕ} [NeZero m] (d:Fin m→{z // z∈G})
   (hnext:∀ i,(d (finRotate m i)).1.1=(d i).1.2)
   (hno:∀ i,(d i).1.1≠(d (finRotate m i)).1.2)
   (hs:∀ i,∀ x∈V,x≠(d i).1.1→x≠(d i).1.2→
     0 < det2 ((d i).1.2 - (d i).1.1) (x - (d i).1.1))
   (b:{z // z∈G}) (hb:∀ i,b≠d i)
   (z:ℝ→P2) (hz:Continuous z) (hx:z 0∈openSegment ℝ b.1.1 b.1.2)
   (hr:∀ t:ℝ,0 < t→det2 (b.1.2-b.1.1) (z t-b.1.1) < 0)
   {L:ℝ} (hL:0 < L)
   (hclear:∀ t∈Set.Ioc 0 L,∀ e∈G,z t∉segment ℝ e.1 e.2):
   (∑ e∈orbitOf hG.toCombMap.phi b,dartArgument (asComplex (z L)) e.1) < 0:=by
 obtain ⟨T,hT,hGT,hmax⟩:=hG.exists_maximal_extension
 let M:=hT.toCombMap
 let dT (i:Fin m):{z // z∈T}:=⟨(d i).1,hGT (d i).2⟩
 let a:{z // z∈T}:=⟨b.1,hGT b.2⟩
 have hcT:GraphConnected V T:=fun u hu v hv =>
   Relation.ReflTransGen.mono (fun _ _ h => hGT h) u v (hc u hu v hv)
 obtain ⟨O,hO,he,hpos,hfaces⟩:=maximal_drawing_clockwise_triangles hT hV hcT hmax
 have hout:=exterior_orbit_of_supporting_cycle hT dT hnext hno hs 0
 have ho:O= orbitOf M.phi (dT 0):=by
   obtain ⟨x,eh⟩:=(mem_orbitsOf_iff M.phi).mp hO
   have h:=(mem_orbitOf_iff M.phi).mp (eh.symm ▸ hpos (dT 0) (hout.2 0))
   exact eh.symm.trans ((orbitOf_eq_iff M.phi).mpr h)
 have hne:orbitOf M.phi a≠O:=by
   intro e
   have ha:a∈orbitOf M.phi a:=(mem_orbitOf_iff _).mpr Equiv.Perm.SameCycle.rfl
   rw [e,ho,hout.1] at ha
   obtain ⟨i,_,hi⟩:=Finset.mem_image.mp ha
   exact hb i (Subtype.ext (congrArg (fun x:{z // z∈T} => x.val) hi.symm))
 obtain ⟨hcard,hclock⟩:=hfaces _ (Finset.mem_erase.mpr
   ⟨hne,(mem_orbitsOf_iff _).mpr ⟨a,rfl⟩⟩)
 have hn:=triangle_orbit_near_dart hT hV hcT a z hz hx hr hcard
   (hclock a ((mem_orbitOf_iff _).mpr Equiv.Perm.SameCycle.rfl))
 have hav:=eventually_clear hT (u:=b.1.1) (v:=b.1.2) (hGT b.2) z hz hx hr
 have hsmall:∀ᶠ t in 𝓝[>] (0:ℝ),t∈Set.Ioc 0 L:=
   Ioc_mem_nhdsGT hL
 obtain ⟨t,hneg,ht,htL⟩:=(hn.and (hav.and hsmall)).exists
 have hp (e:P2×P2) (h:e∈T):
     asComplex (z t)∉segment ℝ (asComplex e.1) (asComplex e.2):=
   fun h' => ht e h ((asComplex_mem_segments _ _ _).1.mp h')
 have hF:orbitOf hG.toCombMap.phi b∈orbitsOf hG.toCombMap.phi:=
   (mem_orbitsOf_iff _).mpr ⟨b,rfl⟩
 have hne':orbitOf hG.toCombMap.phi b≠orbitOf hG.toCombMap.phi (d 0):=by
   intro e
   have h:b∈orbitOf hG.toCombMap.phi b:=(mem_orbitOf_iff _).mpr Equiv.Perm.SameCycle.rfl
   rw [e,(exterior_orbit_of_supporting_cycle hG d hnext hno hs 0).1] at h
   obtain ⟨i,_,hi⟩:=Finset.mem_image.mp h
   exact hb i hi.symm
 have hres:=nonpositive_sum_after_geometric_restriction hG (by omega) hc (d 0) b
   (asComplex (z t)) hT hGT he hp (by
     intro F hf hh
     obtain ⟨h₁,h₂⟩:=hfaces F (Finset.mem_erase.mpr ⟨by rwa [ho],hf⟩)
     exact ⟨sum_dartArgument_nonpos_of_clockwise_triangle hT hV hcT hf h₁ h₂
       (fun e _ => hp e.1 e.2),fun h => h.symm ▸ hneg⟩) _ hF hne'
 have eq:=geometric_dartArgument_eq_of_isPreconnected hG.toCombMap hF
   (isPreconnected_Ioc.image z hz.continuousOn) (by
     rintro _ ⟨s,hs',rfl⟩ e _
     exact hclear s hs' _ e.2)
   (Set.mem_image_of_mem z (show L∈Set.Ioc 0 L from ⟨hL,le_rfl⟩))
   (Set.mem_image_of_mem z htL)
 exact eq.trans_lt (hres.2 rfl)
namespace UnitRim
variable {m:ℕ} [NeZero m] (R:UnitRim m)
lemma ray_start_data {u v x:P2} {a:ℝ}
   (hu:u= x+(1/2:ℝ)•angleVector a)
   (hv:v= x+(-(1/2):ℝ)•angleVector a):
   x∈openSegment ℝ u v∧
   ∀ t:ℝ,0 < t→det2 (v-u) (x+t•angleVector (a+π/2) - u) < 0:=by
 subst u v
 constructor
 · refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
   module
 intro t ht
 rw [show x+(-(1/2):ℝ)•angleVector a - (x+(1/2:ℝ)•angleVector a)=
       -angleVector a by module,
   show x+t•angleVector (a+π/2) - (x+(1/2:ℝ)•angleVector a)=
       t•angleVector (a+π/2) - (1/2:ℝ)•angleVector a by abel]
 simp only [det2,PiLp.neg_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
 simp [angleVector,Real.cos_add_pi_div_two,Real.sin_add_pi_div_two]
 linarith only [ht,congrArg (fun r:ℝ => t*r) (Real.sin_sq_add_cos_sq a)]
lemma ray_center_depth {u v x:P2} {a:ℝ}
   (hu:u= x+(1/2:ℝ)•angleVector a)
   (hv:v= x+(-(1/2):ℝ)•angleVector a)
   (hu':∀ k,168/100≤ R.offset k u)
   (hv':∀ k,168/100≤ R.offset k v)
   (hh:∃ k,R.offset k u≤2):
   x∈R.cell (R.chart x)∧168/100≤ R.offset (R.chart x) x∧
     R.offset (R.chart x) x≤5/2:=by
 have hlow (k:Fin m):168/100≤ R.offset k x:=by
   have e:R.offset k u+R.offset k v=2*R.offset k x:=by
     unfold offset
     rw [← inner_add_left,hu,hv,show
       x+(1/2:ℝ)•angleVector a - R.q k+(x+(-(1/2):ℝ)•angleVector a - R.q k)=
       (2:ℝ)•(x - R.q k) by module,real_inner_smul_left]
   linarith [hu' k,hv' k]
 obtain ⟨k,hk⟩:=hh
 have hd:dist x u=1/2:=by
   rw [hu,dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul,
     Real.norm_of_nonneg (by norm_num),norm_angleVector,mul_one]
 have hhigh:R.offset (R.chart x) x≤5/2:=by
   linarith [R.chart_min x k,(abs_le.mp (R.offset_lipschitz k x u)).1]
 exact ⟨⟨by linarith [hlow (R.chart x)],by linarith,R.chart_min x⟩,hlow _,hhigh⟩
theorem ray_core_orbit {V:Finset P2} (hv:R.pins⊆V)
   (hsep:∀ p∈V,∀ q∈V,p≠q→1≤ dist p q)
   (hside:∀ p∈V,∀ k,0≤ R.offset k p)
   (hdepth:∀ p∈V,∃ k,R.offset k p≤2)
   (hc:GraphConnected V (contactDarts V))
   (rim:ClosedRimBalanceData (contactDarts_nonCrossing hsep).toCombMap R.pins)
   (F:Finset {z // z∈contactDarts V})
   (hzero:∀ B∈(orbitsOf (contactDarts_nonCrossing hsep).toCombMap.phi).erase rim.outer,
     B≠F→∀ p∈deepCore R.q R.normal,(∑ e∈B,dartArgument (asComplex p) e.1)=0)
   (b:{z // z∈contactDarts V}) {x:P2} {a:ℝ}
   (hu:b.1.1= x+(1/2:ℝ)•angleVector a)
   (hw:b.1.2= x+(-(1/2):ℝ)•angleVector a)
   (hu':∀ k,168/100≤ R.offset k b.1.1)
   (hw':∀ k,168/100≤ R.offset k b.1.2)
   (ha:cos (75/1000)≤ ⟪angleVector a,R.tangent (R.chart x)⟫_ℝ):
   b∈F:=by
 let G:=contactDarts V
 have hG:=contactDarts_nonCrossing hsep
 let M:=hG.toCombMap
 have hV:3≤ V.card:=by
   have h:=Finset.card_le_card hv
   rw [R.pin_card] at h
   have:=R.size
   omega
 have hmem:=hG.mem_V _ b.2
 have hout:b.1.1∉R.pins:=by
   intro h
   obtain ⟨i,_,he⟩:=Finset.mem_image.mp h
   have h₀:=hu' i
   rw [← he,offset,sub_self,inner_zero_left] at h₀
   norm_num at h₀
 let d (i:Fin m):{z // z∈G}:=
   ⟨(R.q i,R.q (finRotate m i)),mem_contactDarts.mpr
     ⟨hv (R.pin_mem _),hv (R.pin_mem _),by rw [dist_comm,R.dist_side]⟩⟩
 have hs:∀ i,∀ p∈V,p≠R.q i→p≠R.q (finRotate m i)→
     0 < det2 (R.q (finRotate m i) - R.q i) (p - R.q i):=
   fun i p hp h₁ h₂ => R.strict_support i (hside p hp)
     (hsep p hp _ (hv (R.pin_mem _)) h₁) (hsep p hp _ (hv (R.pin_mem _)) h₂)
 have hb (i:Fin m):b≠d i:=by
   intro h
   apply hout
   rw [h]
   exact R.pin_mem i
 have hcells (p:P2) (hp:p∈V):∃ k,p∈R.cell k∧R.offset k p≤2:=by
   obtain ⟨k,hk⟩:=hdepth p hp
   have h:=(R.chart_min p k).trans hk
   exact ⟨_,⟨hside p hp _,by linarith,R.chart_min p⟩,h⟩
 obtain ⟨hi,hl,hupper⟩:=R.ray_center_depth hu hw hu' hw' (hdepth _ hmem.1)
 have hbase (s:ℝ) (h:|s|=1/2):x+s•angleVector a∈V:=by
   rcases (abs_eq (by norm_num:(0:ℝ)≤1/2)).mp h with h | h
   · rw [h,← hu]; exact hmem.1
   · rw [h,← hw]; exact hmem.2.1
 let z (t:ℝ):=x+t•angleVector (a+π/2)
 obtain ⟨hx,hr⟩:=ray_start_data hu hw
 have hn:=right_orbit_negative hG hV hc d (fun _ => rfl) R.no_backtrack hs b hb
   z (by unfold z; fun_prop) (by simpa [z] using hx) hr (by norm_num:(0:ℝ) < 84/100)
   (fun t ht e he => by
     obtain ⟨hp,hq,hd⟩:=mem_contactDarts.mp he
     exact R.ray_clear hi hl hupper ha hbase hsep hcells ht.1 ht.2 hp hq hd)
 have hb':b∈orbitOf M.phi b:=(mem_orbitOf_iff _).mpr Equiv.Perm.SameCycle.rfl
 have hne:orbitOf M.phi b≠rim.outer:=by
   intro e
   rw [e] at hb'
   exact hout ((rim.pin_darts b).mp (Finset.mem_union_left _ hb')).1
 by_contra h
 have hbf:orbitOf M.phi b≠F:=fun e => h (e ▸ hb')
 exact hn.ne (hzero _ (Finset.mem_erase.mpr
   ⟨hne,(mem_orbitsOf_iff _).mpr ⟨b,rfl⟩⟩) hbf _ (R.ray_core hi hl hupper ha))
lemma unit_dart_angle {u v p:P2} (he:dist u v=1)
   (hu:1≤ dist u p) (hv:1≤ dist v p):
   |dartArgument (asComplex p) (u,v)|≤π/3:=by
 rw [dist_eq_norm] at hu hv
 have hn:‖(u-p)-(v-p)‖=1:=by rw [sub_sub_sub_cancel_right,← dist_eq_norm,he]
 have h:=norm_sub_sq_real (u-p) (v-p)
 rw [hn,inner_eq_cos_mul_norms (norm_pos_iff.mp (by linarith:0 < ‖u-p‖))
   (norm_pos_iff.mp (by linarith:0 < ‖v-p‖))] at h
 have e (x:P2):asComplex x - asComplex p= asComplex (x-p):=by
   apply Complex.ext <;> simp [asComplex,PiLp.sub_apply]
 change |Complex.arg ((asComplex v - asComplex p)/(asComplex u - asComplex p))|≤_
 rw [e,e]
 by_contra! hbad
 have hc:=Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
   (Complex.abs_arg_le_pi _) hbad
 rw [Real.cos_abs,Real.cos_pi_div_three] at hc
 have hm:=mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hc
   (by linarith:0 < ‖u-p‖)) (by linarith:0 < ‖v-p‖)
 nlinarith [sq_nonneg (‖u-p‖ - ‖v-p‖),mul_le_mul hu hv (by norm_num) (by linarith)]
lemma six_darts_of_winding {E:Finset (P2×P2)} (F:Finset {z // z∈E}) (p:P2)
   (hu:∀ a∈F,dist a.1.1 a.1.2=1)
   (hs:∀ a∈F,1≤ dist a.1.1 p∧1≤ dist a.1.2 p)
   (hw:(∑ a∈F,dartArgument (asComplex p) a.1)= -(2*π)):
   6≤ F.card:=by
 have hl:(∑ _a∈F,-(π/3))≤∑ a∈F,dartArgument (asComplex p) a.1:=
   Finset.sum_le_sum fun a ha =>
     (abs_le.mp (unit_dart_angle (hu a ha) (hs a ha).1 (hs a ha).2)).1
 rw [hw,Finset.sum_const,nsmul_eq_mul] at hl
 by_contra! h
 have hc:(F.card:ℝ) < 6:=by exact_mod_cast h
 linarith [mul_lt_mul_of_pos_right hc Real.pi_pos]
theorem core_card {V:Finset P2} {E:Finset (P2×P2)} (hE:NonCrossing V E)
   (hu:∀ e∈E,dist e.1 e.2=1)
   (hd:∀ p∈V,∃ i,R.offset i p≤2)
   {F:Finset {z // z∈E}}
   (hw:∀ p∈deepCore R.q R.normal,(∑ e∈F,dartArgument (asComplex p) e.1)= -(2*π)):
   6≤ F.card:=by
 obtain ⟨c,hc⟩:=R.exists_center 0
 have hp (x:P2) (hx:x∈V):1≤ dist x c:=by
   obtain ⟨i,hi⟩:=hd x hx
   linarith [(abs_le.mp (R.offset_lipschitz i x c)).2,hc i]
 exact six_darts_of_winding F c (fun a _ => hu _ a.2) (fun a _ =>
   ⟨hp _ (hE.mem_V _ a.2).1,hp _ (hE.mem_V _ a.2).2.1⟩)
   (hw c (fun i => lt_of_lt_of_le (by norm_num:(5:ℝ)/2 < 7/2) (hc i)))
theorem top_core {V:Finset P2} (hv:R.pins⊆V)
   (hsep:∀ p∈V,∀ q∈V,p≠q→1≤ dist p q)
   (hside:∀ p∈V,∀ k,0≤ R.offset k p)
   (hdepth:∀ p∈V,∃ k,R.offset k p≤2)
   (hc:GraphConnected V (contactDarts V))
   (rim:ClosedRimBalanceData (contactDarts_nonCrossing hsep).toCombMap R.pins)
   (F:Finset {z // z∈contactDarts V})
   (hwind:∀ x∈deepCore R.q R.normal,
     (∑ e∈F,dartArgument (asComplex x) e.1)= -(2*π))
   (hzero:∀ B∈(orbitsOf (contactDarts_nonCrossing hsep).toCombMap.phi).erase rim.outer,
     B≠F→∀ p∈deepCore R.q R.normal,(∑ e∈B,dartArgument (asComplex p) e.1)=0)
   (b:{z // z∈contactDarts V}) {p t:P2} {i j k:Fin m}
   (hi:p∈R.cell i) (hp:R.offset i p≤2) (hd:dist p b.1.2=1)
   (hj:b.1.1∈R.cell j) (hk:b.1.2∈R.cell k)
   (hu:168/100≤ R.offset j b.1.1) (hw:168/100≤ R.offset k b.1.2)
   (ht:‖t‖=1) (hb:cos (352/10000)≤ ⟪t,R.tangent i⟫_ℝ)
   (ha:cos (16/1000)≤ ⟪b.1.1-b.1.2,t⟫_ℝ):
   b∈F∧6≤ F.card:=by
 have hG:=contactDarts_nonCrossing hsep
 have hunit (e:P2×P2) (he:e∈contactDarts V):dist e.1 e.2=1:=
   (Finset.mem_filter.mp he).2
 refine ⟨?_,R.core_card hG hunit hdepth hwind⟩
 let a:=dartArg (b.1.2,b.1.1)
 let x:=b.1.2+(1/2:ℝ)•angleVector a
 have e:angleVector a= b.1.1-b.1.2:=
   unit_direction (b.1.2,b.1.1) ((dist_comm _ _).trans (hunit _ b.2))
 have h₁:b.1.1= x+(1/2:ℝ)•angleVector a:=by unfold x; rw [e]; module
 have h₂:b.1.2= x+(-(1/2):ℝ)•angleVector a:=by unfold x; module
 have h₃ (l:Fin m):=hu.trans (hj.2.2 l)
 have h₄ (l:Fin m):=hw.trans (hk.2.2 l)
 obtain ⟨hx,_,hh⟩:=R.ray_center_depth h₁ h₂ h₃ h₄ (hdepth _ (hG.mem_V _ b.2).1)
 have hdist:dist b.1.2 x=1/2:=by
   unfold x
   rw [dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul,
     Real.norm_of_nonneg (by norm_num),norm_angleVector,mul_one]
 exact R.ray_core_orbit hv hsep hside hdepth hc rim F hzero b h₁ h₂ h₃ h₄
   (R.middle_alignment hi hx hp hh (by linarith [dist_triangle p b.1.2 x])
     ht (norm_angleVector a) hb (by rw [e]; exact ha))
lemma transport_two {p q v:P2} {i j:Fin m} {δ:ℝ}
   (hi:p∈R.cell i) (hj:q∈R.cell j)
   (hc:∀ x∈segment ℝ p q,∃ k,x∈R.cell k)
   (hd:dist p q≤37/20) (hv:‖v‖=1)
   (hδ:0≤δ) (hu:δ≤9/100) (h:cos δ≤ ⟪v,R.tangent i⟫_ℝ):
   cos (δ+1/100+1/100)≤ ⟪v,R.tangent j⟫_ℝ:=by
 obtain ⟨k,_,⟨u,_,hui,huk⟩,w,_,hwk,hwj⟩:=R.two_pieces hi hj hc hd
 have step {l r:Fin m} {y:P2} {d:ℝ} (hl:y∈R.cell l) (hr:y∈R.cell r)
     (hd₀:0≤ d) (hd₁:d≤1/10) (hp:cos d≤ ⟪v,R.tangent l⟫_ℝ):
     cos (d+1/100)≤ ⟪v,R.tangent r⟫_ℝ:=by
   rcases R.adjacent_of_mem hl hr with g | g | g
   · rw [g]
     exact (Real.cos_le_cos_of_nonneg_of_le_pi hd₀ (by linarith [Real.pi_gt_three])
       (by linarith)).trans hp
   · exact R.adjacent_projection hv hd₀ hd₁ R.turn_le le_rfl hp (Or.inl g)
   · exact R.adjacent_projection hv hd₀ hd₁ R.turn_le le_rfl hp
       (Or.inr (by rw [g,Equiv.apply_symm_apply]))
 exact step hwk hwj (by linarith) (by linarith) (step hui huk hδ (by linarith) h)
lemma short_alignment {p q v:P2} {i j:Fin m}
   (hi:p∈R.cell i) (hj:q∈R.cell j)
   (hp:R.offset i p≤2) (hq:R.offset j q≤2)
   (hd:dist p q≤3) (hv:‖v‖=1)
   (h:cos (201/10000)≤ ⟪v,R.tangent i⟫_ℝ):
   cos (81/1000)≤ ⟪v,R.tangent j⟫_ℝ:=by
 have hc:=R.cover_segment hi hj hp hq (by linarith)
 have hm:midpoint ℝ p q∈segment ℝ p q:=midpoint_mem_segment p q
 obtain ⟨k,hk⟩:=hc _ hm
 have hl:=(convex_segment p q).segment_subset (left_mem_segment ℝ p q) hm
 have hr:=(convex_segment p q).segment_subset hm (right_mem_segment ℝ p q)
 have h₁:=R.transport_two hi hk (fun x hx => hc x (hl hx))
   (by rw [dist_left_midpoint]; norm_num; linarith) hv (by norm_num) (by norm_num) h
 have h₂:=R.transport_two hk hj (fun x hx => hc x (hr hx))
   (by rw [dist_midpoint_right]; norm_num; linarith) hv (by norm_num) (by norm_num) h₁
 exact (Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num)
   (by linarith [Real.pi_gt_three]) (by norm_num)).trans h₂
lemma frame_dist (i:Fin m) (p q:P2):
   (R.coord i q - R.coord i p)^2+(R.offset i q - R.offset i p)^2= dist p q^2:=by
 rw [coord,coord,offset,offset,← inner_sub_left,← inner_sub_left,
   sub_sub_sub_cancel_right,dist_comm,dist_eq_norm]
 exact frame_sq _ _
lemma gap_projection {p q:P2} {i:Fin m}
   (hp:dist p (R.q i)=1) (hq:dist q (R.q (finRotate m i))=1)
   (hs:∀ k,1≤ dist p (R.q k)) (ht:∀ k,1≤ dist q (R.q k))
   (hl:∀ k,0≤ R.offset k p) (hr:∀ k,0≤ R.offset k q)
   (hd:1≤ dist p q):9/10≤ ⟪q-p,R.tangent i⟫_ℝ:=by
 have h₁:=R.foot_offset hs hl i
 have h₂:=R.foot_offset ht hr i
 have hz:R.offset i (R.q (finRotate m i))=0:=by
   have:=(R.vertex_end i).1
   exact le_antisymm (by simpa [offset] using this.2.2 (finRotate m i)) this.1
 have ha:=R.pythagoras i p
 have hb:=R.frame_dist i (R.q (finRotate m i)) q
 rw [hp] at ha
 rw [(R.vertex_end i).2,hz,sub_zero,dist_comm,hq] at hb
 have h₃:R.offset i p≤1:=by nlinarith [sq_nonneg (R.coord i p)]
 have h₄:R.offset i q≤1:=by nlinarith [sq_nonneg (R.coord i q - 1)]
 have hx:R.coord i p≤3/5:=by nlinarith
 have hy:2/5≤ R.coord i q:=by nlinarith
 have hf:=R.frame_dist i p q
 rw [show q-p=(q-R.q i) - (p-R.q i) by abel,inner_sub_left]
 change 9/10≤ R.coord i q - R.coord i p
 by_contra! h
 nlinarith only [hf,pow_le_pow_left₀ (by norm_num:(0:ℝ)≤1) hd 2,
   mul_nonneg (show 0≤9/10 - (R.coord i q - R.coord i p) by linarith)
     (show 0≤9/10+(R.coord i q - R.coord i p) by linarith),
   mul_nonneg (show 0≤1/5 - (R.offset i q - R.offset i p) by linarith)
     (show 0≤1/5+(R.offset i q - R.offset i p) by linarith)]
theorem short_gap_impossible {p q v:P2} {i j:Fin m}
   (hp:dist p (R.q i)=1) (hq:dist q (R.q (finRotate m i))=1)
   (hs:∀ k,1≤ dist p (R.q k)) (ht:∀ k,1≤ dist q (R.q k))
   (hl:∀ k,0≤ R.offset k p) (hr:∀ k,0≤ R.offset k q)
   (hd:1≤ dist p q) (hv:‖v‖=1) (hw:‖q - p+v‖=1)
   (hj:p∈R.cell j∨q∈R.cell j)
   (ha:cos (201/10000)≤ ⟪v,R.tangent j⟫_ℝ):False:=by
 have h:=R.gap_projection hp hq hs ht hl hr hd
 have bound {x:P2} {k:Fin m} (hx:x∈R.cell j)
     (hk:R.q k∈R.cell i) (he:dist x (R.q k)=1):
     cos (81/1000)≤ ⟪v,R.tangent i⟫_ℝ:=by
   have hz:R.offset i (R.q k)≤0:=by simpa [offset] using hk.2.2 k
   exact R.short_alignment hx hk (by linarith [hx.2.2 i,
     (abs_le.mp (R.offset_lipschitz i x (R.q k))).1]) (by linarith) (by linarith) hv ha
 have hc:=hj.elim (fun h => bound h (R.vertex_start i).1 hp)
   (fun h => bound h (R.vertex_end i).1 hq)
 have hb:=(abs_le.mp (abs_real_inner_le_norm (q-p+v) (R.tangent i))).2
 rw [hw,show ‖R.tangent i‖=1 from norm_angleVector _,inner_add_left] at hb
 linarith [Real.one_sub_sq_div_two_le_cos (x:=81/1000)]
end UnitRim
lemma face_period {α:Type*} [Fintype α] {φ:Equiv.Perm α} {F:Finset α}
   (hf:F∈orbitsOf φ) {a:α} (ha:a∈F):
   Function.minimalPeriod φ a= F.card∧
   ∀ b∈F,∃ n < F.card,φ^[n] a= b:=by
 classical
 have he:orbitOf φ a= F:=by
   obtain ⟨x,rfl⟩:=(mem_orbitsOf_iff φ).mp hf
   exact (orbitOf_eq_iff φ).mpr ((mem_orbitOf_iff φ).mp ha).symm
 let k:=Function.minimalPeriod φ a
 have hk:0 < k:=Function.minimalPeriod_pos_of_mem_periodicPts (φ.injective.mem_periodicPts a)
 have h (b:α):b∈F↔∃ n < k,φ^[n] a= b:=by
   rw [← he,mem_orbitOf_iff]
   constructor
   · intro hb
     obtain ⟨n,hn⟩:=hb.exists_nat_pow_eq
     rw [Equiv.Perm.coe_pow] at hn
     exact ⟨n % k,Nat.mod_lt _ hk,Function.iterate_mod_minimalPeriod_eq.trans hn⟩
   · rintro ⟨n,_,rfl⟩
     exact ⟨(n:ℤ),by rw [zpow_natCast,Equiv.Perm.coe_pow]⟩
 have hF:F=(Finset.range k).image (fun n => φ^[n] a):=by
   ext b
   simpa only [Finset.mem_image,Finset.mem_range] using h b
 have hcard:F.card= k:=by
   rw [hF,Finset.card_image_of_injOn,Finset.card_range]
   intro i hi j hj hij
   exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
     (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)).mp hij
 exact ⟨hcard.symm,fun b hb => by rw [hcard]; exact (h b).mp hb⟩
lemma short_orbit_dist {α:Type*} [Fintype α] {φ:Equiv.Perm α} {F:Finset α}
   (hf:F∈orbitsOf φ) (x:α→P2) (hu:∀ a,dist (x a) (x (φ a))=1)
   (hc:F.card≤6) {a b:α} (ha:a∈F) (hb:b∈F):dist (x a) (x b)≤3:=by
 have path (y:α) (n:ℕ):dist (x y) (x (φ^[n] y))≤ n:=by
   induction n with
   | zero => simp
   | succ n ih =>
     rw [Function.iterate_succ_apply',Nat.cast_succ]
     exact (dist_triangle _ (x (φ^[n] y)) _).trans (add_le_add ih (hu _).le)
 obtain ⟨hk,hh⟩:=face_period hf ha
 obtain ⟨n,hn,rfl⟩:=hh _ hb
 by_cases h:n≤3
 · exact (path a n).trans (by exact_mod_cast h)
 have e:φ^[F.card - n] (φ^[n] a)= a:=by
   rw [← Function.iterate_add_apply,Nat.sub_add_cancel hn.le,← hk,Function.iterate_minimalPeriod]
 have h':=path (φ^[n] a) (F.card - n)
 rw [e,dist_comm] at h'
 exact h'.trans (by exact_mod_cast (show F.card - n≤3 by omega))
lemma gap_count {a n u:ℕ} (ha:1≤ a) (hc:2≤ n+u)
   (hw:(a:ℝ) - 1+n*cos (201/10000)≤ u*(1+501/10000)):
   2≤ u∨(a=1∧n=1∧u=1):=by
 by_cases hu:2≤ u
 · exact Or.inl hu
 have hn:1≤ n:=by omega
 have hu':(u:ℝ)≤1:=by exact_mod_cast (show u≤1 by omega)
 have ha':(1:ℝ)≤ a:=by exact_mod_cast ha
 have hn':(1:ℝ)≤ n:=by exact_mod_cast hn
 have hl:=mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos
   (x:=201/10000)) (Nat.cast_nonneg (α:=ℝ) n)
 have h₁:a < 2:=by exact_mod_cast (show (a:ℝ) < 2 by linarith)
 have h₂:n < 2:=by exact_mod_cast (show (n:ℝ) < 2 by linarith)
 omega
lemma deep_count {n u:ℕ} (hc:5≤ n+u)
   (hw:(n:ℝ)*cos (201/10000)≤ u*(1+501/10000))
   (hcl:n+u≤6→2≤ n→
     (n:ℝ)*cos (81/1000)+1 - 174/100*(81/1000)≤ u):
   4≤ u∨(n=2∧u=3):=by
 by_cases hu:4≤ u
 · exact Or.inl hu
 have hu':(u:ℝ)≤3:=by exact_mod_cast (show u≤3 by omega)
 have lb (x:ℝ):=mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos
   (x:=x)) (Nat.cast_nonneg (α:=ℝ) n)
 have hn:n < 4:=by exact_mod_cast (show (n:ℝ) < 4 by linarith [lb (201/10000)])
 have h:=hcl (by omega) (by omega)
 have hn':n < 3:=by exact_mod_cast (show (n:ℝ) < 3 by linarith [lb (81/1000)])
 omega
lemma sum_payments {E:Finset (P2×P2)} (φ τ:Equiv.Perm {z // z∈E})
   (O T:Finset {z // z∈E}) (hO:O∈orbitsOf φ)
   (ho:∀ a∈O,a∉T∧τ a∉T):
   (∑ F∈(orbitsOf φ).erase O,((F.filter (fun a => τ a∈T)).card:ℤ))=
   ∑ F∈(orbitsOf φ).erase O,((F.filter (fun a => a∈T)).card:ℤ):=by
 let f (a:{z // z∈E}):ℤ:=if a∈T then 1 else 0
 have e:(∑ a,f (τ a))=∑ a,f a:=Equiv.sum_comp τ f
 rw [← sum_orbitsOf φ (fun a => f (τ a)),← sum_orbitsOf φ f,
   ← Finset.sum_erase_add _ _ hO,← Finset.sum_erase_add _ (fun F => ∑ a∈F,f a) hO] at e
 have h₁:∑ a∈O,f (τ a)=0:=Finset.sum_eq_zero fun a ha => if_neg (ho a ha).2
 have h₂:∑ a∈O,f a=0:=Finset.sum_eq_zero fun a ha => if_neg (ho a ha).1
 rw [h₁,h₂] at e
 have count {α:Type} (F:Finset α) (p:α→Prop) [DecidablePred p]:
     (∑ a∈F,if p a then (1:ℤ) else 0)=(F.filter p).card:=by
   rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 rw [add_zero,add_zero] at e
 refine Eq.trans (Finset.sum_congr rfl ?_) (e.trans (Finset.sum_congr rfl ?_))
 · intro F _
   refine (count F (fun a => τ a∈T)).symm.trans (Finset.sum_congr rfl ?_)
   intro a _
   by_cases h:τ a∈T <;> simp [f,h]
 · intro F _
   refine (Finset.sum_congr rfl ?_).trans (count F (fun a => a∈T))
   intro a _
   by_cases h:a∈T <;> simp [f,h]

/- Local payments and the global bar bound -/
theorem payment_bound {V P:Finset P2} {E:Finset (P2×P2)}
   (M:CombMap V E) (rim:ClosedRimBalanceData M P)
   (he:2*V.card+2*orbitCount M.phi= E.card+4)
   (hsp:∀ F∈(orbitsOf M.phi).erase rim.outer,
     (F.filter (fun d => d∈rim.outer.image M.alpha)).Nonempty→
     (F.filter (fun d => (d.1.1∈P∧d.1.2∉P)∨(d.1.1∉P∧d.1.2∈P))).card=2)
   (K T:Finset {z // z∈E}) (hK:K∈(orbitsOf M.phi).erase rim.outer)
   (hi:∀ d∈T,d.1.1∉P∧d.1.2∉P)
   (hl:∀ F∈(orbitsOf M.phi).erase rim.outer,F≠K→
     let n:=(F.filter (fun d => M.alpha d∈T)).card
     let s:=(F.filter (fun d => d∈T)).card
     if (F.filter (fun d => d∈rim.outer.image M.alpha)).Nonempty then
       2+n≤(F.filter (fun d => d.1.1∉P∧d.1.2∉P)).card+s
     else 4+n≤ F.card+s):
   (E.filter (fun z => z.1∉P∨z.2∉P)).card≤4*(V \ P).card:=by
 let Fs:=(orbitsOf M.phi).erase rim.outer
 let sector (F:Finset {z // z∈E}):=(F.filter (fun d => d∈rim.outer.image M.alpha)).Nonempty
 let c (F:Finset {z // z∈E}):=(F.filter (fun d => d.1.1∉P∧d.1.2∉P)).card
 let n (F:Finset {z // z∈E}):=(F.filter (fun d => M.alpha d∈T)).card
 let s (F:Finset {z // z∈E}):=(F.filter (fun d => d∈T)).card
 let cost (F:Finset {z // z∈E}):ℤ:=
   (s F:ℤ) - n F+if F= K then 4 else 0
 have ho (a) (ha:a∈rim.outer):a∉T∧M.alpha a∉T:=by
   have h:=(rim.pin_darts a).mp (Finset.mem_union_left _ ha)
   exact ⟨fun g => (hi a g).1 h.1,fun g => (hi _ g).1 h.2⟩
 have hsum:∑ F∈Fs,cost F=4:=by
   have e:(∑ F∈Fs,(n F:ℤ))=∑ F∈Fs,(s F:ℤ):=
     sum_payments M.phi M.alpha _ T rim.outer_mem ho
   unfold cost
   rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,e,sub_self,zero_add]
   refine (Finset.sum_eq_single_of_mem K (show K∈Fs from hK) ?_).trans (if_pos rfl)
   exact fun _ _ h => if_neg h
 have hk:n K≤ c K:=by
   apply Finset.card_le_card
   intro d hd
   obtain ⟨hd,h⟩:=Finset.mem_filter.mp hd
   exact Finset.mem_filter.mpr ⟨hd,(hi _ h).2,(hi _ h).1⟩
 have hs:(∑ F∈Fs.filter sector,(2 - (c F:ℤ))) ≤
     ∑ F∈Fs.filter sector,cost F:=by
   apply Finset.sum_le_sum
   intro F hF
   obtain ⟨hf,h⟩:=Finset.mem_filter.mp hF
   unfold cost
   by_cases g:F= K
   · subst F
     rw [if_pos rfl]
     omega
   · have h':2+n F≤ c F+s F:=by
       have e:=hl F hf g
       dsimp only at e
       rwa [if_pos h] at e
     rw [if_neg g]
     omega
 have hg:(∑ F∈Fs.filter (fun F => ¬ sector F),(4 - (F.card:ℤ))) ≤
     ∑ F∈Fs.filter (fun F => ¬ sector F),cost F:=by
   apply Finset.sum_le_sum
   intro F hF
   obtain ⟨hf,h⟩:=Finset.mem_filter.mp hF
   unfold cost
   by_cases g:F= K
   · subst F
     have hc:c K≤ K.card:=Finset.card_filter_le _ _
     rw [if_pos rfl]
     omega
   · have h':4+n F≤ F.card+s F:=by
       have e:=hl F hf g
       dsimp only at e
       rwa [if_neg h] at e
     rw [if_neg g]
     omega
 let I:=(Finset.univ:Finset {z // z∈E}).filter (fun d => ¬ (d.1.1∈P∧d.1.2∈P))
 have hpin:(Finset.univ:Finset {z // z∈E}).filter
     (fun d => d.1.1∈P∧d.1.2∈P)= rim.outer∪rim.outer.image M.alpha:=by
   ext d
   simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using (rim.pin_darts d).symm
 have htotal:=Finset.card_filter_add_card_filter_not
   (s:=(Finset.univ:Finset {z // z∈E})) (fun d => d.1.1∈P∧d.1.2∈P)
 rw [hpin,Finset.card_union_of_disjoint rim.opposite_disjoint,
   Finset.card_image_of_injective _ M.alpha.injective,rim.outer_length,
   Finset.card_univ,Fintype.card_coe] at htotal
 change P.card+P.card+I.card= E.card at htotal
 have hI:I.card=2*(I.card/2):=by omega
 have hb:=M.closed_rim_bar_balance P rim _ hI hsp he
 change 2*(((I.card/2:ℕ):ℤ) - 2*(V \ P).card)=
   (∑ F∈Fs.filter sector,(2 - (c F:ℤ))) - 4 -
     ∑ F∈Fs.filter (fun F => ¬ sector F),((F.card:ℤ) - 4) at hb
 have hadd:=add_le_add hs hg
 rw [Finset.sum_filter_add_sum_filter_not,hsum] at hadd
 have hu:I.card≤4*(V \ P).card:=by
   have hn:(∑ F∈Fs.filter (fun F => ¬ sector F),((F.card:ℤ) - 4))=
       -(∑ F∈Fs.filter (fun F => ¬ sector F),(4 - (F.card:ℤ))):=by
     rw [← Finset.sum_neg_distrib]
     simp only [neg_sub]
   rw [hn] at hb
   omega
 refine le_trans ?_ hu
 rw [← Finset.card_image_of_injective I Subtype.val_injective]
 apply Finset.card_le_card
 intro z hz
 obtain ⟨hz,h⟩:=Finset.mem_filter.mp hz
 exact Finset.mem_image.mpr ⟨⟨z,hz⟩,Finset.mem_filter.mpr
   ⟨Finset.mem_univ _,fun g => h.elim (fun f => f g.1) (fun f => f g.2)⟩,rfl⟩
lemma weight_budget {α:Type*} [DecidableEq α] {B S:Finset α} (w:α→ℝ)
   (hs:S⊆B) {r:ℝ} (hr:r≤∑ a∈B,w a)
   (hb:∀ a∈B,w a≤1+501/10000)
   (hc:∀ a∈S,w a≤ -cos (201/10000)):
   r+S.card*cos (201/10000)≤(B \ S).card*(1+501/10000:ℝ):=by
 have h₁:=Finset.sum_le_sum hc
 have h₂:(∑ a∈B \ S,w a)≤∑ _a∈B \ S,(1+501/10000:ℝ):=
   Finset.sum_le_sum (fun a ha => hb a (Finset.mem_sdiff.mp ha).1)
 rw [Finset.sum_const,nsmul_eq_mul] at h₁ h₂
 rw [← Finset.sum_sdiff hs] at hr
 linarith
namespace UnitRim
variable {m:ℕ} [NeZero m] (R:UnitRim m)
private def Receipt (c:P2) (z:P2×P2):Prop:=
 R.weight c z.1 z.2≤ -cos (201/10000)∧
 ∀ k,∀ x∈segment ℝ z.1 z.2,x∈R.cell k→
   cos (201/10000)≤ ⟪z.1 - z.2,R.tangent k⟫_ℝ
lemma run_receipt {p q c:P2} {i j:Fin m} (hc:∀ k,7/2≤ R.offset k c)
   (hu:dist p (R.q i)=1) (hv:dist q (R.q (finRotate m j))=1)
   (hgap:j= i∨j= finRotate m i) (hd:dist p q=1)
   (hs:∀ k,1≤ dist p (R.q k)) (ht:∀ k,1≤ dist q (R.q k))
   (hp:∀ k,0≤ R.offset k p) (hq:∀ k,0≤ R.offset k q):
   R.Receipt c (q,p):=by
 obtain ⟨ha,hw⟩:=R.run_edge hc hu hv hgap hd hs ht hp hq R.turn_le le_rfl
 have hh:R.offset (R.chart p) p≤2:=by
   obtain ⟨k,_,_,_,_,hk,_⟩:=R.foot_chart hu hs hp
   exact (R.chart_min p k).trans (by linarith)
 rw [show (201:ℝ)/100*(1/100)=201/10000 by norm_num] at ha hw
 refine ⟨?_,fun k x hx hk => ?_⟩
 · change R.weight c q p≤_
   rw [R.weight_reverse hc hh hd.le]
   exact neg_le_neg hw
 · change x∈segment ℝ q p at hx
   rw [segment_symm] at hx
   exact ha k x hx hk
lemma layer_chart {p:P2} (hs:∀ k,0≤ R.offset k p) (hd:∃ k,R.offset k p≤2):
   p∈R.cell (R.chart p)∧R.offset (R.chart p) p≤2:=by
 obtain ⟨k,hk⟩:=hd
 have h:=(R.chart_min p k).trans hk
 exact ⟨⟨hs _,by linarith,R.chart_min p⟩,h⟩
theorem short_closure {V:Finset P2} {E:Finset (P2×P2)} (hE:NonCrossing V E)
   (hu:∀ z∈E,dist z.1 z.2=1)
   (hs:∀ p∈V,∀ q∈V,p≠q→1≤ dist p q)
   (ht:¬ ∃ p∈V,∃ q∈V,∃ r∈V,dist p q=1∧dist q r=1∧dist p r=1)
   (hside:∀ p∈V,∀ k,0≤ R.offset k p)
   (hdepth:∀ p∈V,∃ k,R.offset k p≤2)
   {F S:Finset {z // z∈E}} (hf:F∈orbitsOf hE.toCombMap.phi)
   (hturn:hE.toCombMap.faceTurn F= -1)
   (hS:S⊆F) {c:P2} (hr:∀ d∈S,R.Receipt c d.1)
   (hl:F.card≤6) (hn:2≤ S.card):
   (S.card:ℝ)*cos (81/1000)+1 - 174/100*(81/1000)≤(F \ S).card:=by
 obtain ⟨b,hb⟩:=Finset.card_pos.mp (by omega:0 < S.card)
 let j:=R.chart b.1.1
 apply closure_on_face hE hu hs ht hf hturn (by norm_num)
   (by linarith [Real.pi_gt_three]) ((R.angle j).toReal+π) hS
 intro a ha
 have hstep (d:{z // z∈E}):dist d.1.1 (hE.toCombMap.phi d).1.1=1:=by
   rw [hE.toCombMap.phi_fst]
   exact hu _ d.2
 have hd:=short_orbit_dist hf (fun d => d.1.1) hstep hl (hS ha) (hS hb)
 have chart' (d:{z // z∈E}):=
   R.layer_chart (hside _ (hE.mem_V _ d.2).1) (hdepth _ (hE.mem_V _ d.2).1)
 obtain ⟨hi,hp⟩:=chart' a
 obtain ⟨hj,hq⟩:=chart' b
 rw [angleVector_add_pi,inner_neg_right,← inner_neg_left,neg_sub]
 exact R.short_alignment hi hj hp hq hd (by rw [← dist_eq_norm]; exact hu _ a.2)
   ((hr a ha).2 _ _ (left_mem_segment ℝ _ _) hi)
theorem deep_face {V:Finset P2} {E:Finset (P2×P2)} (hE:NonCrossing V E)
   (hu:∀ z∈E,dist z.1 z.2=1)
   (hs:∀ p∈V,∀ q∈V,p≠q→1≤ dist p q)
   (ht:¬ ∃ p∈V,∃ q∈V,∃ r∈V,dist p q=1∧dist q r=1∧dist p r=1)
   (hside:∀ p∈V,∀ k,0≤ R.offset k p)
   (hdepth:∀ p∈V,∃ k,R.offset k p≤2)
   {F S:Finset {z // z∈E}} (hf:F∈orbitsOf hE.toCombMap.phi)
   (hturn:hE.toCombMap.faceTurn F= -1)
   {c:P2} (hc:∀ k,7/2≤ R.offset k c)
   (hz:(∑ e∈F,dartArgument (asComplex c) e.1)=0)
   (hS:S⊆F) (hr:∀ d∈S,R.Receipt c d.1) (hl:5≤ F.card):
   4+S.card≤ F.card∨(S.card=2∧F.card=5):=by
 let w (a:{z // z∈E}):=R.weight c a.1.1 a.1.2
 have hw:0≤∑ a∈F,w a:=by
   unfold w
   rw [R.orbit_weight hE.toCombMap hf c,hz,zero_div]
 have hb (a:{z // z∈E}) (_:a∈F):w a≤1+501/10000:=by
   obtain ⟨hp,hq,_⟩:=hE.mem_V _ a.2
   obtain ⟨hi,h₁⟩:=R.layer_chart (hside _ hp) (hdepth _ hp)
   obtain ⟨hj,h₂⟩:=R.layer_chart (hside _ hq) (hdepth _ hq)
   exact (abs_le.mp (R.weight_bar hc hi hj h₁ h₂ (hu _ a.2) R.turn_le).1).2.trans
     (by norm_num)
 have h:=weight_budget w hS hw hb (fun d hd => (hr d hd).1)
 rw [zero_add] at h
 have hcard:=Finset.card_sdiff_add_card_eq_card hS
 have he:=deep_count (by omega) h (fun _ hn =>
   R.short_closure hE hu hs ht hside hdepth hf hturn hS hr (by omega) hn)
 omega
end UnitRim
lemma short_block {V:Finset P2} {P:Set P2} {E:Finset (P2×P2)} (M:CombMap V E)
   {F:Finset {z // z∈E}} (hf:F∈orbitsOf M.phi)
   {x y:{z // z∈E}} (hx:x∈F) (hx₁:x.1.1∉P) (hx₂:x.1.2∈P)
   (hy:∀ a∈F,a.1.1∈P→a.1.2∉P→a= y)
   (A:Finset {z // z∈E})
   (ha:∀ d,d∈A↔d∈F∧d.1.1∈P∧d.1.2∈P)
   (hn:A.Nonempty):
   ∃ a∈A,a.1.1= x.1.2∧(A.card=1→a.1.2= y.1.1)∧
     (A.card=2→∃ b∈A,b≠a∧b.1.1= a.1.2∧b.1.2= y.1.1):=by
 have next (d) (hd:d∈F) (hp:d.1.2∈P):M.phi d∈A∨M.phi d= y:=by
   have hm:M.phi d∈F:=by
     obtain ⟨z,rfl⟩:=(mem_orbitsOf_iff _).mp hf
     exact (mem_orbitOf_iff _).mpr (((mem_orbitOf_iff _).mp hd).trans ⟨1,by simp⟩)
   have h₁:(M.phi d).1.1∈P:=by rw [M.phi_fst]; exact hp
   by_cases h:(M.phi d).1.2∈P
   · exact Or.inl ((ha _).mpr ⟨hm,h₁,h⟩)
   · exact Or.inr (hy _ hm h₁ h)
 have nx:x∉A:=fun h => hx₁ ((ha _).mp h).2.1
 have step (d) (hd:d∈A):=next d ((ha _).mp hd).1 ((ha _).mp hd).2.2
 have first:M.phi x∈A:=by
   rcases next x hx hx₂ with h | h
   · exact h
   obtain ⟨a,h₀⟩:=hn
   obtain ⟨n,_,e⟩:=(face_period hf ((ha a).mp h₀).1).2 x hx
   have hcl (k:ℕ):M.phi^[k] a∈A:=by
     induction k with
     | zero => exact h₀
     | succ k ih =>
       rw [Function.iterate_succ_apply']
       exact (step _ ih).resolve_right (fun g => nx (M.phi.injective (g.trans h.symm) ▸ ih))
   exact (nx (e ▸ hcl n)).elim
 have ne (d):M.phi d≠d:=by
   intro e
   have g:=M.phi_fst d
   rw [e] at g
   exact (M.mem_V _ d.2).2.2 g
 let a:=M.phi x
 refine ⟨a,first,M.phi_fst x,?_,?_⟩
 · intro h
   have e:=(step a first).resolve_left fun g =>
     ne a (Finset.card_le_one.mp h.le _ g _ first)
   rw [← M.phi_fst a,e]
 · intro h
   have hc:(A.erase a).card=1:=by rw [Finset.card_erase_of_mem first,h]
   obtain ⟨b,hb⟩:=Finset.card_eq_one.mp hc
   obtain ⟨hne,hmem⟩:=Finset.mem_erase.mp (show b∈A.erase a by rw [hb]; simp)
   have other (d) (hd:d∈A):M.phi d∈A→M.phi d= b:=by
     intro g
     have hne':M.phi d≠a:=fun e => nx (M.phi.injective e ▸ hd)
     exact Finset.mem_singleton.mp (hb ▸ Finset.mem_erase.mpr ⟨hne',g⟩)
   have eb:=(step b hmem).resolve_left (fun g => ne b (other b hmem g))
   have ea:=other a first ((step a first).resolve_right
     (fun e => hne (M.phi.injective (eb.trans e.symm))))
   exact ⟨b,hmem,hne,by rw [← M.phi_fst a,ea],by rw [← M.phi_fst b,eb]⟩
lemma sector_parts {V P:Finset P2} {E:Finset (P2×P2)} (M:CombMap V E)
   {F:Finset {z // z∈E}} (hf:F∈orbitsOf M.phi)
   (hsp:(F.filter (fun d => (d.1.1∈P∧d.1.2∉P)∨(d.1.1∉P∧d.1.2∈P))).card=2):
   let A:=F.filter (fun d => d.1.1∈P∧d.1.2∈P)
   let B:=F.filter (fun d => d.1.1∉P∧d.1.2∉P)
   ∃ x∈F,∃ y∈F,x.1.1∈P∧x.1.2∉P∧y.1.1∉P∧y.1.2∈P∧
     (∀ a∈F,a.1.1∈P→a.1.2∉P→a= x)∧
     (∀ a∈F,a.1.1∉P→a.1.2∈P→a= y)∧
     F.card= A.card+B.card+2∧
     ∀ w:{z // z∈E}→ℝ,
       ∑ a∈F,w a=(∑ a∈A,w a)+(∑ a∈B,w a)+w x+w y:=by
 intro A B
 let X:=F.filter (fun d => d.1.1∈P∧d.1.2∉P)
 let Y:=F.filter (fun d => d.1.1∉P∧d.1.2∈P)
 have e:X.card= Y.card:=equal_spoke_counts_on_orbit M P hf
 have d:Disjoint X Y:=Finset.disjoint_left.mpr fun _ h g =>
   (Finset.mem_filter.mp g).2.1 (Finset.mem_filter.mp h).2.1
 have h:(X∪Y).card=2:=by rw [Finset.filter_or] at hsp; exact hsp
 rw [Finset.card_union_of_disjoint d] at h
 obtain ⟨x,hx⟩:=Finset.card_eq_one.mp (show X.card=1 by omega)
 obtain ⟨y,hy⟩:=Finset.card_eq_one.mp (show Y.card=1 by omega)
 obtain ⟨hx',hx₁,hx₂⟩:=Finset.mem_filter.mp (show x∈X by rw [hx]; simp)
 obtain ⟨hy',hy₁,hy₂⟩:=Finset.mem_filter.mp (show y∈Y by rw [hy]; simp)
 have hab:Disjoint A B:=Finset.disjoint_left.mpr fun _ h g =>
   (Finset.mem_filter.mp g).2.1 (Finset.mem_filter.mp h).2.1
 have hd:Disjoint (A∪B) (X∪Y):=by
   apply Finset.disjoint_left.mpr
   simp only [A,B,X,Y,Finset.mem_union,Finset.mem_filter]
   grind
 have hf':F=(A∪B)∪(X∪Y):=by
   ext a
   simp only [A,B,X,Y,Finset.mem_union,Finset.mem_filter]
   tauto
 refine ⟨x,hx',y,hy',hx₁,hx₂,hy₁,hy₂,?_,?_,?_,?_⟩
 · intro a ha h₁ h₂
   exact Finset.mem_singleton.mp (hx ▸ (show a∈X from Finset.mem_filter.mpr ⟨ha,h₁,h₂⟩))
 · intro a ha h₁ h₂
   exact Finset.mem_singleton.mp (hy ▸ (show a∈Y from Finset.mem_filter.mpr ⟨ha,h₁,h₂⟩))
 · rw [hf',Finset.card_union_of_disjoint hd,Finset.card_union_of_disjoint hab,
     Finset.card_union_of_disjoint d,h]
 · intro w
   rw [hf',Finset.sum_union hd,Finset.sum_union hab,Finset.sum_union d,hx,hy,
     Finset.sum_singleton,Finset.sum_singleton,← add_assoc]
namespace UnitRim
variable {m:ℕ} [NeZero m] (R:UnitRim m)
private def Run (z:P2×P2):Prop:=
 ∃ i j,dist z.1 (R.q i)=1∧dist z.2 (R.q (finRotate m j))=1∧
   (j= i∨j= finRotate m i)
theorem sector_face {V:Finset P2} {E:Finset (P2×P2)}
   (M:CombMap V E) (hv:R.pins⊆V)
   (hu:∀ z∈E,dist z.1 z.2=1)
   (hs:∀ p∈V,∀ q∈V,p≠q→1≤ dist p q)
   (ht:¬ ∃ p∈V,∃ q∈V,∃ r∈V,dist p q=1∧dist q r=1∧dist p r=1)
   (hside:∀ p∈V,∀ k,0≤ R.offset k p)
   (hdepth:∀ p∈V,∃ k,R.offset k p≤2)
   {F S:Finset {z // z∈E}} (hf:F∈orbitsOf M.phi)
   (hl:4≤ F.card)
   (hsp:(F.filter (fun d => (d.1.1∈R.pins∧d.1.2∉R.pins) ∨
     (d.1.1∉R.pins∧d.1.2∈R.pins))).card=2)
   (ha:(F.filter (fun d => d.1.1∈R.pins∧d.1.2∈R.pins)).Nonempty)
   (hrim:∀ d∈F,d.1.1∈R.pins→d.1.2∈R.pins→
     ∃ i,d.1=(R.q (finRotate m i),R.q i))
   {c:P2} (hc:∀ k,7/2≤ R.offset k c)
   (hz:(∑ e∈F,dartArgument (asComplex c) e.1)=0)
   (hS:S⊆F.filter (fun d => d.1.1∉R.pins∧d.1.2∉R.pins))
   (hr:∀ d∈S,R.Receipt c d.1):
   let B:=F.filter (fun d => d.1.1∉R.pins∧d.1.2∉R.pins)
   2+S.card≤ B.card∨(S.card=0∧B.card=1∧∀ d∈B,R.Run d.1):=by
 intro B
 let A:=F.filter (fun d => d.1.1∈R.pins∧d.1.2∈R.pins)
 let w (a:{z // z∈E}):=R.weight c a.1.1 a.1.2
 obtain ⟨x,hx,y,hy,hx₁,hx₂,hy₁,hy₂,ux,uy,hcard,hsum⟩:=
   sector_parts M hf hsp
 change F.card= A.card+B.card+2 at hcard
 have pos:0 < A.card:=Finset.card_pos.mpr ha
 have rim (d) (hd:d∈A):=hrim d (Finset.mem_filter.mp hd).1
   (Finset.mem_filter.mp hd).2.1 (Finset.mem_filter.mp hd).2.2
 have sep {p:P2} (hp:p∈V) (hn:p∉R.pins) (i:Fin m):1≤ dist p (R.q i):=
   hs _ hp _ (hv (R.pin_mem i)) (fun e => hn (e.symm ▸ R.pin_mem i))
 have pin (i:Fin m):R.offset (R.chart (R.q i)) (R.q i)≤2:=
   (R.chart_min _ i).trans (by simp [offset])
 have wh:(∑ a∈A,w a)= -(A.card:ℝ):=by
   calc
     _=∑ _a∈A,(-1:ℝ):=by
       apply Finset.sum_congr rfl
       intro a h
       obtain ⟨i,e⟩:=rim a h
       unfold w
       rw [e]
       change R.weight c (R.q (finRotate m i)) (R.q i)=_
       rw [R.weight_reverse hc (pin i) (by rw [dist_comm,R.dist_side]),R.weight_rim hc]
     _=_:=by simp
 have px:=(M.mem_V _ x.2).2.1
 have py:=(M.mem_V _ y.2).1
 have wx:w x≤1/2:=by
   obtain ⟨i,_,e⟩:=Finset.mem_image.mp hx₁
   have d:dist x.1.2 (R.q i)=1:=by rw [e,dist_comm]; exact hu _ x.2
   unfold w
   rw [← e]
   exact (abs_le.mp (R.weight_spoke hc i d (sep px hx₂) (hside _ px))).2
 have wy:w y≤1/2:=by
   obtain ⟨i,_,e⟩:=Finset.mem_image.mp hy₂
   have d:dist y.1.1 (R.q i)=1:=by rw [e]; exact hu _ y.2
   unfold w
   rw [← e,R.weight_reverse hc (pin i) (by rw [dist_comm,d])]
   exact neg_le.mp ((abs_le.mp (R.weight_spoke hc i d (sep py hy₁) (hside _ py))).1)
 have ws:(A.card:ℝ) - 1≤∑ a∈B,w a:=by
   have e:(∑ a∈F,w a)=0:=by
     unfold w
     rw [R.orbit_weight M hf c,hz,zero_div]
   have h:(∑ a∈F,w a)=(∑ a∈A,w a)+(∑ a∈B,w a)+w x+w y:=hsum w
   linarith
 have wb (a) (_:a∈B):w a≤1+501/10000:=by
   obtain ⟨hp,hq,_⟩:=M.mem_V _ a.2
   obtain ⟨hi,h₁⟩:=R.layer_chart (hside _ hp) (hdepth _ hp)
   obtain ⟨hj,h₂⟩:=R.layer_chart (hside _ hq) (hdepth _ hq)
   exact (abs_le.mp (R.weight_bar hc hi hj h₁ h₂ (hu _ a.2) R.turn_le).1).2.trans
     (by norm_num)
 have h:=weight_budget w (show S⊆B from hS) ws wb (fun d hd => (hr d hd).1)
 have hcount:=Finset.card_sdiff_add_card_eq_card (show S⊆B from hS)
 have bound:1≤ B.card∧(B.card=1→A.card≤2∧S.card=0):=by
   have l:=mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos
     (x:=201/10000)) (Nat.cast_nonneg (α:=ℝ) S.card)
   have h₁:(1:ℝ)≤ A.card:=by exact_mod_cast pos
   constructor
   · by_contra! h'
     have h₂:(2:ℝ)≤ A.card:=by exact_mod_cast (show 2≤ A.card by omega)
     rw [show (B \ S).card=0 by omega,Nat.cast_zero] at h
     linarith
   · intro h'
     have h₂:((B \ S).card:ℝ)≤1:=by exact_mod_cast (show (B \ S).card≤1 by omega)
     have h₃:A.card < 3:=by exact_mod_cast (show (A.card:ℝ) < 3 by linarith)
     refine ⟨by omega,?_⟩
     by_contra h₄
     rw [show (B \ S).card=0 by omega,Nat.cast_zero] at h
     have h₅:(S.card:ℝ)=1:=by exact_mod_cast (show S.card=1 by omega)
     linarith
 obtain ⟨a,ha',ea,ea₁,ea₂⟩:=short_block (P:=(R.pins:Set P2)) M hf hy hy₁ hy₂ ux
   A (fun _ => Finset.mem_filter) ha
 obtain ⟨b,hb,eb,eb₁,eb₂⟩:=short_block (P:=(R.pins:Set P2)ᶜ) M hf hx
   (fun h => h hx₁) hx₂ (fun d hd h₁ h₂ => uy d hd h₁ (not_not.mp h₂))
   B (fun _ => Finset.mem_filter) (Finset.card_pos.mp bound.1)
 obtain ⟨j,ej⟩:=rim a ha'
 have ey:y.1.2= R.q (finRotate m j):=ea.symm.trans (congrArg Prod.fst ej)
 have dy:dist y.1.1 (R.q (finRotate m j))=1:=by rw [← ey]; exact hu _ y.2
 have dx (i) (e:x.1.1= R.q i):dist x.1.2 (R.q i)=1:=by
   rw [← e,dist_comm]; exact hu _ x.2
 have ex (e:A.card=1):x.1.1= R.q j:=(ea₁ e).symm.trans (congrArg Prod.snd ej)
 by_cases hc₁:B.card=1
 · obtain ⟨h₂,h₃⟩:=bound.2 hc₁
   refine Or.inr ⟨h₃,hc₁,?_⟩
   intro d hd
   rw [Finset.card_le_one.mp hc₁.le d hd b hb]
   have ep:b.1.2= y.1.1:=eb₁ hc₁
   have g:∃ i,x.1.1= R.q i∧(j= i∨j= finRotate m i):=by
     rcases (show A.card=1∨A.card=2 by omega) with e | e
     · exact ⟨j,ex e,Or.inl rfl⟩
     obtain ⟨d,hd,_,e₁,e₂⟩:=ea₂ e
     obtain ⟨i,ei⟩:=rim d hd
     exact ⟨i,e₂.symm.trans (congrArg Prod.snd ei),Or.inr (R.injective_q
       ((congrArg Prod.snd ej).symm.trans (e₁.symm.trans (congrArg Prod.fst ei))))⟩
   obtain ⟨i,ei,hg⟩:=g
   exact ⟨i,j,by rw [eb]; exact dx i ei,by rw [ep]; exact dy,hg⟩
 rcases gap_count pos (by omega) h with g | ⟨h₁,h₂,h₃⟩
 · exact Or.inl (by omega)
 obtain ⟨d,hd,hne,ed,ed'⟩:=eb₂ (by omega)
 have hxp:=dx j (ex h₁)
 have hpq:1≤ dist x.1.2 y.1.1:=by
   apply hs _ px _ py
   intro e
   rw [← e] at dy
   exact ht ⟨_,px,_,hv (R.pin_mem j),_,hv (R.pin_mem _),hxp,
     (dist_comm _ _).trans (R.dist_side j),dy⟩
 have hboth:b∈S∨d∈S:=by
   by_contra! h'
   have hle:(B \ S).card≤1:=h₃.le
   exact hne (Finset.card_le_one.mp hle d (Finset.mem_sdiff.mpr ⟨hd,h'.2⟩)
     b (Finset.mem_sdiff.mpr ⟨hb,h'.1⟩))
 have hj:=R.layer_chart (hside _ px) (hdepth _ px)
 have hk:=R.layer_chart (hside _ py) (hdepth _ py)
 exfalso
 rcases hboth with g | g
 · refine R.short_gap_impossible hxp dy (sep px hx₂) (sep py hy₁) (hside _ px) (hside _ py)
     hpq (v:=b.1.1 - b.1.2) (by rw [← dist_eq_norm]; exact hu _ b.2) ?_ (Or.inl hj.1)
     ((hr b g).2 _ _ (left_mem_segment ℝ _ _) (by rw [eb]; exact hj.1))
   rw [eb,sub_add_sub_cancel,← ed,← ed',← dist_eq_norm,dist_comm]
   exact hu _ d.2
 · refine R.short_gap_impossible hxp dy (sep px hx₂) (sep py hy₁) (hside _ px) (hside _ py)
     hpq (v:=d.1.1 - d.1.2) (by rw [← dist_eq_norm]; exact hu _ d.2) ?_ (Or.inr hk.1)
     ((hr d g).2 _ _ (right_mem_segment ℝ _ _) (by rw [ed']; exact hk.1))
   rw [ed',ed,add_comm,sub_add_sub_cancel,← eb,← dist_eq_norm,dist_comm]
   exact hu _ b.2
end UnitRim
lemma unit_quad {p q x y:P2}
   (hpq:dist p q=1) (hpx:dist p x=1) (hxy:dist x y=1) (hyq:dist y q=1)
   (h₁:1≤ dist p y) (h₂:1≤ dist x q):y - q= x - p:=by
 let e:=q - p
 let w:=x - p
 let z:=y - p
 have he:‖e‖=1:=by rw [← dist_eq_norm,dist_comm,hpq]
 have hw:‖w‖=1:=by rw [← dist_eq_norm,dist_comm,hpx]
 have hz:1≤‖z‖:=by rwa [← dist_eq_norm,dist_comm]
 have hv:1≤‖w-e‖:=by rwa [show w-e= x-q by unfold w e; abel,← dist_eq_norm]
 have ha:‖z-e‖=1:=by rw [show z-e= y-q by unfold z e; abel,← dist_eq_norm,hyq]
 have hb:‖z-w‖=1:=by rw [show z-w= y-x by unfold z w; abel,← dist_eq_norm,dist_comm,hxy]
 have hze:=norm_sub_sq_real z e
 have hzw:=norm_sub_sq_real z w
 rw [ha,he] at hze
 rw [hb,hw] at hzw
 have hzv:⟪z,w-e⟫_ℝ=0:=by rw [inner_sub_right]; linarith
 let t:=z - (e+w)
 have hzt:⟪z,t⟫_ℝ=0:=by
   rw [inner_sub_right,inner_add_right,real_inner_self_eq_norm_sq]; linarith
 have hvt:⟪w-e,t⟫_ℝ=0:=by
   rw [inner_sub_right,real_inner_comm z,hzv,inner_add_right,inner_sub_left w e e,inner_sub_left w e w,
     real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,he,hw,real_inner_comm e w]
   ring
 have hd:det2 z (w-e)≠0:=by
   intro h
   have hh:=UnitRim.det_sq z (w-e)
   rw [h,hzv] at hh
   have hpos:0 < ‖z‖^2*‖w-e‖^2:=
     mul_pos (pow_pos (by linarith) _) (pow_pos (by linarith) _)
   linarith
 have h₆:=det2_mul_det2 z (w-e) t (w-e)
 rw [hzt,hvt,zero_mul,mul_zero,sub_zero] at h₆
 have h₇:=(mul_eq_zero.mp h₆).resolve_left hd
 have h₈:=det2_mul_det2 t (w-e) t (w-e)
 rw [h₇,zero_mul,hvt,mul_zero,sub_zero,
   real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h₈
 have ht:‖t‖^2=0:=
   (mul_eq_zero.mp h₈.symm).resolve_right (pow_ne_zero _ (by linarith))
 have et:z= e+w:=sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ht))
 rw [show y-q= z-e by unfold z e; abel,et,add_sub_cancel_left]
lemma next_mem_face {α:Type*} [Fintype α] {φ:Equiv.Perm α} {F:Finset α}
   (hf:F∈orbitsOf φ) {a:α} (ha:a∈F):φ a∈F:=by
 obtain ⟨z,rfl⟩:=(mem_orbitsOf_iff _).mp hf
 exact (mem_orbitOf_iff _).mpr (((mem_orbitOf_iff _).mp ha).trans ⟨1,by simp⟩)
lemma short_diagonal {V:Finset P2} {E:Finset (P2×P2)} (hE:NonCrossing V E)
   (hu:∀ z∈E,dist z.1 z.2=1)
   (hs:∀ p∈V,∀ q∈V,p≠q→1≤ dist p q)
   (ht:¬ ∃ p∈V,∃ q∈V,∃ r∈V,dist p q=1∧dist q r=1∧dist p r=1)
   {F:Finset {z // z∈E}} (hf:F∈orbitsOf hE.toCombMap.phi)
   (hturn:hE.toCombMap.faceTurn F= -1)
   (hl:F.card≤5) {a:{z // z∈E}} (ha:a∈F):
   1≤ dist a.1.1 (hE.toCombMap.phi a).1.2:=by
 let M:=hE.toCombMap
 apply hs _ (M.mem_V _ a.2).1 _ (M.mem_V _ (M.phi a).2).2.1
 intro e
 have he:M.phi a= M.alpha a:=Subtype.ext (Prod.ext (M.phi_fst a) e.symm)
 have hr:M.cornerExcess a=π:=by
   have h:=hE.cornerExcess_eq_gap a
   change M.cornerExcess a= dartGap (M.alpha a).1 (M.phi a).1 - π at h
   rw [h,he]
   simp [dartGap]
   ring
 have hh:(∑ _b∈F.erase a,-(2*π/3))≤∑ b∈F.erase a,M.cornerExcess b:=
   Finset.sum_le_sum fun b _ => by
     have h:-M.cornerExcess b < 2*π/3:=(corner_bounds hE hu hs ht b).2
     linarith
 have heq:=M.sum_cornerExcess hf
 rw [← Finset.sum_erase_add _ _ ha,hr,show M.faceTurn F= -1 from hturn] at heq
 push_cast at heq
 rw [Finset.sum_const,nsmul_eq_mul] at hh
 have hc:((F.erase a).card:ℝ)≤4:=by
   exact_mod_cast (show (F.erase a).card≤4 by rw [Finset.card_erase_of_mem ha]; omega)
 linarith [Real.pi_pos,mul_le_mul_of_nonneg_right hc Real.pi_pos.le]
namespace UnitRim
variable {m:ℕ} [NeZero m] (R:UnitRim m)

/- Rhombi, pentagons and transfers across their top edges -/
private structure Layer (V:Finset P2):Prop where
 pins:R.pins⊆V
 sep:∀ p∈V,∀ q∈V,p≠q→1≤ dist p q
 tri:¬ ∃ p∈V,∃ q∈V,∃ r∈V,dist p q=1∧dist q r=1∧dist p r=1
 side:∀ p∈V,∀ k,0≤ R.offset k p
 depth:∀ p∈V,∃ k,R.offset k p≤2
private def Top (z:P2×P2):Prop:=
 ∃ (p t:P2) (i j k:Fin m),p∈R.cell i∧R.offset i p≤2∧dist p z.2=1∧
   z.1∈R.cell j∧z.2∈R.cell k∧
   168/100≤ R.offset j z.1∧168/100≤ R.offset k z.2∧
   ‖t‖=1∧cos (352/10000)≤ ⟪t,R.tangent i⟫_ℝ∧
   cos (16/1000)≤ ⟪z.1-z.2,t⟫_ℝ
namespace Layer
variable {R} {V:Finset P2} (L:R.Layer V)
include L
lemma pin_sep {p:P2} (hp:p∈V \ R.pins) (i:Fin m):1≤ dist p (R.q i):=
 L.sep _ (Finset.mem_sdiff.mp hp).1 _ (L.pins (R.pin_mem i))
   (fun e => (Finset.mem_sdiff.mp hp).2 (e.symm ▸ R.pin_mem i))
lemma chart_data {p:P2} (hp:p∈V \ R.pins):
   p∈R.cell (R.chart p)∧R.offset (R.chart p) p≤2:=
 R.layer_chart (L.side _ (Finset.mem_sdiff.mp hp).1) (L.depth _ (Finset.mem_sdiff.mp hp).1)
lemma foot_height {p:P2} {i:Fin m} (hp:p∈V \ R.pins) (hu:dist p (R.q i)=1):
   R.offset (R.chart p) p≤1:=by
 obtain ⟨k,_,_,_,_,h,_⟩:=R.foot_chart hu (L.pin_sep hp) (L.side _ (Finset.mem_sdiff.mp hp).1)
 exact (R.chart_min _ k).trans h
lemma receipt {p q c:P2} (hc:∀ k,7/2≤ R.offset k c)
   (hp:p∈V \ R.pins) (hq:q∈V \ R.pins) (hd:dist p q=1) (h:R.Run (p,q)):
   R.Receipt c (q,p):=by
 obtain ⟨_,_,hu,hv,hgap⟩:=h
 exact R.run_receipt hc hu hv hgap hd (L.pin_sep hp) (L.pin_sep hq)
   (L.side _ (Finset.mem_sdiff.mp hp).1) (L.side _ (Finset.mem_sdiff.mp hq).1)
lemma foot_bar {p q:P2} {i j:Fin m} (hp:p∈V \ R.pins) (hq:q∈V \ R.pins)
   (hu:dist p (R.q i)=1) (hv:dist q (R.q j)=1) (hd:dist p q=1):
   R.Run (p,q)∨R.Run (q,p):=by
 have hn:i≠j:=by
   rintro rfl
   exact L.tri ⟨_,(Finset.mem_sdiff.mp hp).1,_,(Finset.mem_sdiff.mp hq).1,_,
     L.pins (R.pin_mem i),hd,hv,hu⟩
 have h:=R.foot_edge_indices hn hu hv hd (L.pin_sep hp) (L.pin_sep hq)
   (L.side _ (Finset.mem_sdiff.mp hp).1) (L.side _ (Finset.mem_sdiff.mp hq).1)
 simp only [← finRotate_apply] at h
 rcases h with g | g | g | g
 · exact Or.inl ⟨i,i,hu,g ▸ hv,Or.inl rfl⟩
 · exact Or.inl ⟨i,finRotate m i,hu,g ▸ hv,Or.inr rfl⟩
 · exact Or.inr ⟨j,j,hv,g ▸ hu,Or.inl rfl⟩
 · exact Or.inr ⟨j,finRotate m j,hv,g ▸ hu,Or.inr rfl⟩
lemma high_side {p x e:P2} (hp:p∈V \ R.pins) (hx:x∈V \ R.pins)
   (hh:R.offset (R.chart p) p≤1) (hu:dist p x=1) (he:‖e‖=1)
   (hl:1≤‖x-p-e‖) (hr:1≤‖x-p+e‖)
   (ha:cos (201/10000)≤ ⟪e,R.tangent (R.chart p)⟫_ℝ):
   168/100≤ R.offset (R.chart x) x:=by
 let w:=x-p
 have hw:‖w‖=1:=by rw [← dist_eq_norm,dist_comm,hu]
 obtain ⟨hi,h₁⟩:=L.chart_data hp
 obtain ⟨hj,h₂⟩:=L.chart_data hx
 have eq:p+w= x:=by unfold w; abel
 have hj':p+w∈R.cell (R.chart x):=by rw [eq]; exact hj
 have h₂':R.offset (R.chart x) (p+w)≤2:=by rw [eq]; exact h₂
 have hin:0≤ det2 e w:=by
   by_contra! h
   have hneg (a:P2):det2 a (-w)= -det2 a w:=by
     simp only [det2,PiLp.neg_apply]; ring
   have h':=rhombus_rise (t:=R.tangent (R.chart p)) (w:=-w)
     (norm_angleVector _) he (by rw [norm_neg,hw])
     (by rw [show -w - e= -(w+e) by abel,norm_neg]; exact hr)
     (by rw [show -w+e= -(w-e) by abel,norm_neg]; exact hl)
     (by rw [hneg]; linarith) ha
   rw [hneg] at h'
   have hlow:=R.foot_offset (L.pin_sep hx) (L.side _ (Finset.mem_sdiff.mp hx).1) (R.chart x)
   have hupper:=(R.unit_depth_change hi hj' h₁ h₂' hw).2
   rw [eq] at hupper
   linarith
 have h:=R.rhombus_depth hi hj' h₁ h₂' (L.pin_sep hp) he hw hl hr hin ha
 rw [eq] at h
 linarith
lemma quad_top {p q x y c:P2} (hp:p∈V \ R.pins) (hq:q∈V \ R.pins)
   (hx:x∈V \ R.pins) (hy:y∈V \ R.pins)
   (hpq:dist p q=1) (hpx:dist p x=1) (hxy:dist x y=1) (hyq:dist y q=1)
   (h₁:1≤ dist p y) (h₂:1≤ dist x q)
   (hr:R.Run (p,q)) (ha:R.Receipt c (q,p)):R.Top (y,x):=by
 have eq:=unit_quad hpq hpx hxy hyq h₁ h₂
 have et:y-x= q-p:=by rw [show y-x=(y-q)+(q-x) by abel,eq]; abel
 have he:‖q-p‖=1:=by rw [← dist_eq_norm,dist_comm,hpq]
 have hl:1≤‖x-p-(q-p)‖:=by rwa [sub_sub_sub_cancel_right,← dist_eq_norm]
 have hu:1≤‖x-p+(q-p)‖:=by
   rw [← eq,sub_add_sub_cancel,← dist_eq_norm,dist_comm]; exact h₁
 obtain ⟨_,_,hp',hq',_⟩:=hr
 have h₃:=ha.2 _ _ (right_mem_segment ℝ _ _) (L.chart_data hp).1
 have h₄:=ha.2 _ _ (left_mem_segment ℝ _ _) (L.chart_data hq).1
 have h₅:=L.high_side hp hx (L.foot_height hp hp') hpx he hl hu h₃
 have h₆:=L.high_side hq hy (L.foot_height hq hq') ((dist_comm _ _).trans hyq) he
   (by rw [eq]; exact hl) (by rw [eq]; exact hu) h₄
 refine ⟨p,q-p,_,_,_,(L.chart_data hp).1,(L.chart_data hp).2,hpx,
   (L.chart_data hy).1,(L.chart_data hx).1,h₆,h₅,he,?_,?_⟩
 · exact (Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num)
     (by linarith [Real.pi_gt_three]) (by norm_num)).trans h₃
 · change cos _≤ ⟪y-x,q-p⟫_ℝ
   rw [et,real_inner_self_eq_norm_sq,he,one_pow]
   exact Real.cos_le_one _
end Layer
end UnitRim
namespace UnitRim.Layer
variable {m:ℕ} [NeZero m] {R:UnitRim m} {V:Finset P2} (L:R.Layer V)
include L
lemma pent_top {p z q x y c:P2}
   (hp:p∈V \ R.pins) (hz:z∈V \ R.pins) (hq:q∈V \ R.pins)
   (hx:x∈V \ R.pins) (hy:y∈V \ R.pins)
   (hpz:dist p z=1) (hzq:dist z q=1)
   (hpx:dist p x=1) (hxy:dist x y=1) (hyq:dist y q=1)
   (h₁:1≤ dist z x) (h₂:1≤ dist y z)
   (hr:R.Run (p,z)) (hs:R.Run (z,q))
   (ha:R.Receipt c (z,p)) (hb:R.Receipt c (q,z)):R.Top (y,x):=by
 obtain ⟨i,j,hp',hz',g⟩:=hr
 obtain ⟨k,l,hu,hq',g'⟩:=hs
 have sp:=L.side _ (Finset.mem_sdiff.mp hp).1
 have sz:=L.side _ (Finset.mem_sdiff.mp hz).1
 have sq:=L.side _ (Finset.mem_sdiff.mp hq).1
 have eq:k= finRotate m j:=R.unique_spoke hu hz' (L.pin_sep hz) sz
   (fun a b h h' e => L.tri ⟨_,(Finset.mem_sdiff.mp hz).1,_,L.pins (R.pin_mem a),_,
     L.pins (R.pin_mem b),h,e,h'⟩)
 subst k
 have he:=(R.run_ends hp' hz' g hpz (L.pin_sep hp) (L.pin_sep hz) sp sz R.turn_le le_rfl).2
 have hf:=(R.run_ends hu hq' g' hzq (L.pin_sep hz) (L.pin_sep hq) sz sq R.turn_le le_rfl).1
 rw [show (101:ℝ)/100*(1/100)=101/10000 by norm_num] at he hf
 have h₃:=ha.2 _ _ (right_mem_segment ℝ _ _) (L.chart_data hp).1
 have h₄:=hb.2 _ _ (left_mem_segment ℝ _ _) (L.chart_data hq).1
 have en:‖z-p‖=1:=by rw [← dist_eq_norm,dist_comm,hpz]
 have fn':‖q-z‖=1:=by rw [← dist_eq_norm,dist_comm,hzq]
 obtain ⟨t,ht,hd,ht₁,ht₂,ht₃,ht₄⟩:=R.base_direction en fn' he hf h₃ h₄
 have eu:p+(x-p)= x:=by abel
 have ev:q+(y-q)= y:=by abel
 obtain ⟨hk,hk'⟩:=L.chart_data hx
 obtain ⟨hl,hl'⟩:=L.chart_data hy
 have h:=R.pentagon_depth (u:=x-p) (v:=y-q) (z:=y-x)
   (k:=R.chart x) (l:=R.chart y)
   (L.chart_data hp).1 (L.chart_data hq).1 (by rw [eu]; exact hk) (by rw [ev]; exact hl)
   (L.foot_height hp hp') (L.foot_height hq hq') (by rw [eu]; exact hk') (by rw [ev]; exact hl')
   (L.pin_sep hp) (L.pin_sep hq) (by rw [eu]; exact L.pin_sep hx) (by rw [ev]; exact L.pin_sep hy)
   ht en fn' (by rw [← dist_eq_norm,dist_comm,hpx]) (by rw [← dist_eq_norm,hyq])
   (by rw [← dist_eq_norm,dist_comm,hxy]) ht₃ ht₄ ht₁ ht₂
   (by abel) (by rw [show q-p= z-p+(q-z) by abel]; exact hd)
   (by rw [eu,ev]) (by rw [sub_sub_sub_cancel_right,← dist_eq_norm,dist_comm]; exact h₁)
   (by rw [sub_add_sub_cancel,← dist_eq_norm]; exact h₂)
 rw [eu,ev] at h
 exact ⟨p,t,_,_,_,(L.chart_data hp).1,(L.chart_data hp).2,hpx,hl,hk,h.2.1,h.1,ht,ht₃,h.2.2⟩
end UnitRim.Layer
lemma two_marks_five {α:Type*} [Fintype α] {φ:Equiv.Perm α} {F S:Finset α}
   (hf:F∈orbitsOf φ) (hl:F.card=5) (hs:S⊆F) (hn:S.card=2):
   ∃ a∈S,φ a∈S∨φ (φ a)∈S:=by
 obtain ⟨a,b,hab,e⟩:=Finset.card_eq_two.mp hn
 have ha:a∈S:=by rw [e]; simp
 have hb:b∈S:=by rw [e]; simp
 obtain ⟨h,h'⟩:=face_period hf (hs ha)
 obtain ⟨n,hn',he⟩:=h' b (hs hb)
 have hc:φ (φ (φ (φ (φ a))))= a:=by
   change φ^[5] a= a
   rw [← hl,← h,Function.iterate_minimalPeriod]
 rw [hl] at hn'
 interval_cases n
 · exact (hab he).elim
 · exact ⟨a,ha,Or.inl (show φ a∈S from (show φ a= b from he).symm ▸ hb)⟩
 · exact ⟨a,ha,Or.inr (show φ (φ a)∈S from (show φ (φ a)= b from he).symm ▸ hb)⟩
 · change φ (φ (φ a))= b at he
   rw [he] at hc
   exact ⟨b,hb,Or.inr (by rw [hc]; exact ha)⟩
 · change φ (φ (φ (φ a)))= b at he
   rw [he] at hc
   exact ⟨b,hb,Or.inl (by rw [hc]; exact ha)⟩
namespace UnitRim.Layer
variable {m:ℕ} [NeZero m] {R:UnitRim m} {V:Finset P2} (L:R.Layer V)
include L
lemma quad_transfer {E:Finset (P2×P2)} (M:CombMap V E)
   (hu:∀ z∈E,dist z.1 z.2=1)
   {F:Finset {z // z∈E}} (hf:F∈orbitsOf M.phi) (hl:F.card=4)
   (hi:∀ a∈F,a.1.1∈V \ R.pins∧a.1.2∈V \ R.pins)
   (hd:∀ a∈F,1≤ dist a.1.1 (M.phi a).1.2)
   {c:P2} {a:{z // z∈E}} (ha:a∈F)
   (hr:R.Run (M.alpha a).1) (hs:R.Receipt c a.1):
   R.Top (M.alpha (M.phi (M.phi a))).1:=by
 let b:=M.phi a
 let d:=M.phi b
 let g:=M.phi d
 have hb:b∈F:=next_mem_face hf ha
 have h₁:b.1.1= a.1.2:=M.phi_fst _
 have h₂:d.1.1= b.1.2:=M.phi_fst _
 have h₃:g.1.1= d.1.2:=M.phi_fst _
 have h₄:a.1.1= g.1.2:=by
   have e:M.phi g= a:=by
     change M.phi^[4] a= a
     rw [← hl,← (face_period hf ha).1,Function.iterate_minimalPeriod]
   exact (congrArg (fun z => z.1.1) e.symm).trans (M.phi_fst _)
 have hdiag:1≤ dist b.1.1 d.1.2:=hd b hb
 rw [h₁] at hdiag
 have hmem:=hi d (next_mem_face hf hb)
 change R.Top (d.1.2,d.1.1)
 apply L.quad_top (hi a ha).2 (hi a ha).1 hmem.1 hmem.2 _ _ _ _ hdiag _ hr hs
 · rw [dist_comm]; exact hu _ a.2
 · rw [← h₁,h₂]; exact hu _ b.2
 · exact hu _ d.2
 · rw [← h₃,h₄]; exact hu _ g.2
 · rw [h₂,dist_comm]; exact hd a ha
lemma pent_transfer {E:Finset (P2×P2)} (M:CombMap V E)
   (hu:∀ z∈E,dist z.1 z.2=1)
   {F:Finset {z // z∈E}} (hf:F∈orbitsOf M.phi) (hl:F.card=5)
   (hi:∀ a∈F,a.1.1∈V \ R.pins∧a.1.2∈V \ R.pins)
   (hd:∀ a∈F,1≤ dist a.1.1 (M.phi a).1.2)
   {c:P2} {a:{z // z∈E}} (ha:a∈F)
   (hr:R.Run (M.alpha a).1) (hs:R.Receipt c a.1)
   (hr':R.Run (M.alpha (M.phi a)).1) (hs':R.Receipt c (M.phi a).1):
   R.Top (M.alpha (M.phi (M.phi (M.phi a)))).1:=by
 let b:=M.phi a
 let d:=M.phi b
 let g:=M.phi d
 let u:=M.phi g
 have hb:b∈F:=next_mem_face hf ha
 have hg:g∈F:=next_mem_face hf (next_mem_face hf hb)
 have h₁:b.1.1= a.1.2:=M.phi_fst _
 have h₂:d.1.1= b.1.2:=M.phi_fst _
 have h₃:g.1.1= d.1.2:=M.phi_fst _
 have h₄:u.1.1= g.1.2:=M.phi_fst _
 have h₅:M.phi u= a:=by
   change M.phi^[5] a= a
   rw [← hl,← (face_period hf ha).1,Function.iterate_minimalPeriod]
 have h₆:a.1.1= u.1.2:=(congrArg (fun z => z.1.1) h₅.symm).trans (M.phi_fst _)
 have ht:1≤ dist u.1.1 (M.phi u).1.2:=hd u (next_mem_face hf hg)
 rw [h₅,h₄,← h₁] at ht
 change R.Run (b.1.2,b.1.1) at hr'
 change R.Receipt c (b.1.1,b.1.2) at hs'
 change R.Run (a.1.2,a.1.1) at hr
 change R.Receipt c (a.1.1,a.1.2) at hs
 rw [← h₁] at hr hs
 change R.Top (g.1.2,g.1.1)
 apply L.pent_top (hi b hb).2 (hi b hb).1 (hi a ha).1 (hi g hg).1 (hi g hg).2
   _ _ _ _ _ _ ht hr' hr hs' hs
 · rw [dist_comm]; exact hu _ b.2
 · rw [h₁,dist_comm]; exact hu _ a.2
 · rw [← h₂,h₃]; exact hu _ d.2
 · exact hu _ g.2
 · rw [← h₄,h₆]; exact hu _ u.2
 · rw [h₃]; exact hd b hb
lemma pent_payment {E:Finset (P2×P2)} (M:CombMap V E)
   (hu:∀ z∈E,dist z.1 z.2=1)
   {F S:Finset {z // z∈E}} (hf:F∈orbitsOf M.phi) (hl:F.card=5)
   (hi:∀ a∈F,a.1.1∈V \ R.pins∧a.1.2∈V \ R.pins)
   (hd:∀ a∈F,1≤ dist a.1.1 (M.phi a).1.2)
   {c:P2} (hS:S⊆F) (hn:S.card=2)
   (hr:∀ a∈S,R.Run (M.alpha a).1∧R.Receipt c a.1)
   (hall:∀ a∈F,R.Run (M.alpha a).1→a∈S):
   ∃ d∈F,R.Run d.1∨R.Top (M.alpha d).1:=by
 obtain ⟨a,ha,g⟩:=two_marks_five hf hl hS hn
 have h (b) (hb:b∈S) (hg:M.phi b∈S):
     ∃ d∈F,R.Run d.1∨R.Top (M.alpha d).1:=
   ⟨_,next_mem_face hf (next_mem_face hf (hS hg)),Or.inr
     (L.pent_transfer M hu hf hl hi hd (hS hb) (hr _ hb).1 (hr _ hb).2
       (hr _ hg).1 (hr _ hg).2)⟩
 rcases g with g | g
 · exact h a ha g
 let b:=M.phi a
 let d:=M.phi b
 have hb:b∈F:=next_mem_face hf (hS ha)
 obtain ⟨i,_,hp,_,_⟩:=(hr a ha).1
 obtain ⟨_,j,_,hq,_⟩:=(hr d g).1
 change dist a.1.2 (R.q i)=1 at hp
 change dist d.1.1 (R.q (finRotate m j))=1 at hq
 rw [← M.phi_fst a] at hp
 rw [show d.1.1= b.1.2 from M.phi_fst b] at hq
 rcases L.foot_bar (hi b hb).1 (hi b hb).2 hp hq (hu _ b.2) with e | e
 · exact ⟨b,hb,Or.inl e⟩
 · exact h a ha (hall b hb e)
end UnitRim.Layer
namespace UnitRim
variable {m:ℕ} [NeZero m] (R:UnitRim m)
private noncomputable def payments (E:Finset (P2×P2)):Finset {z // z∈E}:=
 Finset.univ.filter fun d => d.1.1∉R.pins∧d.1.2∉R.pins∧
   (R.Run d.1∨R.Top d.1.swap)
lemma mem_payments {E:Finset (P2×P2)} {d:{z // z∈E}}:
   d∈R.payments E↔d.1.1∉R.pins∧d.1.2∉R.pins∧(R.Run d.1∨R.Top d.1.swap):=
 Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
namespace Layer
variable {R} {V:Finset P2} (L:R.Layer V)
include L
set_option maxHeartbeats 1000000 in
lemma incoming {E:Finset (P2×P2)} (M:CombMap V E)
   (hu:∀ z∈E,dist z.1 z.2=1)
   {c:P2} (hc:∀ k,7/2≤ R.offset k c)
   {a:{z // z∈E}} (hn:¬ R.Top a.1) (ha:M.alpha a∈R.payments E):
   (a.1.1∉R.pins∧a.1.2∉R.pins)∧R.Run (M.alpha a).1∧R.Receipt c a.1:=by
 have e:(M.alpha a).1= a.1.swap:=rfl
 rw [R.mem_payments,e,Prod.swap_swap] at ha
 rw [e]
 have hr:=ha.2.2.resolve_right hn
 obtain ⟨hp,hq,_⟩:=M.mem_V _ a.2
 refine ⟨⟨ha.2.1,ha.1⟩,hr,?_⟩
 have g:=L.receipt hc (p:=a.1.2) (q:=a.1.1)
   (Finset.mem_sdiff.mpr ⟨hq,ha.1⟩) (Finset.mem_sdiff.mpr ⟨hp,ha.2.1⟩)
   ((dist_comm _ _).trans (hu _ a.2)) hr
 rw [Prod.mk.eta] at g
 exact g
theorem deep_payments {E:Finset (P2×P2)} (hE:NonCrossing V E)
   (hu:∀ z∈E,dist z.1 z.2=1)
   {c:P2} (hc:∀ k,7/2≤ R.offset k c)
   {F:Finset {z // z∈E}} (hf:F∈orbitsOf hE.toCombMap.phi)
   (hl:4≤ F.card) (ht:hE.toCombMap.faceTurn F= -1)
   (hz:(∑ e∈F,dartArgument (asComplex c) e.1)=0)
   (hn:∀ d∈F,¬ R.Top d.1)
   (hi:∀ a∈F,a.1.1∉R.pins∧a.1.2∉R.pins):
   4+(F.filter (fun d => hE.toCombMap.alpha d∈R.payments E)).card ≤
     F.card+(F.filter (fun d => d∈R.payments E)).card:=by
 let M:=hE.toCombMap
 let S:=F.filter fun d => M.alpha d∈R.payments E
 let T:=F.filter fun d => d∈R.payments E
 change 4+S.card≤ F.card+T.card
 have hS:S⊆F:=Finset.filter_subset _ _
 have hr (a) (ha:a∈S):=
   (L.incoming M hu hc (hn a (hS ha)) (Finset.mem_filter.mp ha).2).2
 have hmem (a) (ha:a∈F):a.1.1∈V \ R.pins∧a.1.2∈V \ R.pins:=
   ⟨Finset.mem_sdiff.mpr ⟨(M.mem_V _ a.2).1,(hi a ha).1⟩,
     Finset.mem_sdiff.mpr ⟨(M.mem_V _ a.2).2.1,(hi a ha).2⟩⟩
 have pay (a) (ha:a∈F) (hp:R.Run a.1∨R.Top (M.alpha a).1):a∈T:=
   Finset.mem_filter.mpr ⟨ha,R.mem_payments.mpr ⟨(hi _ ha).1,(hi _ ha).2,hp⟩⟩
 have di (h:F.card≤5) (a) (ha:a∈F):=
   short_diagonal hE hu L.sep L.tri hf ht h ha
 by_cases h:F.card=4
 · have inj:S.card≤ T.card:=by
     refine Finset.card_le_card_of_injOn (fun a => M.phi (M.phi a)) ?_
       (M.phi.injective.comp M.phi.injective).injOn
     intro a ha
     exact pay _ (next_mem_face hf (next_mem_face hf (hS ha))) (Or.inr
       (L.quad_transfer M hu hf h hmem (di (by omega)) (hS ha) (hr a ha).1 (hr a ha).2))
   omega
 rcases R.deep_face hE hu L.sep L.tri L.side L.depth hf ht hc hz hS (fun a ha => (hr a ha).2)
   (by omega) with g | ⟨g,e⟩
 · omega
 have hall (a) (ha:a∈F) (h':R.Run (M.alpha a).1):a∈S:=
   Finset.mem_filter.mpr ⟨ha,R.mem_payments.mpr ⟨(hi _ ha).2,(hi _ ha).1,Or.inl h'⟩⟩
 obtain ⟨d,hd,hpay⟩:=L.pent_payment M hu hf e hmem (di e.le) hS g hr hall
 have:0 < T.card:=Finset.card_pos.mpr ⟨d,pay d hd hpay⟩
 omega
theorem sector_payments {E:Finset (P2×P2)} (M:CombMap V E)
   (hu:∀ z∈E,dist z.1 z.2=1)
   {c:P2} (hc:∀ k,7/2≤ R.offset k c)
   {F:Finset {z // z∈E}} (hf:F∈orbitsOf M.phi) (hl:4≤ F.card)
   (hz:(∑ e∈F,dartArgument (asComplex c) e.1)=0) (hn:∀ d∈F,¬ R.Top d.1)
   (hsp:(F.filter (fun d => (d.1.1∈R.pins∧d.1.2∉R.pins) ∨
     (d.1.1∉R.pins∧d.1.2∈R.pins))).card=2)
   (ha:(F.filter (fun d => d.1.1∈R.pins∧d.1.2∈R.pins)).Nonempty)
   (hrim:∀ d∈F,d.1.1∈R.pins→d.1.2∈R.pins→
     ∃ i,d.1=(R.q (finRotate m i),R.q i)):
   2+(F.filter (fun d => M.alpha d∈R.payments E)).card ≤
     (F.filter (fun d => d.1.1∉R.pins∧d.1.2∉R.pins)).card +
     (F.filter (fun d => d∈R.payments E)).card:=by
 let S:=F.filter fun d => M.alpha d∈R.payments E
 let B:=F.filter fun d => d.1.1∉R.pins∧d.1.2∉R.pins
 have recd (a) (ha:a∈S):=L.incoming M hu hc (hn a (Finset.mem_filter.mp ha).1)
   (Finset.mem_filter.mp ha).2
 have hS:S⊆B:=fun a ha =>
   Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1,(recd a ha).1⟩
 have h:=R.sector_face M L.pins hu L.sep L.tri L.side L.depth hf hl hsp ha hrim
   hc hz hS (fun a h => (recd a h).2.2)
 change 2+S.card≤ B.card+_
 rcases h with g | ⟨h₁,h₂,h₃⟩
 · exact g.trans (Nat.le_add_right _ _)
 obtain ⟨a,ha⟩:=Finset.card_pos.mp (show 0 < B.card by rw [h₂]; decide)
 obtain ⟨hf',hl',hr'⟩:=Finset.mem_filter.mp ha
 have h₄:0 < (F.filter (fun d => d∈R.payments E)).card:=
   Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr
     ⟨hf',R.mem_payments.mpr ⟨hl',hr',Or.inl (h₃ a ha)⟩⟩⟩
 rw [h₁,h₂]
 omega
end Layer
end UnitRim
namespace UnitRim.Layer
variable {m:ℕ} [NeZero m] {R:UnitRim m} {V:Finset P2} (L:R.Layer V)
include L
set_option maxHeartbeats 1500000 in
theorem attached_bound (hc:GraphConnected (V \ R.pins) (contactDarts (V \ R.pins)))
   {u v:P2} (hu:u∈R.pins) (hw:v∈V \ R.pins) (hd:dist u v=1):
   ((contactDarts V).filter fun z => z.1∉R.pins∨z.2∉R.pins).card ≤
     4*(V \ R.pins).card:=by
 let E:=contactDarts V
 have hE:=contactDarts_nonCrossing L.sep
 let M:=hE.toCombMap
 have hunit:∀ z∈E,dist z.1 z.2=1:=fun _ h => (Finset.mem_filter.mp h).2
 have hconn:=R.contact_connected L.pins hc hu hw hd
 have hV:3≤ V.card:=by
   have:=Finset.card_le_card L.pins
   rw [R.pin_card] at this
   have:=R.size
   omega
 obtain ⟨rim,⟨d,hde,ho,hspoke⟩,_,hsp,K,⟨hK,hwind,hzero⟩,_⟩:=
   R.contact_sectors L.pins L.sep L.side L.depth hc hu hw hd
 have hs:∀ i,∀ x∈V,x≠R.q i→x≠R.q (finRotate m i)→
     0 < det2 (R.q (finRotate m i) - R.q i) (x - R.q i):=
   fun i x hx hl hr => R.strict_support i (L.side x hx)
     (L.sep x hx _ (L.pins (R.pin_mem _)) hl) (L.sep x hx _ (L.pins (R.pin_mem _)) hr)
 have hn:∀ i,(d (finRotate m i)).1.1=(d i).1.2:=by
   intro i
   rw [hde,hde]
 have hb:∀ i,(d i).1.1≠(d (finRotate m i)).1.2:=by
   intro i
   rw [hde,hde]
   exact R.no_backtrack i
 have hsupport:∀ i,∀ x∈V,x≠(d i).1.1→x≠(d i).1.2→
     0 < det2 ((d i).1.2 - (d i).1.1) (x - (d i).1.1):=by
   intro i
   rw [hde]
   exact hs i
 have hout:rim.outer= Finset.univ.image d:=
   ho.trans (exterior_orbit_of_supporting_cycle hE d hn hb hsupport 0).1
 have htop (a:{z // z∈E}) (h:R.Top a.1):a∈K:=by
   obtain ⟨_,_,_,_,_,hi,hp,hx,hj,hk,hl,hr,ht,ht',ha⟩:=h
   exact (R.top_core L.pins L.sep L.side L.depth hconn rim K hwind hzero a
     hi hp hx hj hk hl hr ht ht' ha).1
 obtain ⟨c,hc'⟩:=R.exists_center 0
 have hcin:c∈deepCore R.q R.normal:=fun i =>
   lt_of_lt_of_le (by norm_num:(5:ℝ)/2 < 7/2) (hc' i)
 apply payment_bound M rim (contact_euler_input V L.sep (by omega) hconn) hsp K
   (R.payments E) hK
 · intro a ha
   have h:=R.mem_payments.mp ha
   exact ⟨h.1,h.2.1⟩
 intro F hF hne
 obtain ⟨hno,hf⟩:=Finset.mem_erase.mp hF
 have hl:=contact_face_card_ge_four M hV hconn L.tri hf
 have hz:=hzero F hF hne c hcin
 have hnt (a) (ha:a∈F):¬ R.Top a.1:=fun g =>
   Finset.disjoint_left.mp (orbitsOf_disjoint M.phi hf (Finset.mem_erase.mp hK).2 hne) ha
     (htop a g)
 have hrev (a) (ha:a∈F) (hp:a.1.1∈R.pins) (hq:a.1.2∈R.pins):
     a∈rim.outer.image M.alpha:=
   (Finset.mem_union.mp ((rim.pin_darts a).mpr ⟨hp,hq⟩)).resolve_left
     (Finset.disjoint_left.mp (orbitsOf_disjoint M.phi hf rim.outer_mem hno) ha)
 dsimp only
 split
 · rename_i hsector
   have hA:(F.filter (fun a => a.1.1∈R.pins∧a.1.2∈R.pins)).Nonempty:=by
     obtain ⟨a,ha⟩:=hsector
     obtain ⟨ha,h⟩:=Finset.mem_filter.mp ha
     exact ⟨a,Finset.mem_filter.mpr ⟨ha,(rim.pin_darts a).mp (Finset.mem_union_right _ h)⟩⟩
   apply L.sector_payments M hunit hc' hf hl hz hnt (hsp F hF hsector) hA
   intro a ha hp hq
   have e:=hrev a ha hp hq
   rw [hout] at e
   obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp e
   obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hb
   exact ⟨i,congrArg Prod.swap (hde i)⟩
 · rename_i hdeep
   have ht:=turns_of_supporting_cycle hE hV hconn d hn hb hsupport 0 F hf
   rw [← ho,if_neg hno] at ht
   apply L.deep_payments hE hunit hc' hf hl ht hz hnt
   have hfirst (a) (ha:a∈F):a.1.1∉R.pins:=by
     intro hp
     apply hdeep
     by_cases hq:a.1.2∈R.pins
     · exact ⟨a,Finset.mem_filter.mpr ⟨ha,hrev a ha hp hq⟩⟩
     obtain ⟨j,hj⟩:=hspoke a hp hq
     have hh:M.alpha (d j)∈F:=by
       obtain ⟨z,hz'⟩:=(mem_orbitsOf_iff M.phi).mp hf
       rw [← hz',mem_orbitOf_iff]
       rw [← hz',mem_orbitOf_iff] at ha
       exact ha.trans (show M.phi.SameCycle (M.alpha (d j)) a from ⟨1,by simpa using hj⟩).symm
     refine ⟨_,Finset.mem_filter.mpr ⟨hh,Finset.mem_image_of_mem _ ?_⟩⟩
     rw [hout]
     exact Finset.mem_image_of_mem _ (mem_univ _)
   intro a ha
   refine ⟨hfirst a ha,?_⟩
   rw [← M.phi_fst]
   exact hfirst _ (next_mem_face hf ha)
end UnitRim.Layer
namespace UnitRim
variable {m:ℕ} [NeZero m] (R:UnitRim m)
theorem sum_components (C:Finset P2)
   (bound:∀ D⊆C,GraphConnected D (contactDarts D)→(R.bars D).card≤4*D.card):
   (R.bars C).card≤4*C.card:=by
 induction C using Finset.strongInductionOn with
 | _ C ih =>
   by_cases h:GraphConnected C (contactDarts C)
   · exact bound C (Finset.Subset.refl _) h
   unfold GraphConnected at h
   push Not at h
   obtain ⟨x,hx,y,hy,hn⟩:=h
   let r (z:P2):=Relation.ReflTransGen (fun u v => (u,v)∈contactDarts C) x z
   let A:=C.filter r
   let B:=C.filter (fun z => ¬ r z)
   have hA:A⊂C:=⟨Finset.filter_subset _ _,fun h => hn (Finset.mem_filter.mp (h hy)).2⟩
   have hB:B⊂C:=⟨Finset.filter_subset _ _,fun h =>
     (Finset.mem_filter.mp (h hx)).2 Relation.ReflTransGen.refl⟩
   have ha:=ih A hA (fun D hd => bound D (hd.trans hA.1))
   have hb:=ih B hB (fun D hd => bound D (hd.trans hB.1))
   have split (p q:P2) (hp:p∈R.pins∪C) (hq:q∈R.pins∪C) (hd:dist p q=1):
       (p∈R.pins∪A∧q∈R.pins∪A)∨(p∈R.pins∪B∧q∈R.pins∪B):=by
     have e:p∈C→q∈C→(r p↔r q):=fun h₁ h₂ =>
       ⟨fun g => g.tail (mem_contactDarts.mpr ⟨h₁,h₂,hd⟩),
         fun g => g.tail (mem_contactDarts.mpr ⟨h₂,h₁,(dist_comm _ _).trans hd⟩)⟩
     simp only [A,B,Finset.mem_union,Finset.mem_filter] at hp hq ⊢
     tauto
   have hsub:R.bars C⊆R.bars A∪R.bars B:=by
     rintro ⟨p,q⟩ hz
     obtain ⟨hz,he⟩:=Finset.mem_filter.mp hz
     obtain ⟨hp,hq,hd⟩:=mem_contactDarts.mp hz
     rcases split p q hp hq hd with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
     · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
         ⟨mem_contactDarts.mpr ⟨h₁,h₂,hd⟩,he⟩)
     · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
         ⟨mem_contactDarts.mpr ⟨h₁,h₂,hd⟩,he⟩)
   have e:A.card+B.card= C.card:=Finset.card_filter_add_card_filter_not _
   exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
namespace Layer
variable {R} {V:Finset P2} (L:R.Layer V)
include L
lemma restrict {W:Finset P2} (h:W⊆V) (hp:R.pins⊆W):R.Layer W where
 pins:=hp
 sep:=fun _ hx _ hy => L.sep _ (h hx) _ (h hy)
 tri:=by
   rintro ⟨p,hp,q,hq,r,hr,g⟩
   exact L.tri ⟨p,h hp,q,h hq,r,h hr,g⟩
 side:=fun _ hx => L.side _ (h hx)
 depth:=fun _ hx => L.depth _ (h hx)
lemma component_bound {C:Finset P2} (hsub:C⊆V \ R.pins)
   (hconn:GraphConnected C (contactDarts C)):(R.bars C).card≤4*C.card:=by
 have hv (p) (hp:p∈C):=(Finset.mem_sdiff.mp (hsub hp)).1
 have hn (p) (hp:p∈C):=(Finset.mem_sdiff.mp (hsub hp)).2
 by_cases hs:(R.spokes C).card≤4
 · apply R.four_spokes_bound C (fun _ hp _ hq => L.sep _ (hv _ hp) _ (hv _ hq)) hconn _
     (fun _ hp => L.pin_sep (hsub hp)) (fun _ hp => L.side _ (hv _ hp)) _ hs
   · rintro ⟨p,hp,q,hq,r,hr,g⟩
     exact L.tri ⟨p,hv _ hp,q,hv _ hq,r,hv _ hr,g⟩
   · intro p hp i j h₁ h₂ h₃
     exact L.tri ⟨p,hv _ hp,_,L.pins (R.pin_mem i),_,L.pins (R.pin_mem j),h₁,h₃,h₂⟩
 obtain ⟨⟨u,v⟩,h⟩:=Finset.card_pos.mp (show 0 < (R.spokes C).card by omega)
 obtain ⟨h,hd⟩:=Finset.mem_filter.mp h
 obtain ⟨hu,hw⟩:=Finset.mem_product.mp h
 have sub:R.pins∪C⊆V:=Finset.union_subset L.pins (fun _ hp => hv _ hp)
 have he:(R.pins∪C) \ R.pins= C:=by
   ext p
   simp only [Finset.mem_sdiff,Finset.mem_union]
   exact ⟨fun h => h.1.resolve_left h.2,fun h => ⟨Or.inr h,hn _ h⟩⟩
 have hL:=L.restrict sub (Finset.subset_union_left)
 have hb:=hL.attached_bound (by rw [he]; exact hconn) (u:=u) (v:=v)
   hu (by rw [he]; exact hw) hd
 rw [he] at hb
 exact hb
theorem bars_bound:(R.bars (V \ R.pins)).card≤4*(V \ R.pins).card:=
 R.sum_components _ (fun _ h => L.component_bound h)
end Layer
end UnitRim
private noncomputable def active (A P:Finset P2):Finset P2:=
 A.filter fun p => p∉P∧∃ q∈A,dist p q=1
private noncomputable def trussDarts (A P:Finset P2):Finset (P2×P2):=
 (A ×ˢ A).filter fun z => dist z.1 z.2=1∧(z.1∉P∨z.2∉P)
namespace UnitRim
variable {m:ℕ} [NeZero m] (R:UnitRim m)
lemma active_bars {A:Finset P2} (hv:R.pins⊆A):
   R.bars (active A R.pins)= trussDarts A R.pins:=by
 have sub:R.pins∪active A R.pins⊆A:=Finset.union_subset hv (Finset.filter_subset _ _)
 have mem {p q:P2} (hp:p∈A) (hq:q∈A) (hd:dist p q=1):
     p∈R.pins∪active A R.pins:=by
   by_cases h:p∈R.pins
   · exact Finset.mem_union_left _ h
   · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp,h,q,hq,hd⟩)
 ext ⟨p,q⟩
 simp only [bars,trussDarts,Finset.mem_filter,Finset.mem_product,mem_contactDarts]
 exact ⟨fun ⟨⟨hp,hq,hd⟩,h⟩ => ⟨⟨sub hp,sub hq⟩,hd,h⟩,
   fun ⟨⟨hp,hq⟩,hd,h⟩ => ⟨⟨mem hp hq hd,mem hq hp ((dist_comm _ _).trans hd),hd⟩,h⟩⟩
theorem two_layer_bound {A:Finset P2} (hv:R.pins⊆A)
   (hs:∀ p∈A,∀ q∈A,p≠q→1≤ dist p q)
   (ht:¬ ∃ p∈A,∃ q∈A,∃ r∈A,dist p q=1∧dist q r=1∧dist p r=1)
   (hl:∀ p∈A,∀ i,0≤ R.offset i p)
   (hd:∀ p∈active A R.pins,∃ i,R.offset i p≤2):
   (trussDarts A R.pins).card≤4*(active A R.pins).card:=by
 let I:=active A R.pins
 let V:=R.pins∪I
 have hsub:V⊆A:=Finset.union_subset hv (Finset.filter_subset _ _)
 have he:V \ R.pins= I:=by
   ext p
   have h:p∈I→p∉R.pins:=fun hp => (Finset.mem_filter.mp hp).2.1
   simp only [V,Finset.mem_sdiff,Finset.mem_union]
   tauto
 have L:R.Layer V:=by
   refine ⟨Finset.subset_union_left,fun _ hp _ hq => hs _ (hsub hp) _ (hsub hq),
     ?_,fun _ hp => hl _ (hsub hp),?_⟩
   · rintro ⟨p,hp,q,hq,r,hr,h⟩
     exact ht ⟨p,hsub hp,q,hsub hq,r,hsub hr,h⟩
   · intro p hp
     rcases Finset.mem_union.mp hp with g | g
     · obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp g
       exact ⟨i,by simp [offset]⟩
     · exact hd p g
 have h:=L.bars_bound
 rw [he,R.active_bars hv] at h
 exact h
theorem two_layer_truss {A:Finset P2} (hv:R.pins⊆A)
   (hs:∀ p∈A,∀ q∈A,p≠q→1≤ dist p q)
   (ht:¬ ∃ p∈A,∃ q∈A,∃ r∈A,dist p q=1∧dist q r=1∧dist p r=1)
   (hl:∀ p∈A,∀ i,0≤ R.offset i p)
   (hd:∀ p∈active A R.pins,∃ i,R.offset i p≤2):
   (trussDarts A R.pins).card/2≤2*(active A R.pins).card:=by
 have:=R.two_layer_bound hv hs ht hl hd
 omega
end UnitRim
private def HasRim (A P:Finset P2):Prop:=
 ∃ (m:ℕ) (R:UnitRim (m+1)),R.pins= P∧∀ p∈A,∀ i,0≤ R.offset i p
private def DeepRim (A P I:Finset P2):Prop:=
 ∃ (m:ℕ) (R:UnitRim (m+1)),R.pins= P∧(∀ p∈A,∀ i,0≤ R.offset i p)∧
   ∃ p∈I,∀ i,2 < R.offset i p
theorem excess_cases {A P:Finset P2} (hp:P⊆A)
   (hs:∀ p∈A,∀ q∈A,p≠q→1≤ dist p q)
   (ht:¬ ∃ p∈A,∃ q∈A,∃ r∈A,dist p q=1∧dist q r=1∧dist p r=1)
   (hb:4*(active A P).card+2≤(trussDarts A P).card):
   ¬ HasRim A P∨DeepRim A P (active A P):=by
 by_cases h:HasRim A P
 · obtain ⟨m,R,rfl,hl⟩:=h
   refine Or.inr ⟨m,R,rfl,hl,?_⟩
   by_contra! hd
   have:=R.two_layer_bound hp hs ht hl hd
   omega
 · exact Or.inl h

/- The two remaining cases of the parent statement -/
private def L3Case (goal:Finset P2→Finset P2→Finset P2→Prop→Prop):Prop:=
 ∀ᶠ n:ℕ in Filter.atTop,
 let t:=Real.sqrt 3; let D0:=Real.sqrt (2*t/Real.pi*n)
 let K:=(Real.pi/t*D0+Real.pi/3)/(Real.pi/18-t/12)
 ∀ A:Finset P2,A.card= n →let D:=diam (A:Set P2)
 let V:=A.filter (fun p => ∃ q∈A,dist p q= D)
 let I:=A.filter (fun p => p∉V∧∃ q∈A,dist p q=1)
 (∀ p∈A,∀ q∈A,p≠q →1≤ dist p q)→D0-2/t≤ D →D < D0→
 (n-K≤((A.filter (fun p => 6≤((A.erase p).filter (fun q => dist p q < 2/t)).card)).card:ℝ))→
 ((V.card:ℝ)≤ K)→
 (∀ w:P2 →P2,(∀ p∈V,w p=0)→
   (∀ p∈A,∀ q∈A,dist p q=1 →⟪p-q,w p-w q⟫_ℝ=0)→
   ∀ p∈A,∀ q∈A,dist p q=1 →w p= w q)→
 (∃ ω lam:P2 →P2 →ℝ,(∀ p q,0≤ω p q∧ω p q=ω q p)∧
   (∀ p∈A,∀ q∈A,ω p q≠0 →dist p q=1)∧
   (∀ p q,0≤ lam p q∧lam p q= lam q p)∧
   (∀ p∈A,∀ q∈A,lam p q≠0 →dist p q= D)∧
   (∑ p∈A,∑ q∈A,lam p q=1)∧
   (∀ p∈A,∑ q∈A,ω p q•(p-q)=∑ q∈A,lam p q•(p-q)))→
 (4*I.card+2≤((A ×ˢ A).filter fun z => dist z.1 z.2=1∧(z.1∉V∨z.2∉V)).card)→
 (∃ p∈A,p∉V∧∃ q∈A,∃ r∈A,dist p q=1∧dist p r=1∧
   (p-q) 0*(p-r) 1-(p-q) 1*(p-r) 0≠0)→
 (∃ s:P2 →P2 →ℝ,(∀ p q,0≤ s p q∧s p q= s q p)∧
   (∀ p∈A,∀ q∈A,s p q≠0 →dist p q=1∧(p∉V∨q∉V))∧
   (∀ p∈A,∀ q∈A,dist p q=1→p∉V∨q∉V→0<s p q)∧
   ∀ p∈A,p∉V →∑ q∈A,s p q•(p-q)=0)→
 (¬ ∃ p∈A,∃ q∈A,∃ r∈A,dist p q=1∧dist q r=1∧dist p r=1)→
 goal A V I (∃ B:Finset P2,B.card= n∧(∀ p∈B,∀ q∈B,p≠q →1≤ dist p q)∧diam (B:Set P2) < D)
theorem reduce_L3
   (ho:L3Case (fun A V _ G => ¬ HasRim A V→G))
   (hd:L3Case (fun A V I G => DeepRim A V I→G)):
   L3Case (fun _ _ _ G => G):=by
 unfold L3Case at *
 filter_upwards [ho,hd] with n h₁ h₂
 intro t D₀ K A hA D V I hs hlo hhi hnear hv hr hstress hb hn hpos ht
 have he:=excess_cases (A:=A) (P:=V) (Finset.filter_subset _ _) hs ht hb
 rcases he with h | h
 · exact h₁ A hA hs hlo hhi hnear hv hr hstress hb hn hpos ht h
 · exact h₂ A hA hs hlo hhi hnear hv hr hstress hb hn hpos ht h
end H1Planar.L3Two

namespace OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
open H1Planar H1Planar.L3Two

private lemma rim_iff (A V : Finset P2) :
    HasRim A V ↔
  ∃ (m:ℕ) (q:Fin (m+1)→P2) (a:Fin (m+1)→Real.Angle) (t:Fin (m+1)→ℝ),
    let r:=finRotate (m+1)
    let u:=fun x:ℝ=> WithLp.toLp 2 ![cos x,sin x]
    let h:=fun i (p:P2)=>⟪p-q i,u ((a i).toReal+π/2)⟫_ℝ
    Finset.univ.image q=V ∧ Function.Injective q ∧ (∀ i,0<t i ∧ t i≤1/100) ∧ (∑ i,t i)=2*π ∧
    (∀ i,q (r i)-q i=u (a i).toReal ∧ a (r i)=a i+(t (r i):Real.Angle)) ∧
    (∀ i j,0≤h i (q j)) ∧ (∀ p∈A,∀ i,0≤h i p) := by
  constructor
  · rintro ⟨m,R,hp,hs⟩
    exact ⟨m,R.q,R.angle,R.turn,hp,R.injective_q,fun i => ⟨R.turn_pos i,R.turn_le i⟩,
      R.sum_turn,fun i => ⟨R.side i,R.next_angle i⟩,R.support,hs⟩
  · rintro ⟨m,q,a,t,hp,hi,ht,hsum,he,hq,hs⟩
    exact ⟨m,⟨q,hi,a,t,fun i => (ht i).1,fun i => (ht i).2,hsum,
      fun i => (he i).1,fun i => (he i).2,hq⟩,hp,hs⟩

private lemma deep_iff (A V I : Finset P2) :
    DeepRim A V I ↔
  ∃ (m:ℕ) (q:Fin (m+1)→P2) (a:Fin (m+1)→Real.Angle) (t:Fin (m+1)→ℝ),
    let r:=finRotate (m+1)
    let u:=fun x:ℝ=> WithLp.toLp 2 ![cos x,sin x]
    let h:=fun i (p:P2)=>⟪p-q i,u ((a i).toReal+π/2)⟫_ℝ
    Finset.univ.image q=V ∧ Function.Injective q ∧ (∀ i,0<t i ∧ t i≤1/100) ∧ (∑ i,t i)=2*π ∧
    (∀ i,q (r i)-q i=u (a i).toReal ∧ a (r i)=a i+(t (r i):Real.Angle)) ∧
    (∀ i j,0≤h i (q j)) ∧ (∀ p∈A,∀ i,0≤h i p) ∧ (∃ p∈I,∀ i,2<h i p) := by
  constructor
  · rintro ⟨m,R,hp,hs⟩
    exact ⟨m,R.q,R.angle,R.turn,hp,R.injective_q,fun i => ⟨R.turn_pos i,R.turn_le i⟩,
      R.sum_turn,fun i => ⟨R.side i,R.next_angle i⟩,R.support,hs⟩
  · rintro ⟨m,q,a,t,hp,hi,ht,hsum,he,hq,hs⟩
    exact ⟨m,⟨q,hi,a,t,fun i => (ht i).1,fun i => (ht i).2,hsum,
      fun i => (he i).1,fun i => (he i).2,hq⟩,hp,hs⟩

theorem main : H1 → H2 → OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro ho hd
  apply reduce_L3
  · unfold H1 at ho
    unfold L3Case
    filter_upwards [ho] with n hn
    intro t D₀ K A hA D V I hs hlo hhi hnear hv hr hstress hb hnz hpos ht h
    exact hn A hA hs hlo hhi hnear hv hr hstress hb hnz hpos ht
      (fun hw => h ((rim_iff A V).mpr hw))
  · unfold H2 at hd
    unfold L3Case
    filter_upwards [hd] with n hn
    intro t D₀ K A hA D V I hs hlo hhi hnear hv hr hstress hb hnz hpos ht h
    exact hn A hA hs hlo hhi hnear hv hr hstress hb hnz hpos ht ((deep_iff A V I).mp h)

end OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
