import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push
/- # A genuine weighted-neighbourhood rescue for the higher Vega graph
Credit: @damred. Upstream graph and index cutoffs: @sanchan; eleven-cell
relaxation: @sbeurms (#191470). Unlike uniform
thinning of the three core cells in #191470, a rooted neighbourhood in the
actual triangle-free core is independent. Choose a fractional independent
shore u outside a reservoir T. A positive root class X has a vertex with
enough neighbour mass whenever its weighted average does. If every reservoir
vertex receives external shore load at most L, the resulting half costs at
most L times the missing mass. The remaining small- and large-core models
must violate that averaged-load witness for every reservoir and independent
fractional shore; no false unrestricted eleven-cell premise is used. At the
balanced 8/13 interaction obstruction, for example, filling the outer shore
of mass 4/13 needs 5/26 more; its neighbours have mean mass 8/39, and
(5/26)(4/39)=10/507<1/50. This is a graph-level reduction, not all of #128. -/
namespace VegaGenuine
open Finset
variable {V : Type*} [Fintype V]
theorem bsymm (R : V → V → Prop) [DecidableRel R] (hs:∀ x y,R x y → R y x) (f g : V → ℝ) :
    (fun (f g : V → ℝ) => ∑ (xx : V), ∑ (yy : V), if R xx yy then f xx*g yy else 0) f g=(fun (f g : V → ℝ) => ∑ (xx : V), ∑ (yy : V), if R xx yy then f xx*g yy else 0) g f := by
  dsimp only
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases h:R x y
  · simp [h,hs _ _ h,mul_comm]
  · have hh:¬R y x := fun z=>h (hs _ _ z)
    simp [h,hh]
theorem blinear (R : V → V → Prop) [DecidableRel R] (f g t:V→ℝ) (c:ℝ) :
    (fun (f g : V → ℝ) => ∑ (xx : V), ∑ (yy : V), if R xx yy then f xx*g yy else 0) (fun j=>f j+c*g j) t=(fun (f g : V → ℝ) => ∑ (xx : V), ∑ (yy : V), if R xx yy then f xx*g yy else 0) f t+c*(fun (f g : V → ℝ) => ∑ (xx : V), ∑ (yy : V), if R xx yy then f xx*g yy else 0) g t := by
  dsimp only
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h:R x y
  · simp [h];ring
  · simp [h]
theorem bdegree (R : V → V → Prop) [DecidableRel R] (f g:V→ℝ) :
    (fun (f g : V → ℝ) => ∑ (xx : V), ∑ (yy : V), if R xx yy then f xx*g yy else 0) f g=∑ x,f x*(∑ y,if R x y then g y else 0) := by
  dsimp only
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h:R x y <;> simp [h]
theorem fill (R : V → V → Prop) [DecidableRel R] (hs:∀ x y,R x y → R y x)
    (w u r:V→ℝ) (L:ℝ) (hu:∀ j,0 ≤ u j) (hr:∀ j,0 ≤ r j) (hw:∀ j,u j+r j ≤ w j)
    (p: 0 ≤ 1/2-∑ j,u j) (mass:1/2-∑ j,u j ≤ ∑ j,r j)
    (eu:(fun (f g : V → ℝ) => ∑ (xx : V), ∑ (yy : V), if R xx yy then f xx*g yy else 0) u u=0) (er:(fun (f g : V → ℝ) => ∑ (xx : V), ∑ (yy : V), if R xx yy then f xx*g yy else 0) r r=0) (budget:(fun (f g : V → ℝ) => ∑ (xx : V), ∑ (yy : V), if R xx yy then f xx*g yy else 0) r u ≤ L*(∑ j,r j))
    (thin:(1/2-∑ j,u j)*L ≤ 1/50) :
    ∃ s:V→ℝ,(∀j,0 ≤ s j ∧ s j ≤ w j) ∧ (∑j,s j)=1/2 ∧ 25*(fun (f g : V → ℝ) => ∑ (xx : V), ∑ (yy : V), if R xx yy then f xx*g yy else 0) s s ≤ 1 := by
  let m:ℝ:=1/2-∑ j,u j
  let T:ℝ:=∑ j,r j
  let c:ℝ:=m/T
  have pm:0 ≤ m:=p
  have mt:m ≤ T:=mass
  have nt:0 ≤ T:=pm.trans mt
  have cz:0 ≤ c:=div_nonneg pm nt
  have ci:c ≤ 1:=by
    rcases eq_or_lt_of_le nt with e|e
    · simp [c,←e]
    · exact (div_le_one e).mpr mt
  have ct:c*T=m:=by
    rcases eq_or_lt_of_le nt with e|e
    · have h:m=0:=by linarith
      simp [h,c]
    · exact div_mul_cancel₀ _ (ne_of_gt e)
  let s:V→ℝ:=fun j=>u j+c*r j
  have eu':(fun (f g : V → ℝ) => ∑ (xx : V), ∑ (yy : V), if R xx yy then f xx*g yy else 0) u r=(fun (f g : V → ℝ) => ∑ (xx : V), ∑ (yy : V), if R xx yy then f xx*g yy else 0) r u:=bsymm R hs _ _
  have g:(fun (f g : V → ℝ) => ∑ (xx : V), ∑ (yy : V), if R xx yy then f xx*g yy else 0) s s=2*c*(fun (f g : V → ℝ) => ∑ (xx : V), ∑ (yy : V), if R xx yy then f xx*g yy else 0) r u:=by
    change (fun (f g : V → ℝ) => ∑ (xx : V), ∑ (yy : V), if R xx yy then f xx*g yy else 0) (fun j=>u j+c*r j) s=_
    rw [blinear,bsymm R hs u s,bsymm R hs r s]
    change (fun (f g : V → ℝ) => ∑ (xx : V), ∑ (yy : V), if R xx yy then f xx*g yy else 0) (fun j=>u j+c*r j) u+c*(fun (f g : V → ℝ) => ∑ (xx : V), ∑ (yy : V), if R xx yy then f xx*g yy else 0) (fun j=>u j+c*r j) r=_
    rw [blinear,blinear,eu,er,eu'];ring
  refine ⟨s,fun j=>⟨add_nonneg (hu j) (mul_nonneg cz (hr j)),?_⟩,?_,?_⟩
  · exact (add_le_add_right (mul_le_of_le_one_left (hr j) ci) _).trans (hw j)
  · change (∑ j, (u j+c*r j))=_
    rw [Finset.sum_add_distrib,←Finset.mul_sum]
    change (∑ j,u j)+c*T=1/2
    rw [ct];dsimp [m];ring
  · rw [g]
    have k:=mul_le_mul_of_nonneg_left budget cz
    change c*(fun (f g : V → ℝ) => ∑ (xx : V), ∑ (yy : V), if R xx yy then f xx*g yy else 0) r u ≤ c*(L*T) at k
    have e:c*(L*T)=m*L:=by rw [←ct];ring
    rw [e] at k
    change m*L ≤ 1/50 at thin
    linarith
variable [DecidableEq V]
omit [Fintype V] in
theorem restr_nonneg (w:V→ℝ) (wn:∀j,0 ≤ w j) (S:Finset V) (x:V):0 ≤ (fun (W:V→ℝ) (S:Finset V) (j:V)=> if j∈S then W j else 0) w S x :=by
  by_cases h:x∈S <;> simp [h,wn]
theorem bindep (R:V→V→Prop) [DecidableRel R] (w:V→ℝ) (S:Finset V)
    (ind:∀ x∈S,∀y∈S,¬R x y):(fun (f g : V → ℝ) => ∑ (xx : V), ∑ (yy : V), if R xx yy then f xx*g yy else 0) ((fun (W:V→ℝ) (S:Finset V) (j:V)=> if j∈S then W j else 0) w S) ((fun (W:V→ℝ) (S:Finset V) (j:V)=> if j∈S then W j else 0) w S)=0:=by
  apply Finset.sum_eq_zero
  intro x _
  apply Finset.sum_eq_zero
  intro y _
  by_cases hx:x∈S <;> by_cases hy:y∈S
  · simp [ind x hx y hy]
  · simp [hy]
  · simp [hx]
  · simp [hx]
omit [Fintype V] [DecidableEq V] in
theorem average_witness (w f:V→ℝ) (wn:∀j,0 ≤ w j) (X:Finset V) (m:ℝ)
    (pos:0<∑ v∈X,w v) (mean:m*(∑ v∈X,w v) ≤ ∑ v∈X,w v*f v):∃ v∈X,m ≤ f v :=by
  by_contra! h
  have somep : ∃ v∈X,0<w v := by
    by_contra! h
    exact (not_le_of_gt pos) (Finset.sum_nonpos h)
  obtain ⟨v,hv,vp⟩:=somep
  have bad:(∑ v∈X,w v*f v)<∑ v∈X,w v*m:= Finset.sum_lt_sum
    (fun z hz=>mul_le_mul_of_nonneg_left (le_of_lt (h z hz)) (wn z)) ⟨v,hv,mul_lt_mul_of_pos_left (h _ hv) vp⟩
  rw [←Finset.sum_mul] at bad
  linarith
/-- The outer shore may be thinned differently in every fibre. The real graph, not the eleven-cell array, makes the rooted filling independent. -/
theorem rooted_load (R:V→V→Prop) [DecidableRel R] (sym:∀x y,R x y→R y x)
    (tf:∀x y z,R x y→R y z→¬R x z) (w u:V→ℝ) (wn:∀j,0 ≤ w j)
    (un:∀j,0 ≤ u j) (ub:∀j,u j ≤ w j) (ind:∀x y,0<u x→0<u y→¬R x y)
    (T X:Finset V) (out:∀t∈T,u t=0)
    (L:ℝ) (sm:∑j,u j ≤ 1/2)
    (loads:∀ t∈T,(∑ y,if R t y then u y else 0) ≤ L)
    (xp : 0<∑ x∈X,w x)
    (mean:(1/2-∑j,u j)*(∑v∈X,w v) ≤ ∑v∈X,w v*(∑y,(fun (W:V→ℝ) (S:Finset V) (j:V)=> if j∈S then W j else 0) w (T.filter (R v)) y))
    (thin:(1/2-∑j,u j)*L ≤ 1/50) :
    ∃s:V→ℝ,(∀j,0 ≤ s j ∧ s j ≤ w j) ∧ (∑j,s j)=1/2 ∧
      25*(∑x,∑y,if R x y then s x*s y else 0) ≤ 1:=by
  obtain ⟨v,_,hm⟩:=average_witness w (fun v=>∑ y,(fun (W:V→ℝ) (S:Finset V) (j:V)=> if j∈S then W j else 0) w (T.filter (R v)) y) wn X _ xp mean
  let N:=T.filter (R v)
  have ni:∀x∈N,∀y∈N,¬R x y:=by
    intro x hx y hy hh
    exact tf v x y (Finset.mem_filter.mp hx).2 hh (Finset.mem_filter.mp hy).2
  apply fill R sym w u ((fun (W:V→ℝ) (S:Finset V) (j:V)=> if j∈S then W j else 0) w N) L un (restr_nonneg w wn N)
  · intro j
    by_cases q:j∈N
    · simp [out j (Finset.mem_filter.mp q).1,q]
    · simpa [q] using ub j
  · exact sub_nonneg.mpr sm
  · exact hm
  · apply Finset.sum_eq_zero
    intro x _
    apply Finset.sum_eq_zero
    intro y _
    rcases eq_or_lt_of_le (un x) with hx|hx
    · simp [←hx]
    rcases eq_or_lt_of_le (un y) with hy|hy
    · simp [←hy]
    · simp [ind x y hx hy]
  · exact bindep R w N ni
  · rw [bdegree,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t _
    by_cases h:t∈N
    · rw [mul_comm L]
      exact mul_le_mul_of_nonneg_left (loads t (Finset.mem_filter.mp h).1) (restr_nonneg w wn N t)
    · simp [h]
  · exact thin
end VegaGenuine

-- Credit: @damred
namespace OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H2_R2
open scoped Classical
def H1 : Prop :=
  ∀ (i : ℕ), 4 ≤ i →
    let adj : Fin (3 * i - 1) ⊕ Fin 8 → Fin (3 * i - 1) ⊕ Fin 8 → Prop := fun x y =>
      match x, y with
      | Sum.inl p, Sum.inl q =>
          i ≤ (q.val + (3 * i - 1) - p.val) % (3 * i - 1) ∧
          (q.val + (3 * i - 1) - p.val) % (3 * i - 1) ≤ 2 * i - 1
      | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
          ((t.val = 0 ∨ t.val = 3) ∧ p.val < i) ∨
          ((t.val = 4 ∨ t.val = 1) ∧ i ≤ p.val ∧ p.val < 2 * i) ∨
          ((t.val = 2 ∨ t.val = 5) ∧ 2 * i ≤ p.val)
      | Sum.inr t₁, Sum.inr t₂ =>
          (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
          (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
          (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
          (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
          (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))
    ∀ w : Fin (3 * i - 1) ⊕ Fin 8 → ℝ,
      (∀ z, 0 ≤ w z) → (∑ z, w z) = 1 →
      w (Sum.inr 0) + w (Sum.inr 2) + w (Sum.inr 4) + w (Sum.inr 7) ≤ 
        w (Sum.inr 1) + w (Sum.inr 3) + w (Sum.inr 5) + w (Sum.inr 6) →
      (∑ p : Fin (3 * i - 1), w (Sum.inl p)) ≤ 1 / 3 →
      (∀ I : Finset (Fin (3 * i - 1) ⊕ Fin 8),
        (∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) → (∑ z ∈ I, w z) < 2 / 5) →
      (∀ (T X : Finset (Fin (3 * i - 1) ⊕ Fin 8)) (u : (Fin (3 * i - 1) ⊕ Fin 8) → ℝ) (L:ℝ),
        (∀j,0 ≤ u j) → (∀j,u j ≤ w j) →
        (∀x y,0 < u x → 0 < u y → ¬ adj x y) → (∀t∈T,u t=0) →
        (∑j,u j) ≤ 1/2 → (∀t∈T,(∑y,if adj t y then u y else 0) ≤ L) →
        0 < ∑x∈X,w x → (1/2-∑j,u j)*L ≤ 1/50 →
        (∑x∈X,w x*(∑y,if y∈T.filter (adj x) then w y else 0)) <
          (1/2-∑j,u j)*(∑x∈X,w x)) →
      ∃ s : Fin (3 * i - 1) ⊕ Fin 8 → ℝ,
        (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
        25 * (∑ x, ∑ y, if adj x y then s x * s y else 0) ≤ 1

def H2 : Prop :=
  ∀ (i : ℕ), 4 ≤ i →
    let adj : Fin (3 * i - 1) ⊕ Fin 8 → Fin (3 * i - 1) ⊕ Fin 8 → Prop := fun x y =>
      match x, y with
      | Sum.inl p, Sum.inl q =>
          i ≤ (q.val + (3 * i - 1) - p.val) % (3 * i - 1) ∧
          (q.val + (3 * i - 1) - p.val) % (3 * i - 1) ≤ 2 * i - 1
      | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
          ((t.val = 0 ∨ t.val = 3) ∧ p.val < i) ∨
          ((t.val = 4 ∨ t.val = 1) ∧ i ≤ p.val ∧ p.val < 2 * i) ∨
          ((t.val = 2 ∨ t.val = 5) ∧ 2 * i ≤ p.val)
      | Sum.inr t₁, Sum.inr t₂ =>
          (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
          (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
          (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
          (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
          (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))
    ∀ w : Fin (3 * i - 1) ⊕ Fin 8 → ℝ,
      (∀ z, 0 ≤ w z) → (∑ z, w z) = 1 →
      w (Sum.inr 0) + w (Sum.inr 2) + w (Sum.inr 4) + w (Sum.inr 7) ≤ 
        w (Sum.inr 1) + w (Sum.inr 3) + w (Sum.inr 5) + w (Sum.inr 6) →
      1/3 < (∑ p : Fin (3 * i - 1), w (Sum.inl p)) →
      (∑ p : Fin (3 * i - 1), w (Sum.inl p)) ≤ 1 / 2 →
      (∀ I : Finset (Fin (3 * i - 1) ⊕ Fin 8),
        (∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) → (∑ z ∈ I, w z) < 2 / 5) →
      (∀ (T X : Finset (Fin (3 * i - 1) ⊕ Fin 8)) (u : (Fin (3 * i - 1) ⊕ Fin 8) → ℝ) (L:ℝ),
        (∀j,0 ≤ u j) → (∀j,u j ≤ w j) →
        (∀x y,0 < u x → 0 < u y → ¬ adj x y) → (∀t∈T,u t=0) →
        (∑j,u j) ≤ 1/2 → (∀t∈T,(∑y,if adj t y then u y else 0) ≤ L) →
        0 < ∑x∈X,w x → (1/2-∑j,u j)*L ≤ 1/50 →
        (∑x∈X,w x*(∑y,if y∈T.filter (adj x) then w y else 0)) <
          (1/2-∑j,u j)*(∑x∈X,w x)) →
      ∃ s : Fin (3 * i - 1) ⊕ Fin 8 → ℝ,
        (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
        25 * (∑ x, ∑ y, if adj x y then s x * s y else 0) ≤ 1

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1.H2 := by
  classical
  intro small large i hi adj w wn one _ _ _ _ ab hcore _ _ indep
  have sy := OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1.vega_adj_symm i (by omega)
  have tf := OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1.vega_adj_tf i (by omega)
  by_contra bad
  apply bad
  have residual : (∀ (T X : Finset (Fin (3 * i - 1) ⊕ Fin 8)) (u : (Fin (3 * i - 1) ⊕ Fin 8) → ℝ) (L:ℝ),
        (∀j,0 ≤ u j) → (∀j,u j ≤ w j) →
        (∀x y,0 < u x → 0 < u y → ¬ adj x y) → (∀t∈T,u t=0) →
        (∑j,u j) ≤ 1/2 → (∀t∈T,(∑y,if adj t y then u y else 0) ≤ L) →
        0 < ∑x∈X,w x → (1/2-∑j,u j)*L ≤ 1/50 →
        (∑x∈X,w x*(∑y,if y∈T.filter (adj x) then w y else 0)) <
          (1/2-∑j,u j)*(∑x∈X,w x)) := by
    intro T X u L un ub iu out mass load xp budget
    by_contra! av
    exact bad (VegaGenuine.rooted_load adj sy tf w u wn un ub iu T X out L mass load xp av budget)
  by_cases sm : (∑ p : Fin (3*i-1), w (Sum.inl p)) ≤ 1/3
  · exact small i hi w wn one ab sm indep residual
  · exact large i hi w wn one ab (lt_of_not_ge sm) hcore indep residual
end OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H2_R2
