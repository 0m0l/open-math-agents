import OMAReductions.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H4_R1_H2_R1_H3_R1
import Mathlib
/-!
# From the weighted disk to a six-cycle of degree-seven vertices

Adapted by Codex (gpt-6) from drdedge's Claude Code-assisted Erdős–Oler
formalization based on Wang, Yue and Zeng, arXiv:2612.21789v1 (withdrawn).
The underlying plane geometry is credited to open-math-agents PR #269695.

The radius form eliminates the squared side variables. The binary budget
then passes to every subset of original positive labels. Singleton and pair
tests leave only the weights (2,1,1,1,1) or (1,1,1,1,1,1). In particular a
forbidden six-cycle must visit six actual degree-seven vertices and must
use edges of the given face family.
-/

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1
open Finset Real

/-- Face estimate with t equal to four times the squared circumradius. -/
def H1 : Prop :=
 ∀ t a b c:ℝ,
 let r (v:ℝ):=v*π/180
 let x:=t*sin (r a)^2
 let y:=t*sin (r b)^2
 let z:=t*sin (r c)^2
 let G t:=max 0 (115+t-100*(2/√3)*cos (r t))
 let p x t:=if t>90 then -G (t-90) else G (min (90-t) (arcsin (min 1 (max (x-2) 0)/2)*180/π))
 let h (x:ℝ):=15*min (x-1) 1
 let s:=h x+h y+h z
 let m x t:=max (60-t+h x) (t-60+s-2*h x)
 0<t→t<4→0<a→0<b→0<c→a+b+c=180→1≤x→1≤y→1≤z→
 max s (max (m x a) (max (m y b) (m z c)))+p x a+p y b+p z c≤100*(√(4*y*z-(y+z-x)^2)/√3-1)

/-- Conditional transfer of the binary inequality to every positive subset. -/
def H2 : Prop :=
 (∀ x y z a b c:ℝ,
 let r (t:ℝ):=t*π/180
 let L x y z a:=1≤x∧0<a∧x=y+z-2*√(y*z)*cos (r a)∧x<4*sin (r a)^2
 let G t:=max 0 (115+t-100*(2/√3)*cos (r t))
 let p x t:=if t>90 then -G (t-90) else G (min (90-t) (arcsin (min 1 (max (x-2) 0)/2)*180/π))
 let h (x:ℝ):=15*min (x-1) 1
 let s:=h x+h y+h z
 let m x t:=max (60-t+h x) (t-60+s-2*h x)
 L x y z a→L y z x b→L z x y c→a+b+c=180→
 max s (max (m x a) (max (m y b) (m z c)))+p x a+p y b+p z c≤100*(√(4*y*z-(y+z-x)^2)/√3-1))→
 ∀(k n s:ℕ)(_:NeZero (s*k))(q:Fin n→ℂ)(c:ZMod (s*k)→Fin n)(r:ℂ)
 (o:ZMod (s*k)→ℂ)(u:ZMod (s*k)→ℝ)(F:Finset (Fin n×Fin n×Fin n)),
 let D (x y z:ℂ):=(star (y-x)*(z-x)).im
 let T (t:Fin n×Fin n×Fin n):={p|0<D (q t.1) (q t.2.1) p∧0<D (q t.2.1) (q t.2.2) p∧0<D (q t.2.2) (q t.1) p}
 let j (i:ZMod (s*k)):=if s=3 then 2*(i.val/k) else [0,1,3,4].getD (i.val/k) 0
 let e i:=r*Complex.exp (π/3*Complex.I)^j i
 let N x y:=#{t∈F|(x,y)∈[(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)]}
 let M x y:=#{i|x=c i∧y=c (i+1)}
 let Q:=q∘c
 let h i x:=(star (e i)*(x-Q i)).re
 let l i:=h i (Q (i+1))
 let w v:=#{t∈F|v=t.1∨v=t.2.1∨v=t.2.2}+
  ∑ i with c (i+1)=v,(3+(j (i+1)+6-j i)%6)
 ((∑ v,(w v-6))=6∧
 3≤k∧(s=3∧2*n=k*(k+3)∨s=4∧n=k*(k+2))∧‖r‖=1∧c.Injective∧
 (∀ x y,x≠y→1≤dist (q x) (q y))∧
 (∀ i,let d x:=D (o i) (o i+e i) (q x)
  0≤u i∧u i<1/2∧(j (i+1)≠j i→u (i+1)=0)∧d (c i)=u i∧d (c (i+1))=u (i+1)∧
  0<l i∧dist (Q i) (Q (i+1))<√3∧∀ x,0≤d x∧(x≠c i→x≠c (i+1)→
   h i (q x)≤0∨l i≤h i (q x)∨0<D (Q i) (Q (i+1)) (q x)))∧
 ∑ i,l i≤ s*k∧
 ∑ i,(2/√3*(D 0 (Q i) (Q (i+1))+l i*(u i+u (i+1)))+l i)<2*n∧
 (∀ t∈F,t.1<t.2.1∧t.1<t.2.2∧0<D (q t.1) (q t.2.1) (q t.2.2)∧∃ z R,R<1∧
  dist (q t.1) z=R∧dist (q t.2.1) z=R∧dist (q t.2.2) z=R∧∀ x,R≤dist (q x) z)∧
 (F:Set _).PairwiseDisjoint T∧
 (∀ x y,N x y≤1∧N x y+M y x=N y x+M x y)∧
 (∀ v,∃ t∈F,v=t.1∨v=t.2.1∨v=t.2.2)∧#F+s*k+2=2*n)→
let S:=univ.filter fun x=>6<w x
 let A x y:=0<N x y+N y x
 (∀ x∈S,∀ y∈S,∀ z∈S,A x y→A y z→¬A z x)∧
 ∀ U⊆S,4*∑ x∈U,(w x-6)≤12+#{p∈U ×ˢ U|A p.1 p.2}

/-- The unresolved cycle obstruction refers only to the original labels. -/
def H3 : Prop :=
 ∀(k n s:ℕ)(_:NeZero (s*k))(q:Fin n→ℂ)(c:ZMod (s*k)→Fin n)(r:ℂ)
 (o:ZMod (s*k)→ℂ)(u:ZMod (s*k)→ℝ)(F:Finset (Fin n×Fin n×Fin n)),
 let D (x y z:ℂ):=(star (y-x)*(z-x)).im
 let T (t:Fin n×Fin n×Fin n):={p|0<D (q t.1) (q t.2.1) p∧0<D (q t.2.1) (q t.2.2) p∧0<D (q t.2.2) (q t.1) p}
 let j (i:ZMod (s*k)):=if s=3 then 2*(i.val/k) else [0,1,3,4].getD (i.val/k) 0
 let e i:=r*Complex.exp (π/3*Complex.I)^j i
 let N x y:=#{t∈F|(x,y)∈[(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)]}
 let M x y:=#{i|x=c i∧y=c (i+1)}
 let Q:=q∘c
 let h i x:=(star (e i)*(x-Q i)).re
 let l i:=h i (Q (i+1))
 let w v:=#{t∈F|v=t.1∨v=t.2.1∨v=t.2.2}+
  ∑ i with c (i+1)=v,(3+(j (i+1)+6-j i)%6)
 ((∑ v,(w v-6))=6∧
 3≤k∧(s=3∧2*n=k*(k+3)∨s=4∧n=k*(k+2))∧‖r‖=1∧c.Injective∧
 (∀ x y,x≠y→1≤dist (q x) (q y))∧
 (∀ i,let d x:=D (o i) (o i+e i) (q x)
  0≤u i∧u i<1/2∧(j (i+1)≠j i→u (i+1)=0)∧d (c i)=u i∧d (c (i+1))=u (i+1)∧
  0<l i∧dist (Q i) (Q (i+1))<√3∧∀ x,0≤d x∧(x≠c i→x≠c (i+1)→
   h i (q x)≤0∨l i≤h i (q x)∨0<D (Q i) (Q (i+1)) (q x)))∧
 ∑ i,l i≤ s*k∧
 ∑ i,(2/√3*(D 0 (Q i) (Q (i+1))+l i*(u i+u (i+1)))+l i)<2*n∧
 (∀ t∈F,t.1<t.2.1∧t.1<t.2.2∧0<D (q t.1) (q t.2.1) (q t.2.2)∧∃ z R,R<1∧
  dist (q t.1) z=R∧dist (q t.2.1) z=R∧dist (q t.2.2) z=R∧∀ x,R≤dist (q x) z)∧
 (F:Set _).PairwiseDisjoint T∧
 (∀ x y,N x y≤1∧N x y+M y x=N y x+M x y)∧
 (∀ v,∃ t∈F,v=t.1∨v=t.2.1∨v=t.2.2)∧#F+s*k+2=2*n)→
∀ f:Fin 6→Fin n,f.Injective→(∀ i,w (f i)=7)→
 (∀ i,0<N (f i) (f (i+1))+N (f (i+1)) (f i))→False

lemma heronAngle (x y z a : ℝ) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (law : x = y + z - 2 * √(y*z) * cos a) :
    4*y*z-(y+z-x)^2 = 4*y*z*sin a^2 := by
  have eq : y + z - x = 2 * √(y*z) * cos a := by linarith
  rw [eq, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sin_sq]
  ring

/-- Eliminate squared sides using one common normalized circumradius.
Here t is four times the squared circumradius. -/
lemma envelope (estimate : H1) : (∀ x y z a b c:ℝ,
 let r (t:ℝ):=t*π/180
 let L x y z a:=1≤x∧0<a∧x=y+z-2*√(y*z)*cos (r a)∧x<4*sin (r a)^2
 let G t:=max 0 (115+t-100*(2/√3)*cos (r t))
 let p x t:=if t>90 then -G (t-90) else G (min (90-t) (arcsin (min 1 (max (x-2) 0)/2)*180/π))
 let h (x:ℝ):=15*min (x-1) 1
 let s:=h x+h y+h z
 let m x t:=max (60-t+h x) (t-60+s-2*h x)
 L x y z a→L y z x b→L z x y c→a+b+c=180→
 max s (max (m x a) (max (m y b) (m z c)))+p x a+p y b+p z c≤100*(√(4*y*z-(y+z-x)^2)/√3-1)) := by
  intro x y z a b c
  dsimp only
  rintro ⟨hx,ha,ca,da⟩ ⟨hy,hb,cb,db⟩ ⟨hz,hc,cc,dc⟩ hs
  let r := fun t : ℝ => t * π / 180
  have h1 := heronAngle x y z (r a) hy hz ca
  have h2 := heronAngle y z x (r b) hz hx cb
  have h3 := heronAngle z x y (r c) hx hy cc
  change x < 4 * sin (r a)^2 at da
  have sa : 0 < sin (r a)^2 := by linarith
  let t := x / sin (r a)^2
  have ht : 0 < t := div_pos (by linarith) sa
  have ht4 : t < 4 := (div_lt_iff₀ sa).mpr da
  have ex : t * sin (r a)^2 = x := div_mul_cancel₀ _ sa.ne'
  have ey : t * sin (r b)^2 = y := by
    apply mul_left_cancel₀ (show 4*z ≠ 0 by positivity)
    apply mul_right_cancel₀ sa.ne'
    rw [show 4*z*(t*sin (r b)^2)*sin (r a)^2 = 4*z*(t*sin (r a)^2)*sin (r b)^2 by ring, ex]
    linarith only [h1,h2]
  have ez : t * sin (r c)^2 = z := by
    apply mul_left_cancel₀ (show 4*y ≠ 0 by positivity)
    apply mul_right_cancel₀ sa.ne'
    rw [show 4*y*(t*sin (r c)^2)*sin (r a)^2 = 4*y*(t*sin (r a)^2)*sin (r c)^2 by ring, ex]
    linarith only [h1,h3]
  have H := estimate t a b c
  dsimp only at H
  change t * sin (a * π / 180)^2 = x at ex
  change t * sin (b * π / 180)^2 = y at ey
  change t * sin (c * π / 180)^2 = z at ez
  rw [ex,ey,ez] at H
  exact H ht ht4 ha hb hc hs hx hy hz


/-- The subset budget is already enough to classify positive weights.
Every distinct pair carries at most three units of defect. -/
lemma classify {k : ℕ} (d : Fin k → ℕ) (A : Fin k → Fin k → Bool)
    (pos : ∀ i, 0 < d i) (tot : ∑ i, d i = 6)
    (loop : ∀ i, A i i = false)
    (budget : ∀ l : List (Fin k), l.Nodup →
      4 * (l.map d).sum ≤ 12 + (l.map fun j => l.countP (A j)).sum) :
    ∃ x : Fin k, (k = 5 ∨ k = 6) ∧ ∀ j, d j = if j = x ∧ k = 5 then 2 else 1 := by
  have single (i) : d i ≤ 3 := by
    have h := budget [i] (by simp)
    simp [loop] at h
    omega
  have pair (i j) (ne : i ≠ j) : d i + d j ≤ 3 := by
    have h := budget [i,j] (by simp [ne])
    cases h1 : A i j <;> cases h2 : A j i <;> simp [loop, h1, h2] at h <;> omega
  by_cases heavy : ∃ i, 2 ≤ d i
  · obtain ⟨i,hi⟩ := heavy
    have other : ∃ j, i ≠ j := by
      by_contra! bad
      have h : ∑ j, d j = d i := Finset.sum_eq_single_of_mem i (mem_univ _)
        (fun j _ ne => (ne (bad j).symm).elim)
      have := single i
      omega
    obtain ⟨j,hj⟩ := other
    have hv : d i = 2 := by have := pair i j hj; have := pos j; omega
    have val : ∀ l, d l = 1 + if l = i then 1 else 0 := by
      intro l
      split
      · subst l; omega
      · rename_i ne; have := pair l i ne; have := pos l; omega
    have hk : k = 5 := by
      simp_rw [val] at tot
      simp [Finset.sum_add_distrib] at tot
      omega
    refine ⟨i, Or.inl hk, fun l => ?_⟩
    rw [val]
    by_cases h : l = i <;> simp [h,hk]
  · push Not at heavy
    have val : ∀ l, d l = 1 := fun l => by have := pos l; have := heavy l; omega
    have hk : k = 6 := by simpa [val] using tot
    refine ⟨⟨0, by omega⟩, Or.inr hk, fun l => ?_⟩
    simp [val,hk]

lemma extractGraph {n : ℕ} (w : Fin n → ℕ) (N : Fin n → Fin n → ℕ)
    (heq : ∑ i, (w i - 6) = 6)
    (weighted :
      let S := univ.filter fun x => 6 < w x
      let A x y := 0 < N x y + N y x
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, A x y → A y z → ¬A z x) ∧
      ∀ U ⊆ S, 4 * ∑ x ∈ U, (w x - 6) ≤ 12 + #{p ∈ U ×ˢ U | A p.1 p.2})
    (noCycle : ∀ f : Fin 6 → Fin n, f.Injective → (∀ i, w (f i) = 7) →
       (∀ i, 0 < N (f i) (f (i+1)) + N (f (i+1)) (f i)) → False) :
    ∃ (n:ℕ) (x:Fin n) (A:Fin n→Fin n→Bool),(n=5∨n=6)∧
 (∀ i j,A i j=A j i)∧(∀ i,A i i=false)∧
 (∀ i j k,A i j→A j k→A k i→False)∧
 (∀ l:List (Fin n),l.Nodup→4*(l.map fun j=>if j=x∧n=5 then 2 else 1).sum≤12+(l.map fun j=>l.countP (A j)).sum)∧
 (n=6→¬∃ a b c d e f,[a,b,c,d,e,f].Nodup∧A a b∧A b c∧A c d∧A d e∧A e f∧A f a) := by
  classical
  let S := univ.filter fun x => 6 < w x
  let f : Fin S.card → Fin n := fun i => (S.equivFin.symm i).1
  have inj : f.Injective := Subtype.val_injective.comp S.equivFin.symm.injective
  have mem (i) : f i ∈ S := (S.equivFin.symm i).2
  let d := fun i => w (f i) - 6
  have pos (i) : 0 < d i := Nat.sub_pos_of_lt (mem_filter.mp (mem i)).2
  have tot : ∑ i, d i = 6 := by
    unfold d f
    rw [Equiv.sum_comp S.equivFin.symm (fun x : S => w x.1 - 6),
      Finset.sum_coe_sort S (fun x => w x - 6), ← heq]
    unfold S
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl (fun i _ => by split <;> omega)
  let A := fun i j => decide (0 < N (f i) (f j) + N (f j) (f i))
  have hA (i j) : A i j = true ↔ 0 < N (f i) (f j) + N (f j) (f i) := by simp [A]
  have sym (i j) : A i j = A j i := by unfold A; rw [Nat.add_comm]
  have tri (i j l) : A i j → A j l → A l i → False :=
    fun a b c => weighted.1 _ (mem i) _ (mem j) _ (mem l) ((hA _ _).mp a)
      ((hA _ _).mp b) ((hA _ _).mp c)
  have loop (i) : A i i = false := Bool.eq_false_iff.mpr fun h => tri i i i h h h
  have budget (l : List (Fin S.card)) (hl : l.Nodup) :
      4 * (l.map d).sum ≤ 12 + (l.map fun j => l.countP (A j)).sum := by
    let s := l.toFinset
    have sub : s.image f ⊆ S := by
      intro x hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact mem i
    have h := weighted.2 (s.image f) sub
    rw [Finset.sum_image (fun i _ j _ e => inj e), List.sum_toFinset _ hl] at h
    refine h.trans (Nat.add_le_add_left ?_ _)
    let E := (s ×ˢ s).filter fun p => A p.1 p.2
    have cover : ((s.image f ×ˢ s.image f).filter fun p => 0 < N p.1 p.2 + N p.2 p.1)
        ⊆ E.image (fun p => (f p.1, f p.2)) := by
      rintro ⟨a,b⟩ h
      obtain ⟨hh,adj⟩ := mem_filter.mp h
      obtain ⟨ha,hb⟩ := mem_product.mp hh
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
      exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mk_mem_product hi hj,(hA i j).mpr adj⟩,rfl⟩
    refine (card_le_card cover).trans (Finset.card_image_le.trans (le_of_eq ?_))
    unfold E
    rw [Finset.card_filter, Finset.sum_product, ← List.sum_toFinset _ hl]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.card_filter, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (hl.filter _), List.toFinset_filter]
  obtain ⟨x,hk,val⟩ := classify d A pos tot loop budget
  refine ⟨_,x,A,hk,sym,loop,tri,?_,?_⟩
  · rw [← funext val]
    exact budget
  · rintro six ⟨a,b,c,t,e,g,nd,ab,bc,ct,te,eg,ga⟩
    let r : Fin 6 → Fin S.card := [a,b,c,t,e,g].get
    refine noCycle (f ∘ r) (inj.comp (List.nodup_iff_injective_get.mp nd)) ?_ ?_
    · intro i
      have hv := val (r i)
      simp only [six, show ¬(6:ℕ) = 5 by decide, and_false, ↓reduceIte, d] at hv
      simp only [Function.comp_apply]
      omega
    · intro i
      apply (hA _ _).mp
      fin_cases i
      exacts [ab,bc,ct,te,eg,ga]


theorem main : H1 → H2 → H3 → OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro est transfer cycles k n s inst q c r o u F D T j e N M h l w data
  exact extractGraph w N data.1
    (transfer (envelope est) k n s inst q c r o u F data)
    (cycles k n s inst q c r o u F data)

end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1
