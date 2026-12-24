import OMAReductions.R_opg_friendly_partitions_R2_H2_R1
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Degree seven via the graph, ordering and numerical estimates. -/
open MeasureTheory ProbabilityTheory Real
namespace OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1

-- The cut obstruction and the negative-cost bound.
def H1 : Prop :=
(  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], G.IsRegularOfDegree 7 →
    (¬ ∃ A : Finset V, OMA.S_opg_friendly_partitions.IsFriendlyPartition G A) →
    let arcs := fun (A B : Finset V) => ∑ v ∈ A, (B.filter (G.Adj v)).card
    let sparse := fun (A : Finset V) =>
      ∀ U ⊆ A, ¬ (U.Nonempty ∧ ∀ v ∈ U, 4 ≤ (U.filter (G.Adj v)).card)
    let minimum := fun (A : Finset V) => sparse A ∧ sparse Aᶜ ∧
      ∀ B, sparse B → sparse Bᶜ → arcs A Aᶜ ≤ arcs B Bᶜ
    let peels := fun (A : Finset V) (P : ℕ → Finset V) =>
      (P 0 = ∅ ∧ ∀ i, i < A.card → ∃ v ∈ A, v ∉ P i ∧ P (i+1) = insert v (P i)) ∧
      ∀ i, i ≤ A.card →
        2*(arcs (P i) A : ℤ) - 7*((P i).card : ℤ) - (arcs (P i) (P i) : ℤ) ≤ -(i:ℤ)
    let weight := fun (A S : Finset V) => (arcs S A : ℤ) - 4*(S.card : ℤ)
    ∀ u : ℕ, 3 ≤ u → 5*u ≤ Fintype.card V →
      ∃ A, minimum A ∧ ∀ P, peels A P →
        ∃ i, i ≤ A.card ∧ u ≤ 6*i+8 ∧ i ≤ u+1 ∧
          2*weight A (P i)+6 ≤ 3*(i:ℤ)) ∧
 ( ∃ T : ℕ, ∀ (V:Type) [Fintype V] [DecidableEq V] (G:SimpleGraph V)
 [DecidableRel G.Adj], G.IsRegularOfDegree 7 →
 let d := fun x (S:Finset V) => (S.filter (G.Adj x)).card
 let a := fun (S:Finset V) R => ∑ v ∈ S, d v R
 ∀ A Y W:Finset V, Y⊆A → W⊆Aᶜ → ∀ t ≥ T, Y.card≤t →
 let C := fun (S:Finset V) => ((2*(a S A:ℤ)-7*(S.card:ℤ)-a S S:ℤ):ℚ)+2*(a S W:ℚ)
 let L := fun q => ∃ U:ℕ→Finset V, (U 0=∅ ∧ ∀ i<Y.card, ∃ v∈Y, v∉U i ∧ U (i+1)=insert v (U i)) ∧ ∀ i≤Y.card, C (U i)≤q
 ∀ K⊆Y, (∀ v∈K, 2≤d v K) → (∀ S⊆Y, (∀ v∈S, 2≤d v S) → S⊆K) →
 let E := (((a K K:ℤ)-2*K.card:ℤ):ℚ)/2
 let u := (t:ℚ)/1000000
 (C Y<0 → L (1773/5000*E+u/10)))

-- The density increment and the initial levels, sharing the advance rule.
def H2 : Prop :=
let S:=fun P:ℕ→Prop => (∀ a b c:ℕ, P a →
 let m:=(a:ℚ)/10000
 let M:=(b:ℚ)/10000
 let r:=(c:ℚ)/1000
 let D:=5-2*m
 let k:=1-r*M
 let w:=D-2*r
 m<M → M<2 → 1/100≤r → r≤4/5 → 0<k → k≤D-1-2*r → 1/40≤w-2*k → 7/10≤M*w-2*k →
 (∃ T:ℕ, ∀ (V:Type) [Fintype V] [DecidableEq V] (G:SimpleGraph V)
 [DecidableRel G.Adj], G.IsRegularOfDegree 7 →
 let d:=fun x (S:Finset V) => (S.filter (G.Adj x)).card
 let a:=fun (S:Finset V) R => ∑ v ∈ S, d v R
 ∀ A Y W:Finset V, Y⊆A → W⊆Aᶜ → ∀ t ≥ T, Y.card≤t →
 let C:=fun (S:Finset V) => ((2*(a S A:ℤ)-7*(S.card:ℤ)-a S S:ℤ):ℚ)+2*(a S W:ℚ)
 let L:=fun q => ∃ U:ℕ→Finset V, (U 0=∅ ∧ ∀ i<Y.card, ∃ v∈Y, v∉U i ∧ U (i+1)=insert v (U i)) ∧ ∀ i≤Y.card, C (U i)≤q
 ∀ K⊆Y, (∀ v∈K, 2≤d v K) → (∀ S⊆Y, (∀ v∈S, 2≤d v S) → S⊆K) →
 let H:=K.filter fun v => 6≤d v K
 let I:=K \ H
 let E:=(((a K K:ℤ)-2*K.card:ℤ):ℚ)/2
 let u:=(t:ℚ)/1000000
 (C Y<0 → L (1773/5000*E+u/10)) ∧
 ∀ x z:ℚ, k/(D*D+D-1-2*r)≤x → x≤k/w → 0≤z → z≤2 →
 let e:=M-2*x
 let B:=(2-m)*x*t+2*u
 C Y ≤ -(r*e+2*z)*t+u → E≤(e+z)*t+2*u →
 (132/125 ≤ m → (∀ v∈Y, 4≤d v A+d v W) ∧
 ((K.filter fun v => 0<d v (Y \ K)).card:ℚ)≤B ∧
 (a H H:ℚ)/2-7/2*H.card-69/100*∑ v∈I, ((d v I:ℚ)/2-d v I/(d v K:ℚ))≤B-(1-x)*t/2+u) →
 L ((1-(D-1)*x-r*e)/D*t-2*u)) → P b)
(∃ P:ℕ→Prop, P 0 ∧ S P ∧
 (P 15010 →
 ∃ T:ℕ, ∀ (V:Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
 [DecidableRel G.Adj], G.IsRegularOfDegree 7 →
 (¬ ∃ A, OMA.S_opg_friendly_partitions.IsFriendlyPartition G A) →
 let a:=fun (S R:Finset V) => ∑ v ∈ S, (R.filter (G.Adj v)).card
 let s:=fun (A:Finset V) => ∀ U ⊆ A, ¬ (U.Nonempty ∧ ∀ v ∈ U, 4 ≤ (U.filter (G.Adj v)).card)
 ∀ A, s A → s Aᶜ → (∀ B, s B → s Bᶜ → a A Aᶜ ≤ a B Bᶜ) →
 ∃ P:ℕ→Finset V, (P 0 = ∅ ∧ ∀ i < A.card, ∃ v ∈ A, v ∉ P i ∧ P (i+1) = insert v (P i)) ∧
 (∀ i ≤ A.card, 2*(a (P i) A:ℤ)-7*((P i).card:ℤ)-a (P i) (P i) ≤ -(i:ℤ)) ∧
 ∀ i ≤ A.card, i*T ≤ Fintype.card V → 1501/1000*(i:ℚ)-T ≤ (((a (P i) A:ℤ)-4*((P i).card:ℤ):ℤ):ℚ))) ∧
(∀ P:ℕ→Prop, P 0 → S P → P 10560)

-- The arithmetic schedule and supporting planes, sharing the row encoding.
def H3 : Prop :=
 let d := fun i:ℕ => 606838401936385535907644377108201730764047429718351904303314621838724021008776086814136931180434053476043967700577531807402356343082750517411261756374431021750053516703125288782186357248925296123694858600805345208735650407968751428855552842119580685909037094068341315876248138953816887477803592450595616845366070880794846241288714529251495380247635586643493883648514880589932071912070351947084856189121541761071271708427138410144403201257495032311764398566449906191340718134573348038259584426820347154396086511933517930557856078090185339819868207450960054560516527313394751146576070800227788599312807468301284423722365993399202627498397326929524471205529030682162022519960813431938170788635064043695613933856954758131428324967830649582456057150/160000^i%160000
 let v:ℕ→ℕ := fun i => 10560 + ∑ j ∈ Finset.range i, d j/400
 ( ∀ P : ℕ→Prop, P 10560 → (∀ i<143, P (v i) →
 let m := (v i:ℚ)/10000
 let M := (v (i+1):ℚ)/10000
 let r := ((d i%400:ℕ):ℚ)/1000
 let D := 5-2*m
 let k := 1-r*M
 let w := D-2*r
 m<M → M<2 → 1/100≤r → r≤4/5 → 0<k → k≤D-1-2*r → 1/40≤w-2*k → 7/10≤M*w-2*k →
 P (v (i+1))) → P 15010) ∧
 ( ∀ p q f g:ℚ, 0≤p → 0≤f → 0≤g → ((q≤2*p ∧ ∀ v ∈ ([(399,615,23,1818),(184,614,11,2701),(311,32,219,1985),(208,20,7,2405),(120,41,327,2765),(193,12,467,2416),(333,542,190,2019),(28,95,274,3229),(0,560,0,3580)]:List (ℚ×ℚ×ℚ×ℚ)),
   let (a,b,c,d) := v
   10000*q+10*b*f≤10*a*p+10*c*g+d) ∨
 (f=0 ∧ g=0 ∧ ((p≤1/5 ∧ q-4/5*p≤9/100 ∧ q-2*p≤4/1000) ∨
  (68/100≤p ∧ q≤319/1000)))) →
 ∀ i<143,
 let m := (v i:ℚ)/10000
 let M := (v (i+1):ℚ)/10000
 let r := ((d i%400:ℕ):ℚ)/1000
 let D := 5-2*m
 let k := 1-r*M
 let w := D-2*r
 ∀ x∈[k/(D*D+D-1-2*r),k/w], ∀ z∈[(0:ℚ),2],
 let e := M-2*x
 let y := (2-m)*x
 (-p)*(r*e+2*z)+q*(e+z)+f*y+g*(y-(1-x)/2)+82/100000 ≤ (1-(D-1)*x-r*e)/D)

-- The Gaussian comparison and the three ranges of the coefficient ramp.
def H4 : Prop :=
 ∃ T : ℕ, ∀ (V:Type) [Fintype V] [DecidableEq V] (G:SimpleGraph V)
 [DecidableRel G.Adj], G.IsRegularOfDegree 7 →
 let d := fun x (S:Finset V) => (S.filter (G.Adj x)).card
 let a := fun (S:Finset V) R => ∑ v ∈ S, d v R
 ∀ A Y W:Finset V, Y⊆A → W⊆Aᶜ → ∀ t ≥ T, Y.card≤t →
 let C := fun (S:Finset V) => ((2*(a S A:ℤ)-7*(S.card:ℤ)-a S S:ℤ):ℚ)+2*(a S W:ℚ)
 ∀ K⊆Y, (∀ v∈K, 2≤d v K) → (∀ S⊆Y, (∀ v∈S, 2≤d v S) → S⊆K) →
 let H := K.filter fun v => 6≤d v K
 let I := K \ H
 let E := (((a K K:ℤ)-2*K.card:ℤ):ℚ)/2
 let u := (t:ℚ)/1000000
 (∀ v∈Y, 4≤d v A+d v W) →
 ∃ U:ℕ→Finset V, (U 0=∅ ∧ ∀ i<Y.card, ∃ v∈Y, v∉U i ∧ U (i+1)=insert v (U i)) ∧
 ∀ j≤Y.card, ∃ p q f g:ℚ, 0≤p ∧ 0≤q ∧ 0≤f ∧ 0≤g ∧ p+q+f+g≤2 ∧
 C (U j)≤p*C Y+q*E+f*(K.filter fun v => 0<d v (Y \ K)).card+
 g*((a H H:ℚ)/2-7/2*H.card-69/100*∑ v∈I, ((d v I:ℚ)/2-d v I/(d v K:ℚ)))+810*u ∧
 ((q≤2*p ∧ ∀ v ∈ ([(399,615,23,1818),(184,614,11,2701),(311,32,219,1985),(208,20,7,2405),(120,41,327,2765),(193,12,467,2416),(333,542,190,2019),(28,95,274,3229),(0,560,0,3580)]:List (ℚ×ℚ×ℚ×ℚ)),
   let (a,b,c,d) := v
   10000*q+10*b*f≤10*a*p+10*c*g+d) ∨
 (f=0 ∧ g=0 ∧ ((p≤1/5 ∧ q-4/5*p≤9/100 ∧ q-2*p≤4/1000) ∨
  (68/100≤p ∧ q≤319/1000))))

section

private theorem affine_segment {x l h : ℚ} (P : ℚ → ℚ) (xl : l ≤ x) (xh : x ≤ h)
    (el : P l ≤ 0) (eh : P h ≤ 0)
    (linear : (h-l)*P x = (h-x)*P l+(x-l)*P h) : P x ≤ 0 := by
  rcases (xl.trans xh).eq_or_lt with e | lt
  · have hx : x = l := by linarith
    rwa [hx]
  exact nonpos_of_mul_nonpos_right (linear.le.trans (add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr xh) el)
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr xl) eh))) (sub_pos.mpr lt)

set_option maxHeartbeats 2000000 in
private theorem transfer :
  (
     ∀ m M r x z t N E F H p q f g : ℚ,
     let D := 5-2*m
     let k := 1-r*M
     let l := k/(D*D+D-1-2*r)
     let h := k/(D-2*r)
     let e := fun y => M-2*y
     let b := fun y => (2-m)*y
     let J := fun y => (1-(D-1)*y-r*e y)/D
     let u := t/1000000
     l ≤ x → x ≤ h → 0 ≤ z → z ≤ 2 → 0 ≤ t →
     N ≤ -(r*e x+2*z)*t+u → E ≤ (e x+z)*t+2*u →
     F ≤ b x*t+2*u → H ≤ b x*t+2*u-(1-x)*t/2+u →
     0 ≤ p → 0 ≤ q → 0 ≤ f → 0 ≤ g → p+q+f+g ≤ 2 →
     (∀ y ∈ [l,h], ∀ s ∈ [(0:ℚ),2],
       -p*(r*e y+2*s)+q*(e y+s)+f*b y+g*(b y-(1-y)/2)+82/100000 ≤ J y) →
     p*N+q*E+f*F+g*H+810*u ≤ J x*t-2*u
  ) := by
  intro m M r x z t N E F H p q f g D k l h e b J u xl xh zl zh ht charge ex flags high np nq nf ng bd corner
  let R := fun y s : ℚ => -p*(r*e y+2*s)+q*(e y+s)+f*b y+g*(b y-(1-y)/2)+82/100000-J y
  have column (y : ℚ) (hy : y ∈ [l,h]) : R y z ≤ 0 := by
    apply affine_segment (R y) zl zh
    · exact sub_nonpos.mpr (corner y hy 0 (by simp))
    · exact sub_nonpos.mpr (corner y hy 2 (by simp))
    · unfold R
      ring
  have estimate : R x z ≤ 0 := by
    apply affine_segment (fun y => R y z) xl xh (column l (by simp)) (column h (by simp))
    unfold R J b e
    ring
  have scaled := mul_nonpos_of_nonpos_of_nonneg estimate ht
  unfold R at scaled
  have hu : 0 ≤ u := div_nonneg ht (by norm_num)
  have err := mul_le_mul_of_nonneg_right bd hu
  have cn := mul_le_mul_of_nonneg_left charge np
  have ce := mul_le_mul_of_nonneg_left ex nq
  have cf := mul_le_mul_of_nonneg_left flags nf
  have ch := mul_le_mul_of_nonneg_left high ng
  have pn := mul_nonneg np hu
  have qn := mul_nonneg nq hu
  have fn := mul_nonneg nf hu
  unfold u at cn ce cf ch err pn qn fn ⊢
  linarith only [scaled,cn,ce,cf,ch,err,pn,qn,fn,ht]

set_option maxHeartbeats 2500000 in
private theorem combineCut :
  (
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
        [DecidableRel G.Adj], G.IsRegularOfDegree 7 →
        (¬ ∃ A : Finset V, OMA.S_opg_friendly_partitions.IsFriendlyPartition G A) →
        let arcs := fun (A B : Finset V) => ∑ v ∈ A, (B.filter (G.Adj v)).card
        let sparse := fun (A : Finset V) =>
          ∀ U ⊆ A, ¬ (U.Nonempty ∧ ∀ v ∈ U, 4 ≤ (U.filter (G.Adj v)).card)
        let minimum := fun (A : Finset V) => sparse A ∧ sparse Aᶜ ∧
          ∀ B, sparse B → sparse Bᶜ → arcs A Aᶜ ≤ arcs B Bᶜ
        let peels := fun (A : Finset V) (P : ℕ → Finset V) =>
          (P 0 = ∅ ∧ ∀ i, i < A.card → ∃ v ∈ A, v ∉ P i ∧ P (i+1) = insert v (P i)) ∧
          ∀ i, i ≤ A.card →
            2*(arcs (P i) A : ℤ) - 7*((P i).card : ℤ) - (arcs (P i) (P i) : ℤ) ≤ -(i:ℤ)
        let weight := fun (A S : Finset V) => (arcs S A : ℤ) - 4*(S.card : ℤ)
        ∀ u : ℕ, 3 ≤ u → 5*u ≤ Fintype.card V →
          ∃ A, minimum A ∧ ∀ P, peels A P →
            ∃ i, i ≤ A.card ∧ u ≤ 6*i+8 ∧ i ≤ u+1 ∧
              2*weight A (P i)+6 ≤ 3*(i:ℤ)
  ) →
  (
      ∃ T : ℕ,
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
        [DecidableRel G.Adj], G.IsRegularOfDegree 7 →
        (¬ ∃ A : Finset V, OMA.S_opg_friendly_partitions.IsFriendlyPartition G A) →
        let arcs := fun (A B : Finset V) => ∑ v ∈ A, (B.filter (G.Adj v)).card
        let sparse := fun (A : Finset V) =>
          ∀ U ⊆ A, ¬ (U.Nonempty ∧ ∀ v ∈ U, 4 ≤ (U.filter (G.Adj v)).card)
        let minimum := fun (A : Finset V) => sparse A ∧ sparse Aᶜ ∧
          ∀ B, sparse B → sparse Bᶜ → arcs A Aᶜ ≤ arcs B Bᶜ
        let peels := fun (A : Finset V) (P : ℕ → Finset V) =>
          (P 0 = ∅ ∧ ∀ i, i < A.card → ∃ v ∈ A, v ∉ P i ∧ P (i+1) = insert v (P i)) ∧
          ∀ i, i ≤ A.card →
            2*(arcs (P i) A : ℤ) - 7*((P i).card : ℤ) - (arcs (P i) (P i) : ℤ) ≤ -(i:ℤ)
        let weight := fun (A S : Finset V) => (arcs S A : ℤ) - 4*(S.card : ℤ)
        ∀ A, minimum A → ∃ P, peels A P ∧
          ∀ i, T ≤ i → i ≤ A.card → i*T ≤ Fintype.card V →
            3*(i:ℤ) ≤ 2*weight A (P i)
  ) →
  OMA.R_opg_friendly_partitions_R2_H2_R1.H1 := by
  intro light dense
  obtain ⟨T, lower⟩ := dense
  let u := 6*T+8
  refine ⟨5*u + (u+1)*T, ?_⟩
  intro V _ _ G _ large reg
  by_contra bad
  have hu : 3 ≤ u := by unfold u; omega
  obtain ⟨A, hA, allP⟩ := light V G reg bad u hu (by omega)
  obtain ⟨P, hp, high⟩ := lower V G reg bad A hA
  obtain ⟨i, avail, left, right, low⟩ := allP P hp
  have enough : i*T ≤ Fintype.card V :=
    (Nat.mul_le_mul_right T right).trans (by omega)
  have opposite := high i (by unfold u at left; omega) avail enough
  omega

set_option maxHeartbeats 2500000 in
private theorem combineDensity :
  (
     ∃ P : ℕ→Prop, P 0 ∧ (∀ a b c : ℕ, P a →
     let m := (a:ℚ)/10000
     let M := (b:ℚ)/10000
     let r := (c:ℚ)/1000
     let D := 5-2*m
     let k := 1-r*M
     let w := D-2*r
     m<M → M<2 → 1/100≤r → r≤4/5 → 0<k → k≤D-1-2*r → 1/40≤w-2*k → 7/10≤M*w-2*k →
     (∃ T : ℕ, ∀ (V:Type) [Fintype V] [DecidableEq V] (G:SimpleGraph V)
     [DecidableRel G.Adj], G.IsRegularOfDegree 7 →
     let d := fun x (S:Finset V) => (S.filter (G.Adj x)).card
     let a := fun (S:Finset V) R => ∑ v ∈ S, d v R
     ∀ A Y W:Finset V, Y⊆A → W⊆Aᶜ → ∀ t ≥ T, Y.card≤t →
     let C := fun (S:Finset V) => ((2*(a S A:ℤ)-7*(S.card:ℤ)-a S S:ℤ):ℚ)+2*(a S W:ℚ)
     let L := fun q => ∃ U:ℕ→Finset V, (U 0=∅ ∧ ∀ i<Y.card, ∃ v∈Y, v∉U i ∧ U (i+1)=insert v (U i)) ∧ ∀ i≤Y.card, C (U i)≤q
     ∀ K⊆Y, (∀ v∈K, 2≤d v K) → (∀ S⊆Y, (∀ v∈S, 2≤d v S) → S⊆K) →
     let H := K.filter fun v => 6≤d v K
     let I := K \ H
     let E := (((a K K:ℤ)-2*K.card:ℤ):ℚ)/2
     let u := (t:ℚ)/1000000
     (C Y<0 → L (1773/5000*E+u/10)) ∧
     ∀ x z:ℚ, k/(D*D+D-1-2*r)≤x → x≤k/w → 0≤z → z≤2 →
     let e := M-2*x
     let B := (2-m)*x*t+2*u
     C Y ≤ -(r*e+2*z)*t+u → E≤(e+z)*t+2*u →
     (132/125 ≤ m → (∀ v∈Y, 4≤d v A+d v W) ∧
     ((K.filter fun v => 0<d v (Y \ K)).card:ℚ)≤B ∧
     (a H H:ℚ)/2-7/2*H.card-69/100*∑ v∈I, ((d v I:ℚ)/2-d v I/(d v K:ℚ))≤B-(1-x)*t/2+u) →
     L ((1-(D-1)*x-r*e)/D*t-2*u)) → P b) ∧
     (P 15010 →
     ∃ T : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
     [DecidableRel G.Adj], G.IsRegularOfDegree 7 →
     (¬ ∃ A, OMA.S_opg_friendly_partitions.IsFriendlyPartition G A) →
     let a := fun (S R:Finset V) => ∑ v ∈ S, (R.filter (G.Adj v)).card
     let s := fun (A:Finset V) => ∀ U ⊆ A, ¬ (U.Nonempty ∧ ∀ v ∈ U, 4 ≤ (U.filter (G.Adj v)).card)
     ∀ A, s A → s Aᶜ → (∀ B, s B → s Bᶜ → a A Aᶜ ≤ a B Bᶜ) →
     ∃ P : ℕ→Finset V, (P 0 = ∅ ∧ ∀ i < A.card, ∃ v ∈ A, v ∉ P i ∧ P (i+1) = insert v (P i)) ∧
     (∀ i ≤ A.card, 2*(a (P i) A:ℤ)-7*((P i).card:ℤ)-a (P i) (P i) ≤ -(i:ℤ)) ∧
     ∀ i ≤ A.card, i*T ≤ Fintype.card V → 1501/1000*(i:ℚ)-T ≤ (((a (P i) A:ℤ)-4*((P i).card:ℤ):ℤ):ℚ))
  ) →
  (
     ∀ P : ℕ→Prop, P 0 → (∀ a b c : ℕ, P a →
     let m := (a:ℚ)/10000
     let M := (b:ℚ)/10000
     let r := (c:ℚ)/1000
     let D := 5-2*m
     let k := 1-r*M
     let w := D-2*r
     m<M → M<2 → 1/100≤r → r≤4/5 → 0<k → k≤D-1-2*r → 1/40≤w-2*k → 7/10≤M*w-2*k →
     (∃ T : ℕ, ∀ (V:Type) [Fintype V] [DecidableEq V] (G:SimpleGraph V)
     [DecidableRel G.Adj], G.IsRegularOfDegree 7 →
     let d := fun x (S:Finset V) => (S.filter (G.Adj x)).card
     let a := fun (S:Finset V) R => ∑ v ∈ S, d v R
     ∀ A Y W:Finset V, Y⊆A → W⊆Aᶜ → ∀ t ≥ T, Y.card≤t →
     let C := fun (S:Finset V) => ((2*(a S A:ℤ)-7*(S.card:ℤ)-a S S:ℤ):ℚ)+2*(a S W:ℚ)
     let L := fun q => ∃ U:ℕ→Finset V, (U 0=∅ ∧ ∀ i<Y.card, ∃ v∈Y, v∉U i ∧ U (i+1)=insert v (U i)) ∧ ∀ i≤Y.card, C (U i)≤q
     ∀ K⊆Y, (∀ v∈K, 2≤d v K) → (∀ S⊆Y, (∀ v∈S, 2≤d v S) → S⊆K) →
     let H := K.filter fun v => 6≤d v K
     let I := K \ H
     let E := (((a K K:ℤ)-2*K.card:ℤ):ℚ)/2
     let u := (t:ℚ)/1000000
     (C Y<0 → L (1773/5000*E+u/10)) ∧
     ∀ x z:ℚ, k/(D*D+D-1-2*r)≤x → x≤k/w → 0≤z → z≤2 →
     let e := M-2*x
     let B := (2-m)*x*t+2*u
     C Y ≤ -(r*e+2*z)*t+u → E≤(e+z)*t+2*u →
     (132/125 ≤ m → (∀ v∈Y, 4≤d v A+d v W) ∧
     ((K.filter fun v => 0<d v (Y \ K)).card:ℚ)≤B ∧
     (a H H:ℚ)/2-7/2*H.card-69/100*∑ v∈I, ((d v I:ℚ)/2-d v I/(d v K:ℚ))≤B-(1-x)*t/2+u) →
     L ((1-(D-1)*x-r*e)/D*t-2*u)) → P b) → P 15010
  ) →
  (
      ∃ T : ℕ,
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
        [DecidableRel G.Adj], G.IsRegularOfDegree 7 →
        (¬ ∃ A : Finset V, OMA.S_opg_friendly_partitions.IsFriendlyPartition G A) →
        let arcs := fun (A B : Finset V) => ∑ v ∈ A, (B.filter (G.Adj v)).card
        let sparse := fun (A : Finset V) =>
          ∀ U ⊆ A, ¬ (U.Nonempty ∧ ∀ v ∈ U, 4 ≤ (U.filter (G.Adj v)).card)
        let minimum := fun (A : Finset V) => sparse A ∧ sparse Aᶜ ∧
          ∀ B, sparse B → sparse Bᶜ → arcs A Aᶜ ≤ arcs B Bᶜ
        let peels := fun (A : Finset V) (P : ℕ → Finset V) =>
          (P 0 = ∅ ∧ ∀ i, i < A.card → ∃ v ∈ A, v ∉ P i ∧ P (i+1) = insert v (P i)) ∧
          ∀ i, i ≤ A.card →
            2*(arcs (P i) A : ℤ) - 7*((P i).card : ℤ) - (arcs (P i) (P i) : ℤ) ≤ -(i:ℤ)
        let weight := fun (A S : Finset V) => (arcs S A : ℤ) - 4*(S.card : ℤ)
        ∀ A, minimum A → ∃ P, peels A P ∧
          ∀ i, T ≤ i → i ≤ A.card → i*T ≤ Fintype.card V →
            3*(i:ℤ) ≤ 2*weight A (P i)
  ) := by
  rintro ⟨P, zero, step, top⟩ reach
  obtain ⟨T, high⟩ := top (reach P zero step)
  refine ⟨1000*T, ?_⟩
  intro V _ _ G _ reg bad _ _ _ _ _ A mn
  obtain ⟨P, hp, small, dense⟩ := high V G reg bad A mn.1 mn.2.1 mn.2.2
  refine ⟨P, ⟨hp, small⟩, ?_⟩
  intro i lo hi space
  have gap := dense i hi ((Nat.mul_le_mul_left i (show T ≤ 1000*T by omega)).trans space)
  have room : 1000*(T:ℚ) ≤ i := by exact_mod_cast lo
  let w := (∑ v ∈ P i, (A.filter (G.Adj v)).card : ℕ)
  change 1501/1000*(i:ℚ)-T ≤ (((w:ℤ)-4*((P i).card:ℤ):ℤ):ℚ) at gap
  have low : 3*(i:ℚ) ≤ 2*((((w:ℤ)-4*((P i).card:ℤ)):ℤ):ℚ) := by linarith only [gap,room]
  change 3*(i:ℤ) ≤ 2*((w:ℤ)-4*((P i).card:ℤ))
  exact_mod_cast low

set_option maxHeartbeats 2500000 in
private theorem combineSchedule :
  (
     ∀ P : ℕ→Prop, P 0 → (∀ a b c : ℕ, P a →
     let m := (a:ℚ)/10000
     let M := (b:ℚ)/10000
     let r := (c:ℚ)/1000
     let D := 5-2*m
     let k := 1-r*M
     let w := D-2*r
     m<M → M<2 → 1/100≤r → r≤4/5 → 0<k → k≤D-1-2*r → 1/40≤w-2*k → 7/10≤M*w-2*k →
     (∃ T : ℕ, ∀ (V:Type) [Fintype V] [DecidableEq V] (G:SimpleGraph V)
     [DecidableRel G.Adj], G.IsRegularOfDegree 7 →
     let d := fun x (S:Finset V) => (S.filter (G.Adj x)).card
     let a := fun (S:Finset V) R => ∑ v ∈ S, d v R
     ∀ A Y W:Finset V, Y⊆A → W⊆Aᶜ → ∀ t ≥ T, Y.card≤t →
     let C := fun (S:Finset V) => ((2*(a S A:ℤ)-7*(S.card:ℤ)-a S S:ℤ):ℚ)+2*(a S W:ℚ)
     let L := fun q => ∃ U:ℕ→Finset V, (U 0=∅ ∧ ∀ i<Y.card, ∃ v∈Y, v∉U i ∧ U (i+1)=insert v (U i)) ∧ ∀ i≤Y.card, C (U i)≤q
     ∀ K⊆Y, (∀ v∈K, 2≤d v K) → (∀ S⊆Y, (∀ v∈S, 2≤d v S) → S⊆K) →
     let H := K.filter fun v => 6≤d v K
     let I := K \ H
     let E := (((a K K:ℤ)-2*K.card:ℤ):ℚ)/2
     let u := (t:ℚ)/1000000
     (C Y<0 → L (1773/5000*E+u/10)) ∧
     ∀ x z:ℚ, k/(D*D+D-1-2*r)≤x → x≤k/w → 0≤z → z≤2 →
     let e := M-2*x
     let B := (2-m)*x*t+2*u
     C Y ≤ -(r*e+2*z)*t+u → E≤(e+z)*t+2*u →
     (132/125 ≤ m → (∀ v∈Y, 4≤d v A+d v W) ∧
     ((K.filter fun v => 0<d v (Y \ K)).card:ℚ)≤B ∧
     (a H H:ℚ)/2-7/2*H.card-69/100*∑ v∈I, ((d v I:ℚ)/2-d v I/(d v K:ℚ))≤B-(1-x)*t/2+u) →
     L ((1-(D-1)*x-r*e)/D*t-2*u)) → P b) → P 10560
  ) →
  (
     let d := fun i:ℕ => 606838401936385535907644377108201730764047429718351904303314621838724021008776086814136931180434053476043967700577531807402356343082750517411261756374431021750053516703125288782186357248925296123694858600805345208735650407968751428855552842119580685909037094068341315876248138953816887477803592450595616845366070880794846241288714529251495380247635586643493883648514880589932071912070351947084856189121541761071271708427138410144403201257495032311764398566449906191340718134573348038259584426820347154396086511933517930557856078090185339819868207450960054560516527313394751146576070800227788599312807468301284423722365993399202627498397326929524471205529030682162022519960813431938170788635064043695613933856954758131428324967830649582456057150/160000^i%160000
     let v:ℕ→ℕ := fun i => 10560 + ∑ j ∈ Finset.range i, d j/400
     ∀ P : ℕ→Prop, P 10560 → (∀ i<143, P (v i) →
     let m := (v i:ℚ)/10000
     let M := (v (i+1):ℚ)/10000
     let r := ((d i%400:ℕ):ℚ)/1000
     let D := 5-2*m
     let k := 1-r*M
     let w := D-2*r
     m<M → M<2 → 1/100≤r → r≤4/5 → 0<k → k≤D-1-2*r → 1/40≤w-2*k → 7/10≤M*w-2*k →
     P (v (i+1))) → P 15010
  ) →
  (
     let d := fun i:ℕ => 606838401936385535907644377108201730764047429718351904303314621838724021008776086814136931180434053476043967700577531807402356343082750517411261756374431021750053516703125288782186357248925296123694858600805345208735650407968751428855552842119580685909037094068341315876248138953816887477803592450595616845366070880794846241288714529251495380247635586643493883648514880589932071912070351947084856189121541761071271708427138410144403201257495032311764398566449906191340718134573348038259584426820347154396086511933517930557856078090185339819868207450960054560516527313394751146576070800227788599312807468301284423722365993399202627498397326929524471205529030682162022519960813431938170788635064043695613933856954758131428324967830649582456057150/160000^i%160000
     let v:ℕ→ℕ := fun i => 10560 + ∑ j ∈ Finset.range i, d j/400
     ∀ i<143,
     let m := (v i:ℚ)/10000
     let M := (v (i+1):ℚ)/10000
     let r := ((d i%400:ℕ):ℚ)/1000
     let D := 5-2*m
     let k := 1-r*M
     let w := D-2*r
     ∃ T : ℕ, ∀ (V:Type) [Fintype V] [DecidableEq V] (G:SimpleGraph V)
     [DecidableRel G.Adj], G.IsRegularOfDegree 7 →
     let d := fun x (S:Finset V) => (S.filter (G.Adj x)).card
     let a := fun (S:Finset V) R => ∑ v ∈ S, d v R
     ∀ A Y W:Finset V, Y⊆A → W⊆Aᶜ → ∀ t ≥ T, Y.card≤t →
     let C := fun (S:Finset V) => ((2*(a S A:ℤ)-7*(S.card:ℤ)-a S S:ℤ):ℚ)+2*(a S W:ℚ)
     let L := fun q => ∃ U:ℕ→Finset V, (U 0=∅ ∧ ∀ i<Y.card, ∃ v∈Y, v∉U i ∧ U (i+1)=insert v (U i)) ∧ ∀ i≤Y.card, C (U i)≤q
     ∀ K⊆Y, (∀ v∈K, 2≤d v K) → (∀ S⊆Y, (∀ v∈S, 2≤d v S) → S⊆K) →
     let H := K.filter fun v => 6≤d v K
     let I := K \ H
     let E := (((a K K:ℤ)-2*K.card:ℤ):ℚ)/2
     let u := (t:ℚ)/1000000
     (C Y<0 → L (1773/5000*E+u/10)) ∧
     ∀ x z:ℚ, k/(D*D+D-1-2*r)≤x → x≤k/w → 0≤z → z≤2 →
     let e := M-2*x
     let B := (2-m)*x*t+2*u
     C Y ≤ -(r*e+2*z)*t+u → E≤(e+z)*t+2*u →
     (132/125 ≤ m → (∀ v∈Y, 4≤d v A+d v W) ∧
     ((K.filter fun v => 0<d v (Y \ K)).card:ℚ)≤B ∧
     (a H H:ℚ)/2-7/2*H.card-69/100*∑ v∈I, ((d v I:ℚ)/2-d v I/(d v K:ℚ))≤B-(1-x)*t/2+u) →
     L ((1-(D-1)*x-r*e)/D*t-2*u)
  ) →
  (
     ∀ P : ℕ→Prop, P 0 → (∀ a b c : ℕ, P a →
     let m := (a:ℚ)/10000
     let M := (b:ℚ)/10000
     let r := (c:ℚ)/1000
     let D := 5-2*m
     let k := 1-r*M
     let w := D-2*r
     m<M → M<2 → 1/100≤r → r≤4/5 → 0<k → k≤D-1-2*r → 1/40≤w-2*k → 7/10≤M*w-2*k →
     (∃ T : ℕ, ∀ (V:Type) [Fintype V] [DecidableEq V] (G:SimpleGraph V)
     [DecidableRel G.Adj], G.IsRegularOfDegree 7 →
     let d := fun x (S:Finset V) => (S.filter (G.Adj x)).card
     let a := fun (S:Finset V) R => ∑ v ∈ S, d v R
     ∀ A Y W:Finset V, Y⊆A → W⊆Aᶜ → ∀ t ≥ T, Y.card≤t →
     let C := fun (S:Finset V) => ((2*(a S A:ℤ)-7*(S.card:ℤ)-a S S:ℤ):ℚ)+2*(a S W:ℚ)
     let L := fun q => ∃ U:ℕ→Finset V, (U 0=∅ ∧ ∀ i<Y.card, ∃ v∈Y, v∉U i ∧ U (i+1)=insert v (U i)) ∧ ∀ i≤Y.card, C (U i)≤q
     ∀ K⊆Y, (∀ v∈K, 2≤d v K) → (∀ S⊆Y, (∀ v∈S, 2≤d v S) → S⊆K) →
     let H := K.filter fun v => 6≤d v K
     let I := K \ H
     let E := (((a K K:ℤ)-2*K.card:ℤ):ℚ)/2
     let u := (t:ℚ)/1000000
     (C Y<0 → L (1773/5000*E+u/10)) ∧
     ∀ x z:ℚ, k/(D*D+D-1-2*r)≤x → x≤k/w → 0≤z → z≤2 →
     let e := M-2*x
     let B := (2-m)*x*t+2*u
     C Y ≤ -(r*e+2*z)*t+u → E≤(e+z)*t+2*u →
     (132/125 ≤ m → (∀ v∈Y, 4≤d v A+d v W) ∧
     ((K.filter fun v => 0<d v (Y \ K)).card:ℚ)≤B ∧
     (a H H:ℚ)/2-7/2*H.card-69/100*∑ v∈I, ((d v I:ℚ)/2-d v I/(d v K:ℚ))≤B-(1-x)*t/2+u) →
     L ((1-(D-1)*x-r*e)/D*t-2*u)) → P b) → P 15010
  ) := by
  intro early schedule localBound P zero step
  let d := fun i : ℕ => 606838401936385535907644377108201730764047429718351904303314621838724021008776086814136931180434053476043967700577531807402356343082750517411261756374431021750053516703125288782186357248925296123694858600805345208735650407968751428855552842119580685909037094068341315876248138953816887477803592450595616845366070880794846241288714529251495380247635586643493883648514880589932071912070351947084856189121541761071271708427138410144403201257495032311764398566449906191340718134573348038259584426820347154396086511933517930557856078090185339819868207450960054560516527313394751146576070800227788599312807468301284423722365993399202627498397326929524471205529030682162022519960813431938170788635064043695613933856954758131428324967830649582456057150/160000^i%160000
  let v:ℕ→ℕ := fun i => 10560 + ∑ j ∈ Finset.range i, d j/400
  refine schedule P (early P zero step) ?_
  intro i hi atI _ _ _ _ _ _ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  exact step (v i) (v (i+1)) (d i%400) atI h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ (localBound i hi)

set_option maxHeartbeats 2500000 in
private theorem combineOrders :
  (
     ∃ T : ℕ, ∀ (V:Type) [Fintype V] [DecidableEq V] (G:SimpleGraph V)
     [DecidableRel G.Adj], G.IsRegularOfDegree 7 →
     let d := fun x (S:Finset V) => (S.filter (G.Adj x)).card
     let a := fun (S:Finset V) R => ∑ v ∈ S, d v R
     ∀ A Y W:Finset V, Y⊆A → W⊆Aᶜ → ∀ t ≥ T, Y.card≤t →
     let C := fun (S:Finset V) => ((2*(a S A:ℤ)-7*(S.card:ℤ)-a S S:ℤ):ℚ)+2*(a S W:ℚ)
     let L := fun q => ∃ U:ℕ→Finset V, (U 0=∅ ∧ ∀ i<Y.card, ∃ v∈Y, v∉U i ∧ U (i+1)=insert v (U i)) ∧ ∀ i≤Y.card, C (U i)≤q
     ∀ K⊆Y, (∀ v∈K, 2≤d v K) → (∀ S⊆Y, (∀ v∈S, 2≤d v S) → S⊆K) →
     let E := (((a K K:ℤ)-2*K.card:ℤ):ℚ)/2
     let u := (t:ℚ)/1000000
     (C Y<0 → L (1773/5000*E+u/10))
  ) →
  (
     ∀ m M r x z t N E F H p q f g : ℚ,
     let D := 5-2*m
     let k := 1-r*M
     let l := k/(D*D+D-1-2*r)
     let h := k/(D-2*r)
     let e := fun y => M-2*y
     let b := fun y => (2-m)*y
     let J := fun y => (1-(D-1)*y-r*e y)/D
     let u := t/1000000
     l ≤ x → x ≤ h → 0 ≤ z → z ≤ 2 → 0 ≤ t →
     N ≤ -(r*e x+2*z)*t+u → E ≤ (e x+z)*t+2*u →
     F ≤ b x*t+2*u → H ≤ b x*t+2*u-(1-x)*t/2+u →
     0 ≤ p → 0 ≤ q → 0 ≤ f → 0 ≤ g → p+q+f+g ≤ 2 →
     (∀ y ∈ [l,h], ∀ s ∈ [(0:ℚ),2],
       -p*(r*e y+2*s)+q*(e y+s)+f*b y+g*(b y-(1-y)/2)+82/100000 ≤ J y) →
     p*N+q*E+f*F+g*H+810*u ≤ J x*t-2*u
  ) →
  (
     ∃ T : ℕ, ∀ (V:Type) [Fintype V] [DecidableEq V] (G:SimpleGraph V)
     [DecidableRel G.Adj], G.IsRegularOfDegree 7 →
     let d := fun x (S:Finset V) => (S.filter (G.Adj x)).card
     let a := fun (S:Finset V) R => ∑ v ∈ S, d v R
     ∀ A Y W:Finset V, Y⊆A → W⊆Aᶜ → ∀ t ≥ T, Y.card≤t →
     let C := fun (S:Finset V) => ((2*(a S A:ℤ)-7*(S.card:ℤ)-a S S:ℤ):ℚ)+2*(a S W:ℚ)
     ∀ K⊆Y, (∀ v∈K, 2≤d v K) → (∀ S⊆Y, (∀ v∈S, 2≤d v S) → S⊆K) →
     let H := K.filter fun v => 6≤d v K
     let I := K \ H
     let E := (((a K K:ℤ)-2*K.card:ℤ):ℚ)/2
     let u := (t:ℚ)/1000000
     (∀ v∈Y, 4≤d v A+d v W) →
     ∃ U:ℕ→Finset V, (U 0=∅ ∧ ∀ i<Y.card, ∃ v∈Y, v∉U i ∧ U (i+1)=insert v (U i)) ∧
     ∀ j≤Y.card, ∃ p q f g:ℚ, 0≤p ∧ 0≤q ∧ 0≤f ∧ 0≤g ∧ p+q+f+g≤2 ∧
     C (U j)≤p*C Y+q*E+f*(K.filter fun v => 0<d v (Y \ K)).card+
     g*((a H H:ℚ)/2-7/2*H.card-69/100*∑ v∈I, ((d v I:ℚ)/2-d v I/(d v K:ℚ)))+810*u ∧
     let d := fun i:ℕ => 606838401936385535907644377108201730764047429718351904303314621838724021008776086814136931180434053476043967700577531807402356343082750517411261756374431021750053516703125288782186357248925296123694858600805345208735650407968751428855552842119580685909037094068341315876248138953816887477803592450595616845366070880794846241288714529251495380247635586643493883648514880589932071912070351947084856189121541761071271708427138410144403201257495032311764398566449906191340718134573348038259584426820347154396086511933517930557856078090185339819868207450960054560516527313394751146576070800227788599312807468301284423722365993399202627498397326929524471205529030682162022519960813431938170788635064043695613933856954758131428324967830649582456057150/160000^i%160000
     let v:ℕ→ℕ := fun i => 10560 + ∑ j ∈ Finset.range i, d j/400
     ∀ i<143,
     let m := (v i:ℚ)/10000
     let M := (v (i+1):ℚ)/10000
     let r := ((d i%400:ℕ):ℚ)/1000
     let D := 5-2*m
     let k := 1-r*M
     let w := D-2*r
     ∀ x∈[k/(D*D+D-1-2*r),k/w], ∀ z∈[(0:ℚ),2],
     let e := M-2*x
     let y := (2-m)*x
     (-p)*(r*e+2*z)+q*(e+z)+f*y+g*(y-(1-x)/2)+82/100000 ≤ (1-(D-1)*x-r*e)/D
  ) →
  (
     let d := fun i:ℕ => 606838401936385535907644377108201730764047429718351904303314621838724021008776086814136931180434053476043967700577531807402356343082750517411261756374431021750053516703125288782186357248925296123694858600805345208735650407968751428855552842119580685909037094068341315876248138953816887477803592450595616845366070880794846241288714529251495380247635586643493883648514880589932071912070351947084856189121541761071271708427138410144403201257495032311764398566449906191340718134573348038259584426820347154396086511933517930557856078090185339819868207450960054560516527313394751146576070800227788599312807468301284423722365993399202627498397326929524471205529030682162022519960813431938170788635064043695613933856954758131428324967830649582456057150/160000^i%160000
     let v:ℕ→ℕ := fun i => 10560 + ∑ j ∈ Finset.range i, d j/400
     ∀ i<143,
     let m := (v i:ℚ)/10000
     let M := (v (i+1):ℚ)/10000
     let r := ((d i%400:ℕ):ℚ)/1000
     let D := 5-2*m
     let k := 1-r*M
     let w := D-2*r
     ∃ T : ℕ, ∀ (V:Type) [Fintype V] [DecidableEq V] (G:SimpleGraph V)
     [DecidableRel G.Adj], G.IsRegularOfDegree 7 →
     let d := fun x (S:Finset V) => (S.filter (G.Adj x)).card
     let a := fun (S:Finset V) R => ∑ v ∈ S, d v R
     ∀ A Y W:Finset V, Y⊆A → W⊆Aᶜ → ∀ t ≥ T, Y.card≤t →
     let C := fun (S:Finset V) => ((2*(a S A:ℤ)-7*(S.card:ℤ)-a S S:ℤ):ℚ)+2*(a S W:ℚ)
     let L := fun q => ∃ U:ℕ→Finset V, (U 0=∅ ∧ ∀ i<Y.card, ∃ v∈Y, v∉U i ∧ U (i+1)=insert v (U i)) ∧ ∀ i≤Y.card, C (U i)≤q
     ∀ K⊆Y, (∀ v∈K, 2≤d v K) → (∀ S⊆Y, (∀ v∈S, 2≤d v S) → S⊆K) →
     let H := K.filter fun v => 6≤d v K
     let I := K \ H
     let E := (((a K K:ℤ)-2*K.card:ℤ):ℚ)/2
     let u := (t:ℚ)/1000000
     (C Y<0 → L (1773/5000*E+u/10)) ∧
     ∀ x z:ℚ, k/(D*D+D-1-2*r)≤x → x≤k/w → 0≤z → z≤2 →
     let e := M-2*x
     let B := (2-m)*x*t+2*u
     C Y ≤ -(r*e+2*z)*t+u → E≤(e+z)*t+2*u →
     (132/125 ≤ m → (∀ v∈Y, 4≤d v A+d v W) ∧
     ((K.filter fun v => 0<d v (Y \ K)).card:ℚ)≤B ∧
     (a H H:ℚ)/2-7/2*H.card-69/100*∑ v∈I, ((d v I:ℚ)/2-d v I/(d v K:ℚ))≤B-(1-x)*t/2+u) →
     L ((1-(D-1)*x-r*e)/D*t-2*u)
  ) := by
  intro ordinary transfer support digit level i hi m M r D k w
  obtain ⟨T,base⟩ := ordinary
  obtain ⟨B,order⟩ := support
  refine ⟨T+B,?_⟩
  intro V _ _ G _ reg d a A Y W sub opp t size small C L K ky deg closed H I E u
  constructor
  · exact base V G reg A Y W sub opp t (by omega) small K ky deg closed
  intro x z xl xh zl zh e b charge excess extra
  have lower : (132:ℚ)/125 ≤
      ((10560 + ∑ j ∈ Finset.range i, ((606838401936385535907644377108201730764047429718351904303314621838724021008776086814136931180434053476043967700577531807402356343082750517411261756374431021750053516703125288782186357248925296123694858600805345208735650407968751428855552842119580685909037094068341315876248138953816887477803592450595616845366070880794846241288714529251495380247635586643493883648514880589932071912070351947084856189121541761071271708427138410144403201257495032311764398566449906191340718134573348038259584426820347154396086511933517930557856078090185339819868207450960054560516527313394751146576070800227788599312807468301284423722365993399202627498397326929524471205529030682162022519960813431938170788635064043695613933856954758131428324967830649582456057150:ℕ)/160000^j%160000)/400 : ℕ):ℚ)/10000 := by
    have bound (s : ℕ) : (132:ℚ)/125 ≤ ((10560+s:ℕ):ℚ)/10000 := by
      push_cast
      linarith [Nat.cast_nonneg (α:=ℚ) s]
    exact bound _
  obtain ⟨costs,flags,high⟩ := extra lower
  obtain ⟨U,hU,control⟩ := order V G reg A Y W sub opp t (by omega) small K ky deg closed costs
  refine ⟨U,hU,?_⟩
  intro j hj
  obtain ⟨p,q,f,g,hp,hq,hf,hg,bd,upper,test⟩ := control j hj
  exact upper.trans (transfer m M r x z t _ _ _ _ p q f g xl xh zl zh
    (Nat.cast_nonneg t) charge excess flags high hp hq hf hg bd (test i hi))

set_option maxHeartbeats 2500000 in
private theorem combineFacets :
  (
     ∀ p q f g:ℚ, 0≤p → 0≤f → 0≤g → ((q≤2*p ∧ ∀ v ∈ ([(399,615,23,1818),(184,614,11,2701),(311,32,219,1985),(208,20,7,2405),(120,41,327,2765),(193,12,467,2416),(333,542,190,2019),(28,95,274,3229),(0,560,0,3580)]:List (ℚ×ℚ×ℚ×ℚ)),
       let (a,b,c,d) := v
       10000*q+10*b*f≤10*a*p+10*c*g+d) ∨
     (f=0 ∧ g=0 ∧ ((p≤1/5 ∧ q-4/5*p≤9/100 ∧ q-2*p≤4/1000) ∨
      (68/100≤p ∧ q≤319/1000)))) →
     let d := fun i:ℕ => 606838401936385535907644377108201730764047429718351904303314621838724021008776086814136931180434053476043967700577531807402356343082750517411261756374431021750053516703125288782186357248925296123694858600805345208735650407968751428855552842119580685909037094068341315876248138953816887477803592450595616845366070880794846241288714529251495380247635586643493883648514880589932071912070351947084856189121541761071271708427138410144403201257495032311764398566449906191340718134573348038259584426820347154396086511933517930557856078090185339819868207450960054560516527313394751146576070800227788599312807468301284423722365993399202627498397326929524471205529030682162022519960813431938170788635064043695613933856954758131428324967830649582456057150/160000^i%160000
     let v:ℕ→ℕ := fun i => 10560 + ∑ j ∈ Finset.range i, d j/400
     ∀ i<143,
     let m := (v i:ℚ)/10000
     let M := (v (i+1):ℚ)/10000
     let r := ((d i%400:ℕ):ℚ)/1000
     let D := 5-2*m
     let k := 1-r*M
     let w := D-2*r
     ∀ x∈[k/(D*D+D-1-2*r),k/w], ∀ z∈[(0:ℚ),2],
     let e := M-2*x
     let y := (2-m)*x
     (-p)*(r*e+2*z)+q*(e+z)+f*y+g*(y-(1-x)/2)+82/100000 ≤ (1-(D-1)*x-r*e)/D
  ) →
  (
     ∃ T : ℕ, ∀ (V:Type) [Fintype V] [DecidableEq V] (G:SimpleGraph V)
     [DecidableRel G.Adj], G.IsRegularOfDegree 7 →
     let d := fun x (S:Finset V) => (S.filter (G.Adj x)).card
     let a := fun (S:Finset V) R => ∑ v ∈ S, d v R
     ∀ A Y W:Finset V, Y⊆A → W⊆Aᶜ → ∀ t ≥ T, Y.card≤t →
     let C := fun (S:Finset V) => ((2*(a S A:ℤ)-7*(S.card:ℤ)-a S S:ℤ):ℚ)+2*(a S W:ℚ)
     ∀ K⊆Y, (∀ v∈K, 2≤d v K) → (∀ S⊆Y, (∀ v∈S, 2≤d v S) → S⊆K) →
     let H := K.filter fun v => 6≤d v K
     let I := K \ H
     let E := (((a K K:ℤ)-2*K.card:ℤ):ℚ)/2
     let u := (t:ℚ)/1000000
     (∀ v∈Y, 4≤d v A+d v W) →
     ∃ U:ℕ→Finset V, (U 0=∅ ∧ ∀ i<Y.card, ∃ v∈Y, v∉U i ∧ U (i+1)=insert v (U i)) ∧
     ∀ j≤Y.card, ∃ p q f g:ℚ, 0≤p ∧ 0≤q ∧ 0≤f ∧ 0≤g ∧ p+q+f+g≤2 ∧
     C (U j)≤p*C Y+q*E+f*(K.filter fun v => 0<d v (Y \ K)).card+
     g*((a H H:ℚ)/2-7/2*H.card-69/100*∑ v∈I, ((d v I:ℚ)/2-d v I/(d v K:ℚ)))+810*u ∧
     ((q≤2*p ∧ ∀ v ∈ ([(399,615,23,1818),(184,614,11,2701),(311,32,219,1985),(208,20,7,2405),(120,41,327,2765),(193,12,467,2416),(333,542,190,2019),(28,95,274,3229),(0,560,0,3580)]:List (ℚ×ℚ×ℚ×ℚ)),
       let (a,b,c,d) := v
       10000*q+10*b*f≤10*a*p+10*c*g+d) ∨
     (f=0 ∧ g=0 ∧ ((p≤1/5 ∧ q-4/5*p≤9/100 ∧ q-2*p≤4/1000) ∨
      (68/100≤p ∧ q≤319/1000))))
  ) →
  (
     ∃ T : ℕ, ∀ (V:Type) [Fintype V] [DecidableEq V] (G:SimpleGraph V)
     [DecidableRel G.Adj], G.IsRegularOfDegree 7 →
     let d := fun x (S:Finset V) => (S.filter (G.Adj x)).card
     let a := fun (S:Finset V) R => ∑ v ∈ S, d v R
     ∀ A Y W:Finset V, Y⊆A → W⊆Aᶜ → ∀ t ≥ T, Y.card≤t →
     let C := fun (S:Finset V) => ((2*(a S A:ℤ)-7*(S.card:ℤ)-a S S:ℤ):ℚ)+2*(a S W:ℚ)
     ∀ K⊆Y, (∀ v∈K, 2≤d v K) → (∀ S⊆Y, (∀ v∈S, 2≤d v S) → S⊆K) →
     let H := K.filter fun v => 6≤d v K
     let I := K \ H
     let E := (((a K K:ℤ)-2*K.card:ℤ):ℚ)/2
     let u := (t:ℚ)/1000000
     (∀ v∈Y, 4≤d v A+d v W) →
     ∃ U:ℕ→Finset V, (U 0=∅ ∧ ∀ i<Y.card, ∃ v∈Y, v∉U i ∧ U (i+1)=insert v (U i)) ∧
     ∀ j≤Y.card, ∃ p q f g:ℚ, 0≤p ∧ 0≤q ∧ 0≤f ∧ 0≤g ∧ p+q+f+g≤2 ∧
     C (U j)≤p*C Y+q*E+f*(K.filter fun v => 0<d v (Y \ K)).card+
     g*((a H H:ℚ)/2-7/2*H.card-69/100*∑ v∈I, ((d v I:ℚ)/2-d v I/(d v K:ℚ)))+810*u ∧
     let d := fun i:ℕ => 606838401936385535907644377108201730764047429718351904303314621838724021008776086814136931180434053476043967700577531807402356343082750517411261756374431021750053516703125288782186357248925296123694858600805345208735650407968751428855552842119580685909037094068341315876248138953816887477803592450595616845366070880794846241288714529251495380247635586643493883648514880589932071912070351947084856189121541761071271708427138410144403201257495032311764398566449906191340718134573348038259584426820347154396086511933517930557856078090185339819868207450960054560516527313394751146576070800227788599312807468301284423722365993399202627498397326929524471205529030682162022519960813431938170788635064043695613933856954758131428324967830649582456057150/160000^i%160000
     let v:ℕ→ℕ := fun i => 10560 + ∑ j ∈ Finset.range i, d j/400
     ∀ i<143,
     let m := (v i:ℚ)/10000
     let M := (v (i+1):ℚ)/10000
     let r := ((d i%400:ℕ):ℚ)/1000
     let D := 5-2*m
     let k := 1-r*M
     let w := D-2*r
     ∀ x∈[k/(D*D+D-1-2*r),k/w], ∀ z∈[(0:ℚ),2],
     let e := M-2*x
     let y := (2-m)*x
     (-p)*(r*e+2*z)+q*(e+z)+f*y+g*(y-(1-x)/2)+82/100000 ≤ (1-(D-1)*x-r*e)/D
  ) := by
  intro estimates orders
  obtain ⟨T,base⟩ := orders
  refine ⟨T,?_⟩
  intro V _ _ G _ reg d a A Y W sub opp t big small C K ky deg closed H I E u positive
  obtain ⟨S,chain,control⟩ := base V G reg A Y W sub opp t big small K ky deg closed positive
  refine ⟨S,chain,?_⟩
  intro j hj
  obtain ⟨p,q,f,g,hp,hq,hf,hg,bd,upper,test⟩ := control j hj
  exact ⟨p,q,f,g,hp,hq,hf,hg,bd,upper,estimates p q f g hp hf hg test⟩

set_option maxHeartbeats 2500000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_opg_friendly_partitions_R2_H2_R1.H1 := by
  rintro ⟨light, negative⟩ ⟨increment, early⟩ ⟨schedule, facets⟩ support
  have allLevels := combineFacets facets support
  have localBound := combineOrders negative transfer allLevels
  have reach := combineSchedule early schedule localBound
  exact combineCut light (combineDensity increment reach)

end
end OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1
