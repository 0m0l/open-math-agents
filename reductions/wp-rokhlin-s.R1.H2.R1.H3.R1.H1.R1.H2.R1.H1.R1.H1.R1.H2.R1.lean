import OMAReductions.R_wp_rokhlin_s_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
/- Decomposition of localized array exactness into row-to-column unimodular product transfer
and exact-tuple orthogonality.
Adapted from OpenAI, openai/math, 3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0). -/
open MeasureTheory ProbabilityTheory Filter Set Fintype
open scoped BigOperators Topology ComplexConjugate
namespace OMA.R_wp_rokhlin_s_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-- Row-to-column transfer of unimodular exact product tuples across localized array fibres. -/
def H1 : Prop :=
∀(I:Type)[Fintype I][DecidableEq I],3 ≤ card I →
let F:=Finset I;let A Z n:=(Fin n → I) → Z;let m {Z W}(g:Z → W) n (y:A Z n) v:=g (y v)
let l {Z} n (k:Fin (n+1)) i (y:A Z (n+1)) v:=y (k.insertNth i v)
let s {Z} n (b:Fin 2)(J:F)(y:A Z (n+1))(j:J):=l n (if b=0 then .last n else 0) j y
let c:=@condDistrib;let π:=@Measure.pi
∀(Y U:Type)[MeasurableSpace Y][StandardBorelSpace Y][Nonempty Y]
[MeasurableSpace U][StandardBorelSpace U][Nonempty U]
(p:Y → U)(μ:∀ n,Measure (A Y n))[∀ n,IsProbabilityMeasure (μ n)],
let ν n:=(μ n).map (m p n);let w n:=c id (m p n) (μ n)
let g (B C:F) n (y:A Y (n+2))(i:C)(b:B):=l n 0 b (s (n+1) 0 C y i)
let d (K:F) n (y:A Y (n+1)):=(m p (n+1) y,s n 1 K y)
let X q (h:I → A Y 0 → ℂ):=(∀ i,Measurable (h i)) ∧ (∀ i z,‖h i z‖=1) ∧ ∃ z:ℂ,‖z‖=1 ∧ ∀ᵐ y ∂w 1 q,∏ i,h i (l 0 0 i y)=z
Measurable p → (∀ n k i,(μ (n+1)).map (l n k i)=μ n) →
(∀ n,∀ J < (⊤:F),(μ (n+1)).map (s n 0 J)=π fun _:J => μ n) →
(∀ n b,∀ J < (⊤:F),c (s n b J) (m p (n+1)) (μ (n+1)) =ᵐ[ν (n+1)] fun q =>
π fun j:J => w n (s n b J q j)) →
(∀ a,∀ J < (⊤:F),c (s 1 0 J) (l 1 0 a) (ν 2) =ᵐ[ν 1] fun q =>
π fun j:J => c id (l 0 0 a) (ν 1) (s 0 0 J q j)) →
(∀ n (K J:F),1 < Kᶜ.card → J < ⊤ → c (s (n+1) 0 J) (d K (n+1)) (μ (n+2)) =ᵐ[(μ (n+2)).map (d K (n+1))]
fun v => π fun j:J => c id (d K n) (μ (n+1)) (s (n+1) 0 J v.1 j,fun a:K => l n (.last n) j (v.2 a))) →
(∀ n (K B D:F),1 < Kᶜ.card → Disjoint K B → K ∪ B < ⊤ → D.Nonempty →
let u (y:A Y (n+2)):=(d K (n+1) y,s (n+1) 0 Dᶜ y)
c (g B D n) u (μ (n+2)) =ᵐ[(μ (n+2)).map u] fun v =>
c (g B D n) (fun y => (m p (n+2) y,g B Dᶜ n y)) (μ (n+2)) (v.1.1,fun i b => l n 0 b (v.2 i))) →
∀(a j:I)(f:I → A U 1 × A Y 0 → ℂ),(∀ i,Measurable (f i)) → (∀ i q,‖f i q‖=1) →
(∀ᵐ q ∂ν 1,X q fun i z => f i (q,z)) → ∀ᵐ e ∂ν 2,∃ h,X (l 1 1 j e) h ∧
∀ᵐ z ∂w 0 (l 0 0 a (l 1 1 j e)),h a z=f j (l 1 0 a e,z)

/-- Orthogonality to all unimodular exact product tuples annihilates the array product correlation. -/
def H2 : Prop :=
∀(I:Type)[Fintype I][DecidableEq I],3 ≤ card I →
let F:=Finset I;let A Z n:=(Fin n → I) → Z;let m {Z W}(g:Z → W) n (y:A Z n) v:=g (y v)
let l {Z} n (k:Fin (n+1)) i (y:A Z (n+1)) v:=y (k.insertNth i v)
let s {Z} n (b:Fin 2)(J:F)(y:A Z (n+1))(j:J):=l n (if b=0 then .last n else 0) j y
let c:=@condDistrib;let π:=@Measure.pi
∀(Y U:Type)[MeasurableSpace Y][StandardBorelSpace Y][Nonempty Y]
[MeasurableSpace U][StandardBorelSpace U][Nonempty U]
(p:Y → U)(μ:∀ n,Measure (A Y n))[∀ n,IsProbabilityMeasure (μ n)],
let ν n:=(μ n).map (m p n);let w n:=c id (m p n) (μ n)
let g (B C:F) n (y:A Y (n+2))(i:C)(b:B):=l n 0 b (s (n+1) 0 C y i)
let d (K:F) n (y:A Y (n+1)):=(m p (n+1) y,s n 1 K y)
let X q (h:I → A Y 0 → ℂ):=(∀ i,Measurable (h i)) ∧ (∀ i z,‖h i z‖=1) ∧ ∃ z:ℂ,‖z‖=1 ∧ ∀ᵐ y ∂w 1 q,∏ i,h i (l 0 0 i y)=z
Measurable p → (∀ n k i,(μ (n+1)).map (l n k i)=μ n) →
(∀ n,∀ J < (⊤:F),(μ (n+1)).map (s n 0 J)=π fun _:J => μ n) →
(∀ n b,∀ J < (⊤:F),c (s n b J) (m p (n+1)) (μ (n+1)) =ᵐ[ν (n+1)] fun q =>
π fun j:J => w n (s n b J q j)) →
(∀ a,∀ J < (⊤:F),c (s 1 0 J) (l 1 0 a) (ν 2) =ᵐ[ν 1] fun q =>
π fun j:J => c id (l 0 0 a) (ν 1) (s 0 0 J q j)) →
(∀ n (K J:F),1 < Kᶜ.card → J < ⊤ → c (s (n+1) 0 J) (d K (n+1)) (μ (n+2)) =ᵐ[(μ (n+2)).map (d K (n+1))]
fun v => π fun j:J => c id (d K n) (μ (n+1)) (s (n+1) 0 J v.1 j,fun a:K => l n (.last n) j (v.2 a))) →
(∀ n (K B D:F),1 < Kᶜ.card → Disjoint K B → K ∪ B < ⊤ → D.Nonempty →
let u (y:A Y (n+2)):=(d K (n+1) y,s (n+1) 0 Dᶜ y)
c (g B D n) u (μ (n+2)) =ᵐ[(μ (n+2)).map u] fun v =>
c (g B D n) (fun y => (m p (n+2) y,g B Dᶜ n y)) (μ (n+2)) (v.1.1,fun i b => l n 0 b (v.2 i))) →
∀(i:I)(f:I → A Y 0 → ℂ),(∀ j,Measurable (f j)) → (∀ j y,‖f j y‖ ≤ 1) →
(∀ᵐ q ∂ν 1,∀ h,X q h → ∫ z,f i z*conj (h i z) ∂w 0 (l 0 0 i q)=0) → ∫ y,∏ j,f j (l 0 0 j y) ∂μ 1=0

theorem main : H1 → H2 → OMA.R_wp_rokhlin_s_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 I _ _ hk _ _ _ _ _ _ _ Y U _ _ _ _ _ _ p μ _ _ _ _ _ _ hp hc hpr hcond hpar hcol hgrp
  exact ⟨h1 I hk Y U p μ hp hc hpr hcond hpar hcol hgrp,
    h2 I hk Y U p μ hp hc hpr hcond hpar hcol hgrp⟩

end OMA.R_wp_rokhlin_s_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
