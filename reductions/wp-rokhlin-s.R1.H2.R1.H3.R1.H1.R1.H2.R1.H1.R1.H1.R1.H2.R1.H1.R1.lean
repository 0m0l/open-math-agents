import OMAReductions.R_wp_rokhlin_s_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
/- Three-step decomposition of row-to-column unimodular product transfer:
(1) row-line binary projection and slot-membership transfer across columns,
(2) slot-active membership to column exact product tuple lifting, and
(3) diagonal positive-measure forcing of row-to-slot active membership.
Adapted from OpenAI, openai/math, 3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0). -/
open MeasureTheory ProbabilityTheory Filter Set Fintype Submodule ContinuousLinearMap Lp
open scoped BigOperators Topology ComplexConjugate ENNReal InnerProductSpace
namespace OMA.R_wp_rokhlin_s_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-- Row-line binary orthogonal dichotomy and active slot-membership transfer across columns. -/
def H1 : Prop :=
∀(I:Type)[Fintype I][DecidableEq I],3 ≤ card I →
let A Z n:=(Fin n → I) → Z;let l {Z} n (k:Fin (n+1)) i (y:A Z (n+1)) v:=y (k.insertNth i v)
let s {Z} n (b:Fin 2)(J:Finset I)(y:A Z (n+1))(j:J):=l n (if b=0 then .last n else 0) j y
let c:=@condDistrib;let π:=@Measure.pi
∀(Y U:Type)[MeasurableSpace Y][StandardBorelSpace Y][Nonempty Y][MeasurableSpace U][StandardBorelSpace U][Nonempty U]
(p:Y → U)(μ:∀ n,Measure (A Y n))[∀ n,IsProbabilityMeasure (μ n)],
let m n (y:A Y n) v:=p (y v);let ν n:=(μ n).map (m n);let w n:=c id (m n) (μ n)
let X q (h:I → A Y 0 → ℂ):=(∀ i,Measurable (h i)) ∧ (∀ i z,‖h i z‖=1) ∧ ∃ z,‖z‖=1 ∧ ∀ᵐ y ∂w 1 q,∏ i,h i (l 0 0 i y)=z
let S i η q:Submodule ℂ (Lp ℂ 2 η):=⨆ h:MeasurePreserving (l 0 0 i) (w 1 q) η,((lpMeas ℂ ℂ (.comap (s 0 0 {i}ᶜ) inferInstance) 2 (w 1 q)).map (compMeasurePreservingₗᵢ ℂ _ h).toContinuousLinearMap.adjoint.toLinearMap).topologicalClosure
let E a j e:=w 0 (l 0 0 j (l 1 0 a e));let M {η} u (v:Lp ℂ 2 η):=(v:_ → ℂ) =ᵐ[η] u
let g (B C:Finset I) n (y:A Y (n+2)) i (b:B):=l n 0 b (s (n+1) 0 C y i);let d K n y:=(m (n+1) y,s n 1 K y)
Measurable p → (∀ n k i,(μ (n+1)).map (l n k i)=μ n) → (∀ n,∀ J < ⊤,(μ (n+1)).map (s n 0 J)=π fun _ => μ n) →
(∀ n b,∀ J < ⊤,c (s n b J) (m (n+1)) (μ (n+1)) =ᵐ[ν (n+1)] fun q => π fun j => w n (s n b J q j)) →
(∀ n K J,1 < Kᶜ.card → J < ⊤ → c (s (n+1) 0 J) (d K (n+1)) (μ (n+2)) =ᵐ[(μ (n+2)).map (d K (n+1))] fun v => π fun j => c id (d K n) (μ (n+1)) (s (n+1) 0 J v.1 j,fun a => l n (.last n) j (v.2 a))) →
(∀ n K B D,1 < Kᶜ.card → Disjoint K B → K ∪ B < ⊤ → D.Nonempty → let u y:=(d K (n+1) y,s (n+1) 0 Dᶜ y);c (g B D n) u (μ (n+2)) =ᵐ[(μ (n+2)).map u] fun v => c (g B D n) (fun y => (m (n+2) y,g B Dᶜ n y)) (μ (n+2)) (v.1.1,fun i b => l n 0 b (v.2 i))) →
(∀ a j,∀ᵐ e ∂ν 2,∀ h,X (l 1 0 a e) h →
(∀ v,M (h j) v → v ∈ (S a (E a j e) (l 1 1 j e))ᗮ ∨ v ∈ S a (E a j e) (l 1 1 j e)) ∧
∀ t ≠ j,∀ v₁ v₂,M (h j) v₁ → M (h t) v₂ → (v₁ ∈ S a (E a j e) (l 1 1 j e) ↔ v₂ ∈ S a (E a t e) (l 1 1 t e)))

/-- Lifting active slot membership of a row-exact factor to a column-exact unimodular tuple. -/
def H2 : Prop :=
∀(I:Type)[Fintype I][DecidableEq I],3 ≤ card I →
let A Z n:=(Fin n → I) → Z;let l {Z} n (k:Fin (n+1)) i (y:A Z (n+1)) v:=y (k.insertNth i v)
let s {Z} n (b:Fin 2)(J:Finset I)(y:A Z (n+1))(j:J):=l n (if b=0 then .last n else 0) j y
let c:=@condDistrib;let π:=@Measure.pi
∀(Y U:Type)[MeasurableSpace Y][StandardBorelSpace Y][Nonempty Y][MeasurableSpace U][StandardBorelSpace U][Nonempty U]
(p:Y → U)(μ:∀ n,Measure (A Y n))[∀ n,IsProbabilityMeasure (μ n)],
let m n (y:A Y n) v:=p (y v);let ν n:=(μ n).map (m n);let w n:=c id (m n) (μ n)
let X q (h:I → A Y 0 → ℂ):=(∀ i,Measurable (h i)) ∧ (∀ i z,‖h i z‖=1) ∧ ∃ z,‖z‖=1 ∧ ∀ᵐ y ∂w 1 q,∏ i,h i (l 0 0 i y)=z
let S i η q:Submodule ℂ (Lp ℂ 2 η):=⨆ h:MeasurePreserving (l 0 0 i) (w 1 q) η,((lpMeas ℂ ℂ (.comap (s 0 0 {i}ᶜ) inferInstance) 2 (w 1 q)).map (compMeasurePreservingₗᵢ ℂ _ h).toContinuousLinearMap.adjoint.toLinearMap).topologicalClosure
let E a j e:=w 0 (l 0 0 j (l 1 0 a e));let M {η} u (v:Lp ℂ 2 η):=(v:_ → ℂ) =ᵐ[η] u
let g (B C:Finset I) n (y:A Y (n+2)) i (b:B):=l n 0 b (s (n+1) 0 C y i);let d K n y:=(m (n+1) y,s n 1 K y)
Measurable p → (∀ n k i,(μ (n+1)).map (l n k i)=μ n) → (∀ n,∀ J < ⊤,(μ (n+1)).map (s n 0 J)=π fun _ => μ n) →
(∀ n b,∀ J < ⊤,c (s n b J) (m (n+1)) (μ (n+1)) =ᵐ[ν (n+1)] fun q => π fun j => w n (s n b J q j)) →
(∀ n K J,1 < Kᶜ.card → J < ⊤ → c (s (n+1) 0 J) (d K (n+1)) (μ (n+2)) =ᵐ[(μ (n+2)).map (d K (n+1))] fun v => π fun j => c id (d K n) (μ (n+1)) (s (n+1) 0 J v.1 j,fun a => l n (.last n) j (v.2 a))) →
(∀ n K B D,1 < Kᶜ.card → Disjoint K B → K ∪ B < ⊤ → D.Nonempty → let u y:=(d K (n+1) y,s (n+1) 0 Dᶜ y);c (g B D n) u (μ (n+2)) =ᵐ[(μ (n+2)).map u] fun v => c (g B D n) (fun y => (m (n+2) y,g B Dᶜ n y)) (μ (n+2)) (v.1.1,fun i b => l n 0 b (v.2 i))) →
∀ a j,∀ᵐ e ∂ν 2,∀ f,X (l 1 0 a e) f → (∃ v,M (f j) v ∧ v ∈ S a (E a j e) (l 1 1 j e)) →
∃ h,X (l 1 1 j e) h ∧ ∀ᵐ z ∂w 0 (l 0 0 a (l 1 1 j e)),h a z=f j z

/-- Parameter-pair indicator forcing of active slot membership along localized array rows. -/
def H3 : Prop :=
∀(I:Type)[Fintype I][DecidableEq I],3 ≤ card I →
let A Z n:=(Fin n → I) → Z;let l {Z} n (k:Fin (n+1)) i (y:A Z (n+1)) v:=y (k.insertNth i v)
let s {Z} n (b:Fin 2)(J:Finset I)(y:A Z (n+1))(j:J):=l n (if b=0 then .last n else 0) j y
let c:=@condDistrib;let π:=@Measure.pi
∀(Y U:Type)[MeasurableSpace Y][StandardBorelSpace Y][Nonempty Y][MeasurableSpace U][StandardBorelSpace U][Nonempty U]
(p:Y → U)(μ:∀ n,Measure (A Y n))[∀ n,IsProbabilityMeasure (μ n)],
let m n (y:A Y n) v:=p (y v);let ν n:=(μ n).map (m n);let w n:=c id (m n) (μ n)
let X q (h:I → A Y 0 → ℂ):=(∀ i,Measurable (h i)) ∧ (∀ i z,‖h i z‖=1) ∧ ∃ z,‖z‖=1 ∧ ∀ᵐ y ∂w 1 q,∏ i,h i (l 0 0 i y)=z
let S i η q:Submodule ℂ (Lp ℂ 2 η):=⨆ h:MeasurePreserving (l 0 0 i) (w 1 q) η,((lpMeas ℂ ℂ (.comap (s 0 0 {i}ᶜ) inferInstance) 2 (w 1 q)).map (compMeasurePreservingₗᵢ ℂ _ h).toContinuousLinearMap.adjoint.toLinearMap).topologicalClosure
let E a j e:=w 0 (l 0 0 j (l 1 0 a e));let M {η} u (v:Lp ℂ 2 η):=(v:_ → ℂ) =ᵐ[η] u
Measurable p → (∀ n k i,(μ (n+1)).map (l n k i)=μ n) → (∀ n,∀ J < ⊤,(μ (n+1)).map (s n 0 J)=π fun _ => μ n) →
(∀ n,∀ J < ⊤,c (s n 0 J) (m (n+1)) (μ (n+1)) =ᵐ[ν (n+1)] fun q => π fun j => w n (s n 0 J q j)) →
(∀ a,∀ J < ⊤,c (s 1 0 J) (l 1 0 a) (ν 2) =ᵐ[ν 1] fun q => π fun j => c id (l 0 0 a) (ν 1) (s 0 0 J q j)) →
(∀ a j,∀ᵐ e ∂ν 2,∀ h,X (l 1 0 a e) h →
(∀ v,M (h j) v → v ∈ (S a (E a j e) (l 1 1 j e))ᗮ ∨ v ∈ S a (E a j e) (l 1 1 j e)) ∧
∀ t ≠ j,∀ v₁ v₂,M (h j) v₁ → M (h t) v₂ → (v₁ ∈ S a (E a j e) (l 1 1 j e) ↔ v₂ ∈ S a (E a t e) (l 1 1 t e))) →
∀(a j:I)(f:I → A U 1 × A Y 0 → ℂ),(∀ i,Measurable (f i)) → (∀ i q,‖f i q‖=1) →
(∀ᵐ q ∂ν 1,X q fun i z => f i (q,z)) → ∀ᵐ e ∂ν 2,∃ v,M (fun z => f j (l 1 0 a e,z)) v ∧ v ∈ S a (E a j e) (l 1 1 j e)

section
set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → OMA.R_wp_rokhlin_s_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 I _ _ hk _ _ _ _ _ _ _ Y U _ _ _ _ _ _ p μ _ ν w _ _ X hp hc hpr hcond hpar hcol hgrp a j f hf hfb hex
  have hc1 := h1 I hk Y U p μ hp hc hpr hcond hcol hgrp
  have hmem := h3 I hk Y U p μ hp hc hpr (fun n => hcond n 0) hpar hc1 a j f hf hfb hex
  have hto := h2 I hk Y U p μ hp hc hpr hcond hcol hgrp a j
  have hrow : MeasurePreserving (fun q : (Fin 2 → I) → U => fun v : Fin 1 → I => q ((0 : Fin 2).insertNth a v)) (ν 2) (ν 1) := by
    refine ⟨measurable_pi_iff.mpr fun v => measurable_pi_apply _, ?_⟩
    have hm2 : Measurable (fun (y : (Fin 2 → I) → Y) v => p (y v)) :=
      measurable_pi_iff.mpr fun v => hp.comp (measurable_pi_apply v)
    have hm1 : Measurable (fun (y : (Fin 1 → I) → Y) v => p (y v)) :=
      measurable_pi_iff.mpr fun v => hp.comp (measurable_pi_apply v)
    have hl : Measurable (fun (y : (Fin 2 → I) → Y) (v : Fin 1 → I) => y ((0 : Fin 2).insertNth a v)) :=
      measurable_pi_iff.mpr fun v => measurable_pi_apply _
    dsimp [ν]
    rw [Measure.map_map (measurable_pi_iff.mpr fun v => measurable_pi_apply _) hm2]
    change (μ 2).map ((fun y v => p (y v)) ∘ fun y v => y ((0 : Fin 2).insertNth a v)) = _
    rw [← Measure.map_map hm1 hl, hc 1 0 a]
  filter_upwards [hrow.quasiMeasurePreserving.ae hex, hto, hmem] with e heX he2 he3
  exact he2 (fun i z => f i (_, z)) heX he3
end

end OMA.R_wp_rokhlin_s_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
