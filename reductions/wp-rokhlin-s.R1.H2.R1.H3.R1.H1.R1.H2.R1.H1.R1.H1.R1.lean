import OMAReductions.R_wp_rokhlin_s_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
/- Reduction of stationary Fourier block detection into localized array extension,
unimodular row-to-column transfer and exact-tuple orthogonality, and finite-block extraction.
Adapted from OpenAI, openai/math, 3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0). -/
open MeasureTheory ProbabilityTheory Filter Set Fintype
open scoped BigOperators Topology ComplexConjugate
namespace OMA.R_wp_rokhlin_s_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1

private lemma iterate_proj {X Y I : Type} {S : X → X} {R : Y → Y} {x : Y → X}
    (hxR : x ∘ R = S ∘ x) (n : ℕ) (y : (Fin 0 → I) → Y) :
    x (((fun (z : (Fin 0 → I) → Y) v => R (z v))^[n] y) Fin.elim0) =
      (S^[n]) (x (y Fin.elim0)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (congrFun hxR _).trans (congrArg S ih)

/-- Existence of a conditionally localized array extension over an initial array law hierarchy. -/
def H1 : Prop :=
∀(X I:Type)[MeasurableSpace X][StandardBorelSpace X][Nonempty X][Fintype I][DecidableEq I]
(S:X ≃ᵐ X),3 ≤ card I →
let F:=Finset I;let A Z n:=(Fin n → I) → Z;let m {Z W}(g:Z → W) n (y:A Z n) v:=g (y v)
let l {Z} n (k:Fin (n+1)) i (y:A Z (n+1)) v:=y (k.insertNth i v)
let s {Z} n (b:Fin 2)(J:F)(y:A Z (n+1))(j:J):=l n (if b=0 then .last n else 0) j y
let c:=@condDistrib;let π:=@Measure.pi
let P {Z}[MeasurableSpace Z](T:Z ≃ᵐ Z)(μ:∀ n,Measure (A Z n)):=
(∀ n,(μ n).map (m T n)=μ n) ∧ (∀ n k i,(μ (n+1)).map (l n k i)=μ n) ∧
∀ n,∀ J < (⊤:F),(μ (n+1)).map (s n 0 J)=π fun _:J => μ n
∀(L:∀ n,Measure (A X n))[∀ n,IsProbabilityMeasure (L n)],P S L →
∃(Y U:Type)(_:MeasurableSpace Y)(_:StandardBorelSpace Y)(_:Nonempty Y)
(_:MeasurableSpace U)(_:StandardBorelSpace U)(_:Nonempty U)
(R:Y ≃ᵐ Y)(Q:U ≃ᵐ U)(x:Y → X)(p:Y → U)(μ:∀ n,Measure (A Y n))(_:∀ n,IsProbabilityMeasure (μ n)),
let ν n:=(μ n).map (m p n);let w n:=c id (m p n) (μ n)
let g (B C:F) n (y:A Y (n+2))(i:C)(b:B):=l n 0 b (s (n+1) 0 C y i)
let d (K:F) n (y:A Y (n+1)):=(m p (n+1) y,s n 1 K y)
P R μ ∧ Measurable x ∧ Measurable p ∧ x ∘ R=S ∘ x ∧ p ∘ R=Q ∘ p ∧ (μ 1).map (m x 1)=L 1 ∧
(∀ᵐ a ∂ν 0,(w 0 a).map (x ∘ (· Fin.elim0))=(L 0).map (· Fin.elim0)) ∧
(∀ n b,∀ J < (⊤:F),c (s n b J) (m p (n+1)) (μ (n+1)) =ᵐ[ν (n+1)] fun q =>
π fun j:J => w n (s n b J q j)) ∧
(∀ a,∀ J < (⊤:F),c (s 1 0 J) (l 1 0 a) (ν 2) =ᵐ[ν 1] fun q =>
π fun j:J => c id (l 0 0 a) (ν 1) (s 0 0 J q j)) ∧
(∀ n (K J:F),1 < Kᶜ.card → J < ⊤ → c (s (n+1) 0 J) (d K (n+1)) (μ (n+2)) =ᵐ[(μ (n+2)).map (d K (n+1))]
fun v => π fun j:J => c id (d K n) (μ (n+1)) (s (n+1) 0 J v.1 j,fun a:K => l n (.last n) j (v.2 a))) ∧
∀ n (K B D:F),1 < Kᶜ.card → Disjoint K B → K ∪ B < ⊤ → D.Nonempty →
let u (y:A Y (n+2)):=(d K (n+1) y,s (n+1) 0 Dᶜ y)
c (g B D n) u (μ (n+2)) =ᵐ[(μ (n+2)).map u] fun v =>
c (g B D n) (fun y => (m p (n+2) y,g B Dᶜ n y)) (μ (n+2)) (v.1.1,fun i b => l n 0 b (v.2 i))

/-- Row-to-column unimodular product transfer and exact-tuple orthogonality for localized array laws. -/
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
(∀(a j:I)(f:I → A U 1 × A Y 0 → ℂ),(∀ i,Measurable (f i)) → (∀ i q,‖f i q‖=1) →
(∀ᵐ q ∂ν 1,X q fun i z => f i (q,z)) → ∀ᵐ e ∂ν 2,∃ h,X (l 1 1 j e) h ∧
∀ᵐ z ∂w 0 (l 0 0 a (l 1 1 j e)),h a z=f j (l 1 0 a e,z)) ∧
∀(i:I)(f:I → A Y 0 → ℂ),(∀ j,Measurable (f j)) → (∀ j y,‖f j y‖ ≤ 1) →
(∀ᵐ q ∂ν 1,∀ h,X q h → ∫ z,f i z*conj (h i z) ∂w 0 (l 0 0 i q)=0) → ∫ y,∏ j,f j (l 0 0 j y) ∂μ 1=0

/-- Nonvanishing exact-tuple correlation produces a stationary positive mixture of finite projective character blocks. -/
def H3 : Prop :=
∀(I:Type)[Fintype I][DecidableEq I],3 ≤ card I →
let F:=Finset I;let A Z n:=(Fin n → I) → Z;let m {Z W}(g:Z → W) n (y:A Z n) v:=g (y v)
let l {Z} n (k:Fin (n+1)) i (y:A Z (n+1)) v:=y (k.insertNth i v)
let s {Z} n (b:Fin 2)(J:F)(y:A Z (n+1))(j:J):=l n (if b=0 then .last n else 0) j y
let c:=@condDistrib;let π:=@Measure.pi
∀(Y U:Type)[MeasurableSpace Y][StandardBorelSpace Y][Nonempty Y]
[MeasurableSpace U][StandardBorelSpace U][Nonempty U]
(R:Y ≃ᵐ Y)(Q:U ≃ᵐ U)(p:Y → U)(μ:∀ n,Measure (A Y n))[∀ n,IsProbabilityMeasure (μ n)],
let ν n:=(μ n).map (m p n);let w n:=c id (m p n) (μ n)
let X q (h:I → A Y 0 → ℂ):=(∀ i,Measurable (h i)) ∧ (∀ i z,‖h i z‖=1) ∧ ∃ z:ℂ,‖z‖=1 ∧ ∀ᵐ y ∂w 1 q,∏ i,h i (l 0 0 i y)=z
Measurable p → p ∘ R=Q ∘ p → (∀ n,(μ n).map (m R n)=μ n) →
(∀ n k i,(μ (n+1)).map (l n k i)=μ n) →
(∀ n,∀ J < (⊤:F),(μ (n+1)).map (s n 0 J)=π fun _:J => μ n) →
(∀ n b,∀ J < (⊤:F),c (s n b J) (m p (n+1)) (μ (n+1)) =ᵐ[ν (n+1)] fun q =>
π fun j:J => w n (s n b J q j)) →
(∀ a,∀ J < (⊤:F),c (s 1 0 J) (l 1 0 a) (ν 2) =ᵐ[ν 1] fun q =>
π fun j:J => c id (l 0 0 a) (ν 1) (s 0 0 J q j)) →
(∀(a j:I)(f:I → A U 1 × A Y 0 → ℂ),(∀ i,Measurable (f i)) → (∀ i q,‖f i q‖=1) →
(∀ᵐ q ∂ν 1,X q fun i z => f i (q,z)) → ∀ᵐ e ∂ν 2,∃ h,X (l 1 1 j e) h ∧
∀ᵐ z ∂w 0 (l 0 0 a (l 1 1 j e)),h a z=f j (l 1 0 a e,z)) →
∀(i:I)(f:A Y 0 → ℂ),Measurable f → (∀ y,‖f y‖ ≤ 1) →
(¬∀ᵐ q ∂ν 1,∀ h,X q h → ∫ z,f z*conj (h i z) ∂w 0 (l 0 0 i q)=0) →
∃(K:Type)(_:AddCommGroup K)(G:K ≃ₗ[ℤ] K)(B:Finset K)(b:ℕ → A U 0 → ℝ)(C:ℝ),
0 ≤ C ∧ (∀ n,AEStronglyMeasurable (b n) (ν 0)) ∧ (∀ n,∀ᵐ a ∂ν 0,0 ≤ b n a ∧ b n a ≤ C) ∧
(∀ n,∫ a,b n a ∂ν 0=∫ a,b 0 a ∂ν 0) ∧ 0 < ∫ a,b 0 a ∂ν 0 ∧
∀ᵐ a ∂ν 0,∃ χ:K → A Y 0 → ℂ,(∀ k,AEStronglyMeasurable (χ k) (w 0 a)) ∧
(∀ k,∀ᵐ y ∂w 0 a,‖χ k y‖=1) ∧ (χ 0 =ᵐ[w 0 a] fun _ => 1) ∧
(∀ k r,∃ z:ℂ,‖z‖=1 ∧ (fun y => χ k y*χ r y) =ᵐ[w 0 a] fun y => z*χ (k+r) y) ∧
(∀ k ≠ 0,∫ y,χ k y ∂w 0 a=0) ∧ ∀ n,b n a=∑ r ∈ B,‖∫ y,f ((m R 0)^[n] y)*conj (χ ((G^n) r) y) ∂w 0 a‖

theorem main : H1 → H2 → H3 → OMA.R_wp_rokhlin_s_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  classical
  intro h1 h2 h3 X I _ _ _ _ _ S hk plane L hS hc hp f hf hb hne i
  let _ (n : ℕ) : IsProbabilityMeasure ((L n).toMeasure) := (L n).prop
  obtain ⟨Y, U, mY, sY, nY, mU, sU, nU, R, Q, x, p, μ, hμP, ⟨hμR, hμc, hμp⟩,
      hx, hp', hxR, hpQ, hx1, hx0, hcond, hpar, hcol, hgrp⟩ :=
    h1 X I S hk (fun n => (L n).toMeasure)
      ⟨fun n => (hS n).map_eq, hc, fun n J hJ => hp n J hJ.ne⟩
  let _ := mY; let _ := sY; let _ := nY; let _ := mU; let _ := sU; let _ := nU; let _ := hμP
  have hmp0 : Measurable (fun (y : (Fin 0 → I) → Y) v => p (y v)) :=
    measurable_pi_iff.mpr fun v => hp'.comp (measurable_pi_apply v)
  let ν0 := (μ 0).map (fun y v => p (y v))
  let _ : IsProbabilityMeasure ν0 := Measure.isProbabilityMeasure_map hmp0.aemeasurable
  let w0 := condDistrib (id : ((Fin 0 → I) → Y) → _) (fun y v => p (y v)) (μ 0)
  obtain ⟨hTrans, hOrth⟩ := h2 I hk Y U p μ hp' hμc hμp hcond hpar hcol hgrp
  let F : I → ((Fin 0 → I) → Y) → ℂ := fun j y => (f j (x (y Fin.elim0)) : ℂ)
  have hFm (j : I) : Measurable (F j) :=
    Complex.continuous_ofReal.measurable.comp ((hf j).comp (hx.comp (measurable_pi_apply Fin.elim0)))
  have hFb (j : I) (y : (Fin 0 → I) → Y) : ‖F j y‖ ≤ 1 := by
    simpa [F] using hb j (x (y Fin.elim0))
  have hnot : ¬ ∀ᵐ q ∂(μ 1).map (fun y v => p (y v)),
      ∀ h : I → ((Fin 0 → I) → Y) → ℂ,
      ((∀ j, Measurable (h j)) ∧ (∀ j z, ‖h j z‖ = 1) ∧
        ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ᵐ y ∂condDistrib id (fun y v => p (y v)) (μ 1) q,
          ∏ j, h j (fun v => y ((0 : Fin 1).insertNth j v)) = z) →
      ∫ z, F i z * conj (h i z)
        ∂w0 (fun v => q ((0 : Fin 1).insertNth i v)) = 0 := by
    intro hz
    have h0 := hOrth i F hFm hFb hz
    apply hne
    suffices hc0 : (∫ z, ∏ j, (f j (z (fun _ => j)) : ℂ) ∂(L 1).toMeasure) = 0 by
      exact_mod_cast hc0
    have hmx1 : Measurable (fun (y : (Fin 1 → I) → Y) v => x (y v)) :=
      measurable_pi_iff.mpr fun v => hx.comp (measurable_pi_apply v)
    have hgm : AEStronglyMeasurable
        (fun z : (Fin 1 → I) → X => ∏ j, (f j (z (fun _ => j)) : ℂ))
        ((μ 1).map (fun y v => x (y v))) :=
      (Finset.measurable_prod _ fun j _ =>
        Complex.continuous_ofReal.measurable.comp
          ((hf j).comp (measurable_pi_apply _))).aestronglyMeasurable
    rw [← hx1, integral_map hmx1.aemeasurable hgm]
    convert h0 using 1
    apply integral_congr_ae
    filter_upwards with y
    apply Finset.prod_congr rfl
    intro j _
    dsimp [F]
    congr 4
    funext k
    fin_cases k
    rfl
  obtain ⟨K, gK, G, B, b, C, hC, hbm, hbb, hbi, hbp, hfib⟩ :=
    h3 I hk Y U R Q p μ hp' hpQ hμR hμc hμp hcond hpar hTrans i (F i) (hFm i) (hFb i) hnot
  refine ⟨(Fin 0 → I) → U, inferInstance, ν0, inferInstance, b, C, hC, hbm, hbb, hbi, hbp, ?_⟩
  filter_upwards [hfib, hx0] with a ha hxa
  obtain ⟨χ, hχm, hχ1, hχ0, hχmul, hχmean, hba⟩ := ha
  refine ⟨(Fin 0 → I) → Y, K, inferInstance, gK, w0 a, inferInstance,
    fun y => x (y Fin.elim0), G, χ, B,
    ⟨hx.comp (measurable_pi_apply Fin.elim0), hxa⟩,
    hχm, hχ1, hχ0, hχmul, hχmean, ?_⟩
  intro n
  rw [hba n]
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  dsimp [F]
  rw [iterate_proj hxR n y]

end OMA.R_wp_rokhlin_s_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
