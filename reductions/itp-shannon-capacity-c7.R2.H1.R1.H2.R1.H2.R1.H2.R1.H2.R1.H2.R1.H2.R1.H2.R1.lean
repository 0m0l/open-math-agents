import OMAReductions.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @Acelogic
namespace OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Finset SimpleGraph OMA.S_itp_shannon_capacity_c7 Classical
open scoped BigOperators

/-- Inside an affine-strip unit box, sign faces may be thickened by different
integer radii. Agreements buy additional radius for both members of a pair.
Every subfamily fits inside the binary cube at these exact binomial volumes. -/
def H1 : Prop :=
  ∀ n : ℕ, let W := Fin n → Fin 7
    let β := 1/(2*Real.cos (Real.pi/7))
    ∀ (a : W) (T : Finset W),
      (∀ y∈T,∀ i,a i=y i ∨ a i=y i+1 ∨ a i=y i-1) →
      (∀ u∈T,∀ v∈T,u≠v → |(#{i | u i-v i=2 ∨ u i-v i= -2}:ℝ)-
        (2*β-1)/(1+2*β)*n-(1-2*β^2)/(1+2*β^2)*#{i | u i=v i}|<(n:ℝ)/90) →
      let k (y:W) := #{i | a i≠y i}
      let V (U:Finset W) (r:W→ℕ) := ∑ y∈U,2^(n-k y)*∑ l∈range (r y+1),(k y).choose l
      (∀ y∈T,1<T.card → n/25<k y) ∧ V T (fun y↦k y/27)≤2^n ∧
      ∀ U⊆T,∀ r:W→ℕ,
        (∀ u∈U,∀ v∈U,u≠v → (r u+r v:ℝ)≤(n:ℝ)/25+23/100*#{i | u i=v i}) → V U r≤2^n

/-- Bound the parent class at the next midpoint. Each hereditary strip subcode
comes with an integer sign-packing budget at all agreement-compatible radii.
In particular every word can take radius ⌊n/50⌋ simultaneously. -/
def H2 : Prop :=
  let c := Real.cos (Real.pi/7); let θ := lovaszThetaOddCycle 7; let β := 1/(2*c)
  ∃ b:ℝ,0<b ∧ b<θ ∧ ∀ J:ℕ,∃ j≥J,
  let n :=7*j.factorial
  let I := Fin n; let W := I→Fin 7; let P := I→Bool
  let m := (3317/1000:ℝ)^n
  let t :=1/(2*(1+c))
  let K (s:ℝ) (x a:W) := ∏ i,((if a i=x i then 1-2*s else 0)+(if a i=x i+1 then s else 0)+(if a i=x i-1 then s else 0))
  let d (x y:W) := #{i|x i≠y i ∧ ¬(cycleGraph 7).Adj (x i) (y i)}
  let h (p:P) (x y:W) := #{i|let v:Fin 7 := if p i then 2 else 3; x i-y i=v ∨ x i-y i= -v}
  let z (u v:W) := #{i|u i=v i}
  let L (u v:W) := |(h (fun _↦true) u v:ℝ)-(2*β-1)/(1+2*β)*n-(1-2*β^2)/(1+2*β^2)*z u v|<(n:ℝ)/90
  ∀ D:Finset W,(strongPow (cycleGraph 7) n).IsIndepSet (D:Set _) →
  (∀ x∈D,∀ s,#{i|x i=s}=j.factorial)→(∀ x∈D,∑ i,x i=0) →
  (∀ x∈D,∀ y∈D,x≠y→n/(Nat.log2 n+1)≤d x y) →
  (∀ x∈D,∀ F:Finset I,F.card≤2+n/100000 →
  let S := D.filter fun y => ∀ i∈F,x i=y i
  ⌊m⌋₊<S.card ∧ 2^(n/2000)<#{y∈S|d x y≤n/200} ∧
  (∀ p:P,∀ q∈[(7,101),(21,2000),(25,8000),(27,40000)],2^(n/q.2)<#{y∈S|h p x y=0 ∧ d x y≤n/q.1}) ∧
  (∀ A:Finset (W×P),A.card≤2^(n/200)→S.card≤2*#{y∈S|∀ a∈A,
  (2*n/5<d a.1 y ∧ 4*d a.1 y<3*n) ∧ (n/8<h a.2 a.1 y ∧ 5*h a.2 a.1 y<3*n)}) ∧
  (∀ b:Bool,let s := if b then t else 1/3
    1≤2*∑ a,if m/(8*7^n)≤∑ y∈S,K s y a then K s x a else 0) ∧
  (#{u∈S|(∑ v∈S with L u v,∑ a,K t u a*K t v a)<(3317/7000:ℝ)^n/32}:ℝ)*((3317/1000)/θ*(405083/405000))^n≤64*S.card ∧
  (∃ e k:ℕ,(156255/100000:ℝ)^n/(1024*((n:ℝ)+1)^4)≤#{y∈S.erase x|h (fun _↦false) x y=0 ∧ #{i|x i-y i=1 ∨ x i-y i= -1}=e ∧ h (fun _↦true) x y=k}) ∧
  ∀ R⊆S,R.Nonempty→∃ a:W,∃ T⊆R,(R.card:ℝ)/θ^n*(405083/405000:ℝ)^n≤16*T.card ∧
  (∀ y∈T,∀ i,a i=y i ∨ a i=y i+1 ∨ a i=y i-1) ∧ (∀ u∈T,∀ v∈T,u≠v→L u v) ∧
  let k (y:W) := #{i|a i≠y i}
  let V (U:Finset W) (r:W→ℕ) := ∑ y∈U,2^(n-k y)*∑ l∈range (r y+1),(k y).choose l
  (∀ y∈T,1<T.card→n/25<k y) ∧ V T (fun y↦k y/27)≤2^n ∧
  ∀ U⊆T,∀ r:W→ℕ,(∀ u∈U,∀ v∈U,u≠v→(r u+r v:ℝ)≤(n:ℝ)/25+23/100*z u v)→V U r≤2^n) →
  ((6635/2000+7*θ)/8)^n≤D.card→(D.card:ℝ)≤b^n

theorem main : H1 → H2 → OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro pack
  rintro ⟨b,hb,hθ,bound⟩
  let c := (6635/2000+7*lovaszThetaOddCycle 7)/8
  have prior : (6635/2000:ℝ) < lovaszThetaOddCycle 7 :=
    OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1.sharper_below_theta
  have cp : 0<c := by dsimp [c]; linarith
  have ct : c<lovaszThetaOddCycle 7 := by dsimp [c]; linarith
  refine ⟨max b c,hb.trans_le (le_max_left _ _),max_lt hθ ct,fun J => ?_⟩
  obtain ⟨j,hj,H⟩ := bound J
  refine ⟨j,hj,?_⟩
  dsimp only at H ⊢
  intro D ind bal chk sep rows _
  let n :=7*j.factorial
  by_cases mid : c^n ≤ D.card
  · apply le_trans (H D ind bal chk sep ?_ mid) (pow_le_pow_left₀ hb.le (le_max_left _ _) n)
    intro x hx F hF
    obtain ⟨size,near,hits,ann,hot,spread,shell,box⟩ := rows x hx F hF
    refine ⟨size,near,hits,ann,hot,spread,shell,?_⟩
    intro R hR ne
    obtain ⟨a,T,sub,mass,inside,strip⟩ := box R hR ne
    exact ⟨a,T,sub,mass,inside,strip,pack n a T inside strip⟩
  · exact (le_of_not_ge mid).trans (pow_le_pow_left₀ cp.le (le_max_right _ _) n)
end OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
