import OMAReductions.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @Acelogic
namespace OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Finset SimpleGraph OMA.S_itp_shannon_capacity_c7 Classical
open scoped BigOperators

/-- In every occupied fiber, all but an exponentially small fraction of roots
have a lower bound on their in-strip two-step mass. At each retained root, an exact shell has exponentially many nonself
partners avoiding distance three. Every nonempty subfamily of its frozen fiber contains an actual
common unit box with an exponentially large pairwise affine-strip subcode. -/
def H1 : Prop :=
  ∀ n:ℕ, 128≤n →
    let θ := lovaszThetaOddCycle 7
    let β := 1/(2*Real.cos (Real.pi/7))
    let I := Fin n
    let W := I → Fin 7
    let K (t:I→ℝ) (x a:W) := ∏ i, ((if a i=x i then 1-2*t i else 0)+
      (if a i=x i+1 then t i else 0)+(if a i=x i-1 then t i else 0))
    let m := (3317/1000:ℝ)^n
    let hot t (S:Finset W) x := 1≤2*∑ a, if m/(8*7^n)≤∑ y∈S,K t y a then K t x a else 0
    let f (D:Finset W) (x:W) (F:Finset I) := D.filter fun y => ∀ i∈F,x i=y i
    let h (v:Fin 7) (x y:W) := #{i | x i-y i=v ∨ x i-y i= -v}
    let t : ℝ := 1/(2*(1+Real.cos (Real.pi/7)))
    let L (u v:W) := |(h 2 u v:ℝ)-(2*β-1)/(1+2*β)*n-
      (1-2*β^2)/(1+2*β^2)*#{i | u i=v i}|<(n:ℝ)/90
    ∀ D:Finset W, (strongPow (cycleGraph 7) n).IsIndepSet (D:Set _) →
    (∀ x∈D,∀ F:Finset I,F.card≤2+n/100000 → ∀ b:Bool,
      hot (fun _ => if b then t else 1/3) (f D x F) x) →
    ∀ x∈D,∀ F:Finset I,F.card≤2+n/100000 →
      let S := f D x F
      (#{u∈S | (∑ v∈S with L u v,∑ a,K (fun _=>t) u a*K (fun _=>t) v a)<
        (3317/7000:ℝ)^n/32}:ℝ)*((3317/1000)/θ*(405083/405000))^n≤64*S.card ∧
      (∃ e k:ℕ,(156255/100000:ℝ)^n/(1024*((n:ℝ)+1)^4)≤#{y∈S.erase x |
        h 3 x y=0 ∧ h 1 x y=e ∧ h 2 x y=k}) ∧
      ∀ R⊆S,R.Nonempty → ∃ a:W,∃ T⊆R, (R.card:ℝ)/θ^n*(405083/405000:ℝ)^n≤16*T.card ∧
        (∀ y∈T,∀ i,a i=y i ∨ a i=y i+1 ∨ a i=y i-1) ∧
        ∀ u∈T,∀ v∈T,u≠v → L u v

/-- Bound the parent class with the exceptional-root estimate, both fiber
geometries and the larger
absolute whole-code cardinality floor. -/
def H2 : Prop :=
  let θ := lovaszThetaOddCycle 7
  let β := 1/(2*Real.cos (Real.pi/7))
  ∃ b:ℝ, 0<b ∧ b<θ ∧ ∀ J:ℕ, ∃ j≥J,
    let n := 7*j.factorial
    let I := Fin n
    let W := I → Fin 7
    let P := I→Bool
    let m := (3317/1000:ℝ)^n
    let K (t:I→ℝ) (x a:W) := ∏ i, ((if a i=x i then 1-2*t i else 0)+
      (if a i=x i+1 then t i else 0)+(if a i=x i-1 then t i else 0))
    let hot t (S:Finset W) x := 1≤2*∑ a, if m/(8*7^n)≤∑ y∈S,K t y a then K t x a else 0
    let d (x y:W) := #{i | x i≠y i ∧ ¬(cycleGraph 7).Adj (x i) (y i)}
    let h (p:P) (x y:W) := #{i | let v:Fin 7 := if p i then 2 else 3
                                 x i-y i=v ∨ x i-y i= -v}
    let t : ℝ := 1/(2*(1+Real.cos (Real.pi/7)))
    let L (u v:W) := |(h (fun _=>true) u v:ℝ)-(2*β-1)/(1+2*β)*n-
      (1-2*β^2)/(1+2*β^2)*#{i | u i=v i}|<(n:ℝ)/90
    ∀ D:Finset W, (strongPow (cycleGraph 7) n).IsIndepSet (D:Set _) →
    (∀ x∈D,∀ s,#{i | x i=s}=j.factorial) → (∀ x∈D,∑ i,x i=0) →
    (∀ x∈D,∀ y∈D,x≠y → n/(Nat.log2 n+1)≤d x y) →
    (∀ x∈D,∀ F:Finset I,F.card≤2+n/100000 →
      let S := D.filter fun y => ∀ i∈F,x i=y i
      ⌊m⌋₊<S.card ∧ 2^(n/2000)<#{y∈S | d x y≤n/200} ∧
      (∀ p:P,∀ q∈[(7,101),(21,2000),(25,8000),(27,40000)],
        2^(n/q.2)<#{y∈S | h p x y=0 ∧ d x y≤n/q.1}) ∧
      (∀ A:Finset (W×P),A.card≤2^(n/200) → S.card≤2*#{y∈S | ∀ a∈A,
        (2*n/5<d a.1 y ∧ 4*d a.1 y<3*n) ∧ (n/8<h a.2 a.1 y ∧ 5*h a.2 a.1 y<3*n)}) ∧
      (∀ b:Bool,hot (fun _ => if b then t else 1/3) S x) ∧
      (#{u∈S | (∑ v∈S with L u v,∑ a,K (fun _=>t) u a*K (fun _=>t) v a)<
        (3317/7000:ℝ)^n/32}:ℝ)*((3317/1000)/θ*(405083/405000))^n≤64*S.card ∧
      (∃ e k:ℕ,(156255/100000:ℝ)^n/(1024*((n:ℝ)+1)^4)≤#{y∈S.erase x |
        h (fun _=>false) x y=0 ∧ #{i | x i-y i=1 ∨ x i-y i= -1}=e ∧ h (fun _=>true) x y=k}) ∧
      ∀ R⊆S,R.Nonempty → ∃ a:W,∃ T⊆R, (R.card:ℝ)/θ^n*(405083/405000:ℝ)^n≤16*T.card ∧
        (∀ y∈T,∀ i,a i=y i ∨ a i=y i+1 ∨ a i=y i-1) ∧
        ∀ u∈T,∀ v∈T,u≠v → L u v) →
    ((6635/2000+3*θ)/4)^n≤D.card → (D.card:ℝ)≤b^n

theorem main : H1 → H2 → OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro geometry
  rintro ⟨b,hb,hθ,bound⟩
  let c := (6635/2000+3*lovaszThetaOddCycle 7)/4
  have prior : (6635/2000:ℝ) < lovaszThetaOddCycle 7 :=
    OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1.sharper_below_theta
  have cp : 0<c := by dsimp [c]; linarith
  have ct : c<lovaszThetaOddCycle 7 := by dsimp [c]; linarith
  refine ⟨max b c, hb.trans_le (le_max_left _ _), max_lt hθ ct, fun J => ?_⟩
  obtain ⟨j,hj,H⟩ := bound (max J 128)
  refine ⟨j,(le_max_left _ _).trans hj,?_⟩
  intro D
  dsimp only
  intro ind bal chk sep rows rooted cores
  let n := 7*j.factorial
  have large : 128≤n := by
    have := (le_max_right J 128).trans hj
    have := Nat.self_le_factorial j
    dsimp [n]
    omega
  by_cases mid : c^n ≤ D.card
  · have geo := geometry n large D ind rooted
    have out := H D ind bal chk sep (fun x hx F hF => by
      obtain ⟨size,near,hits,ann⟩ := rows x hx F hF
      exact ⟨size,near,hits,ann,rooted x hx F hF,geo x hx F hF⟩) mid
    exact out.trans (pow_le_pow_left₀ hb.le (le_max_left _ _) n)
  · exact (le_of_not_ge mid).trans (pow_le_pow_left₀ cp.le (le_max_right _ _) n)
end OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
