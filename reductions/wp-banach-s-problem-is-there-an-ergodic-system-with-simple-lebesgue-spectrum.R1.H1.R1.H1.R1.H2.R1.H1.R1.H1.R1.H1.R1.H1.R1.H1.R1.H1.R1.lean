import OMAReductions.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
-- Adapted from OpenAI openai/math @3344da59991ed94f9ba711217b29c1d760badfa6, Apache-2.0.
namespace OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
noncomputable section
open Function Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate FourierTransform
def H1 : Prop :=
 let U:=UnitAddCircle;let T:=U×U×U;let μ:Measure U:=AddCircle.haarAddCircle;let ν:=μ.prod (μ.prod μ)
let M:=λ{V:ℝ→ℝ}(h:Periodic V 1)(β:Equiv.Perm T)(k:ℤ)(x:T)=>β.symm ((β x).1+k•(h.lift (β x).2.1:U),(β x).2)
∀(n:ℕ),let E:=Fin n;∀(τ:E→E),
let P:=E→U→ℝ
let S:=λ(v:E→T→ℂ)(p:P)(V:ℝ→ℝ) o l u=>∃(I:Type)(_:Fintype I)(j:I→ℤ)(A:I→U×U→ℂ)(G:I→U→ℝ→ℂ)(t:I→I)(c:I→E)(f:I→C(U,ℝ))(r:ℝ)(h:Periodic V 1),
Injective j∧(∀ i,j i≠0)∧o≤l∧u≤o+1∧l≤u∧0<r∧ContDiff ℝ ∞ V∧(∀ x∈Icc (l-2*r) (u+2*r),0<deriv V x)∧
(∀ i,Continuous (A i)∧ContDiff ℝ ∞ (λ y:ℝ×ℝ=>A i (y.1,y.2))∧(∀ x y,‖A i (x,y)‖=‖A i (x,0)‖)∧(∀ a x,x∈Ioc o (o+1)→A i (x,a)=G i a x)∧(∀ a,ContDiff ℝ 2 (G i a))∧Continuous (G i).uncurry∧Continuous (λ y:U×ℝ=>deriv (G i y.1) y.2)∧ContDiff ℝ ∞ (λ y:ℝ×ℝ=>G i y.2 y.1)∧(∀ a,support (G i a)⊆Ioc l u)∧(∀ a x,‖G i a x‖=‖G i 0 x‖)∧j (t i)= -j i∧(∀ y,A (t i) y=conj (A i y))∧(∀ a x,G (t i) a x=conj (G i a x))∧c (t i)=τ (c i)∧(∀ z,0≤f i z)∧Measure.map (λ y:U×U=>j i•(h.lift y.1:U)) ((μ.prod μ).withDensity λ y=>ENNReal.ofReal (‖A i y‖^2))=μ.withDensity (λ z=>ENNReal.ofReal (f i z)))∧
v=(λ k x=>∑i,if c i=k then A i x.2*fourier (j i) x.1 else 0)∧p=(λ k z=>∑i,if c i=k then f i z else 0)
∀(b:E→ℂ),Involutive τ→(∀ i,‖b i‖≤1)→(∀ i,b (τ i)=conj (b i))→∀ v p V o l u (h:Periodic V 1),S v p V o l u→∀(N:ℕ)(s d:ℝ),0<s→0<d→d≤1/100→
let m:=λ(p:P)=>∫z,∑i,p i z ∂μ
m p<2→∃(t:ℕ)(a:ℝ)(q:C(U,ℂ)),(∀ z,‖q z‖≤2)∧0<a∧6*a≤1∧d/2≤t*a^2∧t*a^2≤d∧(∫z,Real.sqrt (∑i,p i z)*‖(∑i,((p i z/(∑j,p j z):ℝ):ℂ)*b i)-q z‖^2 ∂μ)≤d∧∀ e>0,let D:=λ(f g:P)=>∑i,∫z,|f i z-g i z| ∂μ
∃R:ℕ→P→Prop,(∀ k f,R k f→∀ i,Continuous (f i))∧(∃f,R 0 f∧D p f≤e)∧(∀ k<t,∀ f,R k f→∀ᶠ L:ℤ in atTop,∃g,R (k+1) g∧D (λ i z=>f i z*(1+2*a*((b i-q z)*conj (fourier 1 (L • z))).re)) g≤e)∧∀ p',R t p'→∃f W,∃(g:Periodic W 1)(l u r:ℝ)(β:Equiv.Perm T),S f p' W 0 l u∧0<r∧r< min s (1/8)∧r<l∧u<1-r∧(∀ x∈Ioo r (1-r),0<deriv W x)∧Continuous β∧MeasurePreserving β ν ν∧(∀ i,Real.sqrt (∫x,‖v i x-f i (β x)‖^2 ∂ν)<s)∧(∀ k:ℤ,k.natAbs≤N→∀ x,dist (M g β k x) (M h (Equiv.refl T) k x)<s)
def H2 : Prop :=
 let U:=UnitAddCircle;let μ:Measure U:=AddCircle.haarAddCircle
 ∀ n:ℕ, let P:=Fin n→U→ℝ; let m:=λ(f:P)=>∫z,∑i,f i z ∂μ;let D:=λ(f g:P)=>∑i,∫z,|f i z-g i z| ∂μ
 (∀ f g:P,(∀ i,Continuous (f i))→(∀ i,Continuous (g i))→m g ≤ m f + D f g) ∧
 ∀(f:P)(c:Fin n→U→ℂ)(a e:ℝ),(∀ i,Continuous (f i))→(∀ i,Continuous (c i))→0<e→∀ᶠ L:ℤ in atTop,m (λ i z=>f i z*(1+2*a*(c i z*conj (fourier 1 (L • z))).re)) < m f+e
theorem main : H1 → H2 → OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
 classical
 intro A lem
 dsimp only [OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1]
 intro n τ b ht hb hc v p V o l u h hp N s d hs hd hd' hm
 obtain ⟨t,a,q,hq,ha,h6,hlo,hhi,hqe,hA⟩ := A n τ b ht hb hc v p V o l u h hp N s d hs hd hd' hm
 refine ⟨t,a,q,hq,ha,h6,hlo,hhi,hqe,?_⟩
 intro e he
 let μ : Measure UnitAddCircle := AddCircle.haarAddCircle
 let m := fun (f:Fin n→UnitAddCircle→ℝ) => ∫ z, ∑ i,f i z ∂μ
 let η := min e ((min (2-m p) s)/(2*(t:ℝ)+2))
 have hgap : 0 < min (2-m p) s := lt_min (sub_pos.mpr hm) hs
 have hden : 0 < 2*(t:ℝ)+2 := by positivity
 have hη : 0<η := lt_min he (div_pos hgap hden)
 have htη := (le_div_iff₀ hden).mp (min_le_right e ((min (2-m p) s)/(2*(t:ℝ)+2)))
 have hηe : η ≤ e := min_le_left _ _
 obtain ⟨R,hC,⟨f,hf,hpf⟩,step,term⟩ := hA η hη
 obtain ⟨massDiff,osc⟩ := lem n
 have hpC i : Continuous (p i) := by
   obtain ⟨I,fi,j,A,G,t,c,f,r,h,_,_,_,_,_,_,_,_,hall,_,rfl⟩ := hp
   apply continuous_finsetSum;intro k hk
   by_cases H : c k=i <;> simp only [H,if_true,if_false];exact (f k).continuous;exact continuous_const
 refine ⟨fun k f=>R k f ∧ m f ≤ m p + (2*(k:ℝ)+1)*η,fun k f hf=>hC k f hf.1, ⟨f, ⟨hf,?_⟩,hpf.trans hηe⟩,?_,?_⟩
 · have H := massDiff p f hpC (hC 0 f hf)
   change m f ≤ m p+_ at H
   simp only [Nat.cast_zero,mul_zero,zero_add,one_mul]; linarith
 · intro k hk f hf
   filter_upwards [step k hk f hf.1,osc f (fun i z=>b i-q z) a η (hC k f hf.1) (fun i=>continuous_const.sub q.continuous) hη] with L H I
   obtain ⟨g,hg,hD⟩ := H
   refine ⟨g,⟨hg,?_⟩,hD.trans hηe⟩
   let f' := fun (i:Fin n)(z:UnitAddCircle)=>f i z*(1+2*a*((b i-q z)*conj (fourier 1 (L • z))).re)
   have hc' i : Continuous (f' i) := by dsimp [f']; apply (hC k f hf.1 i).mul; fun_prop
   have HH := massDiff f' g hc' (hC _ _ hg)
   change m g ≤ m f'+_ at HH
   change m f' < m f+η at I
   change _ ≤ η at hD
   dsimp only [f'] at HH
   push_cast; linarith [hf.2]
 · intro f hf
   obtain ⟨v,W,H,l,u,r,β,hS,rest⟩ := term f hf.1
   refine ⟨v,W,H,l,u,r,β,hS,?_,rest⟩
   change m f < min 2 (m p+s)
   change η*(2*(t:ℝ)+2) ≤ min (2-m p) s at htη
   apply lt_min <;> nlinarith [hf.2,min_le_left (2-m p) s,min_le_right (2-m p) s]
end
end OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
