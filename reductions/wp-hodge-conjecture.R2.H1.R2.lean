import OMAReductions.R_wp_hodge_conjecture_R2
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The divisor step by descent of a complex Cech representative

Credit: @William7743
Original statement by @Hennyrick. Uses the zero case and chain lemmas of
@matthewalbert-tech in R2. The dimension split in #172648 is a separate
approach. The present argument treats all ambient dimensions together.

Here are the four geometric inputs, none proved in this file.
H1 lifts to finitely many smooth sources. It is motivated by resolution
and splitting the image of the pure weight piece (Deligne, Theorie de
Hodge III, section 8.2). H2 is the local potential calculation for a
(1,1)-class, over C. The constants on triple intersections need not be
rational. H3 is good-cover comparison followed by Poincare duality.
H4 concerns an already constructed holomorphic bundle and asks for the
divisor description of its first Chern class (GAGA and divisor theory).
For background see Voisin, Hodge structures and the topology of algebraic
varieties, Theorem 2.19, https://cmsa.fas.harvard.edu/media/HSTAVharvard.pdf .

The proof uses rational linear tests to descend the complex constants.
The error in descent is a constant coboundary by H3. Subtract it at
the level of logarithms before clearing denominators and exponentiating.
This order is necessary since a rational linear projection on C need
not preserve holomorphic functions. Finally separate by cochains on
the given singular chains and push the fillings back to X.
-/

open OMA.S_wp_hodge_conjecture
open OMA.R_wp_hodge_conjecture_R2
open Set
open scoped BigOperators
noncomputable section
namespace OMA.R_wp_hodge_conjecture_R2_H1_R2

variable {n k r m j : ℕ} {X : Set (HSpace n)}
/-- Resolve the given support on ordinary smooth sources of the correct
dimension and split the given diagonal class there. The image condition
concerns sets only. No divisor representing any lifted cycle is supplied. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∀ k : ℕ, 1 ≤ k → k+1 ≤ d →
    ∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
    (∀ ω, OffDiagonalTest X d k ω → period ω c = 0) →
    (∃ Y, Y ⊆ X ∧ SmallSupport n (k+1) Y ∧
      ∃ a : Chain (2*k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b, ChainIn X b ∧ boundary (2*k) b = c-a) →
    ∃ (r m : ℕ) (Z : Fin r → Set (HSpace m)) (F : Fin r → C(HSpace m,HSpace n))
      (u : Fin r → Chain (2*k) (HSpace m)),
      (∀ i, SmoothProj m (k+1) (Z i) ∧ MapsTo (F i) (Z i) X ∧
        ChainIn (Z i) (u i) ∧ IsSmoothChain (u i) ∧ IsCycle (u i) ∧
        ∀ ω, OffDiagonalTest (Z i) (k+1) k ω → period ω (u i) = 0) ∧
      (∀ A : Fin r → Set (HSpace m), (∀ i, A i ⊆ Z i) →
        (∀ i, SmallSupport m k (A i)) → SmallSupport n k (⋃ i, (F i) '' (A i))) ∧
      ∃ b, ChainIn X b ∧ boundary (2*k) b =
        c - ∑ i, Finsupp.mapDomain (fun s : Simplex (2*k) (HSpace m) => (F i).comp s) (u i)

/-- Analytic input over the complex numbers. The holomorphic local
functions need not have integral or rational triple differences. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (X : Set (HSpace n)), SmoothProj n (k+1) X →
    ∀ u : Chain (2*k) (HSpace n), ChainIn X u → IsSmoothChain u → IsCycle u →
    (∀ ω, OffDiagonalTest X (k+1) k ω → period ω u = 0) →
    ∃ (r : ℕ) (U : Fin r → Set (HSpace n)) (l : HSpace n → Fin r)
      (t : Chain (2*k+2) (HSpace n)) (d : Fin r → Fin r → Fin r → ℂ)
      (f : Fin r → Fin r → HSpace n → ℂ),
    (∀ i, IsOpen (U i)) ∧ (X ⊆ ⋃ i, U i) ∧
    (∀ S : Set (Fin r), S.Nonempty → (X ∩ ⋂ i ∈ S, U i).Nonempty →
      ContractibleSpace (↥(X ∩ ⋂ i ∈ S, U i))) ∧
    ChainIn X t ∧ IsCycle t ∧ (¬ ∃ b, ChainIn X b ∧ boundary (2*k+2) b = t) ∧
    (∀ s, t s ≠ 0 → ∀ x i, s x ∈ U (l (s (_root_.stdSimplex.vertex i)))) ∧
    (∀ i j, ContinuousOn (f i j) (X ∩ U i ∩ U j)) ∧
    (∀ i j (V : Set (HChartSpace (k+1))) g, HolLiftInto X V g →
      ∀ y ∈ V, projPt (g y) ∈ U i ∩ U j →
        DifferentiableAt ℂ (fun w => f i j (projPt (g w))) y) ∧
    (∀ i j a, ∀ x ∈ X ∩ U i ∩ U j ∩ U a,
      f j a x - f i a x + f i j x = d i j a) ∧
    let face : C(BarySimplex (2*k), BarySimplex (2*k+2)) :=
      ⟨_root_.stdSimplex.map (fun i : Fin (2*k+1) => (⟨2+i.val, by omega⟩ : Fin (2*k+3))),
        _root_.stdSimplex.continuous_map _⟩
    let v := fun (s : Simplex (2*k+2) (HSpace n)) (i : Fin (2*k+3)) =>
      l (s (_root_.stdSimplex.vertex i))
    ∀ L : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ, (∀ b, ChainIn X b → L (boundary (2*k) b) = 0) →
      ∑ s ∈ t.support, ((t s * L (Finsupp.single (s.comp face) 1) : ℚ) : ℂ) *
        d (v s 0) (v s 1) (v s 2) = (L u : ℂ)

/-- Topological input. A constant Cech two-cocycle on a good open cover
is a coboundary if its cap on a nonzero top cycle tests as zero against
all rational closed cochains. -/
def H3 : Prop :=
  ∀ (n k : ℕ) (X : Set (HSpace n)), SmoothProj n (k+1) X →
    ∀ (r : ℕ) (U : Fin r → Set (HSpace n)) (l : HSpace n → Fin r)
      (t : Chain (2*k+2) (HSpace n)) (d : Fin r → Fin r → Fin r → ℂ),
    (∀ i, IsOpen (U i)) → (X ⊆ ⋃ i, U i) →
    (∀ S : Set (Fin r), S.Nonempty → (X ∩ ⋂ i ∈ S, U i).Nonempty →
      ContractibleSpace (↥(X ∩ ⋂ i ∈ S, U i))) →
    ChainIn X t → IsCycle t → (¬ ∃ b, ChainIn X b ∧ boundary (2*k+2) b = t) →
    (∀ s, t s ≠ 0 → ∀ x i, s x ∈ U (l (s (_root_.stdSimplex.vertex i)))) →
    (∀ i j a b, ∀ x ∈ X ∩ U i ∩ U j ∩ U a ∩ U b,
      d j a b - d i a b + d i j b - d i j a = 0) →
    let face : C(BarySimplex (2*k), BarySimplex (2*k+2)) :=
      ⟨_root_.stdSimplex.map (fun i : Fin (2*k+1) => (⟨2+i.val, by omega⟩ : Fin (2*k+3))),
        _root_.stdSimplex.continuous_map _⟩
    let v := fun (s : Simplex (2*k+2) (HSpace n)) (i : Fin (2*k+3)) =>
      l (s (_root_.stdSimplex.vertex i))
    (∀ L : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ, (∀ b, ChainIn X b → L (boundary (2*k) b) = 0) →
      ∑ s ∈ t.support, ((t s * L (Finsupp.single (s.comp face) 1) : ℚ) : ℂ) *
        d (v s 0) (v s 1) (v s 2) = 0) →
    ∃ a : Fin r → Fin r → ℂ, ∀ i j b, ∀ x ∈ X ∩ U i ∩ U j ∩ U b,
      d i j b = a j b - a i b + a i j

/-- Geometric input for an existing holomorphic line bundle. Use the
integral Chern cocycle of its continuous logarithms on a labelled chain.
No Hodge condition on any cycle or period is assumed here. -/
def H4 : Prop :=
  ∀ (n k : ℕ) (X : Set (HSpace n)), SmoothProj n (k+1) X →
    ∀ (r : ℕ) (U : Fin r → Set (HSpace n)) (l : HSpace n → Fin r)
      (t : Chain (2*k+2) (HSpace n)) (d : Fin r → Fin r → Fin r → ℤ)
      (f g : Fin r → Fin r → HSpace n → ℂ),
    (∀ i, IsOpen (U i)) → (X ⊆ ⋃ i, U i) →
    ChainIn X t → IsCycle t →
    (∀ s, t s ≠ 0 → ∀ x i, s x ∈ U (l (s (_root_.stdSimplex.vertex i)))) →
    (∀ i j, ContinuousOn (f i j) (X ∩ U i ∩ U j)) →
    (∀ i j, ∀ x ∈ X ∩ U i ∩ U j, g i j x ≠ 0 ∧
      g i j x = Complex.exp (f i j x * (2*Real.pi*Complex.I))) →
    (∀ i j (V : Set (HChartSpace (k+1))) p, HolLiftInto X V p →
      ∀ y ∈ V, projPt (p y) ∈ U i ∩ U j →
        DifferentiableAt ℂ (fun w => g i j (projPt (p w))) y) →
    (∀ i j a, ∀ x ∈ X ∩ U i ∩ U j ∩ U a,
      f j a x - f i a x + f i j x = d i j a ∧ g i j x * g j a x = g i a x) →
    let face : C(BarySimplex (2*k), BarySimplex (2*k+2)) :=
      ⟨_root_.stdSimplex.map (fun i : Fin (2*k+1) => (⟨2+i.val, by omega⟩ : Fin (2*k+3))),
        _root_.stdSimplex.continuous_map _⟩
    let v := fun (s : Simplex (2*k+2) (HSpace n)) (i : Fin (2*k+3)) =>
      l (s (_root_.stdSimplex.vertex i))
    ∃ A, A ⊆ X ∧ SmallSupport n k A ∧ ∃ w : Chain (2*k) (HSpace n),
      ChainIn A w ∧ IsCycle w ∧
    ∀ L : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ, (∀ b, ChainIn X b → L (boundary (2*k) b) = 0) →
      ∑ s ∈ t.support, ((t s * L (Finsupp.single (s.comp face) 1) : ℚ) : ℂ) *
        (d (v s 0) (v s 1) (v s 2) : ℂ) = (L w : ℂ)


lemma rational_retraction : ∃ p : ℂ →ₗ[ℚ] ℚ, p 1 = 1 := by
  obtain ⟨f,hf,_⟩ := Submodule.exists_le_ker_of_notMem
    (show (1:ℂ) ∉ (⊥ : Submodule ℚ ℂ) by simp)
  exact ⟨(f 1)⁻¹ • f,by rw [LinearMap.smul_apply,smul_eq_mul,inv_mul_cancel₀ hf]⟩

lemma clear_finite {ι : Type} [Fintype ι] (d : ι → ℚ) :
    ∃ (N : ℕ) (a : ι → ℤ), N ≠ 0 ∧ ∀ i, (a i : ℚ) = N * d i := by
  let N := ∏ i, (d i).den
  have hn : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => Rat.den_ne_zero (d i)
  have h (i : ι) : ∃ a : ℤ, (a : ℚ) = N * d i := by
    obtain ⟨z,hz⟩ : (d i).den ∣ N :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    refine ⟨(d i).num * z,?_⟩
    rw [hz,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,← Rat.mul_den_eq_num]
    ring
  choose a ha using h
  exact ⟨N,a,hn,ha⟩

lemma retract_mul (p : ℂ →ₗ[ℚ] ℚ) (q : ℚ) (z : ℂ) :
    p ((q:ℂ) * z) = q * p z := by
  simpa only [Rat.smul_def,smul_eq_mul,Rat.cast_id] using p.map_smul q z

lemma clear_triples (d : Fin r → Fin r → Fin r → ℚ) :
    ∃ (N : ℕ) (a : Fin r → Fin r → Fin r → ℤ), N ≠ 0 ∧
      ∀ i j l, (a i j l : ℚ) = N * d i j l := by
  obtain ⟨N,b,hN,e⟩ :=
    clear_finite (fun t : Fin r × Fin r × Fin r => d t.1 t.2.1 t.2.2)
  exact ⟨N,fun i j l => b (i,j,l),hN,fun i j l => e (i,j,l)⟩

lemma glued (a b c : ℂ) (v : ℤ) (h : b-c+a = v) :
    Complex.exp (a * (2*Real.pi*Complex.I)) * Complex.exp (b * (2*Real.pi*Complex.I)) =
    Complex.exp (c * (2*Real.pi*Complex.I)) := by
  rw [← Complex.exp_add,← add_mul,show a+b=c+v by rw [← h]; ring,
    add_mul,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

lemma project_sum {ι : Type} (s : Finset ι) (d : ι → ℂ) (q : ι → ℚ)
    (p : ℂ →ₗ[ℚ] ℚ) (hp : p 1 = 1) (x : ℚ)
    (h : (∑ i ∈ s, (q i : ℂ) * d i) = (x : ℂ)) :
    (∑ i ∈ s, (q i : ℂ) * (p (d i) : ℂ)) = (x : ℂ) := by
  have r : p (x:ℂ) = x := by
    simpa only [mul_one,hp] using retract_mul p x 1
  have e := congrArg p h
  simp only [map_sum,retract_mul,r] at e
  exact_mod_cast e

lemma project_error {ι : Type} (s : Finset ι) (d : ι → ℂ) (q : ι → ℚ)
    (p : ℂ →ₗ[ℚ] ℚ) (hp : p 1 = 1) (x : ℚ)
    (h : (∑ i ∈ s, (q i : ℂ) * d i) = (x : ℂ)) :
    (∑ i ∈ s, (q i : ℂ) * (d i - (p (d i) : ℂ))) = 0 := by
  simp only [mul_sub,Finset.sum_sub_distrib,h,project_sum s d q p hp x h,sub_self]

lemma scale_tests {ι : Type} (s : Finset ι) (d : ι → ℂ) (q : ι → ℚ)
    (p : ℂ →ₗ[ℚ] ℚ) (hp : p 1 = 1) (x : ℚ)
    (h : (∑ i ∈ s, (q i : ℂ) * d i) = (x : ℂ))
    (N : ℕ) (a : ι → ℤ) (ha : ∀ i, (a i : ℚ) = N * p (d i)) :
    (∑ i ∈ s, (q i : ℂ) * (a i : ℂ)) = (N:ℂ) * x := by
  rw [← project_sum s d q p hp x h,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have e : (a i : ℂ) = (N:ℂ) * (p (d i) : ℂ) := by exact_mod_cast ha i
  rw [e,mul_left_comm]

lemma project_quad (p : ℂ →ₗ[ℚ] ℚ) (a b c d : ℂ) (e : a-b+c-d = 0) :
    (a-(p a:ℂ)) - (b-(p b:ℂ)) + (c-(p c:ℂ)) - (d-(p d:ℂ)) = 0 := by
  have h := congrArg p e
  rw [map_sub,map_add,map_sub,map_zero] at h
  have hc : (p a:ℂ) - p b + p c - p d = 0 := by exact_mod_cast h
  linear_combination e - hc

lemma adjust_log (N : ℕ) (a : ℤ) (x y z u v w d : ℂ) (q : ℚ)
    (hd : x-y+z=d) (he : d-(q:ℂ)=u-v+w) (ha : (a:ℚ) = N*q) :
    (N:ℂ) * (x-u) - N * (y-v) + N * (z-w) = a := by
  have e : (a:ℂ) = N * (q:ℂ) := by exact_mod_cast ha
  rw [e]
  linear_combination (N:ℂ) * hd + (N:ℂ) * he

set_option maxHeartbeats 1500000 in
/-- Recover a rational representative by dual projection, repair the
logarithms by a constant one-cochain, then clear all periods at once. -/
theorem supported_multiple (analytic : H2) (nerve : H3) (gaga : H4)
    (hX : SmoothProj n (k+1) X)
    (u : Chain (2*k) (HSpace n)) (hu : ChainIn X u) (su : IsSmoothChain u)
    (zu : IsCycle u) (pu : ∀ ω, OffDiagonalTest X (k+1) k ω → period ω u = 0) :
    ∃ N : ℕ, N ≠ 0 ∧
    ∃ A, A ⊆ X ∧ SmallSupport n k A ∧ ∃ w : Chain (2*k) (HSpace n),
      ChainIn A w ∧ IsCycle w ∧
    ∀ L : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ, (∀ b, ChainIn X b → L (boundary (2*k) b) = 0) →
      L w = (N:ℚ) * L u := by
  obtain ⟨r,U,l,t,d,f,op,cov,good,ht,zt,top,label,cont,hol,logRel,eval⟩ :=
    analytic n k X hX u hu su zu pu
  let face : C(BarySimplex (2*k), BarySimplex (2*k+2)) :=
    ⟨_root_.stdSimplex.map (fun i : Fin (2*k+1) => (⟨2+i.val, by omega⟩ : Fin (2*k+3))),
      _root_.stdSimplex.continuous_map _⟩
  let v := fun (s : Simplex (2*k+2) (HSpace n)) (i : Fin (2*k+3)) =>
    l (s (_root_.stdSimplex.vertex i))
  let weight := fun (L : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ)
    (s : Simplex (2*k+2) (HSpace n)) => t s * L (Finsupp.single (s.comp face) 1)
  let D := fun s => d (v s 0) (v s 1) (v s 2)
  obtain ⟨p,hp⟩ := rational_retraction
  let err := fun i j a => d i j a - (p (d i j a) : ℂ)
  have coc : ∀ i j a b, ∀ x ∈ X ∩ U i ∩ U j ∩ U a ∩ U b,
      err j a b - err i a b + err i j b - err i j a = 0 := by
    rintro i j a b x ⟨⟨⟨⟨hx,hi⟩,hj⟩,ha⟩,hb⟩
    apply project_quad
    rw [← logRel j a b x ⟨⟨⟨hx,hj⟩,ha⟩,hb⟩,← logRel i a b x ⟨⟨⟨hx,hi⟩,ha⟩,hb⟩,
      ← logRel i j b x ⟨⟨⟨hx,hi⟩,hj⟩,hb⟩,← logRel i j a x ⟨⟨⟨hx,hi⟩,hj⟩,ha⟩]
    abel
  obtain ⟨a,ha⟩ := nerve n k X hX r U l t err op cov good ht zt top label coc
    (fun L hL => project_error t.support D (weight L) p hp (L u) (eval L hL))
  obtain ⟨N,b,hn,hb⟩ := clear_triples (fun i j z => p (d i j z))
  let F := fun i j x => (N:ℂ) * (f i j x - a i j)
  let G := fun i j x => Complex.exp (F i j x * (2*Real.pi*Complex.I))
  have hc (i j) : ContinuousOn (F i j) (X ∩ U i ∩ U j) :=
    ((cont i j).sub continuousOn_const).const_mul _
  have hg (i j) (V : Set (HChartSpace (k+1))) g (h : HolLiftInto X V g)
      (y) (hy : y ∈ V) (hy' : projPt (g y) ∈ U i ∩ U j) :
      DifferentiableAt ℂ (fun w => G i j (projPt (g w))) y :=
    ((((hol i j V g h y hy hy').sub_const (a i j)).const_mul (N : ℂ)).mul_const _).cexp
  have gluedData (i j z) (x) (hx : x ∈ X ∩ U i ∩ U j ∩ U z) :
      F j z x - F i z x + F i j x = b i j z ∧ G i j x * G j z x = G i z x := by
    have he : F j z x - F i z x + F i j x = b i j z :=
      adjust_log N _ _ _ _ _ _ _ _ (p (d i j z))
        (logRel i j z x hx) (ha i j z x hx) (hb i j z)
    exact ⟨he,glued _ _ _ _ he⟩
  obtain ⟨A,sub,sA,w,hw,zw,ew⟩ := gaga n k X hX r U l t b F G op cov ht zt label hc
    (fun _ _ _ _ => ⟨Complex.exp_ne_zero _,rfl⟩) hg gluedData
  refine ⟨N,hn,A,sub,sA,w,hw,zw,?_⟩
  intro L hL
  have e := (ew L hL).symm.trans (scale_tests t.support D (weight L) p hp (L u) (eval L hL)
    N (fun s => b (v s 0) (v s 1) (v s 2)) (fun s => hb (v s 0) (v s 1) (v s 2)))
  exact_mod_cast e

lemma coeff_in {E : Type} [TopologicalSpace E] {Y : Set E} {a : Chain j E}
    (q : ℚ) (h : ChainIn Y a) : ChainIn Y (q • a) := by
  intro s hs
  apply h
  intro e
  exact hs (by rw [Finsupp.smul_apply,e,smul_zero])

lemma coeff_cycle {E : Type} [TopologicalSpace E] {a : Chain j E}
    (q : ℚ) (h : IsCycle a) : IsCycle (q • a) := by
  cases j with
  | zero => trivial
  | succ j =>
    change boundary j a = 0 at h
    change boundary j (q • a) = 0
    rw [map_smul,h,smul_zero]

lemma fill_of_equal (X : Set (HSpace n)) (u w : Chain j (HSpace n))
    (h : ∀ L : Chain j (HSpace n) →ₗ[ℚ] ℚ,
      (∀ b, ChainIn X b → L (boundary j b) = 0) → L u = L w) :
    ∃ b, ChainIn X b ∧ boundary j b = u-w := by
  let B : Submodule ℚ (Chain j (HSpace n)) :=
    { carrier := {v | ∃ b, ChainIn X b ∧ boundary j b = v}
      zero_mem' := ⟨0,chainIn_zero' _,map_zero _⟩
      add_mem' := by
        rintro _ _ ⟨b,hb,rfl⟩ ⟨a,ha,rfl⟩
        exact ⟨b+a,chainIn_add hb ha,map_add _ _ _⟩
      smul_mem' := by
        rintro q _ ⟨b,hb,rfl⟩
        exact ⟨q • b,coeff_in q hb,map_smul _ _ _⟩ }
  change u-w ∈ B
  by_contra hn
  obtain ⟨L,ne,hL⟩ := Submodule.exists_le_ker_of_notMem hn
  apply ne
  rw [map_sub,h L (fun b hb => hL ⟨b,hb,rfl⟩),sub_self]

theorem on_source (analytic : H2) (nerve : H3) (gaga : H4)
    (hX : SmoothProj n (k+1) X)
    (u : Chain (2*k) (HSpace n)) (hu : ChainIn X u) (su : IsSmoothChain u)
    (zu : IsCycle u) (pu : ∀ ω, OffDiagonalTest X (k+1) k ω → period ω u = 0) :
    ∃ A, A ⊆ X ∧ SmallSupport n k A ∧ ∃ w : Chain (2*k) (HSpace n),
      ChainIn A w ∧ IsCycle w ∧
      ∃ b, ChainIn X b ∧ boundary (2*k) b = u-w := by
  obtain ⟨N,hn,A,sub,sA,w,hw,zw,e⟩ := supported_multiple analytic nerve gaga hX u hu su zu pu
  refine ⟨A,sub,sA,(N:ℚ)⁻¹ • w,coeff_in _ hw,coeff_cycle _ zw,?_⟩
  apply fill_of_equal
  intro L hL
  have nz : (N:ℚ) ≠ 0 := by exact_mod_cast hn
  rw [map_smul,e L hL,smul_eq_mul,inv_mul_cancel_left₀ nz]

-- Author's chain lemmas from PR #325942, included here with no import of that reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/325942
lemma push_boundary {m n r : ℕ} (F : C(HSpace m, HSpace n)) (b : Chain (r+1) (HSpace m)) :
    boundary r (Finsupp.mapDomain (fun s : Simplex (r+1) (HSpace m) => F.comp s) b) =
      Finsupp.mapDomain (fun s : Simplex r (HSpace m) => F.comp s) (boundary r b) := by
  induction b using Finsupp.induction with
  | zero => simp only [Finsupp.mapDomain_zero, map_zero]
  | single_add s q b _ _ ih =>
    rw [Finsupp.mapDomain_add, map_add, ih, map_add, Finsupp.mapDomain_add]
    congr 1
    rw [Finsupp.mapDomain_single, boundary, Finsupp.linearCombination_single,
      boundary, Finsupp.linearCombination_single, Finsupp.mapDomain_smul, Finsupp.mapDomain_finsetSum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Finsupp.mapDomain_single]
    rfl

lemma push_in {m n r : ℕ} {Z : Set (HSpace m)} (F : C(HSpace m, HSpace n))
    {a : Chain r (HSpace m)} (ha : ChainIn Z a) :
    ChainIn (F '' Z) (Finsupp.mapDomain (fun s : Simplex r (HSpace m) => F.comp s) a) := by
  classical
  intro s hs t
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp
    (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hs))
  exact ⟨u t,ha u (Finsupp.mem_support_iff.mp hu) t,rfl⟩

lemma push_cycle {m n r : ℕ} (F : C(HSpace m, HSpace n))
    {a : Chain r (HSpace m)} (ha : IsCycle a) :
    IsCycle (Finsupp.mapDomain (fun s : Simplex r (HSpace m) => F.comp s) a) := by
  cases r with
  | zero => trivial
  | succ r =>
    change boundary r a = 0 at ha
    change boundary r _ = 0
    rw [push_boundary, ha, Finsupp.mapDomain_zero]


lemma sum_in {ι : Type} [Fintype ι] {u : ι → Chain j (HSpace n)}
    (h : ∀ i, ChainIn X (u i)) : ChainIn X (∑ i, u i) := by
  intro s hs x
  by_contra hn
  apply hs
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i _ => by
    by_contra hi
    exact hn (h i s hi x)

lemma sum_cycle {ι : Type} [Fintype ι] {u : ι → Chain j (HSpace n)}
    (h : ∀ i, IsCycle (u i)) : IsCycle (∑ i, u i) := by
  cases j with
  | zero => trivial
  | succ j =>
    change ∀ i, boundary j (u i) = 0 at h
    change boundary j _ = 0
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => h i

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_hodge_conjecture_R2.H1 := by
  intro lift analytic nerve gaga n d X hX k lo c hc sc zc pc support
  by_cases pos : 1 ≤ k
  · obtain ⟨r,m,Z,F,u,hs,image,b,hb,eb⟩ := lift n d X hX k pos lo c hc sc zc pc support
    have aux (i : Fin r) : ∃ A, A ⊆ Z i ∧ SmallSupport m k A ∧
        ∃ w : Chain (2*k) (HSpace m), ChainIn A w ∧ IsCycle w ∧
          ∃ f, ChainIn (Z i) f ∧ boundary (2*k) f = u i-w := by
      obtain ⟨hi,_,hu,su,zu,pu⟩ := hs i
      exact on_source analytic nerve gaga hi (u i) hu su zu pu
    choose A sub sA w hw zw f hf ef using aux
    let v := fun i => Finsupp.mapDomain
      (fun s : Simplex (2*k) (HSpace m) => (F i).comp s) (w i)
    let e := fun i => Finsupp.mapDomain
      (fun s : Simplex (2*k+1) (HSpace m) => (F i).comp s) (f i)
    have hF (i) := (hs i).2.1
    refine ⟨⋃ i, (F i) '' (A i),iUnion_subset (fun i => ((hF i).mono_left (sub i)).image_subset),
      image A sub sA,∑ i, v i,sum_in ?_,sum_cycle ?_,
      b+∑ i, e i,chainIn_add hb (sum_in ?_),?_⟩
    · exact fun i => chainIn_mono (subset_iUnion (fun j => (F j) '' A j) i) (push_in _ (hw i))
    · exact fun i => push_cycle _ (zw i)
    · exact fun i => chainIn_mono (hF i).image_subset (push_in _ (hf i))
    · simp only [v,e,map_add,eb,map_sum,push_boundary,ef,Finsupp.mapDomain_sub,
        Finset.sum_sub_distrib]
      abel
  · have he : k=0 := by omega
    subst k
    exact zero_case n d X hX c hc sc

end OMA.R_wp_hodge_conjecture_R2_H1_R2
