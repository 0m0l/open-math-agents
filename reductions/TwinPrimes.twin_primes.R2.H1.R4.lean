import OMAReductions.R_TwinPrimes_twin_primes_R2
import Mathlib

/-!
# Dyadic estimates for the original Kuhn sum
The first estimate supplies the common analytic inputs. The second covers three
classes of weights in a single prime distribution bound. The third uses this bound
for both the lower count and the marked terms through the cube root. The fourth
treats the remaining marked terms. Abel summation is performed on the original
sets starting at 32. The two complementary filters count every occurrence.
-/
open Filter Finset Real MeasureTheory
open scoped BigOperators Topology Interval

/- The mass of a rectangle counts its two smooth weights in absolute value.
   The frequency set, the coefficients, and all the physical scales are still
   arbitrary at each truncation.  A triangle inequality proves finiteness.
   Uniformity in the truncation is the substantive assertion used below. -/
open scoped Classical FourierTransform ContDiff

namespace InversePhase

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem rowCost (e : ℝ) (k t : ℕ) :
    ∃ n : ℕ, let w:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩
  ∀ (E R C D M L S a:ℝ)(T:Finset ((ℕ×ℕ)×ℤ)),
  let Q:=T.image Prod.fst
  let I:=(Icc (-(⌊16*R^4/E^10⌋₊:ℤ)) (⌊16*R^4/E^10⌋₊:ℤ)).erase 0
  4096≤E→1≤R→E^12≤R^2→16≤C→0<D→0<M→R^4*E^256≤M→R^5*C*E^256≤M^2→
  (R^8)^e≤E→1+log (C^2*R^6)≤E→1≤D→12*C≤D*E^8→18*C^2*R^2≤E^k→R^4≤16*L→L≤R^4→R^2≤4*S→S≤R^2→
  (∀ q:Q,let u:=q.val.1;let s:=q.val.2
   1<u∧0< s∧u.Coprime s∧((u*s:ℕ):ℝ)∈Set.Icc L (2*L)∧(u:ℝ)≤R^2∧(s:ℝ)∈Set.Icc S (2*S)∧
   ((u*s).divisors.card:ℝ)≤E)→(Q.card:ℝ)≤R^4→0≤a→a≤1→
  (∀ i∈I,(i.natAbs.divisors.card:ℝ)≤E)→(∀ y∈T,y.2∈I)→(∑ r∈Icc ⌈C/2⌉₊ ⌊3*C⌋₊,‖(w (r/C):ℂ)‖*∑ j∈Icc 0 ⌈a*r+3*D⌉₊,‖(w ((j-a*r)/D):ℂ)‖)≤(t:ℝ)→
  ∀ g:(ℕ×ℕ)×ℤ→ℂ,
  ‖∑ y∈T,g y*(let u:=y.1.1;let s:=y.1.2
    ∑ r∈Icc ⌈C/2⌉₊ ⌊3*C⌋₊,(w (r/C):ℂ)*∑ j∈Icc 0 ⌈a*r+3*D⌉₊,(w ((j-a*r)/D):ℂ)*
    if (u*j*1).Coprime (r*s) then fourier 1 (((y.2:ℝ)*((u*j*1).gcdA (r*s):ℝ)/((r:ℝ)*s):ℝ):UnitAddCircle) else 0)‖≤
    (n:ℝ)*(D*M/E^86)*sqrt (∑ y∈T,‖g y‖^2)+(∑ y∈T,‖g y‖)*((n:ℝ)*D*E) := by
  refine ⟨t, ?_⟩
  intro w E R C D M L S a T Q I hE hR hER hC hD hM hM₁ hM₂ heR hlog hD₁ hDC hk hL hL₁ hS hS₁ hQ hcard ha ha₁ hi hy hmass g
  have hE₁ : 1 ≤ E := by linarith only [hE]
  have hD₀ : 0 ≤ D := hD.le
  have hE₀ : 0 ≤ E := zero_le_one.trans hE₁
  have hunit : (t:ℝ) ≤ (t:ℝ)*D*E :=
    (le_mul_of_one_le_right (Nat.cast_nonneg t) hD₁).trans
      (le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg t) hD₀) hE₁)
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine le_trans ?_ (hmass.trans hunit)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  split_ifs <;> simp [fourier_apply, Circle.norm_coe]

private theorem raise_cost {V W U D M E s m : ℝ}
    (hV : V ≤ U) (hW : W ≤ U) (hd : 0 < D) (hm : 0 < M) (he : 4096 ≤ E)
    (hs : 0 ≤ s) (ha : 0 ≤ m) :
    V*(D*M/E^86)*s + m*(W*D*E) ≤ U*(D*M/E^86)*s + m*(U*D*E) := by
  have hE : 0 ≤ E := by linarith only [he]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hV (by positivity)) hs)
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hW hd.le) hE) ha)

/- The two original constants may differ. Rounding their maximum upwards
   preserves both the square norm and the absolute mass term. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem uniform_of_estimate (h : let w:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩
  ∀ e>(0:ℝ),∀ k:ℕ,∃ V≥(0:ℝ),∃ W>(0:ℝ),∀ (E R C D M L S a:ℝ)(T:Finset ((ℕ×ℕ)×ℤ)),
  let Q:=T.image Prod.fst
  let I:=(Icc (-(⌊16*R^4/E^10⌋₊:ℤ)) (⌊16*R^4/E^10⌋₊:ℤ)).erase 0
  4096≤E→1≤R→E^12≤R^2→16≤C→0<D→0<M→R^4*E^256≤M→R^5*C*E^256≤M^2→
  (R^8)^e≤E→1+log (C^2*R^6)≤E→1≤D→12*C≤D*E^8→18*C^2*R^2≤E^k→R^4≤16*L→L≤R^4→R^2≤4*S→S≤R^2→
  (∀ q:Q,let u:=q.val.1;let s:=q.val.2
   1<u∧0< s∧u.Coprime s∧((u*s:ℕ):ℝ)∈Set.Icc L (2*L)∧(u:ℝ)≤R^2∧(s:ℝ)∈Set.Icc S (2*S)∧
   ((u*s).divisors.card:ℝ)≤E)→(Q.card:ℝ)≤R^4→0≤a→a≤1→
  (∀ i∈I,(i.natAbs.divisors.card:ℝ)≤E)→(∀ y∈T,y.2∈I)→∀ g:(ℕ×ℕ)×ℤ→ℂ,
  ‖∑ y∈T,g y*(let u:=y.1.1;let s:=y.1.2
    ∑ r∈Icc ⌈C/2⌉₊ ⌊3*C⌋₊,(w (r/C):ℂ)*∑ j∈Icc 0 ⌈a*r+3*D⌉₊,(w ((j-a*r)/D):ℂ)*
    if (u*j*1).Coprime (r*s) then fourier 1 (((y.2:ℝ)*((u*j*1).gcdA (r*s):ℝ)/((r:ℝ)*s):ℝ):UnitAddCircle) else 0)‖≤
    V*(D*M/E^86)*sqrt (∑ y∈T,‖g y‖^2)+(∑ y∈T,‖g y‖)*(W*D*E)) :
    ∀e>(0:ℝ),∀k,∃N:ℕ,∀b,Nat.find (rowCost e k b)≤N := by
  intro e he k
  obtain ⟨V,hV,W,hW,hw⟩ := h e he k
  obtain ⟨N,hN⟩ := exists_nat_ge (max V W)
  refine ⟨N, fun t => Nat.find_min' (rowCost e k t) ?_⟩
  intro w E R C D M L S a T Q I hE hR hER hC hD hM hM₁ hM₂ heR hlog hD₁ hDC hk hL hL₁ hS hS₁ hQ hcard ha ha₁ hi hy _ g
  have hv := hw E R C D M L S a T hE hR hER hC hD hM hM₁ hM₂ heR hlog hD₁ hDC hk hL hL₁ hS hS₁ hQ hcard ha ha₁ hi hy g
  exact hv.trans (raise_cost ((le_max_left _ _).trans hN)
    ((le_max_right _ _).trans hN) hD hM hE (Real.sqrt_nonneg _)
    (Finset.sum_nonneg fun _ _ => norm_nonneg _))

/- Conversely, every actual rectangle has finite mass. The same integer
   majorant works at the ceiling of that mass, independently of the data. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem estimate_of_uniform (h : ∀e>(0:ℝ),∀k,∃N:ℕ,∀b,Nat.find (rowCost e k b)≤N) :
    let w:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩
  ∀ e>(0:ℝ),∀ k:ℕ,∃ V≥(0:ℝ),∃ W>(0:ℝ),∀ (E R C D M L S a:ℝ)(T:Finset ((ℕ×ℕ)×ℤ)),
  let Q:=T.image Prod.fst
  let I:=(Icc (-(⌊16*R^4/E^10⌋₊:ℤ)) (⌊16*R^4/E^10⌋₊:ℤ)).erase 0
  4096≤E→1≤R→E^12≤R^2→16≤C→0<D→0<M→R^4*E^256≤M→R^5*C*E^256≤M^2→
  (R^8)^e≤E→1+log (C^2*R^6)≤E→1≤D→12*C≤D*E^8→18*C^2*R^2≤E^k→R^4≤16*L→L≤R^4→R^2≤4*S→S≤R^2→
  (∀ q:Q,let u:=q.val.1;let s:=q.val.2
   1<u∧0< s∧u.Coprime s∧((u*s:ℕ):ℝ)∈Set.Icc L (2*L)∧(u:ℝ)≤R^2∧(s:ℝ)∈Set.Icc S (2*S)∧
   ((u*s).divisors.card:ℝ)≤E)→(Q.card:ℝ)≤R^4→0≤a→a≤1→
  (∀ i∈I,(i.natAbs.divisors.card:ℝ)≤E)→(∀ y∈T,y.2∈I)→∀ g:(ℕ×ℕ)×ℤ→ℂ,
  ‖∑ y∈T,g y*(let u:=y.1.1;let s:=y.1.2
    ∑ r∈Icc ⌈C/2⌉₊ ⌊3*C⌋₊,(w (r/C):ℂ)*∑ j∈Icc 0 ⌈a*r+3*D⌉₊,(w ((j-a*r)/D):ℂ)*
    if (u*j*1).Coprime (r*s) then fourier 1 (((y.2:ℝ)*((u*j*1).gcdA (r*s):ℝ)/((r:ℝ)*s):ℝ):UnitAddCircle) else 0)‖≤
    V*(D*M/E^86)*sqrt (∑ y∈T,‖g y‖^2)+(∑ y∈T,‖g y‖)*(W*D*E) := by
  intro w e he k
  obtain ⟨N,hN⟩ := h e he k
  refine ⟨(N:ℝ)+1, by positivity, (N:ℝ)+1, by positivity, ?_⟩
  intro E R C D M L S a T Q I hE hR hER hC hD hM hM₁ hM₂ heR hlog hD₁ hDC hk hL hL₁ hS hS₁ hQ hcard ha ha₁ hi hy g
  obtain ⟨t,ht⟩ := exists_nat_ge ((∑ r∈Icc ⌈C/2⌉₊ ⌊3*C⌋₊,‖(w (r/C):ℂ)‖*∑ j∈Icc 0 ⌈a*r+3*D⌉₊,‖(w ((j-a*r)/D):ℂ)‖))
  have hu : (Nat.find (rowCost e k t):ℝ) ≤ (N:ℝ)+1 :=
    (Nat.cast_le.mpr (hN t)).trans (le_add_of_nonneg_right zero_le_one)
  have hv := Nat.find_spec (rowCost e k t) E R C D M L S a T hE hR hER hC hD hM hM₁ hM₂ heR hlog hD₁ hDC hk hL hL₁ hS hS₁ hQ hcard ha ha₁ hi hy ht g
  exact hv.trans (raise_cost hu hu hD hM hE (Real.sqrt_nonneg _)
    (Finset.sum_nonneg fun _ _ => norm_nonneg _))

end InversePhase

/- For the completed orbital integrals, truncate by the sum of the
   absolute matrix entries. The coefficient energy is kept in the estimate.
   This also covers an empty set of moduli or either empty frequency axis. -/
namespace InversePhase

private theorem entrywise_bound {ι : Type} (Q : Finset ι) (I J : ℕ)
    (d : ι → ℕ → ℂ) (G : ι → ℕ → ℕ → ℂ) (b B : ℝ)
    (hB : 0 ≤ B) (hd : ∀ q ∈ Q, ∀ j ∈ range J, ‖d q j‖ ≤ B)
    (hG : (∑ q ∈ Q, ∑ i ∈ range I, ∑ j ∈ range J, ‖G q i j‖) ≤ b) :
    (∑ q ∈ Q, ‖∑ i ∈ range I, ∑ j ∈ range J, d q j * G q i j‖) ≤ b*B := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hG hB)
  simp only [Finset.sum_mul]
  refine Finset.sum_le_sum fun q hq => ?_
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (hd q hq j hj) (norm_nonneg _)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem taylorCost (e : ℝ) (b : ℕ) :
    ∃ n : ℕ, let Qs:=Finset (ℕ×ℕ)
 let k(q:ℕ)(m n:ℤ):=if h:0<q then (letI:NeZero q:=⟨h.ne'⟩;
 ∑ z:ZMod q,ZMod.stdAddChar ((m:ZMod q)*z)*
 (if IsUnit z then ZMod.stdAddChar ((n:ZMod q)*z⁻¹) else 0)) else 0
 let boxes(P N L μ:ℝ)(Q:Qs)(A B:ℤ)(I J:ℕ):=
 1≤P∧P≤L∧1≤N∧N≤L∧P≤(A:ℝ)∧(I:ℝ)≤2*P∧
 (∀ i∈range I,(A:ℝ)+i≤2*P)∧
 (∀ j∈range J,((B+(j:ℤ)).natAbs:ℝ)∈Set.Icc N (2*N))∧
 (∀ q:Q,let (u,s):=q.val
 1<u∧u.Coprime s∧↑(u*s)∈Set.Icc L (2*L)∧((u*s).divisors.card:ℝ)≤μ)
 let z(P L Y:ℝ):ℝ:=max 1 (Y^2*P/L^2)
 let p(e P N L μ Y r A:ℝ):ℝ:=
 (1+log Y)^2*(sqrt (r*P)+sqrt (μ*(L*P)*(L*P)^e*(1+sqrt (N*z P L Y/L))*(1+sqrt (N/L))))*sqrt A
 let m(Q:Qs)(J:ℕ)(d:Q→ℕ→ℂ):ℝ:=∑ q∈Q.attach,∑ j∈range J,‖d q j‖^2
 let g(u s K:ℕ)(j n:ℤ)(F:ℝ→ℝ→ℝ):=
 ∑ c∈(Icc 1 K).filter (fun c=>s∣c∧u.Coprime c),
 let w:ℝ:=c*sqrt u;let N:ℝ:=n.natAbs;let M:ℝ:=j.natAbs
 w⁻¹ • (k c (j*u.gcdA c) n*∫ x in Set.Ioi (0:ℝ),∫ z:ℝ,
 let r:=z^2+(w*x/N)^2
 (N/(x^2*sqrt (N*M))) • ((F x (M*x/N/r):ℂ)*
 Complex.exp ((2*π*(z/w*((-(n:ℝ)/N)*N+(-(j:ℝ)/M)*M/r)):ℝ)*Complex.I)))
 let h(x t:ℝ):ℝ:=smoothTransition (2048*x-1)*smoothTransition (2-x/24)*max (x-t) 0^5/120
 let H(P N Y:ℝ):ℕ:=let l:=(1/4096)/(2*(P+N)*Y);⌊sqrt ((64/Y)/l)/l⌋₊
 ∀ (P N L μ Y:ℝ)(Q:Qs)(A B:ℤ)(I J:ℕ),
 boxes P N L μ Q A B I J→1≤Y→∀ K≥H P N Y,∀ (d:Q→ℕ→ℂ)(t s:ℝ),
 t∈Set.Icc 0 64→s∈Set.Icc 0 64→
 (∑ q∈Q.attach,∑ i∈range I,∑ j∈range J,‖g q.1.1 q.1.2 K (A+i) (B+j) (fun x y=>h (Y*x) t*h (Y*y) s/Y)‖)≤(b:ℝ)→
 (∑ q∈Q.attach,‖∑ i∈range I,∑ j∈range J,d q j*
 g q.1.1 q.1.2 K (A+i) (B+j) (fun x y=>h (Y*x) t*h (Y*y) s/Y)‖)≤
 (n:ℝ)*p e P N L μ Y Q.card (m Q J d) := by
  refine ⟨b, ?_⟩
  intro Qs k boxes z p m g h H P N L μ Y Q A B I J hbox hY K hK d t s ht hs hsum
  have pos : 0 ≤ p e P N L μ Y Q.card (m Q J d) := by
    dsimp only [p]
    positivity
  refine entrywise_bound Q.attach I J d (fun q i j => g q.1.1 q.1.2 K (A+i) (B+j) (fun x y=>h (Y*x) t*h (Y*y) s/Y)) b _ pos ?_ hsum
  intro q hq j hj
  have hsq : ‖d q j‖^2 ≤ m Q J d := by
    refine (Finset.single_le_sum (f:=fun r => ‖d q r‖^2)
      (fun _ _ => sq_nonneg _) hj).trans ?_
    exact Finset.single_le_sum (f:=fun u : Q => ∑ r∈range J, ‖d u r‖^2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hq
  have hcoef : ‖d q j‖ ≤ sqrt (m Q J d) := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq
  have hc : 1 ≤ (Q.card:ℝ) := by
    exact_mod_cast (show 1 ≤ Q.card from Finset.card_pos.mpr ⟨q.val,q.property⟩)
  have hP : 1 ≤ P := hbox.1
  have hroot : 1 ≤ sqrt ((Q.card:ℝ)*P) := by
    simpa only [Real.sqrt_one] using
      Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le hc hP)
  have hlog : 1 ≤ (1+log Y)^2 := by
    have hl := Real.log_nonneg hY
    nlinarith [sq_nonneg (log Y)]
  refine hcoef.trans ?_
  dsimp only [p]
  exact le_mul_of_one_le_left (Real.sqrt_nonneg _)
    (one_le_mul_of_one_le_of_one_le hlog (le_add_of_le_of_nonneg hroot (Real.sqrt_nonneg _)))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem uniform_of_taylor (hT : let Qs:=Finset (ℕ×ℕ)
 let k(q:ℕ)(m n:ℤ):=if h:0<q then (letI:NeZero q:=⟨h.ne'⟩;
 ∑ z:ZMod q,ZMod.stdAddChar ((m:ZMod q)*z)*
 (if IsUnit z then ZMod.stdAddChar ((n:ZMod q)*z⁻¹) else 0)) else 0
 let boxes(P N L μ:ℝ)(Q:Qs)(A B:ℤ)(I J:ℕ):=
 1≤P∧P≤L∧1≤N∧N≤L∧P≤(A:ℝ)∧(I:ℝ)≤2*P∧
 (∀ i∈range I,(A:ℝ)+i≤2*P)∧
 (∀ j∈range J,((B+(j:ℤ)).natAbs:ℝ)∈Set.Icc N (2*N))∧
 (∀ q:Q,let (u,s):=q.val
 1<u∧u.Coprime s∧↑(u*s)∈Set.Icc L (2*L)∧((u*s).divisors.card:ℝ)≤μ)
 let z(P L Y:ℝ):ℝ:=max 1 (Y^2*P/L^2)
 let p(e P N L μ Y r A:ℝ):ℝ:=
 (1+log Y)^2*(sqrt (r*P)+sqrt (μ*(L*P)*(L*P)^e*(1+sqrt (N*z P L Y/L))*(1+sqrt (N/L))))*sqrt A
 let m(Q:Qs)(J:ℕ)(d:Q→ℕ→ℂ):ℝ:=∑ q∈Q.attach,∑ j∈range J,‖d q j‖^2
 let g(u s K:ℕ)(j n:ℤ)(F:ℝ→ℝ→ℝ):=
 ∑ c∈(Icc 1 K).filter (fun c=>s∣c∧u.Coprime c),
 let w:ℝ:=c*sqrt u;let N:ℝ:=n.natAbs;let M:ℝ:=j.natAbs
 w⁻¹ • (k c (j*u.gcdA c) n*∫ x in Set.Ioi (0:ℝ),∫ z:ℝ,
 let r:=z^2+(w*x/N)^2
 (N/(x^2*sqrt (N*M))) • ((F x (M*x/N/r):ℂ)*
 Complex.exp ((2*π*(z/w*((-(n:ℝ)/N)*N+(-(j:ℝ)/M)*M/r)):ℝ)*Complex.I)))
 let h(x t:ℝ):ℝ:=smoothTransition (2048*x-1)*smoothTransition (2-x/24)*max (x-t) 0^5/120
 let H(P N Y:ℝ):ℕ:=let l:=(1/4096)/(2*(P+N)*Y);⌊sqrt ((64/Y)/l)/l⌋₊
 ∀ e>(0:ℝ),
 ∃ V≥(0:ℝ),∀ (P N L μ Y:ℝ)(Q:Qs)(A B:ℤ)(I J:ℕ),
 boxes P N L μ Q A B I J→1≤Y→∀ K≥H P N Y,∀ (d:Q→ℕ→ℂ)(t s:ℝ),
 t∈Set.Icc 0 64→s∈Set.Icc 0 64→
 (∑ q∈Q.attach,‖∑ i∈range I,∑ j∈range J,d q j*
 g q.1.1 q.1.2 K (A+i) (B+j) (fun x y=>h (Y*x) t*h (Y*y) s/Y)‖)≤
 V*p e P N L μ Y Q.card (m Q J d)) :
    ∀e>(0:ℝ),∃N:ℕ,∀b,Nat.find (taylorCost e b)≤N := by
  intro e he
  obtain ⟨V,hV,hv⟩ := hT e he
  obtain ⟨N₀,hN₀⟩ := exists_nat_ge V
  refine ⟨N₀, fun b => Nat.find_min' (taylorCost e b) ?_⟩
  intro Qs k boxes z p m g h H P N L μ Y Q A B I J hbox hY K hK d t s ht hs _
  have hbound := hv P N L μ Y Q A B I J hbox hY K hK d t s ht hs
  have hpos : 0 ≤ p e P N L μ Y Q.card (m Q J d) := by
    dsimp only [p]
    positivity
  exact hbound.trans (mul_le_mul_of_nonneg_right hN₀ hpos)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem taylor_of_uniform (hT : ∀e>(0:ℝ),∃N:ℕ,∀b,Nat.find (taylorCost e b)≤N) :
    let Qs:=Finset (ℕ×ℕ)
 let k(q:ℕ)(m n:ℤ):=if h:0<q then (letI:NeZero q:=⟨h.ne'⟩;
 ∑ z:ZMod q,ZMod.stdAddChar ((m:ZMod q)*z)*
 (if IsUnit z then ZMod.stdAddChar ((n:ZMod q)*z⁻¹) else 0)) else 0
 let boxes(P N L μ:ℝ)(Q:Qs)(A B:ℤ)(I J:ℕ):=
 1≤P∧P≤L∧1≤N∧N≤L∧P≤(A:ℝ)∧(I:ℝ)≤2*P∧
 (∀ i∈range I,(A:ℝ)+i≤2*P)∧
 (∀ j∈range J,((B+(j:ℤ)).natAbs:ℝ)∈Set.Icc N (2*N))∧
 (∀ q:Q,let (u,s):=q.val
 1<u∧u.Coprime s∧↑(u*s)∈Set.Icc L (2*L)∧((u*s).divisors.card:ℝ)≤μ)
 let z(P L Y:ℝ):ℝ:=max 1 (Y^2*P/L^2)
 let p(e P N L μ Y r A:ℝ):ℝ:=
 (1+log Y)^2*(sqrt (r*P)+sqrt (μ*(L*P)*(L*P)^e*(1+sqrt (N*z P L Y/L))*(1+sqrt (N/L))))*sqrt A
 let m(Q:Qs)(J:ℕ)(d:Q→ℕ→ℂ):ℝ:=∑ q∈Q.attach,∑ j∈range J,‖d q j‖^2
 let g(u s K:ℕ)(j n:ℤ)(F:ℝ→ℝ→ℝ):=
 ∑ c∈(Icc 1 K).filter (fun c=>s∣c∧u.Coprime c),
 let w:ℝ:=c*sqrt u;let N:ℝ:=n.natAbs;let M:ℝ:=j.natAbs
 w⁻¹ • (k c (j*u.gcdA c) n*∫ x in Set.Ioi (0:ℝ),∫ z:ℝ,
 let r:=z^2+(w*x/N)^2
 (N/(x^2*sqrt (N*M))) • ((F x (M*x/N/r):ℂ)*
 Complex.exp ((2*π*(z/w*((-(n:ℝ)/N)*N+(-(j:ℝ)/M)*M/r)):ℝ)*Complex.I)))
 let h(x t:ℝ):ℝ:=smoothTransition (2048*x-1)*smoothTransition (2-x/24)*max (x-t) 0^5/120
 let H(P N Y:ℝ):ℕ:=let l:=(1/4096)/(2*(P+N)*Y);⌊sqrt ((64/Y)/l)/l⌋₊
 ∀ e>(0:ℝ),
 ∃ V≥(0:ℝ),∀ (P N L μ Y:ℝ)(Q:Qs)(A B:ℤ)(I J:ℕ),
 boxes P N L μ Q A B I J→1≤Y→∀ K≥H P N Y,∀ (d:Q→ℕ→ℂ)(t s:ℝ),
 t∈Set.Icc 0 64→s∈Set.Icc 0 64→
 (∑ q∈Q.attach,‖∑ i∈range I,∑ j∈range J,d q j*
 g q.1.1 q.1.2 K (A+i) (B+j) (fun x y=>h (Y*x) t*h (Y*y) s/Y)‖)≤
 V*p e P N L μ Y Q.card (m Q J d) := by
  intro Qs k boxes z p m g h H e he
  obtain ⟨N₀,hN₀⟩ := hT e he
  refine ⟨N₀,Nat.cast_nonneg _,?_⟩
  intro P N L μ Y Q A B I J hbox hY K hK d t s ht hs
  obtain ⟨b,hb⟩ := exists_nat_ge (∑ q∈Q.attach,∑ i∈range I,∑ j∈range J,‖g q.1.1 q.1.2 K (A+i) (B+j) (fun x y=>h (Y*x) t*h (Y*y) s/Y)‖)
  have hbound := Nat.find_spec (taylorCost e b) P N L μ Y Q A B I J hbox hY K hK d t s ht hs hb
  have hpos : 0 ≤ p e P N L μ Y Q.card (m Q J d) := by
    dsimp only [p]
    positivity
  exact hbound.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hN₀ b)) hpos)

theorem join_bounds (r : ∀e>(0:ℝ),∀k,∃N:ℕ,∀b,Nat.find (rowCost e k b)≤N) (s : ∀e>(0:ℝ),∃N:ℕ,∀b,Nat.find (taylorCost e b)≤N) : ∀e>(0:ℝ),∀k,∃N:ℕ,∀b,Nat.find (rowCost e k b)+Nat.find (taylorCost e b)≤N := by
  intro e he k
  obtain ⟨C,hC⟩ := r e he k
  obtain ⟨D,hD⟩ := s e he
  exact ⟨C+D,fun b => Nat.add_le_add (hC b) (hD b)⟩

theorem row_part (h : ∀e>(0:ℝ),∀k,∃N:ℕ,∀b,Nat.find (rowCost e k b)+Nat.find (taylorCost e b)≤N) : ∀e>(0:ℝ),∀k,∃N:ℕ,∀b,Nat.find (rowCost e k b)≤N := by
  intro e he k
  obtain ⟨C,hC⟩ := h e he k
  exact ⟨C,fun b => (Nat.le_add_right _ _).trans (hC b)⟩

theorem taylor_part (h : ∀e>(0:ℝ),∀k,∃N:ℕ,∀b,Nat.find (rowCost e k b)+Nat.find (taylorCost e b)≤N) : ∀e>(0:ℝ),∃N:ℕ,∀b,Nat.find (taylorCost e b)≤N := by
  intro e he
  obtain ⟨C,hC⟩ := h e he 0
  exact ⟨C,fun b => (Nat.le_add_left _ _).trans (hC b)⟩

end InversePhase

open scoped Classical
open InversePhase renaming rowCost → ρ, taylorCost → σ
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4

set_option maxHeartbeats 3500000 in
private theorem finite_on_support (h : let P(S:BoundingSieve):=S.prodPrimes.primeFactors
   let V S s:=∏ p∈(P S).filter (fun p:ℕ=>(p:ℝ)<s), (1-S.nu p)
   let dim S K:=∀ x y:ℝ,2≤x→x≤y→
     (∏ p∈(P S).filter (fun p:ℕ=>x≤(p:ℝ)∧(p:ℝ)<y),(1-S.nu p)⁻¹)≤log y/log x*(1+K/log x)
   let L:ℕ→ℝ→ℝ:=Nat.rec (fun _=>0) (fun n f s=>
     if n=0 then s⁻¹*(3-min s 3) else s⁻¹*∫ t in
       min (max s (2+(((n+1)%2:ℕ):ℝ))) (2+((n+1:ℕ):ℝ))..(2+((n+1:ℕ):ℝ)), f (t-1))
   let J N s:=∑ n∈Icc 1 N, if n%2=N%2 then L n s else 0
   let R(b:Bool) S D:=∑ t∈(P S).powerset,
     (if ((t.prod id:ℕ):ℝ)<D∧(∀ p∈t,let U:=t.filter (p≤·);
         U.card%2=(if b then 1 else 0)→((U.prod id:ℕ):ℝ)*(p:ℝ)^2<D)
       then (-1:ℝ)^t.card else 0)*∏ p∈t,S.nu p
   ∃ C>0,∀ S K,2≤K→dim S K→∀ D z:ℝ,1<D→1<z→z≤D→(∀ p∈P S,(p:ℝ)<z)→
     let r:=(⌈D⌉₊:ℝ)
     let s:=log r/log z
     2≤ s→s^13≤log r→exp 1≤log r→∀ b,
     let N:=2*(P S).card+(if b then 1 else 2)
     let E:=exp (sqrt K)*(log r)^(-(1/3:ℝ))
     |R b S D-V S z|≤V S z*min (J N s+C*exp (-s)*E) (C*exp (-s)*(1+E))) :
    (let L:ℕ→ℝ→ℝ:=Nat.rec (fun _=>0) (fun n f s=>
  let y:ℝ:=2+((n+1:ℕ):ℝ)
  if n=0 then s⁻¹*(3-min s 3) else s⁻¹*∫ t in
  min (max s (2+(((n+1)%2:ℕ):ℝ))) y..y,f (t-1))
  ∃ C>0,∀ S:BoundingSieve,
  let P:=S.prodPrimes.primeFactors
  ∀ K:ℝ,2≤K→(∀ x y:ℝ,2≤x→x≤y→
  (∏ p∈P.filter (fun p:ℕ=>x≤(p:ℝ)∧(p:ℝ)<y),(1-S.nu p)⁻¹)≤log y/log x*(1+K/log x))→
  ∀ D z:ℝ,1<D→1<z→z≤D→(∀ p∈P,(p:ℝ)<z)→
  let u:=log (⌈D⌉₊:ℝ)
  let s:=u/log z
  2≤ s→s^13≤u→exp 1≤u→∀ b:Bool,
  let V:=∏ p∈P,(1-S.nu p)
  let N:=2*P.card+(if b then 1 else 2)
  let E:=exp (sqrt K)*u^(-(1/3:ℝ))
  |(∑ t∈P.powerset,(if ((t.prod id:ℕ):ℝ)<D∧(∀ p∈t,let U:=t.filter (p≤·);
   U.card%2=(if b then 1 else 0)→((U.prod id:ℕ):ℝ)*(p:ℝ)^2<D)
    then (-1:ℝ)^t.card else 0)*∏ p∈t,S.nu p)-V|≤
  V*min ((∑ i∈Icc 1 N,if i%2=N%2 then L i s else 0)+C*exp (-s)*E) (C*exp (-s)*(1+E))) := by
  obtain ⟨C,hC,he⟩ := h
  refine ⟨C,hC,?_⟩
  intro S P K hk hd D z hD hz hdz hP u s hs hr hx b
  have ht := he S K hk hd D z hD hz hdz hP hs hr hx b
  dsimp only at ht ⊢
  rw [Finset.filter_eq_self.mpr hP] at ht
  exact ht

set_option maxHeartbeats 3500000 in
private theorem two_counts (h : ∀ᶠ x:ℝ in atTop,
  let P:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter fun p=>32≤p∧p.Prime∧∀ q∈(p+2).primeFactorsList,p<q^10
  let V:ℝ:=(∏' p:ℕ,if p.Prime∧2<p then 1-1/((p:ℝ)-1)^2 else 1)*x/(50000*(log x)^2)
  561245*V≤P.card∧(∑ p∈P,((((p+2).primeFactorsList.filter fun q=>decide (q^5≤p^2)).filter fun q=>decide (q^3≤p)).length:ℝ))≤722773*V) :
    (let C:=∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1
  ∀ᶠ x:ℝ in atTop,
    20*C*(561245/1000000)*(x/(log x)^2)≤
      ∑ p∈Ioc ⌊x⌋₊ ⌊2*x⌋₊,if 32≤p∧p.Prime∧∀ q∈(p+2).primeFactorsList,p<q^10 then (1:ℝ) else 0) ∧ (let C:=∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1
  ∀ᶠ x:ℝ in atTop,
    (∑ p∈Ioc ⌊x⌋₊ ⌊2*x⌋₊,(if 32≤p∧p.Prime∧∀ q∈(p+2).primeFactorsList,p<q^10 then (1:ℝ) else 0)*
      (((p+2).primeFactorsList.filter (fun q=>decide (q^5≤p^2))).filter (fun q=> decide (q^3≤p))).length)≤
    20*C*(722773/1000000)*(x/(log x)^2)) := by
  constructor
  · filter_upwards [h] with x he
    dsimp only at he ⊢
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine le_trans ?_ he.1
    exact le_of_eq (by ring)
  · filter_upwards [h] with x he
    dsimp only at he ⊢
    simp only [ite_mul,one_mul,zero_mul,← Finset.sum_filter]
    exact he.2.trans_eq (by ring)

def H1 : Prop :=
  ((let Λ:=ArithmeticFunction.vonMangoldt
   (∃ a>(0:ℝ),∀ A>(0:ℝ),∃ C>(0:ℝ),∀ {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q),
    χ≠1→∀ {x:ℕ},2≤x→(q:ℝ)≤(log x)^A→
    ‖∑ n∈Icc 1 x,(Λ n:ℂ)*χ (n:ZMod q)‖≤C*((x:ℝ)*exp (-(a*sqrt (log x)))))∧
   (∀ t:ℝ,t<1/2→∀ A:ℝ,1≤A→∃ C>(0:ℝ),∀ {X:ℝ},3≤X→
    (∑ q∈Icc 1 ⌊X^t⌋₊,⨆ a:(ZMod q)ˣ,⨆ y:Fin (⌊X⌋₊+1),
      |(∑ n∈Icc 1 y.val,if (a:ZMod q)=n then Λ n else 0)-
        (∑ n∈Icc 1 y.val,Λ n)/(q.totient:ℝ)|)≤C*(X/(log X)^A))∧
   (∃ M K:ℝ,0<K∧∀ n:ℕ,2≤n→
    let P:=(Ioc 0 n).filter Nat.Prime
    |(∑ p∈P,(1:ℝ)/p)-(log (log n)+M)|≤K/log n∧
    ∃ E:ℝ,|E|≤K/log n∧(∏ p∈P,(1-(1:ℝ)/p))=exp (-eulerMascheroniConstant)*exp E/log n)∧
   let P(S:BoundingSieve):=S.prodPrimes.primeFactors
   let V S s:=∏ p∈(P S).filter (fun p:ℕ=>(p:ℝ)<s), (1-S.nu p)
   let dim S K:=∀ x y:ℝ,2≤x→x≤y→
     (∏ p∈(P S).filter (fun p:ℕ=>x≤(p:ℝ)∧(p:ℝ)<y),(1-S.nu p)⁻¹)≤log y/log x*(1+K/log x)
   let L:ℕ→ℝ→ℝ:=Nat.rec (fun _=>0) (fun n f s=>
     if n=0 then s⁻¹*(3-min s 3) else s⁻¹*∫ t in
       min (max s (2+(((n+1)%2:ℕ):ℝ))) (2+((n+1:ℕ):ℝ))..(2+((n+1:ℕ):ℝ)), f (t-1))
   let J N s:=∑ n∈Icc 1 N, if n%2=N%2 then L n s else 0
   let R(b:Bool) S D:=∑ t∈(P S).powerset,
     (if ((t.prod id:ℕ):ℝ)<D∧(∀ p∈t,let U:=t.filter (p≤·);
         U.card%2=(if b then 1 else 0)→((U.prod id:ℕ):ℝ)*(p:ℝ)^2<D)
       then (-1:ℝ)^t.card else 0)*∏ p∈t,S.nu p
   ∃ C>0,∀ S K,2≤K→dim S K→∀ D z:ℝ,1<D→1<z→z≤D→(∀ p∈P S,(p:ℝ)<z)→
     let r:=(⌈D⌉₊:ℝ)
     let s:=log r/log z
     2≤ s→s^13≤log r→exp 1≤log r→∀ b,
     let N:=2*(P S).card+(if b then 1 else 2)
     let E:=exp (sqrt K)*(log r)^(-(1/3:ℝ))
     |R b S D-V S z|≤V S z*min (J N s+C*exp (-s)*E) (C*exp (-s)*(1+E))) ∧
  ((66015/100000:ℝ) ≤ ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1)) ∧
  (∀e>(0:ℝ),∀k,∃N,∀b,Nat.find (ρ e k b)+Nat.find (σ e b)≤N)

def H2 : Prop :=
  (∀e>(0:ℝ),∀k,∃N,∀b,Nat.find (ρ e k b)≤N)→
  (∀ t : ℝ, t < 1/2 → ∀ A : ℝ, 1 ≤ A → ∃ C > (0:ℝ), ∀ {X : ℝ}, 3 ≤ X →
    (∑ q ∈ Icc 1 ⌊X^t⌋₊, ⨆ a : (ZMod q)ˣ, ⨆ y : Fin (⌊X⌋₊+1),
      |(∑ n ∈ Icc 1 y.val, if (a:ZMod q)=(n:ZMod q) then ArithmeticFunction.vonMangoldt n else 0) -
        (∑ n ∈ Icc 1 y.val, ArithmeticFunction.vonMangoldt n)/(q.totient:ℝ)|) ≤
      C*(X/(log X)^A)) →
  (∃ M K:ℝ,0<K∧∀ n:ℕ,2≤n→
    let P:=(Ioc 0 n).filter Nat.Prime
    |(∑ p∈P,(1:ℝ)/p)-(log (log n)+M)|≤K/log n∧
    ∃ E:ℝ,|E|≤K/log n∧(∏ p∈P,(1-(1:ℝ)/p))=exp (-eulerMascheroniConstant)*exp E/log n) →
  (∀ t<(1/2:ℝ),∀ A≥(1:ℝ),∃ c>(0:ℝ),∀ x≥(3:ℝ),
   (∑ q∈Icc 1 ⌊x^t⌋₊,⨆ a:(ZMod q)ˣ,
     |({p:ℕ|p.Prime∧(p:ZMod q)=a∧p≤x}.ncard:ℝ)-(Nat.primeCounting ⌊x⌋₊:ℝ)/q.totient|)≤c*x/(log x)^A) ∧
  (let A:=ArithmeticFunction ℝ
  let B(w:A):=∀ n,|w n|≤1
  let e:ℝ:=1/1000000
  ∀ t:ℝ,t≤8/13→∀ η>(0:ℝ),∀ r>(0:ℝ),∀ᶠ x:ℝ in atTop,
  let V(f:A)(a:ℝ):=B f∧∀ n,f n≠0→(n:ℝ)≤x^a
  ∀ w:A,B w→
  (t=499999/1000000∨(t=4/7-1/50000∧V w t∧∀ a d:ℝ,1/3-e≤a→a≤1/2+e→0≤d→d≤e→
  ∃ f g,V f (a-d)∧V g (t-a+d+1/2000000000)∧
  (∀ n,g n≠0→∀ p∈n.primeFactors,x^η≤(p:ℝ))∧w=f*g)∨
  (1/2≤t∧∀ a d:ℝ,0<d→d≤e→d≤a→a≤1/3+e→∃ m:ℝ,
  let l:=a-d
  let v:=t-m-l
  let u:=t+d
  1/9≤ m∧m≤2/7∧0≤v∧t-m≤4/9∧2*u-m≤1-1/30000∧2*u+3*m≤2-1/30000∧
  23*u+8*m≤16-1/2500∧23*u+16*m≤18-1/2500∧∃ f g h,V f l∧V g m∧V h v∧w=f*g*h))→
  let P:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime
  |∑ d∈(Icc 1 ⌊x^t⌋₊).filter (fun d=>d.Coprime 2),
  w d*((∑ p∈P,if (p+2)%d=0 then (1:ℝ) else 0)-P.card/(d.totient:ℝ))|≤r*(x/(log x)^2))

def H3 : Prop :=
  (∀e>(0:ℝ),∀k,∃N,∀b,Nat.find (ρ e k b)≤N)→
  (let L:ℕ→ℝ→ℝ:=Nat.rec (fun _=>0) (fun n f s=>let y:ℝ:=2+((n+1:ℕ):ℝ)
 if n=0 then s⁻¹*(3-min s 3) else s⁻¹*∫ t in
 min (max s (2+(((n+1)%2:ℕ):ℝ))) y..y,f (t-1))
 ∃C>0,∀S:BoundingSieve,let P:=S.prodPrimes.primeFactors
 ∀K:ℝ,2≤K→(∀x y:ℝ,2≤x→x≤y→(∏p∈P.filter (fun p:ℕ=>x≤(p:ℝ)∧(p:ℝ)<y),(1-S.nu p)⁻¹)≤log y/log x*(1+K/log x))→∀D z:ℝ,1<D→1<z→z≤D→(∀p∈P,(p:ℝ)<z)→let u:=log (⌈D⌉₊:ℝ);let s:=u/log z
 2≤ s→s^13≤u→exp 1≤u→∀b:Bool,let V:=∏p∈P,(1-S.nu p);let N:=2*P.card+(if b then 1 else 2);let E:=exp (sqrt K)*u^(-(1/3:ℝ))
 |(∑t∈P.powerset,(if ((t.prod id:ℕ):ℝ)<D∧(∀p∈t,let U:=t.filter (p≤·);
 U.card%2=(if b then 1 else 0)→((U.prod id:ℕ):ℝ)*(p:ℝ)^2<D)
 then (-1:ℝ)^t.card else 0)*∏p∈t,S.nu p)-V|≤
 V*min ((∑i∈Icc 1 N,if i%2=N%2 then L i s else 0)+C*exp (-s)*E) (C*exp (-s)*(1+E)))→(∀t<(1/2:ℝ),∀A≥(1:ℝ),∃c>(0:ℝ),∀x≥(3:ℝ),(∑q∈Icc 1 ⌊x^t⌋₊,⨆a:(ZMod q)ˣ,|({p:ℕ|p.Prime∧(p:ZMod q)=a∧p≤x}.ncard:ℝ)-(Nat.primeCounting ⌊x⌋₊:ℝ)/q.totient|)≤c*x/(log x)^A)→(let A:=ArithmeticFunction ℝ;let B(w:A):=∀n,|w n|≤1;let e:ℝ:=1/1000000
 ∀t:ℝ,t≤8/13→∀η>(0:ℝ),∀r>(0:ℝ),∀ᶠ x:ℝ in atTop,let V(f:A)(a:ℝ):=B f∧∀n,f n≠0→(n:ℝ)≤x^a
 ∀w:A,B w→(t=499999/1000000∨(t=4/7-1/50000∧V w t∧∀a d:ℝ,1/3-e≤a→a≤1/2+e→0≤d→d≤e→∃f g,V f (a-d)∧V g (t-a+d+1/2000000000)∧(∀n,g n≠0→∀p∈n.primeFactors,x^η≤(p:ℝ))∧w=f*g)∨
 (1/2≤t∧∀a d:ℝ,0<d→d≤e→d≤a→a≤1/3+e→∃m:ℝ,let l:=a-d;let v:=t-m-l;let u:=t+d
 1/9≤ m∧m≤2/7∧0≤v∧t-m≤4/9∧2*u-m≤1-1/30000∧2*u+3*m≤2-1/30000∧23*u+8*m≤16-1/2500∧23*u+16*m≤18-1/2500∧∃f g h,V f l∧V g m∧V h v∧w=f*g*h))→let P:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime
 |∑d∈(Icc 1 ⌊x^t⌋₊).filter (fun d=>d.Coprime 2),w d*((∑p∈P,if (p+2)%d=0 then (1:ℝ) else 0)-P.card/(d.totient:ℝ))|≤r*(x/(log x)^2))→∀ᶠ x:ℝ in atTop,let P:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter fun p=>32≤p∧p.Prime∧∀q∈(p+2).primeFactorsList,p<q^10;let V:ℝ:=(∏' p:ℕ,if p.Prime∧2<p then 1-1/((p:ℝ)-1)^2 else 1)*x/(50000*(log x)^2)
 561245*V≤P.card∧(∑p∈P,((((p+2).primeFactorsList.filter fun q=>decide (q^5≤p^2)).filter fun q=>decide (q^3≤p)).length:ℝ))≤722773*V

def H4 : Prop :=
  (∀e>(0:ℝ),∀k,∃N,∀b,Nat.find (ρ e k b)+Nat.find (σ e b)≤N)→
  (let Λ:=ArithmeticFunction.vonMangoldt
 (∃a>(0:ℝ),∀A>(0:ℝ),∃C>(0:ℝ),∀{q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q),
 χ≠1→∀{x:ℕ},2≤x→(q:ℝ)≤(log x)^A→
 ‖∑n∈Icc 1 x,(Λ n:ℂ)*χ (n:ZMod q)‖≤C*((x:ℝ)*exp (-(a*sqrt (log x)))))∧
 (∀t:ℝ,t<1/2→∀A:ℝ,1≤A→∃C>(0:ℝ),∀{X:ℝ},3≤X→
 (∑q∈Icc 1 ⌊X^t⌋₊,⨆a:(ZMod q)ˣ,⨆y:Fin (⌊X⌋₊+1),
 |(∑n∈Icc 1 y.val,if (a:ZMod q)=n then Λ n else 0)-
 (∑n∈Icc 1 y.val,Λ n)/(q.totient:ℝ)|)≤C*(X/(log X)^A))∧
 (∃M K:ℝ,0<K∧∀n:ℕ,2≤n→
 let P:=(Ioc 0 n).filter Nat.Prime
 |(∑p∈P,(1:ℝ)/p)-(log (log n)+M)|≤K/log n∧
 ∃E:ℝ,|E|≤K/log n∧(∏p∈P,(1-(1:ℝ)/p))=exp (-eulerMascheroniConstant)*exp E/log n)∧
 let P(S:BoundingSieve):=S.prodPrimes.primeFactors
 let V S s:=∏p∈(P S).filter (fun p:ℕ=>(p:ℝ)<s),(1-S.nu p)
 let dim S K:=∀x y:ℝ,2≤x→x≤y→
 (∏p∈(P S).filter (fun p:ℕ=>x≤(p:ℝ)∧(p:ℝ)<y),(1-S.nu p)⁻¹)≤log y/log x*(1+K/log x)
 let L:ℕ→ℝ→ℝ:=Nat.rec (fun _=>0) (fun n f s=>
 if n=0 then s⁻¹*(3-min s 3) else s⁻¹*∫ t in
 min (max s (2+(((n+1)%2:ℕ):ℝ))) (2+((n+1:ℕ):ℝ))..(2+((n+1:ℕ):ℝ)),f (t-1))
 let J N s:=∑n∈Icc 1 N,if n%2=N%2 then L n s else 0
 let R(b:Bool) S D:=∑t∈(P S).powerset,
 (if ((t.prod id:ℕ):ℝ)<D∧(∀p∈t,let U:=t.filter (p≤·);
 U.card%2=(if b then 1 else 0)→((U.prod id:ℕ):ℝ)*(p:ℝ)^2<D)
 then (-1:ℝ)^t.card else 0)*∏p∈t,S.nu p
 ∃C>0,∀S K,2≤K→dim S K→∀D z:ℝ,1<D→1<z→z≤D→(∀p∈P S,(p:ℝ)<z)→
 let r:=(⌈D⌉₊:ℝ)
 let s:=log r/log z
 2≤ s→s^13≤log r→exp 1≤log r→∀b,
 let N:=2*(P S).card+(if b then 1 else 2)
 let E:=exp (sqrt K)*(log r)^(-(1/3:ℝ))
 |R b S D-V S z|≤V S z*min (J N s+C*exp (-s)*E) (C*exp (-s)*(1+E)))→
 let C:=∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1
 ∀ᶠ x:ℝ in atTop,
 (∑p∈Ioc ⌊x⌋₊ ⌊2*x⌋₊,(if 32≤p∧p.Prime∧∀q∈(p+2).primeFactorsList,p<q^10 then (1:ℝ) else 0)*
 (((p+2).primeFactorsList.filter (fun q=>decide (q^5≤p^2))).filter (fun q=> !(decide (q^3≤p)))).length)≤
 20*C*(202790/1000000)*(x/(log x)^2)

section
set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_TwinPrimes_twin_primes_R2.H1 := by
  classical
  intro common source shells tail
  obtain ⟨⟨distribution,hEuler⟩,hJoint⟩ := common
  have hRows := InversePhase.row_part hJoint
  specialize source hRows
  specialize shells hRows
  specialize tail hJoint
  obtain ⟨hp,hb⟩ := source distribution.2.1 distribution.2.2.1
  obtain ⟨hR,hBefore⟩ := two_counts (shells (finite_on_support distribution.2.2.2) hp hb)
  have hAfter := tail distribution
  let roughPrimes (X : ℕ) : Finset ℕ :=
    (Icc 32 X).filter (fun p => p.Prime ∧ ∀ q ∈ (p + 2).primeFactorsList, p < q ^ 10)

  let primeWeight (p : ℕ) : ℝ := log (p : ℝ) / p

  let marked (p : ℕ) : List ℕ :=
    (p+2).primeFactorsList.filter (fun q => decide (q^5 ≤ p^2))

  let roughMass (X : ℕ) : ℝ :=
    ∑ p ∈ roughPrimes X, primeWeight p

  let markedMass (select : ℕ → ℕ → Bool) (X : ℕ) : ℝ :=
    ∑ p ∈ roughPrimes X, primeWeight p * ((marked p).filter (select p)).length

  let kuhnMass (X : ℕ) : ℝ :=
    ∑ p ∈ roughPrimes X, primeWeight p *
      ((1/2 : ℝ) * (1 - (1/2 : ℝ) * ((marked p).length : ℝ)))

  /- Exact splitting at any chosen factor cutoff, including repeated factors. -/
  have split_mass (select : ℕ → ℕ → Bool) (X : ℕ) :
      kuhnMass X = roughMass X / 2 -
        (markedMass select X + markedMass (fun p q => !(select p q)) X) / 4 := by
    unfold kuhnMass roughMass markedMass
    simp only [div_eq_mul_inv, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    have hlen : ((marked p).length : ℝ) =
        (((marked p).filter (select p)).length : ℝ) +
          (((marked p).filter (fun q => !(select p q))).length : ℝ) := by
      exact_mod_cast List.length_eq_length_filter_add (l := marked p) (select p)
    rw [hlen]
    ring

  let throughCubeRoot (p q : ℕ) : Bool := decide (q ^ 3 ≤ p)

  let countScale (x : ℝ) : ℝ := x / (log x)^2

  let prefixCount (coeff : ℕ → ℝ) (x : ℝ) : ℝ :=
    ∑ n ∈ Icc 0 ⌊x⌋₊, coeff n

  let shell (coeff : ℕ → ℝ) (x : ℝ) : ℝ :=
    ∑ n ∈ Ioc ⌊x⌋₊ ⌊2*x⌋₊, coeff n

  have prefix_nonneg {coeff : ℕ → ℝ} (hn : ∀ n, 0 ≤ coeff n) (x : ℝ) :
      0 ≤ prefixCount coeff x :=
    sum_nonneg fun n _ => hn n

  have prefix_mono {coeff : ℕ → ℝ} (hn : ∀ n, 0 ≤ coeff n) :
      Monotone (prefixCount coeff) := by
    intro x y h
    exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.floor_mono h))
      fun n _ _ => hn n

  have sum_Icc_zero_add_sum_Ioc (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
      (∑ n ∈ Icc 0 a, f n) + (∑ n ∈ Ioc a b, f n) = ∑ n ∈ Icc 0 b, f n := by
    have hd : Disjoint (Icc 0 a) (Ioc a b) := by
      rw [disjoint_left]
      intro n h₁ h₂
      exact ((mem_Ioc.mp h₂).1.not_ge) (mem_Icc.mp h₁).2
    rw [← sum_union hd]
    refine sum_congr ?_ fun _ _ => rfl
    ext n
    simp only [mem_union, mem_Icc, mem_Ioc, Nat.zero_le, true_and]
    omega

  have mem_shell_interval {x : ℝ} {n : ℕ} (hx : 0 ≤ x) :
      n ∈ Ioc ⌊x⌋₊ ⌊2*x⌋₊ ↔ x < (n : ℝ) ∧ (n : ℝ) ≤ 2*x := by
    rw [mem_Ioc, Nat.floor_lt hx, Nat.le_floor_iff (by linarith)]

  have prefix_double_sub {coeff : ℕ → ℝ} {x : ℝ} (hx : 0 ≤ x) :
      prefixCount coeff (2*x) - prefixCount coeff x = shell coeff x := by
    have hf : ⌊x⌋₊ ≤ ⌊2*x⌋₊ := Nat.floor_mono (by linarith)
    unfold prefixCount shell
    rw [← sum_Icc_zero_add_sum_Ioc coeff hf]
    ring

  have tendsto_countScale : Tendsto countScale atTop atTop := by
    apply tendsto_atTop.2
    intro C
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      tendsto_log_atTop.eventually_ge_atTop (6*C)] with x hx hC
    have hpos : 0 < log x := log_pos hx
    have hexp := pow_div_factorial_le_exp (log x) hpos.le 3
    rw [exp_log (lt_trans zero_lt_one hx)] at hexp
    norm_num [Nat.factorial] at hexp
    have hle : log x / 6 ≤ countScale x := by
      unfold countScale
      rw [le_div_iff₀ (sq_pos_of_pos hpos)]
      calc
        log x / 6 * log x ^ 2 = log x ^ 3 / 6 := by ring
        _ ≤ x := hexp
    exact (by linarith : C ≤ log x / 6).trans hle

  let doubleRatio (x : ℝ) : ℝ := 2 * (log x / log (2*x))^2 - 1

  have tendsto_doubleRatio : Tendsto doubleRatio atTop (𝓝 1) := by
    have hzero : Tendsto (fun x : ℝ => log 2 / log x) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := log 2)).mul (tendsto_inv_atTop_zero.comp tendsto_log_atTop)
    have hquot : Tendsto (fun x : ℝ => 1 / (1 + log 2 / log x)) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).div
        ((tendsto_const_nhds (x := (1 : ℝ))).add hzero) (by norm_num)
      change Tendsto (fun x : ℝ => 1 / (1 + log 2 / log x)) atTop (𝓝 (1 / (1 + 0))) at h
      simpa only [add_zero, div_one] using h
    have hl : Tendsto (fun x : ℝ => 2 * (1 / (1 + log 2 / log x))^2 - 1) atTop (𝓝 1) := by
      have h := ((tendsto_const_nhds (x := (2 : ℝ))).mul (hquot.pow 2)).sub
        (tendsto_const_nhds (x := (1 : ℝ)))
      norm_num at h
      simpa using h
    refine hl.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hlog : 0 < log x := log_pos hx
    have hsum : 0 < log 2 + log x := add_pos (log_pos (by norm_num)) hlog
    have h : (1 : ℝ) / (1 + log 2 / log x) = log x / (log 2 + log x) := by
      field_simp
      <;> ring
    dsimp only [doubleRatio]
    rw [log_mul (by norm_num) (ne_of_gt (by linarith : 0 < x)), h]

  have countScale_double_sub {x : ℝ} (hx : 1 < x) :
      countScale (2*x) - countScale x = doubleRatio x * countScale x := by
    have hlog : 0 < log x := log_pos hx
    have hlog2 : 0 < log (2*x) := log_pos (by linarith)
    unfold countScale doubleRatio
    field_simp

  have eventually_bound_of_doubling {D : ℝ → ℝ} {R K : ℝ}
      (hR : 0 < R) (hd : ∀ y ≥ R, D (2*y) ≤ D y)
      (hb : ∀ y ∈ Set.Icc R (2*R), D y ≤ K) :
      ∀ᶠ x in atTop, D x ≤ K := by
    refine eventually_atTop.2 ⟨R, fun x hx => ?_⟩
    have hpow : Tendsto (fun n : ℕ => (2 : ℝ)^n * (2*R)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const
        (by linarith)
    have he : ∃ n : ℕ, x ≤ (2 : ℝ)^n * (2*R) := (hpow.eventually_ge_atTop x).exists
    let n := Nat.find he
    let y := x / (2 : ℝ)^n
    have hp : (0 : ℝ) < 2^n := pow_pos (by norm_num) _
    have htop : y ≤ 2*R := (div_le_iff₀ hp).2 (by simpa [n, mul_comm] using Nat.find_spec he)
    have hlo : R ≤ y := by
      refine (le_div_iff₀ hp).2 ?_
      cases hn : n with
      | zero => simpa [hn] using hx
      | succ k =>
        by_contra! hh
        have hsmall : x ≤ (2 : ℝ)^k * (2*R) := by
          calc
            x ≤ R * (2 : ℝ)^(k+1) := hh.le
            _ = (2 : ℝ)^k * (2*R) := by rw [pow_succ]; ring
        have hk : n ≤ k := Nat.find_min' he hsmall
        omega
    have hDn (k : ℕ) : D ((2 : ℝ)^k * y) ≤ D y := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hky : R ≤ (2 : ℝ)^k * y := hlo.trans <| by
          calc
            y = 1*y := by simp
            _ ≤ (2 : ℝ)^k*y :=
              mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num)) (hR.le.trans hlo)
        have hEq : (2 : ℝ)^(k+1)*y = 2*(2^k*y) := by rw [pow_succ]; ring
        rw [hEq]
        exact (hd _ hky).trans ih
    have hxy : (2 : ℝ)^n * y = x := by
      dsimp [y]
      field_simp
    exact hxy ▸ (hDn n).trans (hb y ⟨hlo, htop⟩)

  have eventually_prefix_upper {coeff : ℕ → ℝ} {a b : ℝ}
      (hn : ∀ n, 0 ≤ coeff n) (ha : 0 ≤ a) (hab : a < b)
      (hs : ∀ᶠ x in atTop, shell coeff x ≤ a * countScale x) :
      ∀ᶠ x in atTop, prefixCount coeff x ≤ b * countScale x := by
    let c := (a+b)/2
    let D := fun x => prefixCount coeff x - c * countScale x
    have hc : 0 < c := by dsimp [c]; linarith
    have hac : a < c := by dsimp [c]; linarith
    have hcb : c < b := by dsimp [c]; linarith
    have hr := tendsto_doubleRatio.eventually_const_lt ((div_lt_iff₀ hc).2 (by simpa using hac))
    have hd : ∀ᶠ x in atTop, D (2*x) ≤ D x := by
      filter_upwards [hs, hr, eventually_gt_atTop (1 : ℝ)] with x hx hrat hpos
      have hsc : 0 ≤ countScale x := div_nonneg (by linarith) (sq_nonneg _)
      have hs' : prefixCount coeff (2*x) - prefixCount coeff x ≤ c * (countScale (2*x) - countScale x) := by
        rw [prefix_double_sub (by linarith), countScale_double_sub hpos]
        calc
          _ ≤ a * countScale x := hx
          _ ≤ (c * doubleRatio x) * countScale x :=
            mul_le_mul_of_nonneg_right (by linarith [(div_lt_iff₀ hc).1 hrat]) hsc
          _ = _ := by ring
      dsimp [D]
      linarith
    obtain ⟨R, hR⟩ := eventually_atTop.1 hd
    let T := max R 2
    have hT : 0 < T := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hD : ∀ᶠ x in atTop, D x ≤ prefixCount coeff (2*T) :=
      eventually_bound_of_doubling hT (fun y hy => hR y ((le_max_left _ _).trans hy))
        (fun y hy => by
          dsimp [D]
          have hsc : 0 ≤ countScale y := div_nonneg (hT.le.trans hy.1) (sq_nonneg _)
          exact (sub_le_self _ (mul_nonneg hc.le hsc)).trans (prefix_mono hn hy.2))
    filter_upwards [hD, tendsto_countScale.eventually_ge_atTop (prefixCount coeff (2*T) / (b-c))]
      with x hx hsc
    have hgap := (div_le_iff₀ (sub_pos.mpr hcb)).1 hsc
    dsimp [D] at hx
    linarith

  have eventually_prefix_lower {coeff : ℕ → ℝ} {a b : ℝ}
      (hn : ∀ n, 0 ≤ coeff n) (hb : 0 ≤ b) (hba : b < a)
      (hs : ∀ᶠ x in atTop, a * countScale x ≤ shell coeff x) :
      ∀ᶠ x in atTop, b * countScale x ≤ prefixCount coeff x := by
    let c := (a+b)/2
    let D := fun x => c * countScale x - prefixCount coeff x
    have hc : 0 < c := by dsimp [c]; linarith
    have hca : c < a := by dsimp [c]; linarith
    have hbc : b < c := by dsimp [c]; linarith
    have hr := tendsto_doubleRatio.eventually_lt_const ((lt_div_iff₀ hc).2 (by simpa using hca))
    have hd : ∀ᶠ x in atTop, D (2*x) ≤ D x := by
      filter_upwards [hs, hr, eventually_gt_atTop (1 : ℝ)] with x hx hrat hpos
      have hsc : 0 ≤ countScale x := div_nonneg (by linarith) (sq_nonneg _)
      have hs' : c * (countScale (2*x) - countScale x) ≤ prefixCount coeff (2*x) - prefixCount coeff x := by
        rw [prefix_double_sub (by linarith), countScale_double_sub hpos]
        calc
          _ = (c * doubleRatio x) * countScale x := by ring
          _ ≤ a * countScale x :=
            mul_le_mul_of_nonneg_right (by linarith [(lt_div_iff₀ hc).1 hrat]) hsc
          _ ≤ _ := hx
      dsimp [D]
      linarith
    obtain ⟨R, hR⟩ := eventually_atTop.1 hd
    let T := max R 2
    have hT1 : 1 < T := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hT : 0 < T := zero_lt_one.trans hT1
    let K := c * (2*T / (log T)^2)
    have hD : ∀ᶠ x in atTop, D x ≤ K := by
      refine eventually_bound_of_doubling hT
        (fun y hy => hR y ((le_max_left _ _).trans hy)) ?_
      intro y hy
      have hlog := log_le_log hT hy.1
      have hsc : countScale y ≤ 2*T / (log T)^2 := by
        unfold countScale
        gcongr <;> first
        | exact sq_pos_of_pos (log_pos hT1)
        | exact hy.2
        | exact (log_pos hT1).le
      exact (sub_le_self _ (prefix_nonneg hn y)).trans (mul_le_mul_of_nonneg_left hsc hc.le)
    filter_upwards [hD, tendsto_countScale.eventually_ge_atTop (K / (c-b))] with x hx hsc
    have hgap := (div_le_iff₀ (sub_pos.mpr hbc)).1 hsc
    dsimp [D] at hx
    linarith

  let weight (x : ℝ) : ℝ := log x / x

  let weighted (coeff : ℕ → ℝ) (x : ℝ) : ℝ :=
    ∑ n ∈ Icc 0 ⌊x⌋₊, weight (n : ℝ) * coeff n

  let loss (x : ℝ) : ℝ := (log x - 1) / x^2

  let reference (x : ℝ) : ℝ := 1 / (x * log x)

  have hasDerivAt_weight {x : ℝ} (hx : 0 < x) :
      HasDerivAt weight (-loss x) x := by
    have h := (hasDerivAt_log hx.ne').div (hasDerivAt_id x) hx.ne'
    have he : (x⁻¹*x - log x*1) / x^2 = -loss x := by
      rw [inv_mul_cancel₀ hx.ne', mul_one]
      unfold loss
      ring
    simp only [id_eq] at h
    rw [he] at h
    exact h

  have hasDerivAt_loglog {x : ℝ} (hx : 1 < x) :
      HasDerivAt (fun y : ℝ => log (log y)) (reference x) x := by
    have ht := (zero_lt_one.trans hx).ne'
    have hl := (log_pos hx).ne'
    have h := (hasDerivAt_log hl).comp x (hasDerivAt_log ht)
    have he : (log x)⁻¹ * x⁻¹ = reference x := by
      unfold reference
      field_simp
    rw [he] at h
    exact h

  have continuous_log {R X : ℝ} (hR : 1 < R) :
      ContinuousOn Real.log (Set.Icc R X) :=
    fun x hx => (continuousAt_log (by linarith [hx.1])).continuousWithinAt

  have continuous_loss {R X : ℝ} (hR : 1 < R) :
      ContinuousOn loss (Set.Icc R X) := by
    unfold loss
    refine ((continuous_log hR).sub continuousOn_const).div (continuousOn_id.pow 2) ?_
    exact fun x hx => pow_ne_zero 2 (by linarith [hx.1])

  have continuous_reference {R X : ℝ} (hR : 1 < R) :
      ContinuousOn reference (Set.Icc R X) := by
    unfold reference
    refine continuousOn_const.div (continuousOn_id.mul (continuous_log hR)) ?_
    intro x hx
    have h : 1 < x := hR.trans_le hx.1
    exact mul_ne_zero (zero_lt_one.trans h).ne' (log_pos h).ne'

  have abel {R X : ℝ} (coeff : ℕ → ℝ) (hR : 1 < R) (hRX : R ≤ X) :
      weighted coeff X = weighted coeff R +
        weight X * prefixCount coeff X - weight R * prefixCount coeff R +
          ∫ t in R..X, loss t * prefixCount coeff t := by
    have hR0 : 0 ≤ R := by linarith
    have hf : ∀ t ∈ Set.Icc R X, HasDerivAt weight (-loss t) t :=
      fun t ht => hasDerivAt_weight (by linarith [ht.1])
    have hi : IntegrableOn (deriv weight) (Set.Icc R X) :=
      ((continuous_loss hR).neg.integrableOn_Icc).congr_fun
        (fun t ht => (hf t ht).deriv.symm) measurableSet_Icc
    have hsum := sum_mul_eq_sub_sub_integral_mul coeff hR0 hRX
      (fun t ht => (hf t ht).differentiableAt) hi
    rw [← intervalIntegral.integral_of_le hRX] at hsum
    have hrewrite :
        (∫ t in R..X, deriv weight t * prefixCount coeff t) =
          -(∫ t in R..X, loss t * prefixCount coeff t) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr ?_
      intro t ht
      rw [Set.uIcc_of_le hRX] at ht
      change deriv weight t * prefixCount coeff t = -(loss t * prefixCount coeff t)
      rw [(hf t ht).deriv, neg_mul]
    change (∑ k ∈ Ioc ⌊R⌋₊ ⌊X⌋₊, weight (k : ℝ) * coeff k) =
      weight X * prefixCount coeff X - weight R * prefixCount coeff R -
        ∫ t in R..X, deriv weight t * prefixCount coeff t at hsum
    rw [hrewrite] at hsum
    unfold weighted
    have hfloors := Nat.floor_mono hRX
    rw [← sum_Icc_zero_add_sum_Ioc (fun n => weight (n : ℝ) * coeff n) hfloors, hsum]
    ring

  have loss_mul_prefix_integrable {R X : ℝ} (coeff : ℕ → ℝ)
      (hR : 1 < R) (hRX : R ≤ X) :
      IntervalIntegrable (fun t => loss t * prefixCount coeff t) volume R X := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hRX]
    exact integrableOn_mul_sum_Icc coeff (by linarith) (continuous_loss hR).integrableOn_Icc

  have reference_integrable {R X : ℝ} (hR : 1 < R) (hRX : R ≤ X) :
      IntervalIntegrable reference volume R X :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hRX).2 (continuous_reference hR).integrableOn_Icc

  have reference_integral {R X : ℝ} (hR : 1 < R) (hRX : R ≤ X) :
      ∫ t in R..X, reference t = log (log X) - log (log R) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => log (log t)) ?_
      (reference_integrable hR hRX)
    intro t ht
    rw [Set.uIcc_of_le hRX] at ht
    exact hasDerivAt_loglog (hR.trans_le ht.1)

  have weight_mul_scale {x : ℝ} (hx : 1 < x) :
      weight x * countScale x = 1 / log x := by
    unfold weight countScale
    have hlog := log_pos hx
    field_simp

  have loss_mul_scale {x : ℝ} (hx : 1 < x) :
      loss x * countScale x = (1 - 1 / log x) * reference x := by
    unfold loss countScale reference
    have hlog := log_pos hx
    field_simp

  have loss_mul_scaled {x : ℝ} (a : ℝ) (hx : 1 < x) :
      loss x * (a * countScale x) = a * (1 - 1 / log x) * reference x := by
    calc
      _ = a * (loss x * countScale x) := by ring
      _ = _ := by rw [loss_mul_scale hx, mul_assoc]

  have tendsto_loglog : Tendsto (fun x : ℝ => log (log x)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_log_atTop

  have eventually_weighted_upper {coeff : ℕ → ℝ} {a b : ℝ}
      (ha : 0 ≤ a) (hab : a < b)
      (hp : ∀ᶠ x in atTop, prefixCount coeff x ≤ a * countScale x) :
      ∀ᶠ x in atTop, weighted coeff x ≤ b * log (log x) := by
    obtain ⟨R, hR⟩ := eventually_atTop.1 <|
      hp.and (tendsto_log_atTop.eventually_ge_atTop 1)
    let T := max 2 R
    have hT : 1 < T := (by norm_num : (1 : ℝ) < 2).trans_le (le_max_left _ _)
    let K := weighted coeff T - weight T * prefixCount coeff T + a - a * log (log T)
    filter_upwards [eventually_ge_atTop T, tendsto_loglog.eventually_ge_atTop (K / (b-a))]
      with x hx hlog
    have bound_at (t : ℝ) (ht : T ≤ t) :
        prefixCount coeff t ≤ a * countScale t ∧ 1 ≤ log t := hR t ((le_max_right _ _).trans ht)
    have hpos : 1 < x := hT.trans_le hx
    have hlog1 := (bound_at x hx).2
    have hfront : weight x * prefixCount coeff x ≤ a := by
      calc
        _ ≤ weight x * (a * countScale x) :=
          mul_le_mul_of_nonneg_left (bound_at x hx).1 (div_nonneg (by linarith) (by linarith))
        _ = a * (1 / log x) := by rw [← weight_mul_scale hpos]; ring
        _ ≤ a * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_iff₀ (by linarith : 0 < log x)).2 (by simpa using hlog1)) ha
        _ = a := by ring
    have hint : (∫ t in T..x, loss t * prefixCount coeff t) ≤
        a * (log (log x) - log (log T)) := by
      rw [← reference_integral hT hx, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hx (loss_mul_prefix_integrable coeff hT hx)
        ((reference_integrable hT hx).const_mul a) ?_
      intro t ht
      obtain ⟨hcount, hl⟩ := bound_at t ht.1
      have hp' : 1 < t := hT.trans_le ht.1
      calc
        _ ≤ loss t * (a * countScale t) :=
          mul_le_mul_of_nonneg_left hcount (div_nonneg (sub_nonneg.mpr hl) (sq_nonneg _))
        _ = a * (1 - 1 / log t) * reference t := loss_mul_scaled a hp'
        _ ≤ a * 1 * reference t :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith [le_of_lt (one_div_pos.mpr (log_pos hp'))]) ha)
            (one_div_nonneg.mpr (mul_nonneg (by linarith) (log_pos hp').le))
        _ = _ := by ring
    rw [abel coeff hT hx]
    have hK := (div_le_iff₀ (sub_pos.mpr hab)).1 hlog
    dsimp [K] at hK
    linarith

  have eventually_weighted_lower {coeff : ℕ → ℝ} {a b : ℝ}
      (hn : ∀ n, 0 ≤ coeff n) (hb : 0 ≤ b) (hba : b < a)
      (hp : ∀ᶠ x in atTop, a * countScale x ≤ prefixCount coeff x) :
      ∀ᶠ x in atTop, b * log (log x) ≤ weighted coeff x := by
    let c := (a+b)/2
    have ha : 0 < a := hb.trans_lt hba
    have hbc : b < c := by dsimp [c]; linarith
    have hca : c < a := by dsimp [c]; linarith
    obtain ⟨R, hR⟩ := eventually_atTop.1 <|
      hp.and (tendsto_log_atTop.eventually_ge_atTop (max 1 (a/(a-c))))
    let T := max 2 R
    have hT : 1 < T := (by norm_num : (1 : ℝ) < 2).trans_le (le_max_left _ _)
    let K := weight T * prefixCount coeff T - weighted coeff T + c * log (log T)
    filter_upwards [eventually_ge_atTop T, tendsto_loglog.eventually_ge_atTop (K / (c-b))]
      with x hx hlog
    have bound_at (t : ℝ) (ht : T ≤ t) :
        a * countScale t ≤ prefixCount coeff t ∧ max 1 (a/(a-c)) ≤ log t :=
      hR t ((le_max_right _ _).trans ht)
    have hfront : 0 ≤ weight x * prefixCount coeff x :=
      mul_nonneg (div_nonneg (log_pos (hT.trans_le hx)).le (by linarith)) (prefix_nonneg hn x)
    have hint : c * (log (log x) - log (log T)) ≤ (∫ t in T..x, loss t * prefixCount coeff t) := by
      rw [← reference_integral hT hx, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hx ((reference_integrable hT hx).const_mul c)
        (loss_mul_prefix_integrable coeff hT hx) ?_
      intro t ht
      obtain ⟨hcount, hl⟩ := bound_at t ht.1
      have h1 := (le_max_left (1 : ℝ) _).trans hl
      have hp' : 1 < t := hT.trans_le ht.1
      have hsub : a / log t ≤ a-c := by
        have htemp := (div_le_iff₀ (sub_pos.mpr hca)).1 ((le_max_right (1 : ℝ) _).trans hl)
        exact (div_le_iff₀ (by linarith : 0 < log t)).2 (by rwa [mul_comm])
      have hfac : c ≤ a * (1 - 1 / log t) := by
        rw [mul_sub, mul_one, mul_one_div]
        linarith
      calc
        _ ≤ a * (1 - 1 / log t) * reference t :=
          mul_le_mul_of_nonneg_right hfac (one_div_nonneg.mpr (mul_nonneg (by linarith) (log_pos hp').le))
        _ = loss t * (a * countScale t) := (loss_mul_scaled a hp').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hcount (div_nonneg (sub_nonneg.mpr h1) (sq_nonneg _))
    rw [abel coeff hT hx]
    have hK := (div_le_iff₀ (sub_pos.mpr hbc)).1 hlog
    dsimp [K] at hK
    linarith

  /- An eventual upper shell estimate transfers to any strictly larger weighted coefficient. -/
  have eventually_weighted_upper_of_shell {coeff : ℕ → ℝ} {a b : ℝ}
      (hn : ∀ n, 0 ≤ coeff n) (ha : 0 ≤ a) (hab : a < b)
      (hs : ∀ᶠ x in atTop, shell coeff x ≤ a * countScale x) :
      ∀ᶠ x in atTop, weighted coeff x ≤ b * log (log x) := by
    let c := (a+b)/2
    have hac : a < c := by dsimp [c]; linarith
    have hcb : c < b := by dsimp [c]; linarith
    exact eventually_weighted_upper (ha.trans hac.le) hcb (eventually_prefix_upper hn ha hac hs)

  /- An eventual lower shell estimate transfers to any strictly smaller nonnegative coefficient. -/
  have eventually_weighted_lower_of_shell {coeff : ℕ → ℝ} {a b : ℝ}
      (hn : ∀ n, 0 ≤ coeff n) (hb : 0 ≤ b) (hba : b < a)
      (hs : ∀ᶠ x in atTop, a * countScale x ≤ shell coeff x) :
      ∀ᶠ x in atTop, b * log (log x) ≤ weighted coeff x := by
    let c := (a+b)/2
    have hbc : b < c := by dsimp [c]; linarith
    have hca : c < a := by dsimp [c]; linarith
    exact eventually_weighted_lower hn hb hbc (eventually_prefix_lower hn (hb.trans hbc.le) hca hs)

  let roughCoeff (p : ℕ) : ℝ := if p ∈ roughPrimes p then 1 else 0

  let markedCoeff (select : ℕ → ℕ → Bool) (p : ℕ) : ℝ :=
    roughCoeff p * ((marked p).filter (select p)).length

  have roughCoeff_nonneg (p : ℕ) : 0 ≤ roughCoeff p := by
    unfold roughCoeff
    split <;> norm_num

  have markedCoeff_nonneg (select : ℕ → ℕ → Bool) (p : ℕ) : 0 ≤ markedCoeff select p :=
    mul_nonneg (roughCoeff_nonneg p) (Nat.cast_nonneg _)

  have filter_roughPrimes (X : ℕ) :
      (Icc 0 X).filter (fun p => p ∈ roughPrimes p) = roughPrimes X := by
    ext p
    simp [roughPrimes, and_assoc, and_left_comm, and_comm]

  have weighted_roughCoeff (X : ℕ) : weighted roughCoeff X = roughMass X := by
    unfold weighted roughMass
    rw [Nat.floor_natCast, ← filter_roughPrimes X, sum_filter]
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : p ∈ roughPrimes p <;> simp [roughCoeff, hp, weight, primeWeight]

  have weighted_markedCoeff (select : ℕ → ℕ → Bool) (X : ℕ) :
      weighted (markedCoeff select) X = markedMass select X := by
    unfold weighted markedMass
    rw [Nat.floor_natCast, ← filter_roughPrimes X, sum_filter]
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : p ∈ roughPrimes p <;> simp [markedCoeff, roughCoeff, hp, weight, primeWeight]

  /- Any strict budget for the three unweighted counts gives the corresponding weighted bound. -/
  have eventually_kuhn_of_shell_bounds (select : ℕ → ℕ → Bool)
      {r m₁ m₂ c : ℝ} (hr : 0 < r) (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂)
      (hbudget : c < r/2 - (m₁+m₂)/4)
      (hR : ∀ᶠ x : ℝ in atTop, r * countScale x ≤ shell roughCoeff x)
      (hM₁ : ∀ᶠ x : ℝ in atTop, shell (markedCoeff select) x ≤ m₁ * countScale x)
      (hM₂ : ∀ᶠ x : ℝ in atTop,
        shell (markedCoeff (fun p q => !(select p q))) x ≤ m₂ * countScale x) :
      ∀ᶠ X : ℕ in atTop, c * log (log (X : ℝ)) ≤ kuhnMass X := by
    let d := min (r/2) ((r/2 - (m₁+m₂)/4-c)/2)
    have hd : 0 < d := lt_min (by linarith) (by linarith)
    have hdR : d ≤ r/2 := min_le_left _ _
    have hdC : d ≤ (r/2 - (m₁+m₂)/4-c)/2 := min_le_right _ _
    have hpos : 0 ≤ r-d := by linarith
    have hbudget' : c ≤ (r-d)/2 - ((m₁+d)+(m₂+d))/4 := by linarith
    have hrough := eventually_weighted_lower_of_shell roughCoeff_nonneg hpos
      (by linarith : r-d < r) hR
    have hbelow := eventually_weighted_upper_of_shell (markedCoeff_nonneg select) hm₁
      (by linarith : m₁ < m₁+d) hM₁
    have habove := eventually_weighted_upper_of_shell (markedCoeff_nonneg (fun p q => !(select p q)))
      hm₂ (by linarith : m₂ < m₂+d) hM₂
    have hcast : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hlog : Tendsto (fun X : ℕ => log (log (X : ℝ))) atTop atTop :=
      tendsto_log_atTop.comp (tendsto_log_atTop.comp hcast)
    filter_upwards [hcast.eventually hrough, hcast.eventually hbelow, hcast.eventually habove,
      hlog.eventually_ge_atTop 0] with X hR' hM₁' hM₂' hL
    rw [weighted_roughCoeff] at hR'
    rw [weighted_markedCoeff] at hM₁' hM₂'
    rw [split_mass select X]
    linarith [mul_le_mul_of_nonneg_right hbudget' hL]

  let C : ℝ := ∏' q : ℕ, if q.Prime ∧ 2 < q then (1 : ℝ) - 1 / ((q : ℝ) - 1)^2 else 1
  let r : ℝ := 20 * C * (561245 / 1000000)
  let m₁ : ℝ := 20 * C * (722773 / 1000000)
  let m₂ : ℝ := 20 * C * (202790 / 1000000)
  have hC : (66015 / 100000 : ℝ) ≤ C := hEuler
  have hCpos : 0 < C := lt_of_lt_of_le (by norm_num) hC
  have hR' : ∀ᶠ x : ℝ in atTop, r * countScale x ≤ shell roughCoeff x := by
    simp only [shell, roughCoeff, roughPrimes, Finset.mem_filter, Finset.mem_Icc, le_refl, and_true]
    exact hR
  have hBefore' : ∀ᶠ x : ℝ in atTop,
      shell (markedCoeff throughCubeRoot) x ≤ m₁ * countScale x := by
    simp only [shell, markedCoeff, roughCoeff, roughPrimes, Finset.mem_filter, Finset.mem_Icc,
      le_refl, and_true]
    exact hBefore
  have hAfter' : ∀ᶠ x : ℝ in atTop,
      shell (markedCoeff (fun p q => !(throughCubeRoot p q))) x ≤ m₂ * countScale x := by
    simp only [shell, markedCoeff, roughCoeff, roughPrimes, Finset.mem_filter, Finset.mem_Icc,
      le_refl, and_true]
    exact hAfter
  have hstrict : (13 / 20 : ℝ) < r / 2 - (m₁ + m₂) / 4 := by
    calc
      _ < (66015 / 100000 : ℝ) * (196927 / 200000) := by norm_num
      _ ≤ C * (196927 / 200000) := mul_le_mul_of_nonneg_right hC (by norm_num)
      _ = _ := by dsimp only [r, m₁, m₂]; ring
  have hmul : 0 ≤ 20 * C := mul_nonneg (by norm_num) hCpos.le
  have hweighted := eventually_kuhn_of_shell_bounds throughCubeRoot
    (show 0 < r from mul_pos (mul_pos (by norm_num) hCpos) (by norm_num))
    (show 0 ≤ m₁ from mul_nonneg hmul (by norm_num))
    (show 0 ≤ m₂ from mul_nonneg hmul (by norm_num)) hstrict hR' hBefore' hAfter'
  exact hweighted

end
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4
