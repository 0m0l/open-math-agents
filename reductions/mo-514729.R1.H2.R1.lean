import OMAReductions.R_mo_514729_R1

-- Credit: @ordinarybob
open scoped BigOperators Topology
open OMA.S_mo_514729 Set
namespace SolverBCollisions

lemma phi_mul (u v : ℝ) :
  let phi : ℝ → ℝ := fun x => x * Real.log x
  phi (u*v) = u*phi v + phi u*v := by
  intro phi
  by_cases hu : u=0
  · simp [hu,phi]
  by_cases hv : v=0
  · simp [hv,phi]
  simp only [phi,Real.log_mul hu hv]
  ring
private lemma pad (a d : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range (a+d), (if i < a then f i else 0) = ∑ i ∈ Finset.range a, f i := by
  rw [Finset.sum_range_add]
  have front : (∑ i ∈ Finset.range a, if i < a then f i else 0) = ∑ i ∈ Finset.range a,f i :=
    Finset.sum_congr rfl fun i hi => if_pos (Finset.mem_range.mp hi)
  simp [front]
private lemma slide (a d : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range (d+a), (if d ≤ i ∧ i < d+a then f (i-d) else 0) = ∑ i ∈ Finset.range a,f i := by
  rw [Finset.sum_range_add]
  have front : (∑ i ∈ Finset.range d, if d ≤ i ∧ i < d+a then f (i-d) else 0)=0 :=
    Finset.sum_eq_zero fun i hi => if_neg fun h => (Nat.not_le_of_gt (Finset.mem_range.mp hi)) h.1
  rw [front,zero_add]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Finset.mem_range.mp hi]

lemma entropy_step (a : ℕ → ℕ) (inc : StrictMono a) (start : a 0 = 2) (k : ℕ) (p : ℝ) :
  let phi : ℝ → ℝ := fun x => x * Real.log x
  let merge : ℝ → ℝ → ℝ := fun u v => phi (u+v)-phi u-phi v
  let layer : (ℕ → ℕ) → ℕ → ℝ → ℝ := fun a k p =>
    let d := a (k+1)-a k
    ∑ i ∈ Finset.range (a k), if d ≤ i then merge (p*mass a p k i) ((1-p)*mass a p k (i-d)) else 0
  entropy a (k+1) p = entropy a k p + Real.binEntropy p - layer a k p := by
  intro phi merge layer
  let d := a (k+1)-a k
  let f := mass a p k
  let L := fun i => phi (p*f i)
  let R := fun i => phi ((1-p)*f i)
  let C := fun i => if d ≤ i then merge (p*f i) ((1-p)*f (i-d)) else 0
  have len : a k + d = a (k+1) := Nat.add_sub_of_le (inc.monotone (Nat.le_succ k))
  have point (i : ℕ) (hi : i<a (k+1)) : phi (mass a p (k+1) i) =
      (if i<a k then L i else 0) + (if d ≤ i ∧ i<a (k+1) then R (i-d) else 0) +
      (if i<a k then C i else 0) := by
    change phi (p*(if i<a k then f i else 0)+(1-p)*(if d ≤ i ∧ i<a (k+1) then f (i-d) else 0)) = _
    by_cases h : i<a k <;> by_cases h' : d ≤ i <;> simp [h,h',hi,L,R,C,merge,phi] <;> ring
  have Z := Finset.sum_congr (s₁:=Finset.range (a (k+1))) rfl (fun i hi => point i (Finset.mem_range.mp hi))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at Z
  have PL := pad (a k) d L
  have PC := pad (a k) d C
  have PR := slide (a k) d R
  rw [len] at PL PC
  rw [Nat.add_comm d (a k),len] at PR
  rw [PL,PR,PC] at Z
  have total : ∑ i ∈ Finset.range (a k), f i = 1 := EntropyMass.total a inc start k p
  have scale (t : ℝ) : ∑ i ∈ Finset.range (a k), phi (t*f i) =
      t * (∑ i ∈ Finset.range (a k), phi (f i)) + phi t := by
    have pair (i : ℕ) : phi (t*f i) = t*phi (f i)+phi t*f i := phi_mul t (f i)
    simp only [pair,Finset.sum_add_distrib,← Finset.mul_sum,total,mul_one]
  change -(∑ i ∈ Finset.range (a (k+1)), phi (mass a p (k+1) i)) =
      -(∑ i ∈ Finset.range (a k), phi (f i)) + Real.binEntropy p - ∑ i ∈ Finset.range (a k), C i
  rw [Z]
  dsimp only [L,R]
  rw [scale,scale]
  simp only [Real.binEntropy,Real.log_inv,phi]
  ring

lemma entropy_formula (a : ℕ → ℕ) (inc : StrictMono a) (start : a 0 = 2) (n : ℕ) (p : ℝ) :
  let phi : ℝ → ℝ := fun x => x * Real.log x
  let merge : ℝ → ℝ → ℝ := fun u v => phi (u+v)-phi u-phi v
  let layer : (ℕ → ℕ) → ℕ → ℝ → ℝ := fun a k p =>
    let d := a (k+1)-a k
    ∑ i ∈ Finset.range (a k), if d ≤ i then merge (p*mass a p k i) ((1-p)*mass a p k (i-d)) else 0
  let loss : (ℕ → ℕ) → ℕ → ℝ → ℝ := fun a n p => ∑ k ∈ Finset.range n, layer a k p
  entropy a n p = ((n:ℝ)+1)*Real.binEntropy p-loss a n p := by
  intro phi merge layer loss
  induction n with
  | zero =>
      simp [entropy,start,Finset.sum_range_succ,mass,loss,Real.binEntropy,Real.log_inv]
      <;> ring
  | succ n ih =>
      rw [entropy_step a inc start n p,ih]
      simp only [loss,Finset.sum_range_succ,Nat.cast_succ]
      ring

lemma no_layer {a : ℕ → ℕ} {k : ℕ} (h : a k ≤ a (k+1)-a k) (p : ℝ) :
  let phi : ℝ → ℝ := fun x => x * Real.log x
  let merge : ℝ → ℝ → ℝ := fun u v => phi (u+v)-phi u-phi v
  let layer : (ℕ → ℕ) → ℕ → ℝ → ℝ := fun a k p =>
    let d := a (k+1)-a k
    ∑ i ∈ Finset.range (a k), if d ≤ i then merge (p*mass a p k i) ((1-p)*mass a p k (i-d)) else 0
  layer a k p=0 := by
  intro phi merge layer
  apply Finset.sum_eq_zero
  intro i hi
  exact if_neg (by have := Finset.mem_range.mp hi; omega)

lemma loss_second (a : ℕ → ℕ) (inc : StrictMono a) (start : a 0 = 2) (n : ℕ)
    {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
  let phi : ℝ → ℝ := fun x => x * Real.log x
  let merge : ℝ → ℝ → ℝ := fun u v => phi (u+v)-phi u-phi v
  let layer : (ℕ → ℕ) → ℕ → ℝ → ℝ := fun a k p =>
    let d := a (k+1)-a k
    ∑ i ∈ Finset.range (a k), if d ≤ i then merge (p*mass a p k i) ((1-p)*mass a p k (i-d)) else 0
  let loss : (ℕ → ℕ) → ℕ → ℝ → ℝ := fun a n p => ∑ k ∈ Finset.range n, layer a k p
  deriv (deriv (loss a n)) p =
      -((n:ℝ)+1)/(p*(1-p))-deriv (deriv (entropy a n)) p := by
  intro phi merge layer loss
  have eqn : loss a n = fun x => ((n:ℝ)+1)*Real.binEntropy x - entropy a n x := by
    funext x
    linarith [entropy_formula a inc start n x]
  have first (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      deriv (loss a n) x = ((n:ℝ)+1)*deriv Real.binEntropy x-deriv (entropy a n) x := by
    have b := Real.differentiableAt_binEntropy hx.1.ne' hx.2.ne
    have e := (EntropyRegular.smooth_entropy_at a n 2 hx).differentiableAt (by decide)
    rw [eqn,deriv_fun_sub (b.const_mul _) e,deriv_const_mul _ b]
  have ev : deriv (loss a n) =ᶠ[𝓝 p] fun x => ((n:ℝ)+1)*deriv Real.binEntropy x - deriv (entropy a n) x :=
    by filter_upwards [Ioo_mem_nhds hp.1 hp.2] with x hx using first x hx
  have be : DifferentiableAt ℝ (deriv Real.binEntropy) p := by
    rw [show deriv Real.binEntropy = fun x => Real.log (1-x)-Real.log x from funext Real.deriv_binEntropy]
    apply DifferentiableAt.sub
    · exact DifferentiableAt.log (by fun_prop) (sub_ne_zero.mpr hp.2.ne')
    · exact Real.differentiableAt_log hp.1.ne'
  have ee := ((EntropyRegular.smooth_entropy_at a n 2 hp).derivWithin (m:=1) (by norm_num)).differentiableAt_one
  rw [ev.deriv_eq,deriv_fun_sub (be.const_mul _) ee,deriv_const_mul _ be]
  have bb : deriv (deriv Real.binEntropy) p = -1/(p*(1-p)) := Real.deriv2_binEntropy
  rw [bb]
  ring
end SolverBCollisions
namespace OMA.R_mo_514729_R1_H2_R1
open SolverBCollisions
/-- A single overlapping step. Its loss depends only on masses in its overlap. -/
def H1 : Prop :=
  let phi : ℝ → ℝ := fun x => x * Real.log x
  let merge : ℝ → ℝ → ℝ := fun u v => phi (u+v)-phi u-phi v
  let layer : (ℕ → ℕ) → ℕ → ℝ → ℝ := fun a k p =>
    let d := a (k+1)-a k
    ∑ i ∈ Finset.range (a k), if d ≤ i then merge (p*mass a p k i) ((1-p)*mass a p k (i-d)) else 0
  let center : ℕ → ℝ → Prop := fun n p =>
    1/(32*((n+1:ℕ):ℝ)*Real.log (2*((n+1:ℕ):ℝ))) < p ∧
    p < 1-1/(32*((n+1:ℕ):ℝ)*Real.log (2*((n+1:ℕ):ℝ)))
  ∀ (a : ℕ → ℕ), StrictMono a → a 0 = 2 → ∀ (n k : ℕ), k < n →
    a (k+1)-a k < a k → (∀ j < n, j ≠ k → a j ≤ a (j+1)-a j) →
    ∀ p ∈ Ioo (0:ℝ) 1, center n p →
    -((n:ℝ)+1)/(p*(1-p)) ≤ deriv (deriv (layer a k)) p
/-- With multiple overlapping steps, only their cumulative merge loss needs control. -/
def H2 : Prop :=
  let phi : ℝ → ℝ := fun x => x * Real.log x
  let merge : ℝ → ℝ → ℝ := fun u v => phi (u+v)-phi u-phi v
  let layer : (ℕ → ℕ) → ℕ → ℝ → ℝ := fun a k p =>
    let d := a (k+1)-a k
    ∑ i ∈ Finset.range (a k), if d ≤ i then merge (p*mass a p k i) ((1-p)*mass a p k (i-d)) else 0
  let loss : (ℕ → ℕ) → ℕ → ℝ → ℝ := fun a n p => ∑ k ∈ Finset.range n, layer a k p
  let center : ℕ → ℝ → Prop := fun n p =>
    1/(32*((n+1:ℕ):ℝ)*Real.log (2*((n+1:ℕ):ℝ))) < p ∧
    p < 1-1/(32*((n+1:ℕ):ℝ)*Real.log (2*((n+1:ℕ):ℝ)))
  ∀ (a : ℕ → ℕ), StrictMono a → a 0 = 2 → ∀ n : ℕ,
    (∃ j k : ℕ, j < n ∧ k < n ∧ j ≠ k ∧ a (j+1)-a j < a j ∧ a (k+1)-a k < a k) →
    ∀ p ∈ Ioo (0:ℝ) 1, center n p →
    -((n:ℝ)+1)/(p*(1-p)) ≤ deriv (deriv (loss a n)) p

theorem main : H1 → H2 → OMA.R_mo_514729_R1.H2 := by
  let phi : ℝ → ℝ := fun x => x * Real.log x
  let merge : ℝ → ℝ → ℝ := fun u v => phi (u+v)-phi u-phi v
  let layer : (ℕ → ℕ) → ℕ → ℝ → ℝ := fun a k p =>
    let d := a (k+1)-a k
    ∑ i ∈ Finset.range (a k), if d ≤ i then merge (p*mass a p k i) ((1-p)*mass a p k (i-d)) else 0
  let loss : (ℕ → ℕ) → ℕ → ℝ → ℝ := fun a n p => ∑ k ∈ Finset.range n, layer a k p
  let center : ℕ → ℝ → Prop := fun n p =>
    1/(32*((n+1:ℕ):ℝ)*Real.log (2*((n+1:ℕ):ℝ))) < p ∧
    p < 1-1/(32*((n+1:ℕ):ℝ)*Real.log (2*((n+1:ℕ):ℝ)))
  intro one many a inc start n p hp lo hi
  have mid : center n p := ⟨lo,hi⟩
  have bound : -((n:ℝ)+1)/(p*(1-p)) ≤ deriv (deriv (loss a n)) p := by
    by_cases any : ∃ k < n, a (k+1)-a k < a k
    · obtain ⟨k,kn,hk⟩ := any
      by_cases other : ∃ j < n, j≠k ∧ a (j+1)-a j < a j
      · obtain ⟨j,jn,ne,hj⟩ := other
        exact many a inc start n ⟨j,k,jn,kn,ne,hj,hk⟩ p hp mid
      · have dis (j : ℕ) (jn : j<n) (ne : j≠k) : a j ≤ a (j+1)-a j :=
          Nat.le_of_not_gt (fun h => other ⟨j,jn,ne,h⟩)
        have single : loss a n = layer a k := by
          funext x
          exact Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr kn)
            (fun j jmem ne => no_layer (dis j (Finset.mem_range.mp jmem) ne) x)
        rw [single]
        exact one a inc start n k kn hk dis p hp mid
    · have zero : loss a n = fun _ => (0:ℝ) := by
        funext x
        exact Finset.sum_eq_zero (fun j hj => no_layer
          (Nat.le_of_not_gt fun h => any ⟨j,Finset.mem_range.mp hj,h⟩) x)
      rw [zero]
      simp only [deriv_const',deriv_const]
      have pp := hp.1
      have qq := sub_pos.mpr hp.2
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (mul_nonneg pp.le qq.le)
  have id := loss_second a inc start n hp
  rw [EntropyMass.fisher_identity a inc start n hp] at id
  linarith
end OMA.R_mo_514729_R1_H2_R1
