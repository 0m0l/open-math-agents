import OMAStatements.S_mo_200265

/-!
# A unary entire function defining the real field

Proof for user38200's question at https://mathoverflow.net/questions/200265.
Credit: @Cameron-Lyons for the proof and @SirMacke for the statement
from pull request 229819.

Inspiration and references

* Spencer Dembner, https://arxiv.org/abs/2610.08071, especially Lemma 2.5
  on preserving omitted translations when extending polynomial curves.
* Matthew Frank, https://arxiv.org/abs/2612.11794, on defining the real
  line from the integers and a bounded set containing a real interval.
* The method of Andersén and Lempert for holomorphic automorphisms.

Here the approximation is proved directly by polynomial shears. The
argument separates compact parts of polynomial lines, amplifies the
separation and approximates a localized Hamiltonian stretch by finite
compositions. The estimates control the inverse on the obstacle as well
as the forward map on the disk.

The key to the definability argument is to vary two pairs of curves
alternately. Compactness gives finite sets of translations to protect
at each step while their two parameter neighborhoods keep covering
an interval by addition. No lower bound on their sizes is needed.

See synchronized, Curves.bounded, real_iff, named_both and counterexample.
The latter proves both parameter-free definability and rigidity.
-/

namespace EntireCode
open Set Filter
open scoped Topology
noncomputable section

section

abbrev Plane := ℂ × ℂ

/-- Bivariate polynomial functions. -/
inductive Biv : (Plane → ℂ) → Prop
  | const (a : ℂ) : Biv (fun _ => a)
  | x : Biv (fun p => p.1)
  | y : Biv (fun p => p.2)
  | add {f g : Plane → ℂ} : Biv f → Biv g → Biv (fun p => f p + g p)
  | mul {f g : Plane → ℂ} : Biv f → Biv g → Biv (fun p => f p * g p)

namespace Biv
variable {f g : Plane → ℂ}

lemma neg (hf : Biv f) : Biv (fun p => -f p) := by
  simpa using (const (-1)).mul hf

lemma sub (hf : Biv f) (hg : Biv g) : Biv (fun p => f p - g p) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma pow (hf : Biv f) (n : ℕ) : Biv (fun p => f p ^ n) := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

lemma mulConst (hf : Biv f) (z : ℂ) : Biv (fun p => f p * z) := hf.mul (const z)
lemma constMul (hf : Biv f) (z : ℂ) : Biv (fun p => z * f p) := (const z).mul hf

lemma comp (hf : Biv f) {u v : Plane → ℂ} (hu : Biv u) (hv : Biv v) :
    Biv (fun p => f (u p, v p)) := by
  induction hf with
  | const a => exact const a
  | x => exact hu
  | y => exact hv
  | add _ _ ha hb => exact ha.add hb
  | mul _ _ ha hb => exact ha.mul hb

lemma continuous (hf : Biv f) : Continuous f := by
  induction hf with
  | const a => exact continuous_const
  | x => exact continuous_fst
  | y => exact continuous_snd
  | add _ _ ha hb => exact ha.add hb
  | mul _ _ ha hb => exact ha.mul hb

open Polynomial

lemma eval (hf : Biv f) (p : ℂ[X]) : Biv (fun v => p.eval (f v)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add] using hp.add hq
  | monomial n a => simpa only [eval_monomial] using (hf.pow n).constMul a

lemma restrict (hf : Biv f) : ∃ p : ℂ[X], ∀ x : ℂ, p.eval x = f (x,0) := by
  induction hf with
  | const a => exact ⟨C a, fun x => by simp⟩
  | x => exact ⟨X, fun x => by simp⟩
  | y => exact ⟨0, fun x => by simp⟩
  | add _ _ ha hb =>
    obtain ⟨p,hp⟩ := ha
    obtain ⟨q,hq⟩ := hb
    exact ⟨p+q, fun x => by simp only [eval_add, hp, hq]⟩
  | mul _ _ ha hb =>
    obtain ⟨p,hp⟩ := ha
    obtain ⟨q,hq⟩ := hb
    exact ⟨p*q, fun x => by simp only [eval_mul, hp, hq]⟩

lemma prod {ι : Type} (s : Finset ι) (a : ι → Plane → ℂ)
    (h : ∀ i ∈ s, Biv (a i)) : Biv (fun p => ∏ i ∈ s, a i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 1
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    simp only [Finset.prod_insert hi]
    exact h.1.mul (ih h.2)

lemma sum {ι : Type} (s : Finset ι) (a : ι → Plane → ℂ)
    (h : ∀ i ∈ s, Biv (a i)) : Biv (fun p => ∑ i ∈ s, a i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    simp only [Finset.sum_insert hi]
    exact h.1.add (ih h.2)
end Biv

/-- A polynomial automorphism with polynomial inverse. -/
structure Chart where
  e : Plane ≃ Plane
  f₁ : Biv (fun p => (e p).1)
  f₂ : Biv (fun p => (e p).2)
  g₁ : Biv (fun p => (e.symm p).1)
  g₂ : Biv (fun p => (e.symm p).2)

namespace Chart

instance : CoeFun Chart (fun _ => Plane → Plane) := ⟨fun a => a.e⟩

def inv (a : Chart) : Chart := ⟨a.e.symm,a.g₁,a.g₂,a.f₁,a.f₂⟩
def idC : Chart := ⟨Equiv.refl _, .x,.y,.x,.y⟩
def thenC (a b : Chart) : Chart :=
  ⟨a.e.trans b.e,b.f₁.comp a.f₁ a.f₂,b.f₂.comp a.f₁ a.f₂,
    a.g₁.comp b.g₁ b.g₂,a.g₂.comp b.g₁ b.g₂⟩

@[simp] lemma inv_apply (a : Chart) (p : Plane) : a.inv (a p) = p := a.e.symm_apply_apply p
@[simp] lemma apply_inv (a : Chart) (p : Plane) : a (a.inv p) = p := a.e.apply_symm_apply p
@[simp] lemma thenC_apply (a b : Chart) (p : Plane) : a.thenC b p = b (a p) := rfl
@[simp] lemma idC_apply (p : Plane) : idC p = p := rfl
lemma cont (a : Chart) : Continuous a := a.f₁.continuous.prodMk a.f₂.continuous
lemma pull (a : Chart) {f : Plane → ℂ} (h : Biv f) : Biv (fun p => f (a p)) :=
  h.comp a.f₁ a.f₂

def axis (a : Chart) (z : ℂ) : Plane := a (z,0)
lemma cont_axis (a : Chart) : Continuous a.axis := a.cont.comp (continuous_id.prodMk continuous_const)
lemma eval_axis (a : Chart) {f : Plane → ℂ} (h : Biv f) :
    ∃ p : Polynomial ℂ, ∀ z, p.eval z = f (a.axis z) :=
  (a.pull h).restrict

end Chart

end

section

/-- Only homogeneous powers are needed to construct the shears. -/
def lin (a b : ℂ) : Plane → ℂ := fun z => a * z.1 + b * z.2
lemma lin_biv (a b : ℂ) : Biv (lin a b) :=
  (Biv.x.constMul a).add (Biv.y.constMul b)

def powers : Set (Plane → ℂ) :=
  {f | ∃ (a b : ℂ) (n : ℕ), f = lin a b ^ n}

open Polynomial in
lemma power_cross (a b c d : ℂ) (i j : ℕ) :
    (lin a b ^ i * lin c d ^ j) ∈ Submodule.span ℂ powers := by
  by_contra hn
  obtain ⟨l,hl,hle⟩ := Submodule.exists_le_ker_of_notMem hn
  let N := i+j
  let A (k : ℕ) : ℂ := (N.choose k : ℂ) * l (lin a b ^ k * lin c d ^ (N-k))
  have t (x : ℂ) : l ((x • lin a b + lin c d) ^ N) = 0 := by
    apply LinearMap.mem_ker.mp
    apply hle
    apply Submodule.subset_span
    refine ⟨x*a+c,x*b+d,N,?_⟩
    have he : x • lin a b + lin c d = lin (x*a+c) (x*b+d) := by
      ext1 p
      simp only [lin, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [he]
  have hz : (∑ k ∈ Finset.range (N+1), C (A k) * X^k) = 0 := by
    apply Polynomial.funext
    intro x
    rw [eval_zero, eval_finsetSum]
    refine Eq.trans ?_ (t x)
    rw [add_pow, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hu : (x • lin a b)^k * lin c d^(N-k) * (N.choose k : Plane → ℂ) =
        ((x^k) * (N.choose k : ℂ)) • (lin a b ^ k * lin c d ^ (N-k)) := by
      ext1 p
      simp only [Pi.mul_apply, Pi.pow_apply, Pi.smul_apply, smul_eq_mul, Pi.natCast_apply]
      ring
    rw [hu, map_smul, smul_eq_mul, eval_mul, eval_C, eval_pow, eval_X]
    dsimp [A]
    ring
  have eq : A i = 0 := by
    have h := congrArg (fun p : ℂ[X] => p.coeff i) hz
    have hi : i ∈ Finset.range (N+1) := Finset.mem_range.mpr (by dsimp [N]; omega)
    simpa [finsetSum_coeff, coeff_C_mul_X_pow, hi] using h
  have hi : (N.choose i : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show i ≤ N by dsimp [N]; omega)).ne'
  have he : N-i = j := by dsimp [N]; omega
  exact hl (by simpa only [he] using (mul_eq_zero.mp eq).resolve_left hi)

lemma span_power_mul {f g : Plane → ℂ} (hf : f ∈ Submodule.span ℂ powers)
    (hg : g ∈ Submodule.span ℂ powers) : f*g ∈ Submodule.span ℂ powers := by
  refine Submodule.span_induction₂ (p := fun x y _ _ => x*y ∈ Submodule.span ℂ powers)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hf hg
  · rintro _ _ ⟨a,b,m,rfl⟩ ⟨c,d,n,rfl⟩
    exact power_cross a b c d m n
  · intros; simp
  · intros; simp
  · intro x y z _ _ _ hx hy
    rw [add_mul]
    exact Submodule.add_mem _ hx hy
  · intro x y z _ _ _ hy hz
    rw [mul_add]
    exact Submodule.add_mem _ hy hz
  · intro r x y _ _ h
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ _ h
  · intro r x y _ _ h
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ _ h

lemma Biv.mem_span {f : Plane → ℂ} (hf : Biv f) :
    f ∈ Submodule.span ℂ powers := by
  induction hf with
  | const a =>
    have h : (1 : Plane → ℂ) ∈ Submodule.span ℂ powers :=
      Submodule.subset_span ⟨0,0,0,(pow_zero _).symm⟩
    convert Submodule.smul_mem _ a h using 1
    ext1 z
    simp
  | x => exact Submodule.subset_span ⟨1,0,1,by ext1 z; simp [lin]⟩
  | y => exact Submodule.subset_span ⟨0,1,1,by ext1 z; simp [lin]⟩
  | add _ _ ha hb => exact Submodule.add_mem _ ha hb
  | mul _ _ ha hb => exact span_power_mul ha hb

end

section

/-- Initial velocity of a continuous family of polynomial coordinate changes.
The divided differences have a jointly continuous extension across time zero. -/
def Motion (f : Plane → Plane) : Prop :=
  ∃ V W : ℂ → Plane → Plane, Continuous (Function.uncurry V) ∧
    Continuous (Function.uncurry W) ∧ (∀ p, V 0 p = f p) ∧ (∀ p, W 0 p = -f p) ∧
    ∀ t, ∃ a : Chart, (∀ p, a p = p + t • V t p) ∧ (∀ p, a.inv p = p + t • W t p)

namespace Motion
variable {f g : Plane → Plane}

lemma stationary : Motion (fun _ => 0) :=
  ⟨fun _ _ => 0, fun _ _ => 0, continuous_const, continuous_const, fun _ => rfl,
    by simp, fun t => ⟨.idC, by simp, fun p => by simp; rfl⟩⟩

lemma add (hf : Motion f) (hg : Motion g) : Motion (fun p => f p + g p) := by
  obtain ⟨U,R,hU,hR,u,r,au⟩ := hf
  obtain ⟨V,S,hV,hS,v,s,av⟩ := hg
  refine ⟨fun t p => U t p + V t (p + t • U t p),
    fun t p => S t p + R t (p + t • S t p), ?_, ?_, ?_, ?_, ?_⟩
  · exact hU.add (hV.comp (continuous_fst.prodMk (continuous_snd.add
      (continuous_fst.smul hU))))
  · exact hS.add (hR.comp (continuous_fst.prodMk (continuous_snd.add
      (continuous_fst.smul hS))))
  · simp [u,v]
  · simp [s,r,add_comm]
  · intro t
    obtain ⟨a,ha,hr⟩ := au t
    obtain ⟨b,hb,hs⟩ := av t
    refine ⟨a.thenC b, fun p => by simp only [Chart.thenC_apply,hb,ha,smul_add,add_assoc],?_⟩
    intro p
    change a.inv (b.inv p) = _
    simp only [hr,hs,smul_add,add_assoc]

lemma scale (hf : Motion f) (c : ℂ) : Motion (fun p => c • f p) := by
  obtain ⟨V,W,hV,hW,v,w,av⟩ := hf
  have ht : Continuous (fun p : ℂ × Plane => (p.1*c,p.2)) := by fun_prop
  refine ⟨fun t p => c • V (t*c) p,fun t p => c • W (t*c) p,
    (continuous_const (y := c)).smul (hV.comp ht),
    (continuous_const (y := c)).smul (hW.comp ht), by simp [v], by simp [w], ?_⟩
  intro t
  obtain ⟨a,ha,hb⟩ := av (t*c)
  exact ⟨a,fun p => by rw [ha,mul_smul], fun p => by rw [hb,mul_smul]⟩

end Motion

/-- A shear fixes the linear form on which its speed depends. -/
def glide (a b : ℂ) (q : ℂ → ℂ) (z : Plane) : Plane :=
  (z.1 + b * q (lin a b z), z.2 - a * q (lin a b z))

lemma glide_lin (a b : ℂ) (q : ℂ → ℂ) (z : Plane) :
    lin a b (glide a b q z) = lin a b z := by
  simp only [glide, lin]
  ring

lemma glide_cancel (a b : ℂ) (q r : ℂ → ℂ) (h : ∀ t, r t = -q t) :
    Function.LeftInverse (glide a b r) (glide a b q) := by
  intro x
  rw [glide,glide_lin,h,glide]
  ext1 <;> dsimp <;> ring

def shear (a b : ℂ) (q : ℂ → ℂ) (h : Biv (fun z => q (lin a b z))) : Chart :=
  ⟨⟨glide a b q, glide a b (-q), glide_cancel _ _ _ _ (fun _ => rfl),
      glide_cancel _ _ _ _ (fun _ => by simp)⟩,
      Biv.x.add (h.constMul _), Biv.y.sub (h.constMul _),
      Biv.x.add (h.neg.constMul _), Biv.y.sub (h.neg.constMul _)⟩

lemma shear_motion (a b c : ℂ) (n : ℕ) :
    Motion (fun z => (c * lin a b z ^ n * b, -(c * lin a b z ^ n * a))) := by
  let v : Plane → Plane := fun z => (c * lin a b z ^ n * b, -(c * lin a b z ^ n * a))
  have hv : Continuous v := by unfold v lin; fun_prop
  refine ⟨fun _ => v, fun _ z => -v z,hv.comp continuous_snd,hv.neg.comp continuous_snd,
    fun _ => rfl,fun _ => rfl, fun t =>
    ⟨shear a b (fun x => (t*c)*x^n) (((lin_biv a b).pow n).constMul _), fun p => ?_, fun p => ?_⟩⟩
  · change glide a b (fun x => (t*c)*x^n) p = p + t • v p
    ext1 <;> simp [glide,v] <;> ring
  · change glide a b (-(fun x : ℂ => (t*c)*x^n)) p = p + t • -v p
    ext1 <;> simp [glide,v] <;> ring

end

section

/-- The Hamiltonian vector field, specified using the two complex derivatives. -/
def Ham (f : Plane → ℂ) (v : Plane → Plane) : Prop :=
  ∀ p, HasDerivAt (fun y => f (p.1,y)) (v p).1 p.2 ∧
       HasDerivAt (fun x => f (x,p.2)) (-(v p).2) p.1

namespace Ham
variable {f g : Plane → ℂ} {v w : Plane → Plane}

lemma unique (hf : Ham f v) (hg : Ham f w) : v = w := by
  funext p
  exact Prod.ext ((hf p).1.unique (hg p).1) (neg_injective ((hf p).2.unique (hg p).2))

lemma add (hf : Ham f v) (hg : Ham g w) :
    Ham (fun z => f z + g z) (fun z => v z + w z) := by
  intro z
  exact ⟨(hf z).1.add (hg z).1, ((hf z).2.add (hg z).2).congr_deriv (by simp [add_comm])⟩

lemma scale (hf : Ham f v) (a : ℂ) : Ham (fun z => a * f z) (fun z => a • v z) := by
  intro z
  exact ⟨(hf z).1.const_mul a, ((hf z).2.const_mul a).congr_deriv (by simp)⟩

lemma mul (hf : Ham f v) (hg : Ham g w) :
    Ham (fun z => f z * g z) (fun z => g z • v z + f z • w z) := by
  intro z
  exact ⟨((hf z).1.mul (hg z).1).congr_deriv (by simp [mul_comm]),
    ((hf z).2.mul (hg z).2).congr_deriv (by simp [add_comm, mul_comm])⟩

lemma xy : Ham (fun p => p.1*p.2) (fun p => (p.1,-p.2)) := by
  intro z
  exact ⟨by simpa using (hasDerivAt_id' z.2).const_mul z.1,
    by simpa using (hasDerivAt_id' z.1).mul_const z.2⟩

lemma linpow (a b : ℂ) (n : ℕ) : Ham (lin a b ^ n)
    (fun z => ((n:ℂ)*lin a b z^(n-1)*b, -((n:ℂ)*lin a b z^(n-1)*a))) := by
  intro z
  have hy := (((hasDerivAt_id' z.2).const_mul b).const_add (a*z.1)).pow n
  have hx := (((hasDerivAt_id' z.1).const_mul a).add_const (b*z.2)).pow n
  exact ⟨hy.congr_deriv (by simp [lin]),hx.congr_deriv (by simp [lin])⟩

end Ham

lemma Biv.flow {f : Plane → ℂ} (hf : Biv f) :
    ∃ v, Ham f v ∧ Continuous v ∧ Motion v := by
  have hp := hf.mem_span
  clear hf
  induction hp using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨a,b,n,rfl⟩ := hg
    exact ⟨_,Ham.linpow a b n,by unfold lin; fun_prop,shear_motion a b _ _⟩
  | zero =>
    refine ⟨fun _ => 0,?_,continuous_const,Motion.stationary⟩
    intro z
    simp only [Pi.zero_apply,Prod.fst_zero,Prod.snd_zero,neg_zero]
    exact ⟨hasDerivAt_const _ _, hasDerivAt_const _ _⟩
  | add f g _ _ h k =>
    obtain ⟨v,hv,cv,mv⟩ := h
    obtain ⟨w,hw,cw,mw⟩ := k
    exact ⟨_,hv.add hw,cv.add cw,mv.add mw⟩
  | smul c f _ h =>
    obtain ⟨v,hv,cv,mv⟩ := h
    exact ⟨_,hv.scale c,(continuous_const (y := c)).smul cv,mv.scale c⟩

lemma Ham.motion {f : Plane → ℂ} {v : Plane → Plane} (hv : Ham f v) (hf : Biv f) :
    Motion v := by
  obtain ⟨w,hw,_,mw⟩ := hf.flow
  exact hv.unique hw ▸ mw

end

section

/-- A polynomial with superattracting fixed points at both zero and one. -/
def snap (x : ℂ) : ℂ := x^2 * (3 - 2*x)
def slope (x : ℂ) : ℂ := 6*x*(1-x)

lemma snap_small (x : ℂ) (hx : ‖x‖ ≤ 1/16) :
    ‖snap x‖ ≤ 1/2 * ‖x‖ ∧ ‖slope x‖ ≤ 1/2 := by
  have ha : ‖(3:ℂ) - 2*x‖ ≤ 4 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    norm_num
    linarith
  have hb : ‖(1:ℂ) - x‖ ≤ 5/4 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    linarith
  unfold snap slope
  rw [norm_mul, norm_pow, norm_mul, norm_mul]
  constructor
  · refine (mul_le_mul_of_nonneg_left ha (sq_nonneg _)).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hx (norm_nonneg x)]
  · refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
    norm_num
    linarith

lemma snap_bound {c x : ℂ} (hc : c = 0 ∨ c = 1) (h : ‖x-c‖ ≤ 1/16) :
    ‖snap x-c‖ ≤ 1/2 * ‖x-c‖ ∧ ‖slope x‖ ≤ 1/2 := by
  rcases hc with rfl|rfl
  · simpa using snap_small x (by simpa using h)
  · have h1 : ‖1-x‖ ≤ 1/16 := by rw [norm_sub_rev]; exact h
    have e := snap_small _ h1
    rw [show slope (1-x) = slope x by unfold slope; ring,
      show snap (1-x) = 1 - snap x by unfold snap; ring,
      norm_sub_rev, norm_sub_rev (1:ℂ) x] at e
    exact e

lemma snap_deriv {g : ℂ → ℂ} {z t : ℂ} (h : HasDerivAt g t z) :
    HasDerivAt (fun x => snap (g x)) (slope (g z)*t) z := by
  exact ((h.pow 2).mul ((h.const_mul 2).const_sub 3)).congr_deriv
    (by simp [slope]; ring)

lemma Ham.snap_rule {f : Plane → ℂ} {v : Plane → Plane} (h : Ham f v) :
    Ham (fun z => snap (f z)) (fun z => slope (f z) • v z) := by
  intro z
  exact ⟨snap_deriv (h z).1, (snap_deriv (h z).2).congr_deriv (by simp)⟩

lemma snap_many {f : Plane → ℂ} {v : Plane → Plane} (hf : Biv f) (h : Ham f v) (n : ℕ) :
    ∃ g w, Biv g ∧ Ham g w ∧ ∀ (z : Plane) (c : ℂ), (c = 0 ∨ c = 1) →
      ‖f z - c‖ ≤ 1/16 →
      ‖g z - c‖ ≤ 1/16 ∧ ‖g z - c‖ ≤ (1/2:ℝ)^n * ‖f z - c‖ ∧
        ‖w z‖ ≤ (1/2:ℝ)^n * ‖v z‖ := by
  induction n with
  | zero => exact ⟨f,v,hf,h,by intros; simp_all⟩
  | succ n ih =>
    obtain ⟨g,w,hg,hw,hbound⟩ := ih
    refine ⟨_,_,(hg.pow 2).mul ((Biv.const 3).sub (hg.constMul 2)),hw.snap_rule,?_⟩
    intro z c hc hz
    obtain ⟨h0,h1,h2⟩ := hbound z c hc hz
    obtain ⟨hs,hd⟩ := snap_bound hc h0
    refine ⟨hs.trans (by linarith),hs.trans ?_,?_⟩
    · rw [pow_succ',mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 (by norm_num)
    · rw [norm_smul,pow_succ',mul_assoc]
      exact mul_le_mul hd h2 (norm_nonneg _) (by norm_num)

end

section

/-- Uniformizing an open condition over a compact set of parameters. -/
lemma tube {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X}
    {K : Set Y} (hK : IsCompact K) {P : X → Y → Prop}
    (ho : IsOpen {u : X × Y | P u.1 u.2}) (h : ∀ y ∈ K, P x y) :
    ∀ᶠ u in 𝓝 x, ∀ y ∈ K, P u y := by
  obtain ⟨U,V,hu,_,hx,hv,hs⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := x)) hK ho (by
      rintro ⟨a,b⟩ ⟨rfl : a = x, hb⟩
      exact h b hb)
  filter_upwards [hu.mem_nhds (hx (mem_singleton x))] with u hU y hy
  exact hs (show (u,y) ∈ U ×ˢ V from ⟨hU,hv hy⟩)

def stretch (z : Plane) : Plane := (z.1,-z.2)

lemma stretch_norm (z : Plane) : ‖stretch z‖ = ‖z‖ := by
  simp [stretch, Prod.norm_def]

lemma stretch_dist (z w : Plane) : dist (stretch z) (stretch w) = dist z w := by
  simp [stretch, Prod.dist_eq]

lemma patch {K : Set Plane} (hK : IsCompact K) {f : Plane → ℂ} (hf : Biv f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v, Motion v ∧ ∀ z ∈ K, ∀ c : ℂ, (c = 0 ∨ c = 1) → ‖f z-c‖ ≤ 1/16 →
      ‖v z - c • stretch z‖ < ε := by
  obtain ⟨w,hw,cw,_⟩ := hf.flow
  let R : Plane → ℝ := fun z => ‖z‖ + ‖z.1*z.2‖ * ‖w z‖
  have hR : Continuous R := by unfold R; fun_prop
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hR.continuousOn
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num)
    (by norm_num)).mul_const B
  rw [zero_mul] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  obtain ⟨g,v,hg,hv,bound⟩ := snap_many hf hw n
  refine ⟨_,(Ham.xy.mul hv).motion ((Biv.x.mul Biv.y).mul hg),?_⟩
  intro z hz c hc h
  obtain ⟨_,hg',hv'⟩ := bound z c hc h
  change ‖g z • stretch z + (z.1*z.2) • v z - c • stretch z‖ < ε
  rw [add_sub_right_comm, ← sub_smul]
  calc
    _ ≤ ‖(g z-c) • stretch z‖ + ‖(z.1*z.2) • v z‖ := norm_add_le _ _
    _ ≤ (1/2:ℝ)^n * ‖z‖ + ‖z.1*z.2‖ * ((1/2:ℝ)^n * ‖w z‖) := by
      rw [norm_smul, norm_smul, stretch_norm]
      exact add_le_add (mul_le_mul_of_nonneg_right
        (hg'.trans (mul_le_of_le_one_right (by positivity) (by linarith))) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hv' (norm_nonneg _))
    _ = (1/2:ℝ)^n * R z := by unfold R; ring
    _ ≤ (1/2:ℝ)^n * B := mul_le_mul_of_nonneg_left
      ((show R z ≤ ‖R z‖ by rw [Real.norm_eq_abs]; exact le_abs_self _).trans (hB z hz)) (by positivity)
    _ < ε := hn

lemma velocity_error {K : Set Plane} (hK : IsCompact K)
    {V : ℂ → Plane → Plane} (hV : Continuous (Function.uncurry V))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ z ∈ K, dist (z + (t:ℂ) • V t z)
        (z + t • V 0 z) ≤ |t| * ε := by
  have ht : ∀ᶠ t : ℝ in 𝓝 0, ∀ z ∈ K, ‖V t z - V 0 z‖ < ε := by
    apply tube hK
    · have h1 : Continuous (fun p : ℝ × Plane => V p.1 p.2) :=
        hV.comp ((Complex.continuous_ofReal.comp continuous_fst).prodMk continuous_snd)
      have h2 : Continuous (fun p : ℝ × Plane => V 0 p.2) :=
        hV.comp ((continuous_const (y := (0:ℂ))).prodMk continuous_snd)
      exact isOpen_lt (h1.sub h2).norm continuous_const
    · intro z _
      simpa
  filter_upwards [ht] with t hh z hz
  have he : (t:ℂ) • V t z = t • V t z := by
    ext1 <;> simp [Complex.real_smul]
  rw [he,dist_add_left,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hh z hz).le (abs_nonneg _)

lemma Motion.approx {v : Plane → Plane} (hv : Motion v)
    {K : Set Plane} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ a : Chart,
      (∀ z ∈ K, dist (a z) (z + t • v z) ≤ |t| * ε) ∧
      (∀ z ∈ K, dist (a.inv z) (z + t • -v z) ≤ |t| * ε) := by
  obtain ⟨V,W,hV,hW,h0,k0,ha⟩ := hv
  filter_upwards [velocity_error hK hV hε,velocity_error hK hW hε] with t h k
  obtain ⟨a,af,ai⟩ := ha t
  refine ⟨a,fun z hz => ?_,fun z hz => ?_⟩
  · rw [af, ← h0]
    exact h z hz
  · rw [ai, ← k0]
    exact k z hz

end

section

open Metric

/-- An infinitesimal expansion on one compact set, keeping inverse images
near their starting points on the other one. -/
lemma simultaneous_step {L K : Set Plane} (hL : IsCompact L) (hK : IsCompact K)
    {f : Plane → ℂ} (hf : Biv f)
    (h1 : ∀ z ∈ L, ‖f z-1‖ < 1/16) (h0 : ∀ z ∈ K, ‖f z‖ < 1/16)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ ∀ᶠ t : ℝ in 𝓝 0, ∃ a : Chart,
      (∀ y ∈ L, ∀ x, dist x y ≤ δ →
        dist (a x) (y + t • stretch y) ≤ (1 + |t|) * dist x y + |t| * δ) ∧
      (∀ y ∈ K, ∀ x, dist x y ≤ δ →
        dist (a.inv x) y ≤ (1 + |t|) * dist x y + |t| * δ) := by
  obtain ⟨r,hr,hr'⟩ := hL.exists_cthickening_subset_open
    (show IsOpen {z | ‖f z-1‖ < 1/16} from
      isOpen_lt (hf.continuous.sub continuous_const).norm continuous_const)
    (fun z hz => h1 z hz)
  obtain ⟨s,hs,hs'⟩ := hK.exists_cthickening_subset_open
    (show IsOpen {z | ‖f z‖ < 1/16} from isOpen_lt hf.continuous.norm continuous_const)
    (fun z hz => h0 z hz)
  let δ := min (ε/2) (min r s)
  have hd : 0 < δ := by unfold δ; positivity
  have hε' : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let M := cthickening r L ∪ cthickening s K
  have cm : IsCompact M := hL.cthickening.union hK.cthickening
  obtain ⟨v,hv,hh⟩ := patch cm hf (half_pos hd)
  refine ⟨δ,hd,hε',?_⟩
  filter_upwards [hv.approx cm (half_pos hd)] with t ht
  obtain ⟨a,ha,hb⟩ := ht
  refine ⟨a,?_,?_⟩
  · intro y hy x hxy
    have hx : x ∈ cthickening r L := mem_cthickening_of_dist_le _ _ _ _ hy
      (hxy.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hx' : x ∈ M := Or.inl hx
    have hx'' : ‖f x-1‖ < 1/16 := hr' hx
    have hvx := hh x hx' 1 (Or.inr rfl) hx''.le
    rw [one_smul, ← dist_eq_norm] at hvx
    have hdv := (dist_triangle (v x) (stretch x) (stretch y)).trans
      (add_le_add hvx.le (stretch_dist x y).le)
    refine (dist_triangle _ (x + t • v x) _).trans ?_
    have hsm := dist_add_add_le x (t • v x) y (t • stretch y)
    rw [dist_smul₀,Real.norm_eq_abs] at hsm
    nlinarith [ha x hx', mul_le_mul_of_nonneg_left hdv (abs_nonneg t)]
  · intro y hy x hxy
    have hx : x ∈ cthickening s K := mem_cthickening_of_dist_le _ _ _ _ hy
      (hxy.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hx' : x ∈ M := Or.inr hx
    have hx'' : ‖f x‖ < 1/16 := hs' hx
    have hvx := hh x hx' 0 (Or.inl rfl) (by simpa using hx''.le)
    rw [zero_smul,sub_zero] at hvx
    have hvx' : dist (x + t • -v x) x ≤ |t| * (δ/2) := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,norm_neg,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hvx.le (abs_nonneg t)
    have j := (dist_triangle (a.inv x) (x + t • -v x) x).trans
      (add_le_add (hb x hx') hvx')
    refine (dist_triangle _ x _).trans ?_
    nlinarith [mul_nonneg (abs_nonneg t) (dist_nonneg (x := x) (y := y))]

end

section

/-- Error propagation for small steps over a total time of one half. -/
lemma steps_bound {a : Plane → Plane} {z : ℕ → Plane}
    {t δ : ℝ} (ht : 0 ≤ t) (hd : 0 < δ) {n : ℕ} (hn : (n:ℝ) * t = 1/2)
    (hm : ∀ j < n, ∀ x, dist x (z j) ≤ δ →
      dist (a x) (z (j+1)) ≤ (1+|t|) * dist x (z j) + |t| * δ) :
    dist (a^[n] (z 0)) (z n) ≤ δ := by
  have aux : ∀ j ≤ n, dist (a^[j] (z 0)) (z j) ≤ 2 * j * t * δ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have hle : j ≤ n := Nat.le_of_succ_le hj
      have cur := ih hle
      have hhalf : (j:ℝ) * t ≤ 1/2 :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) ht).trans hn.le
      have hδ : dist (a^[j] (z 0)) (z j) ≤ δ := by
        refine cur.trans ?_
        exact mul_le_of_le_one_left hd.le (by linarith)
      rw [Function.iterate_succ_apply',Nat.cast_succ]
      refine (hm j hj _ hδ).trans ?_
      rw [abs_of_nonneg ht]
      nlinarith [mul_le_mul_of_nonneg_left hδ ht]
  refine (aux n le_rfl).trans ?_
  rw [mul_assoc (2:ℝ) _ t,hn]
  linarith

lemma choose_step {P : ℝ → Prop} (h : ∀ᶠ t : ℝ in 𝓝 0, P t) :
    ∃ (n : ℕ) (t : ℝ), 0 < t ∧ (n:ℝ)*t = 1/2 ∧ P t := by
  have ht : Tendsto (fun n : ℕ => (1/2:ℝ)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨n,hn,hp⟩ := ((eventually_gt_atTop 0).and (ht.eventually h)).exists
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  exact ⟨n,_,by positivity,by field_simp,hp⟩

def along (t : ℝ) (z : ℂ) (j : ℕ) : Plane := (((1+t)^j:ℝ) • z,0)

lemma along_zero (t : ℝ) (z : ℂ) : along t z 0 = (z,0) := by simp [along]

lemma along_step (t : ℝ) (z : ℂ) (j : ℕ) :
    along t z (j+1) = along t z j + t • stretch (along t z j) := by
  ext1
  · simp only [along,stretch,Prod.fst_add,Prod.smul_fst,pow_succ',add_mul,
      one_mul, add_smul, mul_smul]
  · simp [along,stretch]

namespace Chart

def scaleX (d : ℝ) (hd : 0 < d) : Chart :=
  ⟨⟨fun p => (d⁻¹ • p.1,p.2),fun p => (d • p.1,p.2),
    fun p => by simp only [smul_inv_smul₀ hd.ne',Prod.mk.eta],
    fun p => by simp only [inv_smul_smul₀ hd.ne',Prod.mk.eta]⟩,
    by simp only [Complex.real_smul]; exact Biv.x.constMul _,.y,
    by simp only [Complex.real_smul]; exact Biv.x.constMul _,.y⟩

def repeated (a : Chart) : ℕ → Chart
  | 0 => .idC
  | n+1 => (a.repeated n).thenC a

lemma repeated_apply (a : Chart) (n : ℕ) (x : Plane) :
    a.repeated n x = a^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [repeated,thenC_apply,ih,Function.iterate_succ_apply']

end Chart

end

section

open Metric

def disk (r : ℝ) := closedBall (0 : ℂ) r
def flat (r : ℝ) : Set Plane := (fun z => (z,0)) '' disk r

lemma disk_compact (r : ℝ) : IsCompact (disk r) := isCompact_closedBall _ _

lemma flat_compact (r : ℝ) : IsCompact (flat r) :=
  (disk_compact r).image (continuous_id.prodMk continuous_const)

lemma disk_mem {z : ℂ} {r : ℝ} : z ∈ disk r ↔ ‖z‖ ≤ r := by
  simp [disk, mem_closedBall]

lemma disk_mono {s t : ℝ} (h : s ≤ t) : disk s ⊆ disk t := closedBall_subset_closedBall h

lemma expand_flat {r : ℝ} (hr : 0 < r) {K : Set Plane} (hK : IsCompact K)
    {f : Plane → ℂ} (hf : Biv f)
    (h1 : ∀ z ∈ flat r, ‖f z-1‖ < 1/16) (h0 : ∀ z ∈ K, ‖f z‖ < 1/16)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b : Chart, (∀ z ∈ disk r, dist (b.axis z) (z,0) < ε) ∧
      ∀ z ∈ disk (3/2*r), b.axis z ∉ K := by
  have dis : Disjoint K (flat r) := by
    rw [Set.disjoint_left]
    intro x hx hy
    have h := dist_triangle (1:ℂ) (f x) 0
    rw [dist_zero_right, dist_zero_right, dist_comm, dist_eq_norm, norm_one] at h
    linarith [h1 x hy,h0 x hx]
  obtain ⟨ρ,hρ,sep⟩ := dis.exists_cthickenings hK (flat_compact r).isClosed
  obtain ⟨δ,hd,hde,ha⟩ :=
    simultaneous_step (flat_compact r) hK hf h1 h0 (lt_min hε hρ)
  obtain ⟨n,t,ht,hn,a,hfwd,hback⟩ := choose_step ha
  let d := (1+t)^n
  have hd' : 0 < d := by unfold d; positivity
  have hd2 : 3/2 ≤ d :=
    (show 3/2 ≤ 1 + n*t by linarith).trans (one_add_mul_le_pow (by linarith) n)
  have small : ∀ z ∈ disk (3/2*r), d⁻¹ • z ∈ disk r := by
    intro z hz
    rw [disk_mem,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd'),
      inv_mul_le_iff₀ hd']
    exact (disk_mem.mp hz).trans (mul_le_mul_of_nonneg_right hd2 hr.le)
  let b := (Chart.scaleX d hd').thenC (a.repeated n)
  have hb (z : ℂ) : b.axis z = a^[n] (d⁻¹ • z,0) := by
    simp only [b,Chart.axis,Chart.thenC_apply,Chart.repeated_apply]
    rfl
  refine ⟨b,?_,?_⟩
  · intro z hz
    let w := d⁻¹ • z
    have hw (j : ℕ) (hj : j ≤ n) : along t w j ∈ flat r := by
      refine ⟨(1+t)^j • w, disk_mem.mpr ?_, rfl⟩
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (1+t)^j)]
      have hu : (1+t)^j ≤ d := pow_le_pow_right₀ (by linarith) hj
      refine (mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans ?_
      change d * ‖d⁻¹ • z‖ ≤ r
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd'),mul_inv_cancel_left₀ hd'.ne']
      exact disk_mem.mp hz
    have he := steps_bound (a := a.e) (z := along t w) ht.le hd hn (by
      intro j hj x hx
      rw [along_step]
      exact hfwd _ (hw j hj.le) x hx)
    have hlast : along t w n = (z,0) := by
      change (d • d⁻¹ • z, (0:ℂ)) = _
      rw [smul_inv_smul₀ hd'.ne']
    rw [hlast, along_zero] at he
    rw [hb]
    exact he.trans_lt (lt_min_iff.mp hde).1
  · intro z hz he
    have he' := steps_bound (a := a.inv.e) (z := fun _ => b.axis z)
      ht.le hd hn (fun _ _ => hback _ he)
    have hli : Function.LeftInverse a.inv.e a.e := fun p => a.inv_apply p
    have eq : a.inv^[n] (b.axis z) = (d⁻¹ • z,0) := by
      rw [hb]
      exact hli.iterate n _
    rw [eq] at he'
    exact Set.disjoint_left.mp sep
      (mem_cthickening_of_dist_le _ _ _ _ he (he'.trans (lt_min_iff.mp hde).2.le))
      (self_subset_cthickening _ (show (d⁻¹ • z,(0:ℂ)) ∈ flat r from
        ⟨_,small z hz,rfl⟩))

end

section

open Polynomial

lemma prod_close {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℂ, ‖x-1‖ < δ → ‖y-1‖ < δ → ‖x*y-1‖ < ε := by
  have h : Continuous (fun z : Plane => z.1*z.2) := by fun_prop
  obtain ⟨δ,hd,ha⟩ := Metric.continuousAt_iff.mp (h.continuousAt (x := ((1:ℂ),(1:ℂ)))) ε hε
  refine ⟨δ,hd,fun x y hx hy => ?_⟩
  have hj : dist (x,y) ((1:ℂ),(1:ℂ)) < δ := by
    rw [Prod.dist_eq,max_lt_iff,dist_eq_norm,dist_eq_norm]
    exact ⟨hx,hy⟩
  simpa only [one_mul,dist_eq_norm] using ha hj

/-- A factor vanishing at a prescribed point outside a disk can be uniformly
as close to one on the disk as desired. -/
lemma root_factor {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε)
    {a : ℂ} (ha : R < ‖a‖) :
    ∃ p : ℂ[X], p.eval a = 0 ∧ ∀ z ∈ disk R, ‖p.eval z - 1‖ < ε := by
  have hpos := hR.trans_lt ha
  have hne := norm_pos_iff.mp hpos
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg hR hpos.le) ((div_lt_one hpos).mpr ha)
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  refine ⟨1-(X * C a⁻¹)^n,by simp [hne],fun z hz => ?_⟩
  rw [eval_sub,eval_one,sub_right_comm,sub_self,zero_sub,norm_neg,eval_pow,eval_mul,
    eval_X,eval_C,norm_pow,norm_mul,norm_inv, ← div_eq_mul_inv]
  exact lt_of_le_of_lt (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (disk_mem.mp hz) hpos.le) n) hn

lemma flat_factor {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 < ε)
    {v : Plane} (hv : v ∉ flat r) :
    ∃ f : Plane → ℂ, Biv f ∧ f v = 0 ∧ ∀ z ∈ flat r, ‖f z-1‖ < ε := by
  by_cases h : v.2 = 0
  · have hl : r < ‖v.1‖ := by
      by_contra! hg
      exact hv ⟨v.1,disk_mem.mpr hg,Prod.ext rfl h.symm⟩
    obtain ⟨p,hp,hp'⟩ := root_factor hr hε hl
    exact ⟨_,Biv.x.eval p,hp,by rintro _ ⟨z,hz,rfl⟩; exact hp' z hz⟩
  · refine ⟨_,(Biv.const 1).sub (Biv.y.mulConst v.2⁻¹),by simp [h],?_⟩
    rintro _ ⟨z,hz,rfl⟩
    simpa

/-- Along a chart line, impose divisibility by the given polynomial. An
auxiliary univariate factor can absorb any roots outside the parameter disk. -/
def LiftAt (Q : Chart) (S : ℝ) (g : ℂ → ℂ) (f : Plane → ℂ) (ε : ℝ) : Prop :=
  ∃ u w : ℂ[X], (∀ z ∈ disk S, ‖w.eval z - 1‖ < ε) ∧
    ∀ z, f (Q.axis z) * w.eval z = g z * u.eval z

lemma factor_one {Q : Chart} {r S ε : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ S) (hε : 0 < ε)
    (sep : ∀ z ∈ disk S, Q.axis z ∉ flat r) (a : ℂ) :
    ∃ f, Biv f ∧ (∀ p ∈ flat r, ‖f p - 1‖ < ε) ∧
      LiftAt Q S (fun z => (X-C a).eval z) f ε := by
  by_cases ha : a ∈ disk S
  · obtain ⟨f,hf,h0,h⟩ := flat_factor hr hε (sep a ha)
    obtain ⟨p,hp⟩ := Q.eval_axis hf
    obtain ⟨u,hu⟩ := dvd_iff_isRoot.mpr (show p.IsRoot a from (hp a).trans h0)
    refine ⟨f,hf,h,u,1,by intro z _; simpa using hε,fun z => ?_⟩
    rw [← hp,hu,eval_mul,eval_one,mul_one]
  · obtain ⟨w,hw,hw'⟩ := root_factor hs hε
      (lt_of_not_ge (mt disk_mem.mpr ha))
    obtain ⟨u,hu⟩ := dvd_iff_isRoot.mpr (show w.IsRoot a from hw)
    refine ⟨_,Biv.const 1,by intro z _; simpa using hε,u,w,hw',fun z => ?_⟩
    rw [one_mul,hu,eval_mul]

end

section

open Polynomial

lemma factor_poly {Q : Chart} {r S : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ S)
    (sep : ∀ z ∈ disk S, Q.axis z ∉ flat r) (p : ℂ[X]) (hp : p ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f, Biv f ∧ (∀ z ∈ flat r, ‖f z - 1‖ < ε) ∧
      LiftAt Q S (fun z => p.eval z) f ε := by
  induction p using WellFounded.induction (measure Polynomial.natDegree).wf generalizing ε with
  | h p ih =>
    by_cases hn : p.natDegree = 0
    · have he := eq_C_of_natDegree_eq_zero hn
      have hc : p.coeff 0 ≠ 0 := C_ne_zero.mp (he ▸ hp : C (p.coeff 0) ≠ 0)
      refine ⟨_,Biv.const 1,fun _ _ => by simpa using hε,
        C (p.coeff 0)⁻¹,1,fun _ _ => by simpa using hε,fun z => ?_⟩
      have hv := congrArg (fun q : ℂ[X] => q.eval z) he
      simpa [hc] using (show (1:ℂ) = p.eval z * (p.coeff 0)⁻¹ by
        rw [show p.eval z = _ from hv, eval_C, mul_inv_cancel₀ hc])
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_root p
      (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hn)).ne'
    obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr ha
    have hq' : q ≠ 0 := by rintro rfl; simp [hq] at hp
    have hlt : q.natDegree < p.natDegree := by
      rw [hq,natDegree_mul (X_sub_C_ne_zero _) hq',natDegree_X_sub_C]
      omega
    obtain ⟨δ,hd,hprod⟩ := prod_close hε
    obtain ⟨f,hf,hf',u,w,hw,hu⟩ := factor_one hr hs hd sep a
    obtain ⟨g,hg,hg',v,l,hl,hv⟩ := ih q hlt hq' hd
    refine ⟨_,hf.mul hg,fun z hz => hprod _ _ (hf' z hz) (hg' z hz),u*v,w*l,?_,?_⟩
    · intro z hz
      rw [eval_mul]
      exact hprod _ _ (hw z hz) (hl z hz)
    · intro z
      simp only [hq,eval_mul]
      rw [mul_mul_mul_comm,hu,hv]
      ring

lemma LiftAt.mulBiv {Q : Chart} {S ε : ℝ} {g : ℂ → ℂ} {f h : Plane → ℂ}
    (hl : LiftAt Q S g f ε) (hh : Biv h) :
    LiftAt Q S g (fun z => f z * h z) ε := by
  obtain ⟨u,w,hw,hu⟩ := hl
  obtain ⟨p,hp⟩ := Q.eval_axis hh
  refine ⟨u*p,w,hw,fun z => ?_⟩
  rw [eval_mul,hp,mul_right_comm,hu,mul_assoc]

lemma many_factors {ι : Type} (s : Finset ι) (Q : ι → Chart)
    (g : ι → Plane → ℂ) {r S : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ S)
    (hg : ∀ i ∈ s, Biv (g i)) (hne : ∀ i ∈ s, ∃ z, g i ((Q i).axis z) ≠ 0)
    (sep : ∀ i ∈ s, ∀ z ∈ disk S, (Q i).axis z ∉ flat r) {ε : ℝ} (hε : 0 < ε) :
    ∃ f, Biv f ∧ (∀ z ∈ flat r, ‖f z - 1‖ < ε) ∧
       ∀ i ∈ s, LiftAt (Q i) S (fun z => g i ((Q i).axis z)) f (1/2) := by
  classical
  induction s using Finset.induction_on generalizing ε with
  | empty => exact ⟨_,Biv.const 1,fun _ _ => by simpa using hε,by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at hg hne sep ⊢
    obtain ⟨δ,hd,hprod⟩ := prod_close hε
    obtain ⟨p,hp⟩ := (Q i).eval_axis hg.1
    have hp' : p ≠ 0 := by
      obtain ⟨z,hz⟩ := hne.1
      intro he
      rw [← hp,he,eval_zero] at hz
      exact hz rfl
    obtain ⟨f,hf,hf',u,w,hw,hu⟩ := factor_poly hr hs sep.1 p hp'
      (lt_min hd (show (0:ℝ)<1/2 by norm_num))
    obtain ⟨a,ha,ha',hb⟩ := ih hg.2 hne.2 sep.2 hd
    have hfi : LiftAt (Q i) S (fun z => g i ((Q i).axis z)) f (1/2) :=
      ⟨u,w,fun z hz => (lt_min_iff.mp (hw z hz)).2,fun z => by simpa only [hp] using hu z⟩
    refine ⟨_,hf.mul ha,fun z hz => hprod _ _ (lt_min_iff.mp (hf' z hz)).1 (ha' z hz),
      hfi.mulBiv ha,fun j hj => ?_⟩
    simpa only [mul_comm] using (hb j hj).mulBiv hf

end

section

open Polynomial

lemma LiftAt.approx {Q : Chart} {S : ℝ} {g : ℂ → ℂ} {f : Plane → ℂ}
    (hl : LiftAt Q S g f (1/2)) (hf : Biv f) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : ℂ[X], ∀ z ∈ disk S, ‖f (Q.axis z) - g z * u.eval z‖ < ε := by
  obtain ⟨u,w,hw,hu⟩ := hl
  obtain ⟨B,hB⟩ := (disk_compact S).exists_bound_of_continuousOn
    (hf.continuous.comp Q.cont_axis).continuousOn
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num)
    (by norm_num)).mul_const B
  rw [zero_mul] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  refine ⟨u * (∑ i ∈ Finset.range n, (1-w)^i),fun z hz => ?_⟩
  have he := geom_sum_mul_neg (1-w.eval z) n
  rw [sub_sub_cancel] at he
  rw [eval_mul,← mul_assoc,← hu,eval_finsetSum]
  simp only [eval_pow,eval_sub,eval_one]
  rw [mul_assoc,mul_comm (w.eval z),he]
  rw [show f (Q.axis z) - f (Q.axis z) * (1-(1-w.eval z)^n) =
      (1-w.eval z)^n * f (Q.axis z) by ring, norm_mul,norm_pow,norm_sub_rev]
  exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hw z hz).le n)
    (hB z hz) (norm_nonneg _) (by positivity)).trans_lt hn

/-- Correct the approximate unit on each chart separately by a term
which vanishes on the other lines and on the horizontal line. -/
lemma correct_many {ι : Type} (s : Finset ι) (Q : ι → Chart)
    (g : ι → Plane → ℂ) {r S : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ S)
    (hg : ∀ i ∈ s, Biv (g i)) (hne : ∀ i ∈ s, ∃ z, g i ((Q i).axis z) ≠ 0)
    (h0 : ∀ i ∈ s, ∀ z ∈ flat r, g i z = 0)
    (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ z, g i ((Q j).axis z) = 0)
    (sep : ∀ i ∈ s, ∀ z ∈ disk S, (Q i).axis z ∉ flat r) {ε : ℝ} (hε : 0 < ε) :
    ∃ f, Biv f ∧ (∀ z ∈ flat r, ‖f z - 1‖ < ε) ∧
      ∀ i ∈ s, ∀ z ∈ disk S, ‖f ((Q i).axis z)‖ < ε := by
  classical
  obtain ⟨f,hf,h1,h⟩ := many_factors s Q g hr hs hg hne sep hε
  choose! u hu using fun i hi => (h i hi).approx hf hε
  let A := fun i z => g i z * (u i).eval (((Q i).inv z).1)
  have hA : Biv (fun z => ∑ i ∈ s, A i z) :=
    Biv.sum s A (fun i hi => (hg i hi).mul ((Q i).g₁.eval (u i)))
  refine ⟨_,hf.sub hA,?_,?_⟩
  · intro z hz
    have he : ∑ i ∈ s, A i z = 0 :=
      Finset.sum_eq_zero (fun i hi => by simp [A,h0 i hi z hz])
    simpa only [he,sub_zero] using h1 z hz
  · intro j hj z hz
    have he : ∑ i ∈ s, A i ((Q j).axis z) = A j ((Q j).axis z) :=
      Finset.sum_eq_single_of_mem j hj (fun i hi hij => by simp [A,hc i hi j hj hij])
    simp only [he]
    simp only [A,Chart.axis,Chart.inv_apply]
    exact hu j hj z hz

end

section

lemma finite_zeros (Q : Chart) {g : Plane → ℂ} (hg : Biv g)
    (hne : ∃ z, g (Q.axis z) ≠ 0) : {z | g (Q.axis z) = 0}.Finite := by
  obtain ⟨p,hp⟩ := Q.eval_axis hg
  obtain ⟨z,hz⟩ := hne
  have h : p ≠ 0 := by
    intro he
    rw [← hp,he,Polynomial.eval_zero] at hz
    exact hz rfl
  exact (Polynomial.finite_setOfPred_isRoot h).subset (fun a ha => (hp a).trans ha)

lemma separate_lines {ι : Type} (s : Finset ι) (Q : ι → Chart)
    {r S : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ S)
    (h0 : ∀ i ∈ s, ∃ z, ((Q i).axis z).2 ≠ 0)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∃ z, ((Q j).inv ((Q i).axis z)).2 ≠ 0)
    (sep : ∀ i ∈ s, ∀ z ∈ disk S, (Q i).axis z ∉ flat r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f, Biv f ∧ (∀ z ∈ flat r, ‖f z - 1‖ < ε) ∧
      ∀ i ∈ s, ∀ z ∈ disk S, ‖f ((Q i).axis z)‖ < ε := by
  classical
  let d (j : ι) (p : Plane) := ((Q j).inv p).2
  let g (i : ι) (p : Plane) := p.2 * ∏ j ∈ s.erase i, d j p
  have hb (j : ι) : Biv (d j) := (Q j).g₂
  refine correct_many s Q g hr hs (fun i _ =>
    Biv.y.mul (Biv.prod _ d (fun j _ => hb j))) ?_ ?_ ?_ sep hε
  · intro i hi
    let bad := fun j => {z | d j ((Q i).axis z) = 0}
    have h₁ : {z | ((Q i).axis z).2 = 0}.Finite := finite_zeros _ Biv.y (h0 i hi)
    have h₂ : (⋃ j ∈ (↑(s.erase i) : Set ι), bad j).Finite := by
      refine (s.erase i).finite_toSet.biUnion ?_
      intro j hj
      obtain ⟨hne,hj'⟩ := Finset.mem_erase.mp hj
      exact finite_zeros _ (hb j) (hd i hi j hj' hne.symm)
    obtain ⟨x,hx⟩ := (h₁.union h₂).exists_notMem
    refine ⟨x,mul_ne_zero (fun e => hx (Or.inl e)) ?_⟩
    exact Finset.prod_ne_zero_iff.mpr fun j hj e =>
      hx (.inr (mem_iUnion₂.mpr ⟨j,hj,e⟩))
  · rintro i _ _ ⟨z,_,rfl⟩
    simp [g]
  · intro i hi j hj hij z
    have hj' : j ∈ s.erase i := Finset.mem_erase.mpr ⟨hij.symm,hj⟩
    have h : d j ((Q j).axis z) = 0 := by simp [d,Chart.axis]
    unfold g
    rw [Finset.prod_eq_zero hj' h,mul_zero]

namespace Chart

def translate (p : Plane) : Chart :=
  ⟨⟨fun x => x+p,fun x => x-p,fun _ => add_sub_cancel_right _ _,
    fun _ => sub_add_cancel _ _⟩,
   Biv.x.add (Biv.const _),Biv.y.add (Biv.const _),
   Biv.x.sub (Biv.const _),Biv.y.sub (Biv.const _)⟩

@[simp] lemma translate_apply (p x : Plane) : translate p x = x+p := rfl
@[simp] lemma translate_inv (p x : Plane) : (translate p).inv x = x-p := rfl
@[simp] lemma inv_thenC (a b : Chart) (x : Plane) : (a.thenC b).inv x = a.inv (b.inv x) := rfl

lemma inv_axis (a : Chart) (p : Plane) (h : (a.inv p).2 = 0) :
    a.axis (a.inv p).1 = p := by
  rw [axis,← h,Prod.mk.eta,apply_inv]

/-- A nonhorizontal polynomial line cannot be invariant under a
nonzero horizontal translation, since every horizontal fiber is finite. -/
lemma shift_distinct (a : Chart) (h : (a.axis 1).2 ≠ (a.axis 0).2)
    {u : ℂ} (hu : u ≠ 0) : ∃ z, (a.inv (a.axis z + (u,0))).2 ≠ 0 := by
  by_contra! he
  let P (n : ℕ) := a.axis 0 + ((n:ℂ)*u,0)
  have hm : ∀ n : ℕ, ∃ z, a.axis z = P n := by
    intro n
    induction n with
    | zero => exact ⟨0,by simp [P]⟩
    | succ n ih =>
      obtain ⟨z,hz⟩ := ih
      have he' := a.inv_axis _ (he z)
      refine ⟨_,he'.trans ?_⟩
      rw [hz]
      ext1 <;> simp [P]
      ring
  choose f hf using hm
  have hin : Function.Injective f := by
    intro i j hij
    have hh : P i = P j := by rw [← hf, ← hf, hij]
    have eq := congrArg Prod.fst hh
    simp only [P,Prod.fst_add,add_right_inj] at eq
    exact_mod_cast mul_right_cancel₀ hu eq
  have hfin := finite_zeros a (Biv.y.sub (Biv.const (a.axis 0).2))
    ⟨1,sub_ne_zero.mpr h⟩
  apply (Set.infinite_range_of_injective hin)
  apply hfin.subset
  rintro _ ⟨n,rfl⟩
  simp [hf,P]
end Chart

end

section

lemma compact_close {X Y : Type*} [NormedAddCommGroup X] [MetricSpace Y]
    {K : Set X} (hK : IsCompact K) {f : X → Y} (hf : Continuous f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ K, ∀ w, dist w z < δ → dist (f w) (f z) < ε := by
  have ev : ∀ᶠ u in 𝓝 (0 : X), ∀ z ∈ K, dist (f (z+u)) (f z) < ε := by
    refine tube hK (P := fun u z => dist (f (z+u)) (f z) < ε) ?_ ?_
    · exact isOpen_lt ((hf.comp (continuous_snd.add continuous_fst)).dist
        (hf.comp continuous_snd)) continuous_const
    · intro z _
      simpa using hε
  obtain ⟨δ,hδ,he⟩ := Metric.eventually_nhds_iff.mp ev
  refine ⟨δ,hδ,fun z hz w hw => ?_⟩
  have h : dist (w-z) 0 < δ := by rwa [dist_zero_right,← dist_eq_norm]
  simpa using he h z hz

lemma stretch_chart {ι : Type} (P : Chart) (s : Finset ι) (Q : ι → Chart)
    {r S : ℝ} (hr : 0 < r) (hs : 0 ≤ S)
    (h0 : ∀ i ∈ s, ∃ z, ((Q i).axis z).2 ≠ 0)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∃ z, ((Q j).inv ((Q i).axis z)).2 ≠ 0)
    (sep : ∀ i ∈ s, ∀ z ∈ disk S, (Q i).axis z ∉ flat r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : Chart, (∀ z ∈ disk r, dist (R.axis z) (P.axis z) < ε) ∧
      ∀ i ∈ s, ∀ z ∈ disk (3/2*r), ∀ w ∈ disk S, R.axis z ≠ P ((Q i).axis w) := by
  obtain ⟨δ,hδ,hp⟩ := compact_close (flat_compact r) P.cont hε
  let K := ⋃ i ∈ (↑s : Set ι), (Q i).axis '' disk S
  have hK : IsCompact K := s.finite_toSet.isCompact_biUnion fun i _ =>
    (disk_compact S).image (Q i).cont_axis
  obtain ⟨f,hf,h1,h2⟩ := separate_lines s Q hr.le hs h0 hd sep (by norm_num : (0:ℝ)<1/16)
  have h3 : ∀ z ∈ K, ‖f z‖ < 1/16 := by
    intro z hz
    obtain ⟨i,hi,w,hw,rfl⟩ := mem_iUnion₂.mp hz
    exact h2 i hi w hw
  obtain ⟨b,hb,hb'⟩ := expand_flat hr hK hf h1 h3 hδ
  refine ⟨b.thenC P,fun z hz => hp _ ⟨z,hz,rfl⟩ _ (hb z hz),?_⟩
  intro i hi z hz w hw eq
  exact hb' z hz (mem_iUnion₂.mpr ⟨i,hi,w,hw,(P.e.injective eq).symm⟩)

def Apart (P Q : Chart) (E : Finset ℂ) (r S : ℝ) :=
  ∀ u ∈ E, ∀ z ∈ disk r, ∀ w ∈ disk S, P.axis z ≠ Q.axis w + (u,0)

lemma perturb (P Q : Chart) (E : Finset ℂ) {r S : ℝ}
    (sep : Apart P Q E r S) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : Chart, (∀ z ∈ disk r, dist (R.axis z) (P.axis z) < ε) ∧
      Apart R Q E r S ∧ ∀ u ∈ E, (R.inv (Q.axis 0 + (u,0))).2 ≠ 0 := by
  let v (c : ℂ) := (Chart.translate (0,c)).thenC P
  have hv (c z : ℂ) : (v c).axis z = P (z,c) := by simp [v,Chart.axis]
  have ev₁ : ∀ᶠ c in 𝓝 (0:ℂ), ∀ z ∈ disk r, dist (P (z,c)) (P.axis z) < ε := by
    refine tube (disk_compact r) (P := fun c z => dist (P (z,c)) (P.axis z) < ε) ?_ ?_
    · exact isOpen_lt ((P.cont.comp continuous_swap).dist
        (P.cont_axis.comp continuous_snd)) continuous_const
    · intro z _
      simpa [Chart.axis] using hε
  have ev₂ : ∀ᶠ c in 𝓝 (0:ℂ), ∀ u ∈ E, ∀ p ∈ disk r ×ˢ disk S,
      P (p.1,c) ≠ Q.axis p.2 + (u,0) := by
    refine (Finset.eventually_all E).mpr fun u hu => ?_
    refine tube ((disk_compact r).prod (disk_compact S))
      (P := fun c p => P (p.1,c) ≠ Q.axis p.2 + (u,0)) ?_ ?_
    · exact isOpen_ne_fun (P.cont.comp (continuous_snd.fst.prodMk continuous_fst))
        ((Q.cont_axis.comp continuous_snd.snd).add continuous_const)
    · exact fun p hp => sep u hu p.1 hp.1 p.2 hp.2
  have ev₃ : ∀ᶠ c in 𝓝[≠] (0:ℂ), ∀ u ∈ E, c ≠ (P.inv (Q.axis 0 + (u,0))).2 := by
    refine (Finset.eventually_all E).mpr fun u _ => ?_
    by_cases he : (P.inv (Q.axis 0 + (u,0))).2 = 0
    · rw [he]
      exact self_mem_nhdsWithin
    exact (eventually_ne_nhds (Ne.symm he)).filter_mono nhdsWithin_le_nhds
  obtain ⟨c,hc,h₁,h₂⟩ := (ev₃.and ((ev₁.and ev₂).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨v c,fun z hz => by rw [hv]; exact h₁ z hz,?_,?_⟩
  · intro u hu z hz w hw
    rw [hv]
    exact h₂ u hu (z,w) ⟨hz,hw⟩
  · intro u hu
    simp only [v,Chart.inv_thenC,Chart.translate_inv,Prod.snd_sub]
    exact sub_ne_zero.mpr (hc u hu).symm

end

section

def Inclined (Q : Chart) := (Q.axis 1).2 ≠ (Q.axis 0).2

lemma extend_one (P Q : Chart) (E : Finset ℂ) {r S : ℝ} (hr : 0 < r) (hs : 0 ≤ S)
    (hq : Inclined Q) (sep : Apart P Q E r S) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : Chart, (∀ z ∈ disk r, dist (R.axis z) (P.axis z) < ε) ∧
      Apart R Q E (3/2*r) S := by
  obtain ⟨T,ht,hs',h0⟩ := perturb P Q E sep (half_pos hε)
  let D (u : ℂ) := (Q.thenC (Chart.translate (u,0))).thenC T.inv
  have hD (u z : ℂ) : (D u).axis z = T.inv (Q.axis z + (u,0)) := rfl
  have h₁ : ∀ u ∈ E, ∃ z, ((D u).axis z).2 ≠ 0 := fun u hu => ⟨0,h0 u hu⟩
  have h₂ : ∀ u ∈ E, ∀ v ∈ E, u ≠ v → ∃ z, ((D v).inv ((D u).axis z)).2 ≠ 0 := by
    intro u _ v _ huv
    obtain ⟨z,hz⟩ := Q.shift_distinct hq (sub_ne_zero.mpr huv)
    have hh : Q.axis z + (u,0) - (v,0) = Q.axis z + (u-v,0) := by
      ext1 <;> simp [add_sub_assoc]
    refine ⟨z,?_⟩
    rw [hD]
    change (Q.inv (T (T.inv (Q.axis z + (u,0))) - (v,0))).2 ≠ 0
    rwa [Chart.apply_inv,hh]
  have h₃ : ∀ u ∈ E, ∀ w ∈ disk S, (D u).axis w ∉ flat r := by
    rintro u hu w hw ⟨z,hz,eq⟩
    rw [hD] at eq
    apply hs' u hu z hz w hw
    exact (congrArg T eq).trans (T.apply_inv _)
  obtain ⟨R,hR,hR'⟩ := stretch_chart T E D hr hs h₁ h₂ h₃ (half_pos hε)
  refine ⟨R,?_,?_⟩
  · intro z hz
    exact (dist_triangle _ (T.axis z) _).trans_lt
      ((add_lt_add (hR z hz) (ht z hz)).trans_eq (add_halves ε))
  · intro u hu z hz w hw
    have h := hR' u hu z hz w hw
    rwa [hD,Chart.apply_inv] at h

lemma extend_inclined (P Q : Chart) (E : Finset ℂ) {r S : ℝ}
    (hr : 1 ≤ r) (hs : 0 ≤ S) (hp : Inclined P) (hq : Inclined Q)
    (sep : Apart P Q E r S) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : Chart, Inclined R ∧ (∀ z ∈ disk r, dist (R.axis z) (P.axis z) < ε) ∧
      Apart R Q E (3/2*r) S := by
  let d := dist (P.axis 1).2 (P.axis 0).2
  have hd : 0 < d := dist_pos.mpr hp
  obtain ⟨R,hR,hR'⟩ := extend_one P Q E (by linarith) hs hq sep (lt_min hε (half_pos hd))
  refine ⟨R,?_,fun z hz => (lt_min_iff.mp (hR z hz)).1,hR'⟩
  have h (z : ℂ) (hz : ‖z‖ ≤ 1) : dist (R.axis z).2 (P.axis z).2 < d/2 := by
    have hh := (lt_min_iff.mp (hR z (disk_mem.mpr (hz.trans hr)))).2
    rw [Prod.dist_eq] at hh
    exact (max_lt_iff.mp hh).2
  intro he
  have hh := h 1 (by simp)
  rw [he,dist_comm] at hh
  exact ((dist_triangle _ (R.axis 0).2 _).trans_lt
    ((add_lt_add hh (h 0 (by simp))).trans_eq (add_halves d))).false

def Avoid (A B : ℂ → Plane) (r : ℝ) (x : ℝ) : Prop :=
  ∀ z ∈ disk r, ∀ w ∈ disk r, A z ≠ B w + ((x:ℂ)⁻¹,0)

lemma extend_pair (P Q : Chart) (E : Finset ℝ) {r : ℝ}
    (hr : 1 ≤ r) (hp : Inclined P) (hq : Inclined Q)
    (sep : ∀ x ∈ E, Avoid P.axis Q.axis r x) {ε : ℝ} (hε : 0 < ε) :
    ∃ R T : Chart, Inclined R ∧ Inclined T ∧
      (∀ z ∈ disk r, dist (R.axis z) (P.axis z) < ε) ∧
      (∀ w ∈ disk r, dist (T.axis w) (Q.axis w) < ε) ∧
      ∀ x ∈ E, Avoid R.axis T.axis (3/2*r) x := by
  classical
  have h : Apart P Q (E.image fun x : ℝ => (x:ℂ)⁻¹) r r := by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    exact sep x hx
  obtain ⟨R,hR,hr',h₁⟩ := extend_inclined P Q _ hr (by linarith) hp hq h hε
  have h' : Apart Q R (E.image fun x : ℝ => -(x:ℂ)⁻¹) r (3/2*r) := by
    intro u hu w hw z hz he
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    apply h₁ _ (Finset.mem_image_of_mem _ hx) z hz w hw
    rw [he]
    ext1 <;> simp
  obtain ⟨T,hT,ht',h₂⟩ := extend_inclined Q R _ hr (by linarith) hq hR h' hε
  refine ⟨R,T,hR,hT,hr',ht',?_⟩
  intro x hx z hz w hw he
  apply h₂ _ (Finset.mem_image_of_mem _ hx) w hw z hz
  rw [he]
  ext1 <;> simp

end

section

def band := Icc (2/3 : ℝ) (5/6)
def box := Icc (1/4 : ℝ) (1/2)

def Covers (U V : Set ℝ) := ∀ t ∈ band, ∃ x ∈ U, ∃ y ∈ V, t = x+y

lemma Covers.swap {U V : Set ℝ} (h : Covers U V) : Covers V U := by
  intro t ht
  obtain ⟨x,hx,y,hy,rfl⟩ := h t ht
  exact ⟨y,hy,x,hx,add_comm _ _⟩

lemma Covers.finite_left {U V : Set ℝ} (h : Covers U V) (hv : IsOpen V) :
    ∃ E : Finset ℝ, (↑E : Set ℝ) ⊆ U ∧ Covers E V := by
  let c (x : ℝ) := {t | t-x ∈ V}
  have ho (x : ℝ) (_ : x ∈ U) : IsOpen (c x) := hv.preimage (continuous_id.sub continuous_const)
  have hs : band ⊆ ⋃ x ∈ U, c x := by
    intro t ht
    obtain ⟨x,hx,y,hy,rfl⟩ := h t ht
    exact mem_iUnion₂.mpr ⟨x,hx,show x+y-x ∈ V by simpa⟩
  obtain ⟨E,he,hf,hc⟩ := (show IsCompact band from isCompact_Icc).elim_finite_subcover_image ho hs
  refine ⟨hf.toFinset,?_⟩
  rw [hf.coe_toFinset]
  refine ⟨he,?_⟩
  intro t ht
  obtain ⟨x,hx,htx⟩ := mem_iUnion₂.mp (hc ht)
  exact ⟨x,hx,t-x,htx,(add_sub_cancel _ _).symm⟩

structure Duo where
  A : Chart
  B : Chart
  ha : Inclined A
  hb : Inclined B
  U : Set ℝ
  op : IsOpen U
  bound : closure U ⊆ box

namespace Duo

def Safe (d : Duo) (r : ℝ) := ∀ x ∈ closure d.U, Avoid d.A.axis d.B.axis r x

def Near (d : Duo) (A B : ℂ → Plane) (r ε : ℝ) :=
  (∀ z ∈ disk r, dist (A z) (d.A.axis z) ≤ ε) ∧
  (∀ z ∈ disk r, dist (B z) (d.B.axis z) ≤ ε)

def Room (d : Duo) (r ε : ℝ) :=
  ∀ A B, d.Near A B r ε → ∀ x ∈ closure d.U, Avoid A B r x

lemma compact (d : Duo) : IsCompact (closure d.U) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure d.bound

lemma nz (d : Duo) {x : ℝ} (hx : x ∈ closure d.U) : (x:ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (show 0 < x from lt_of_lt_of_le (by norm_num) (d.bound hx).1).ne'

lemma safe_of_room {d : Duo} {r ε : ℝ} (h : d.Room r ε) (he : 0 ≤ ε) : d.Safe r :=
  h _ _ ⟨fun _ _ => by simpa,fun _ _ => by simpa⟩

lemma make_room (d : Duo) {r : ℝ} (hs : d.Safe r) :
    ∃ ε > 0, ∀ δ ≤ ε, d.Room r δ := by
  let K := (fun x : ℝ => (x:ℂ)⁻¹) '' (closure d.U)
  have hk : IsCompact K := d.compact.image_of_continuousOn
    (Complex.continuous_ofReal.continuousOn.inv₀ (fun _ hx => d.nz hx))
  have ev : ∀ᶠ t in 𝓝 (0:ℝ), ∀ p ∈ K ×ˢ (disk r ×ˢ disk r),
      2*t < dist (d.A.axis p.2.1) (d.B.axis p.2.2 + (p.1,0)) := by
    refine tube (hk.prod ((disk_compact r).prod (disk_compact r)))
      (P := fun t p => 2*t < dist (d.A.axis p.2.1) (d.B.axis p.2.2 + (p.1,0))) ?_ ?_
    · exact isOpen_lt (continuous_const.mul continuous_fst)
        ((d.A.cont_axis.comp continuous_snd.snd.fst).dist
          ((d.B.cont_axis.comp continuous_snd.snd.snd).add
            (continuous_snd.fst.prodMk continuous_const)))
    · rintro ⟨_,z,w⟩ ⟨⟨x,hx,rfl⟩,hz,hw⟩
      rw [mul_zero]
      exact dist_pos.mpr (hs x hx z hz w hw)
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp ev
  refine ⟨ε/2,half_pos hε,?_⟩
  intro δ hδ A B hn x hx z hz w hw he
  have ht : dist (ε/2) 0 < ε := by
    rwa [Real.dist_eq,sub_zero,abs_of_pos (half_pos hε),half_lt_self_iff]
  let u : Plane := ((x:ℂ)⁻¹,0)
  have hlow : 2*(ε/2) < dist (d.A.axis z) (d.B.axis w + u) :=
    h ht ((x:ℂ)⁻¹,z,w) ⟨⟨x,hx,rfl⟩,hz,hw⟩
  apply hlow.not_ge
  apply (dist_triangle _ (A z) _).trans
  rw [dist_comm _ (A z),he,dist_add_right]
  have ha := hn.1 z hz
  rw [he] at ha
  linarith [hn.2 w hw]

lemma grow {d : Duo} {r : ℝ} (hr : 1 ≤ r) (hs : d.Safe r) {V : Set ℝ}
    (hv : IsOpen V) (hc : Covers d.U V) {ε : ℝ} (hε : 0 < ε) :
    ∃ e : Duo, closure e.U ⊆ d.U ∧ Covers e.U V ∧
      d.Near e.A.axis e.B.axis r ε ∧ e.Safe (3/2*r) := by
  obtain ⟨E,hE,hc'⟩ := hc.finite_left hv
  obtain ⟨P,Q,hp,hq,h₁,h₂,h₃⟩ := extend_pair d.A d.B E hr d.ha d.hb
    (fun x hx => hs x (subset_closure (hE hx))) hε
  let s := 3/2*r
  have mem : d.U ∩ {x | Avoid P.axis Q.axis s x} ∈ 𝓝ˢ (↑E : Set ℝ) := by
    refine mem_nhdsSet_iff_forall.mpr fun x hx => inter_mem (d.op.mem_nhds (hE hx)) ?_
    have ev : ∀ᶠ u in 𝓝 (x:ℂ)⁻¹, ∀ p ∈ disk s ×ˢ disk s, P.axis p.1 ≠ Q.axis p.2 + (u,0) := by
      refine tube ((disk_compact s).prod (disk_compact s))
        (P := fun u p => P.axis p.1 ≠ Q.axis p.2 + (u,0)) ?_ ?_
      · exact isOpen_ne_fun (P.cont_axis.comp continuous_snd.fst)
          ((Q.cont_axis.comp continuous_snd.snd).add (continuous_fst.prodMk continuous_const))
      · exact fun p h => h₃ x hx p.1 h.1 p.2 h.2
    have ht := Complex.continuous_ofReal.continuousAt.inv₀ (d.nz (subset_closure (hE hx)))
    filter_upwards [ht.eventually ev] with y hy z hz w hw
    exact hy (z,w) ⟨hz,hw⟩
  obtain ⟨U,ho,hu,hu'⟩ := E.finite_toSet.isCompact.exists_isOpen_closure_subset mem
  have hsub := hu'.trans inter_subset_left
  let e : Duo := ⟨P,Q,hp,hq,U,ho,hsub.trans (subset_closure.trans d.bound)⟩
  refine ⟨e,hsub,?_,⟨fun z hz => (h₁ z hz).le,fun z hz => (h₂ z hz).le⟩,fun x hx => (hu' hx).2⟩
  intro t ht
  obtain ⟨x,hx,y,hy,he⟩ := hc' t ht
  exact ⟨x,hu hx,y,hy,he⟩

end Duo

end

section

def diagonal : Chart :=
  ⟨⟨fun p => (p.1,p.1+p.2),fun p => (p.1,p.2-p.1),
    fun _ => by simp, fun _ => by simp⟩,
   Biv.x,Biv.x.add Biv.y,Biv.x,Biv.y.sub Biv.x⟩

def vertical : Chart :=
  ⟨Equiv.prodComm _ _,Biv.y,Biv.x,Biv.y,Biv.x⟩

@[simp] lemma diagonal_axis (z : ℂ) : diagonal.axis z = (z,z) := by
  change (z,z+0) = _
  rw [add_zero]

@[simp] lemma vertical_axis (z : ℂ) : vertical.axis z = (0,z) := rfl

def initial : Duo :=
  ⟨diagonal,vertical,by simp [Inclined],by simp [Inclined],
    Ioo (1/4) (1/2),isOpen_Ioo,(closure_Ioo (by norm_num)).subset⟩

lemma initial_safe : initial.Safe 1 := by
  intro x hx z hz w _ he
  have h : (1/4:ℝ) ≤ x ∧ x ≤ 1/2 := initial.bound hx
  have hpos : 0 < x := by linarith
  have e : z = (x:ℂ)⁻¹ := by simpa [initial] using congrArg Prod.fst he
  apply (disk_mem.mp hz).not_gt
  rw [e,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos,one_lt_inv₀ hpos]
  linarith

lemma initial_covers : Covers initial.U initial.U := by
  intro t ht
  change (2/3:ℝ) ≤ t ∧ t ≤ 5/6 at ht
  have h : t/2 ∈ initial.U := by
    change (1/4:ℝ) < t/2 ∧ t/2 < 1/2
    constructor <;> linarith
  exact ⟨_,h,_,h,(add_halves t).symm⟩

/-- The future error on the current disks can be as large as the budget b. -/
structure Frame where
  r : ℝ
  b : ℝ
  L : Duo
  R : Duo
  big : 1 ≤ r
  pos : 0 < b
  cover : Covers L.U R.U
  left : L.Room r b
  right : R.Room r b

namespace Frame

lemma build (L R : Duo) {r ε : ℝ} (hr : 1 ≤ r) (he : 0 < ε)
    (hc : Covers L.U R.U) (hl : L.Safe r) (hr' : R.Safe r) :
    ∃ f : Frame, f.L = L ∧ f.R = R ∧ f.r = r ∧ f.b ≤ ε := by
  obtain ⟨a,ha,hl'⟩ := L.make_room hl
  obtain ⟨b,hb,hr''⟩ := R.make_room hr'
  let t := min ε (min a b)
  have ht : 0 < t := lt_min he (lt_min ha hb)
  exact ⟨⟨r,t,L,R,hr,ht,hc,hl' t ((min_le_right ..).trans (min_le_left ..)),
    hr'' t ((min_le_right ..).trans (min_le_right ..))⟩,rfl,rfl,rfl,min_le_left ..⟩

structure Step (f g : Frame) : Prop where
  grow : g.r = 3/2*f.r
  shrink : g.b ≤ f.b/2
  lsub : closure g.L.U ⊆ f.L.U
  rsub : closure g.R.U ⊆ f.R.U
  lnear : f.L.Near g.L.A.axis g.L.B.axis f.r (f.b/2)
  rnear : f.R.Near g.R.A.axis g.R.B.axis f.r (f.b/2)

lemma advance (f : Frame) : ∃ g, f.Step g := by
  obtain ⟨L,hl,hc,hl',hl''⟩ := Duo.grow f.big (Duo.safe_of_room f.left f.pos.le)
    f.R.op f.cover (half_pos f.pos)
  obtain ⟨R,hr,hc',hr',hr''⟩ := Duo.grow f.big (Duo.safe_of_room f.right f.pos.le)
    L.op hc.swap (half_pos f.pos)
  obtain ⟨g,eg,eg',eq,hle⟩ := build L R (by linarith [f.big]) (half_pos f.pos) hc'.swap hl'' hr''
  subst L R
  exact ⟨g,eq,hle,hl,hr,hl',hr'⟩

lemma chain {ε : ℝ} (he : 0 < ε) :
    ∃ F : ℕ → Frame, (F 0).L = initial ∧ (F 0).R = initial ∧ (F 0).r = 1 ∧
      (F 0).b ≤ ε ∧ ∀ n, (F n).Step (F (n+1)) := by
  obtain ⟨f,hl,hr,eq,hb⟩ := build initial initial le_rfl he initial_covers initial_safe initial_safe
  choose next hn using advance
  exact ⟨fun n => next^[n] f,hl,hr,eq,hb,fun n => by
    simp only [Function.iterate_succ_apply']; exact hn _⟩

lemma split {F : ℕ → Frame} (hs : ∀ n, (F n).Step (F (n+1))) {t : ℝ} (ht : t ∈ band) :
    ∃ x y, t = x+y ∧ (∀ n, x ∈ closure (F n).L.U) ∧ (∀ n, y ∈ closure (F n).R.U) := by
  let K (n : ℕ) := closure (F n).L.U ∩ (fun x => t-x) ⁻¹' closure (F n).R.U
  have hd (n : ℕ) : K (n+1) ⊆ K n := fun _ hx =>
    ⟨subset_closure ((hs n).lsub hx.1),subset_closure ((hs n).rsub hx.2)⟩
  have hn (n : ℕ) : (K n).Nonempty := by
    obtain ⟨x,hx,y,hy,he⟩ := (F n).cover t ht
    refine ⟨x,subset_closure hx,subset_closure ?_⟩
    change t-x ∈ _
    simpa [he]
  have hk (n : ℕ) : IsCompact (K n) :=
    (F n).L.compact.inter_right (isClosed_closure.preimage (continuous_const.sub continuous_id))
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K hd hn
    (hk 0) (fun n => (hk n).isClosed)
  exact ⟨x,t-x,(add_sub_cancel _ _).symm,fun n => (mem_iInter.mp hx n).1,
    fun n => (mem_iInter.mp hx n).2⟩

end Frame

end

section

lemma Chart.hol (P : Chart) : Differentiable ℂ P.axis := by
  obtain ⟨p,hp⟩ := P.eval_axis Biv.x
  obtain ⟨q,hq⟩ := P.eval_axis Biv.y
  have he : P.axis = fun z => (p.eval z,q.eval z) := by
    ext1 z
    rw [hp,hq]
  rw [he]
  exact p.differentiable.prodMk q.differentiable

namespace Frame

variable {F : ℕ → Frame}

lemma rad_mono (hs : ∀ n, (F n).Step (F (n+1))) :
    Monotone (fun n => (F n).r) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [(hs n).grow]
  linarith [(F n).big]

lemma large (hs : ∀ n, (F n).Step (F (n+1))) :
    Tendsto (fun n => (F n).r) atTop atTop := by
  refine tendsto_atTop_mono ?_ (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<3/2))
  intro n
  induction n with
  | zero => simpa using (F 0).big
  | succ n ih =>
    rw [pow_succ',(hs n).grow]
    exact mul_le_mul_of_nonneg_left ih (by norm_num)

lemma small (hs : ∀ n, (F n).Step (F (n+1))) :
    Tendsto (fun n => (F n).b) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_const (F 0).b
  rw [zero_mul] at h
  refine squeeze_zero (fun n => (F n).pos.le) ?_ h
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    linarith [(hs n).shrink]

lemma limit (hs : ∀ n, (F n).Step (F (n+1))) (P : ℕ → Chart)
    (h : ∀ n, ∀ z ∈ disk (F n).r, dist ((P (n+1)).axis z) ((P n).axis z) ≤ (F n).b/2) :
    ∃ A : ℂ → Plane, Differentiable ℂ A ∧
      ∀ n, ∀ z ∈ disk (F n).r, dist (A z) ((P n).axis z) ≤ (F n).b := by
  have bound (n m : ℕ) (hm : n ≤ m) (z : ℂ) (hz : z ∈ disk (F n).r) :
      dist ((P m).axis z) ((P n).axis z) + (F m).b ≤ (F n).b := by
    induction m,hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have he := h m z (disk_mono (rad_mono hs hm) hz)
      linarith [dist_triangle ((P (m+1)).axis z) ((P m).axis z) ((P n).axis z), (hs m).shrink]
  have c (z : ℂ) : CauchySeq fun n => (P n).axis z := by
    refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
    obtain ⟨n,hn,hb⟩ := (((large hs).eventually (eventually_ge_atTop ‖z‖)).and
      ((small hs).eventually (gt_mem_nhds hε))).exists
    refine ⟨n,fun m hm => ?_⟩
    exact (le_of_add_le_of_nonneg_left (bound n m hm z (disk_mem.mpr hn))
      (F m).pos.le).trans_lt hb
  choose A ha using fun z => cauchySeq_tendsto_of_complete (c z)
  have H (n : ℕ) (z : ℂ) (hz : z ∈ disk (F n).r) :
      dist (A z) ((P n).axis z) ≤ (F n).b := by
    refine le_of_tendsto ((ha z).dist tendsto_const_nhds) ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    exact le_of_add_le_of_nonneg_left (bound n m hm z hz) (F m).pos.le
  have lu : TendstoLocallyUniformly (fun n => (P n).axis) A atTop := by
    refine Metric.tendstoLocallyUniformly_iff.mpr fun ε hε z => ?_
    let r := ‖z‖+1
    have hr : disk r ∈ 𝓝 z := Metric.closedBall_mem_nhds_of_mem (by simp [Metric.mem_ball,r])
    refine ⟨_,hr,?_⟩
    filter_upwards [(large hs).eventually (eventually_ge_atTop r),
      (small hs).eventually (gt_mem_nhds hε)] with n hn hb w hw
    exact (H n w (disk_mono hn hw)).trans_lt hb
  exact ⟨A,differentiableOn_univ.mp ((tendstoLocallyUniformlyOn_univ.mpr lu).differentiableOn
    (.of_forall fun n => (P n).hol.differentiableOn) isOpen_univ),H⟩

end Frame

end

section

structure Curves where
  A : ℂ → Plane
  B : ℂ → Plane
  ha : Differentiable ℂ A
  hb : Differentiable ℂ B
  close : initial.Near A B 1 (1/32)

def Curves.omitSet (C : Curves) (x : ℂ) :=
  x ≠ 0 ∧ ∀ z w, C.A z ≠ C.B w + (x⁻¹,0)

lemma Frame.extract {F : ℕ → Frame} (hs : ∀ n, (F n).Step (F (n+1)))
    (s : Frame → Duo) (hi : s (F 0) = initial) (hr : (F 0).r = 1) (he : (F 0).b ≤ 1/32)
    (hroom : ∀ f, (s f).Room f.r f.b)
    (hn : ∀ n, (s (F n)).Near (s (F (n+1))).A.axis (s (F (n+1))).B.axis (F n).r ((F n).b/2)) :
    ∃ C : Curves, ∀ x : ℝ, (∀ n, x ∈ closure (s (F n)).U) → C.omitSet x := by
  obtain ⟨A,hA,h₁⟩ := limit hs (fun n => (s (F n)).A) (fun n => (hn n).1)
  obtain ⟨B,hB,h₂⟩ := limit hs (fun n => (s (F n)).B) (fun n => (hn n).2)
  have h (n : ℕ) : (s (F n)).Near A B (F n).r (F n).b := ⟨h₁ n,h₂ n⟩
  have h' := h 0
  rw [hi,hr] at h'
  let C : Curves := ⟨A,B,hA,hB,fun z hz => (h'.1 z hz).trans he,
    fun z hz => (h'.2 z hz).trans he⟩
  refine ⟨C,fun x hx => ⟨(s (F 0)).nz (hx 0),?_⟩⟩
  intro z w
  obtain ⟨n,hn⟩ := ((large hs).eventually (eventually_ge_atTop (max ‖z‖ ‖w‖))).exists
  exact hroom (F n) _ _ (h n) x (hx n) z (disk_mem.mpr ((le_max_left ..).trans hn))
    w (disk_mem.mpr ((le_max_right ..).trans hn))

/-- Synchronized approximation keeps a whole interval in the sum of
two sets of omitted translation parameters. -/
theorem synchronized :
    ∃ C D : Curves, ∀ t ∈ band, ∃ x y : ℝ, t = x+y ∧ C.omitSet x ∧ D.omitSet y := by
  obtain ⟨F,hl,hr,hr',he,hs⟩ := Frame.chain (by norm_num : (0:ℝ) < 1/32)
  obtain ⟨C,hC⟩ := Frame.extract hs Frame.L hl hr' he Frame.left (fun n => (hs n).lnear)
  obtain ⟨D,hD⟩ := Frame.extract hs Frame.R hr hr' he Frame.right (fun n => (hs n).rnear)
  refine ⟨C,D,fun t ht => ?_⟩
  obtain ⟨x,y,heq,hx,hy⟩ := Frame.split hs ht
  exact ⟨x,y,heq,hC x hx,hD y hy⟩

end

section

open Metric
open scoped NNReal

lemma small_error {f : ℂ → Plane} (hf : Differentiable ℂ f)
    (hb : ∀ z ∈ disk 1, ‖f z‖ ≤ 1/32) {z w : ℂ}
    (hz : z ∈ disk (1/2)) (hw : w ∈ disk (1/2)) :
    dist (f z) (f w) ≤ (1/16) * dist z w := by
  have hd (c : ℂ) (hc : c ∈ disk (1/2)) : ‖deriv f c‖ ≤ 1/16 := by
    have hu : ∀ u ∈ sphere c (1/2), ‖f u‖ ≤ 1/32 := by
      intro u hu
      apply hb u
      rw [disk_mem,← dist_zero_right]
      exact (dist_triangle _ c _).trans (by
        rw [mem_sphere.mp hu,dist_zero_right]
        linarith [disk_mem.mp hc])
    exact (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (by norm_num) hf.diffContOnCl hu).trans (by norm_num)
  rw [dist_eq_norm,dist_eq_norm]
  exact Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ => hf x)
    hd (convex_closedBall _ _) hw hz

def flipLine (p : Plane) : Plane := (p.1,p.1-p.2)

lemma flipLine_invol : Function.Involutive flipLine := by
  intro p
  simp [flipLine]

lemma flipLine_lip (p q : Plane) : dist (flipLine p) (flipLine q) ≤ 2 * dist p q := by
  rw [Prod.dist_eq,Prod.dist_eq]
  have hx := le_max_left (dist p.1 q.1) (dist p.2 q.2)
  have hy := le_max_right (dist p.1 q.1) (dist p.2 q.2)
  exact max_le (by simp only [flipLine]; linarith [dist_nonneg (x:=p.1) (y:=q.1)])
    ((dist_sub_sub_le _ _ _ _).trans (by linarith))

lemma flipLine_bound (p : Plane) : ‖flipLine p‖ ≤ 2 * ‖p‖ := by
  have hz : flipLine 0 = 0 := by simp [flipLine]
  simpa only [hz,dist_zero_right] using flipLine_lip p 0

lemma transverse {f g : ℂ → Plane} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h₁ : ∀ z ∈ disk 1, ‖f z‖ ≤ 1/32) (h₂ : ∀ z ∈ disk 1, ‖g z‖ ≤ 1/32)
    {a : Plane} (ha : ‖a‖ ≤ 1/8) :
    ∃ p : Plane, flipLine p + (f p.1 - g p.2) = a := by
  let K := closedBall (0:Plane) (1/2)
  have mem {p : Plane} (hp : p ∈ K) : p.1 ∈ disk (1/2) ∧ p.2 ∈ disk (1/2) := by
    simpa only [K,mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff,disk_mem] using hp
  let T (p : Plane) := flipLine (a - (f p.1 - g p.2))
  have tm : MapsTo T K K := by
    intro p hp
    rw [mem_closedBall,dist_zero_right]
    apply (flipLine_bound _).trans
    have h := disk_mono (by norm_num : (1/2:ℝ) ≤ 1)
    linarith [norm_sub_le a (f p.1 - g p.2),norm_sub_le (f p.1) (g p.2),
      h₁ p.1 (h (mem hp).1),h₂ p.2 (h (mem hp).2)]
  have tc : ContractingWith (1/4 : ℝ≥0) (MapsTo.restrict T K K tm) := by
    refine ⟨by norm_num,lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro p q
    change dist (T p) (T q) ≤ ((↑(1/4:ℝ≥0)):ℝ) * dist (p:Plane) (q:Plane)
    apply (flipLine_lip _ _).trans
    rw [dist_sub_left]
    norm_num only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    have h₃ := small_error hf h₁ (mem p.2).1 (mem q.2).1
    have h₄ := small_error hg h₂ (mem p.2).2 (mem q.2).2
    rw [Prod.dist_eq (x := p.val) (y := q.val)]
    linarith [dist_sub_sub_le (f p.val.1) (g p.val.2) (f q.val.1) (g q.val.2),
      le_max_left (dist p.val.1 q.val.1) (dist p.val.2 q.val.2),
      le_max_right (dist p.val.1 q.val.1) (dist p.val.2 q.val.2)]
  obtain ⟨p,_,he,_⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete tm tc (mem_closedBall_self (by norm_num)) (edist_ne_top _ _)
  have e : flipLine (a - (f p.1 - g p.2)) = p := he
  have eq := congrArg flipLine e
  rw [flipLine_invol] at eq
  exact ⟨p,by rw [← eq,sub_add_cancel]⟩

lemma Curves.bounded (C : Curves) {x : ℂ} (hx : C.omitSet x) : ‖x‖ ≤ 8 := by
  by_contra! h
  have ha : ‖(x⁻¹,(0:ℂ))‖ ≤ 1/8 := by
    simp only [Prod.norm_def,norm_inv,norm_zero,max_le_iff]
    exact ⟨by simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<8) h.le,
      by norm_num⟩
  have h₁ (z : ℂ) (hz : z ∈ disk 1) : ‖C.A z - diagonal.axis z‖ ≤ 1/32 := by
    rw [← dist_eq_norm]
    exact C.close.1 _ hz
  have h₂ (z : ℂ) (hz : z ∈ disk 1) : ‖C.B z - vertical.axis z‖ ≤ 1/32 := by
    rw [← dist_eq_norm]
    exact C.close.2 _ hz
  obtain ⟨p,hp⟩ := transverse (C.ha.sub diagonal.hol) (C.hb.sub vertical.hol) h₁ h₂ ha
  have he : flipLine p = diagonal.axis p.1 - vertical.axis p.2 := by
    simp [flipLine,Prod.mk_sub_mk]
  apply hx.2 p.1 p.2
  simp only [Pi.sub_apply,he] at hp
  rw [← hp]
  abel

end

section

open OMA.S_mo_200265 FirstOrder FirstOrder.Language

/-- Predicates and functions with no parameters in the graph expansion. -/
def Pred (F : ℂ → ℂ) {α : Type} (p : (α → ℂ) → Prop) : Prop :=
  let _ := structureOf F
  (∅ : Set ℂ).Definable ringWithGraph {v | p v}

def Fn (F : ℂ → ℂ) {α : Type} (f : (α → ℂ) → ℂ) : Prop :=
  let _ := structureOf F
  (∅ : Set ℂ).DefinableFun ringWithGraph f

def Named (F g : ℂ → ℂ) : Prop := Fn F (fun v : Unit → ℂ => g (v ()))

variable {F : ℂ → ℂ} {α β : Type} {p q : (α → ℂ) → Prop} {f g : (α → ℂ) → ℂ}

namespace Pred

lemma conj (hp : Pred F p) (hq : Pred F q) : Pred F (fun v => p v ∧ q v) := by
  let _ := structureOf F
  exact Set.Definable.inter hp hq

lemma disj (hp : Pred F p) (hq : Pred F q) : Pred F (fun v => p v ∨ q v) := by
  let _ := structureOf F
  exact Set.Definable.union hp hq

lemma neg (hp : Pred F p) : Pred F (fun v => ¬p v) := by
  let _ := structureOf F
  exact Set.Definable.compl hp

lemma congr (hp : Pred F p) (e : ∀ v, p v ↔ q v) : Pred F q :=
  (funext fun v => propext (e v) : p = q) ▸ hp

lemma imp (hp : Pred F p) (hq : Pred F q) : Pred F (fun v => p v → q v) :=
  (hp.neg.disj hq).congr (fun _ => or_iff_not_imp_left.trans (by simp))

lemma ex {r : (α → ℂ) → ℂ → Prop}
    (h : Pred F (fun v : α ⊕ Unit → ℂ => r (v ∘ Sum.inl) (v (.inr ())))) :
    Pred F (fun v => ∃ z, r v z) := by
  let _ := structureOf F
  have hv : Pred F (fun v => ∃ u : Unit → ℂ, r v (u ())) :=
    Set.Definable.exists_of_finite h
  exact hv.congr fun _ => ⟨fun ⟨u,hu⟩ => ⟨_,hu⟩,fun ⟨z,hz⟩ => ⟨fun _ => z,hz⟩⟩

lemma all {r : (α → ℂ) → ℂ → Prop}
    (h : Pred F (fun v : α ⊕ Unit → ℂ => r (v ∘ Sum.inl) (v (.inr ())))) :
    Pred F (fun v => ∀ z, r v z) := by
  let _ := structureOf F
  have hv : Pred F (fun v => ∀ u : Unit → ℂ, r v (u ())) :=
    Set.Definable.forall_of_finite h
  exact hv.congr fun _ => ⟨fun H z => H (fun _ => z),fun H u => H (u ())⟩

lemma params {s : Set ℂ} (hp : Pred F (fun v : Fin 1 → ℂ => v 0 ∈ s)) :
    DefinableIn F s := by
  let _ := structureOf F
  exact Set.Definable.mono hp (empty_subset _)
end Pred

namespace Fn

lemma var (i : α) : Fn F (fun v => v i) := by
  let _ := structureOf F
  exact ringWithGraph.definableFun_var i

lemma eq (hf : Fn F f) (hg : Fn F g) : Pred F (fun v => f v = g v) := by
  let _ := structureOf F
  exact Set.DefinableFun.ofPred_eq hf hg

lemma ne (hf : Fn F f) (hg : Fn F g) : Pred F (fun v => f v ≠ g v) := (hf.eq hg).neg

lemma comp [Finite α] (hf : Fn F f) {k : (β → ℂ) → α → ℂ}
    (hk : ∀ i, Fn F (fun v => k v i)) : Fn F (fun v => f (k v)) := by
  let _ := structureOf F
  exact Set.DefinableFun.comp hk hf

lemma relabel (hf : Fn F f) (k : α → β) : Fn F (fun v => f (v ∘ k)) := by
  let _ := structureOf F
  exact Set.Definable.preimage_comp (Option.map k) hf

lemma zero : Fn F (fun _ : α → ℂ => 0) := by
  let _ := structureOf F
  have h : Fn F (fun _ : Fin 0 → ℂ => 0) :=
    Set.DefinableFun.fun_symbol (L := ringWithGraph) (.inl Ring.zeroFunc)
  exact h.comp (k := fun _ _ => 0) (fun i => Fin.elim0 i)

lemma one : Fn F (fun _ : α → ℂ => 1) := by
  let _ := structureOf F
  have h : Fn F (fun _ : Fin 0 → ℂ => 1) :=
    Set.DefinableFun.fun_symbol (L := ringWithGraph) (.inl Ring.oneFunc)
  exact h.comp (k := fun _ _ => 0) (fun i => Fin.elim0 i)

lemma neg (hf : Fn F f) : Fn F (fun v => -f v) := by
  let _ := structureOf F
  have h : Fn F (fun v : Fin 1 → ℂ => -v 0) :=
    Set.DefinableFun.fun_symbol (L := ringWithGraph) (.inl Ring.negFunc)
  exact h.comp (k := fun v _ => f v) (fun _ => hf)

lemma add (hf : Fn F f) (hg : Fn F g) : Fn F (fun v => f v + g v) := by
  let _ := structureOf F
  have h : Fn F (fun v : Fin 2 → ℂ => v 0 + v 1) :=
    Set.DefinableFun.fun_symbol (L := ringWithGraph) (.inl Ring.addFunc)
  exact h.comp (k := fun v => ![f v,g v]) (by intro i; fin_cases i; exact hf; exact hg)

lemma mul (hf : Fn F f) (hg : Fn F g) : Fn F (fun v => f v * g v) := by
  let _ := structureOf F
  have h : Fn F (fun v : Fin 2 → ℂ => v 0 * v 1) :=
    Set.DefinableFun.fun_symbol (L := ringWithGraph) (.inl Ring.mulFunc)
  exact h.comp (k := fun v => ![f v,g v]) (by intro i; fin_cases i; exact hf; exact hg)

lemma sub (hf : Fn F f) (hg : Fn F g) : Fn F (fun v => f v - g v) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma sq (hf : Fn F f) : Fn F (fun v => f v ^ 2) := by
  simpa only [pow_two] using hf.mul hf

lemma nat (n : ℕ) : Fn F (fun _ : α → ℂ => (n:ℂ)) := by
  induction n with
  | zero => simpa using (zero (F:=F) (α:=α))
  | succ n ih => simpa using ih.add one
end Fn

lemma Named.apply {h : ℂ → ℂ} (hh : Named F h) (hf : Fn F f) :
    Fn F (fun v => h (f v)) :=
  Fn.comp (k := fun v _ => f v) hh (fun _ => hf)

lemma named_self (hf : Differentiable ℂ F) : Named F F := by
  let _ := structureOf F
  let R : ringWithGraph.Relations 2 := .inr GraphRel.graph
  unfold Named Fn
  apply Set.empty_definableFun_iff.mpr
  refine ⟨Relations.formula₂ R (.var (some ())) (.var none),?_⟩
  ext v
  rw [mem_ofPred_eq,Formula.realize_rel₂]
  change F (v (some ())) = v none ↔ IsRegular F (v (some ())) ∧ F (v (some ())) = v none
  exact (and_iff_right (hf.analyticAt _)).symm

end

section

def mix (f g : ℂ → ℂ) (z : ℂ) := f (z^2) + z * g (z^2)

def encode (f g : ℂ → ℂ) := mix (mix f g) (fun z => g (z+1))

def evenTest (h : ℂ → ℂ) (x y : ℂ) :=
  ∃ z : ℂ, z^2 = x ∧ h z + h (-z) = y+y

def oddTest (h : ℂ → ℂ) (x y : ℂ) :=
  ∃ z : ℂ, z^2 = x ∧ z ≠ 0 ∧ h z - h (-z) = z*(y+y)

variable {F f g h : ℂ → ℂ}

lemma even_eq (x y : ℂ) : evenTest (mix f g) x y ↔ f x = y := by
  have he (z : ℂ) : mix f g z + mix f g (-z) = y+y ↔ f (z^2) = y := by
    have hh : mix f g z + mix f g (-z) = 2 * f (z^2) := by
      simp only [mix,neg_sq]
      ring
    rw [hh,← two_mul,mul_right_inj' (by norm_num : (2:ℂ) ≠ 0)]
  constructor
  · rintro ⟨z,rfl,hz⟩
    exact (he z).mp hz
  · intro hx
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq x (by decide : 0 < 2)
    exact ⟨z,hz,(he z).mpr (hz.symm ▸ hx)⟩

lemma odd_eq (x y : ℂ) : oddTest (mix f g) x y ↔ x ≠ 0 ∧ g x = y := by
  have he (z : ℂ) (hz : z ≠ 0) :
      mix f g z - mix f g (-z) = z*(y+y) ↔ g (z^2) = y := by
    have hh : mix f g z - mix f g (-z) = z * (2 * g (z^2)) := by
      simp only [mix,neg_sq]
      ring
    rw [hh,mul_right_inj' hz,← two_mul,mul_right_inj' (by norm_num : (2:ℂ) ≠ 0)]
  constructor
  · rintro ⟨z,rfl,hz,hz'⟩
    exact ⟨pow_ne_zero _ hz,(he z hz).mp hz'⟩
  · rintro ⟨hx,hy⟩
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq x (by decide : 0 < 2)
    have hn : z ≠ 0 := fun eq => hx (by rw [← hz,eq]; norm_num)
    exact ⟨z,hz,hn,(he z hn).mpr (hz.symm ▸ hy)⟩

lemma def_even {α : Type} {u v : (α → ℂ) → ℂ} (hh : Named F h) (hu : Fn F u) (hv : Fn F v) :
    Pred F (fun a => evenTest h (u a) (v a)) := by
  unfold evenTest
  apply Pred.ex
  have z := Fn.var (F:=F) (Sum.inr () : α ⊕ Unit)
  have y := hv.relabel (β := α ⊕ Unit) Sum.inl
  exact (z.sq.eq (hu.relabel Sum.inl)).conj
    (((hh.apply z).add (hh.apply z.neg)).eq (y.add y))

lemma def_odd {α : Type} {u v : (α → ℂ) → ℂ} (hh : Named F h) (hu : Fn F u) (hv : Fn F v) :
    Pred F (fun a => oddTest h (u a) (v a)) := by
  unfold oddTest
  apply Pred.ex
  have z := Fn.var (F:=F) (Sum.inr () : α ⊕ Unit)
  have y := hv.relabel (β := α ⊕ Unit) Sum.inl
  exact (z.sq.eq (hu.relabel Sum.inl)).conj ((z.ne Fn.zero).conj
    (((hh.apply z).sub (hh.apply z.neg)).eq (z.mul (y.add y))))

lemma named_left (hm : Named F (mix f g)) : Named F f := by
  have h := def_even hm (Fn.var (some ())) (Fn.var none)
  exact Pred.congr h (fun v => even_eq _ _)

lemma named_both (he : Named F (encode f g)) : Named F f ∧ Named F g := by
  have hm : Named F (mix f g) := named_left he
  refine ⟨named_left hm,?_⟩
  have x := Fn.var (F:=F) (some ())
  have y := Fn.var (F:=F) (none : Option Unit)
  have h := (def_odd hm x y).disj ((x.eq Fn.zero).conj (def_odd he Fn.one.neg y))
  have iff (x y : ℂ) : (oddTest (mix f g) x y ∨ (x = 0 ∧ oddTest (encode f g) (-1) y)) ↔
      g x = y := by
    simp only [encode,odd_eq]
    by_cases hx : x = 0 <;> simp [hx]
  exact Pred.congr h (fun v => iff _ _)

lemma diff_mix (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) :
    Differentiable ℂ (mix f g) :=
  (hf.comp (differentiable_id.pow 2)).add (differentiable_id.mul (hg.comp (differentiable_id.pow 2)))

lemma encode_list (l : List (ℂ → ℂ)) (hl : ∀ f ∈ l, Differentiable ℂ f) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
      ∀ H : ℂ → ℂ, Named H G → ∀ f ∈ l, Named H f := by
  induction l with
  | nil => exact ⟨id,differentiable_id,by simp⟩
  | cons f l ih =>
    obtain ⟨g,hg,hn⟩ := ih (fun a ha => hl a (List.mem_cons_of_mem _ ha))
    have hf := hl f List.mem_cons_self
    refine ⟨encode f g,diff_mix (diff_mix hf hg)
      (hg.comp (differentiable_id.add (differentiable_const 1))),?_⟩
    intro H h a ha
    obtain ⟨h₁,h₂⟩ := named_both h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h₁
    exact hn H h₂ a ha

end

section

def intSin (z : ℂ) := Complex.sin (z * Real.pi)
def integers := Set.range ((↑) : ℤ → ℂ)
def reals := Set.range ((↑) : ℝ → ℂ)

lemma intSin_zero (z : ℂ) : intSin z = 0 ↔ z ∈ integers := by
  rw [intSin,Complex.sin_eq_zero_iff]
  exact exists_congr fun k =>
    (mul_left_inj' (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)).trans eq_comm

def witnesses (C D : Curves) (t : ℂ) :=
  ∃ x y : ℂ, C.omitSet x ∧ D.omitSet y ∧ t = 6*(x+y)-4

lemma witnesses_bound {C D : Curves} {t : ℂ} (ht : witnesses C D t) : |t.im| ≤ 96 := by
  obtain ⟨x,y,hx,hy,rfl⟩ := ht
  have h₁ := abs_le.mp ((Complex.abs_im_le_norm x).trans (C.bounded hx))
  have h₂ := abs_le.mp ((Complex.abs_im_le_norm y).trans (D.bounded hy))
  norm_num [Complex.sub_im,Complex.mul_im,Complex.add_im]
  have hu : |x.im+y.im| ≤ 16 := abs_le.mpr (by constructor <;> linarith)
  linarith

def HasBand (C D : Curves) :=
  ∀ t ∈ band, ∃ x y : ℝ, t = x+y ∧ C.omitSet x ∧ D.omitSet y

lemma witnesses_interval {C D : Curves} (h : HasBand C D) (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
    witnesses C D u := by
  have ht : (u+4)/6 ∈ band := by
    change (2/3:ℝ) ≤ (u+4)/6 ∧ (u+4)/6 ≤ 5/6
    constructor <;> linarith [hu.1,hu.2]
  obtain ⟨x,y,e,hx,hy⟩ := h _ ht
  refine ⟨x,y,hx,hy,?_⟩
  have he : u = 6*(x+y)-4 := by linarith
  exact_mod_cast he

/-- The integer translates test the imaginary part at all scales. -/
def realTest (C D : Curves) (z : ℂ) :=
  ∀ n : ℂ, n ∈ integers → ∃ m : ℂ, m ∈ integers ∧ witnesses C D (n*z-m)

lemma real_iff {C D : Curves} (h : HasBand C D) (z : ℂ) :
    realTest C D z ↔ z ∈ reals := by
  constructor
  · intro hz
    refine ⟨z.re,Complex.ext rfl ?_⟩
    rw [Complex.ofReal_im]
    by_contra he
    have hp : 0 < |z.im| := abs_pos.mpr (Ne.symm he)
    obtain ⟨n,hn⟩ := exists_nat_gt (96/|z.im|)
    obtain ⟨_,⟨m,rfl⟩,hm⟩ := hz (n:ℂ) ⟨n,by simp⟩
    have hb := witnesses_bound hm
    simp only [Complex.sub_im,Complex.mul_im,Complex.intCast_im,Complex.natCast_re,
      Complex.natCast_im,zero_mul,add_zero,sub_zero,abs_mul,Nat.abs_cast] at hb
    exact ((div_lt_iff₀ hp).mp hn).not_ge hb
  · rintro ⟨x,rfl⟩ _ ⟨n,rfl⟩
    let u := (n:ℝ)*x
    let m := ⌊u⌋
    have hw : u-(m:ℝ) ∈ Icc (0:ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le u),by linarith [Int.lt_floor_add_one u]⟩
    refine ⟨m,⟨m,rfl⟩,?_⟩
    simpa [u] using witnesses_interval h _ hw

def Curves.Readable (C : Curves) (F : ℂ → ℂ) :=
  Named F (fun z => (C.A z).1) ∧ Named F (fun z => (C.A z).2) ∧
  Named F (fun z => (C.B z).1) ∧ Named F (fun z => (C.B z).2)

variable {α : Type} {F : ℂ → ℂ} {f : (α → ℂ) → ℂ} {C D : Curves}

lemma def_int (hs : Named F intSin) (hf : Fn F f) :
    Pred F (fun v => f v ∈ integers) :=
  ((hs.apply hf).eq Fn.zero).congr (fun _ => intSin_zero _)

lemma def_omitted (hc : C.Readable F) (hf : Fn F f) :
    Pred F (fun v => C.omitSet (f v)) := by
  let p (x : ℂ) := ∃ u : ℂ, x*u = 1 ∧ ∀ z w : ℂ,
    ¬ ((C.A z).1 = (C.B w).1 + u ∧ (C.A z).2 = (C.B w).2)
  have he (x : ℂ) : p x ↔ C.omitSet x := by
    have e (u z w : ℂ) : C.A z = C.B w + (u,0) ↔
        (C.A z).1 = (C.B w).1 + u ∧ (C.A z).2 = (C.B w).2 := by
      simp [Prod.ext_iff]
    constructor
    · rintro ⟨u,hu,h⟩
      have hn : x ≠ 0 := by intro he; simp [he] at hu
      have eq : u = x⁻¹ := mul_left_cancel₀ hn (hu.trans (mul_inv_cancel₀ hn).symm)
      subst u
      exact ⟨hn,fun z w hh => h z w ((e _ _ _).mp hh)⟩
    · exact fun ⟨hx,h⟩ => ⟨_,mul_inv_cancel₀ hx,fun z w hh => h z w ((e _ _ _).mpr hh)⟩
  refine Pred.congr (p := fun v => p (f v)) ?_ (fun _ => he _)
  unfold p
  apply Pred.ex
  refine Pred.conj (((hf.relabel Sum.inl).mul (Fn.var (.inr ()))).eq Fn.one) ?_
  apply Pred.all
  apply Pred.all
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hc
  have u := Fn.var (F:=F) (Sum.inl (.inl (.inr ())) : ((α ⊕ Unit) ⊕ Unit) ⊕ Unit)
  have z := Fn.var (F:=F) (Sum.inl (.inr ()) : ((α ⊕ Unit) ⊕ Unit) ⊕ Unit)
  have w := Fn.var (F:=F) (Sum.inr () : ((α ⊕ Unit) ⊕ Unit) ⊕ Unit)
  exact (((h₁.apply z).eq ((h₃.apply w).add u)).conj ((h₂.apply z).eq (h₄.apply w))).neg

lemma def_witness (hc : C.Readable F) (hd : D.Readable F) (hf : Fn F f) :
    Pred F (fun v => witnesses C D (f v)) := by
  unfold witnesses
  apply Pred.ex
  apply Pred.ex
  have x := Fn.var (F:=F) (Sum.inl (.inr ()) : (α ⊕ Unit) ⊕ Unit)
  have y := Fn.var (F:=F) (Sum.inr () : (α ⊕ Unit) ⊕ Unit)
  have s := (hf.relabel Sum.inl).relabel (Sum.inl : α ⊕ Unit → (α ⊕ Unit) ⊕ Unit)
  refine (def_omitted hc x).conj ((def_omitted hd y).conj ?_)
  simpa only [Nat.cast_ofNat,Function.comp_apply] using s.eq (((Fn.nat 6).mul (x.add y)).sub (Fn.nat 4))

lemma def_real (hc : C.Readable F) (hd : D.Readable F) (hs : Named F intSin)
    (h : HasBand C D) (hf : Fn F f) : Pred F (fun v => f v ∈ reals) := by
  refine Pred.congr (p := fun v => realTest C D (f v)) ?_ (fun _ => real_iff h _)
  unfold realTest
  apply Pred.all
  refine (def_int hs (Fn.var (Sum.inr ()))).imp ?_
  apply Pred.ex
  have n := Fn.var (F:=F) (Sum.inl (.inr ()) : (α ⊕ Unit) ⊕ Unit)
  have m := Fn.var (F:=F) (Sum.inr () : (α ⊕ Unit) ⊕ Unit)
  have s := (hf.relabel Sum.inl).relabel (Sum.inl : α ⊕ Unit → (α ⊕ Unit) ⊕ Unit)
  exact (def_int hs m).conj (def_witness hc hd ((n.mul s).sub m))

end

section

open OMA.S_mo_200265 FirstOrder FirstOrder.Language Cardinal

variable {F : ℂ → ℂ} {σ : ℂ ≃+* ℂ}

/-- An automorphism commuting with an entire function is an automorphism
of the graph expansion, hence preserves each parameter-free formula. -/
lemma Pred.invariant {α : Type} {p : (α → ℂ) → Prop}
    (hp : Pred F p) (hf : Differentiable ℂ F) (hs : Commutes F σ) (v : α → ℂ) :
    p (σ ∘ v) ↔ p v := by
  let _ := structureOf F
  let e : ℂ ≃[ringWithGraph] ℂ :=
    { σ.toEquiv with
      map_fun' := by
        intro n f w
        rcases f with f | f
        · change ringFunc n at f
          cases f with
          | add => exact map_add σ (w 0) (w 1)
          | mul => exact map_mul σ (w 0) (w 1)
          | neg => exact map_neg σ (w 0)
          | zero => exact map_zero σ
          | one => exact map_one σ
        · exact Empty.elim f
      map_rel' := by
        intro n r w
        rcases r with r | r
        · exact Empty.elim r
        change GraphRel n at r
        cases r
        change (IsRegular F (σ (w 0)) ∧ F (σ (w 0)) = σ (w 1)) ↔
          (IsRegular F (w 0) ∧ F (w 0) = w 1)
        rw [← (hs _).1,← (hs _).2 (hf.analyticAt _),σ.injective.eq_iff] }
  obtain ⟨φ,hφ⟩ := Set.empty_definable_iff.mp hp
  have he (w : α → ℂ) : p w ↔ φ.Realize w := Set.ext_iff.mp hφ w
  rw [he,he]
  exact StrongHomClass.realize_formula e φ

lemma fixes_reals (hs : ∀ x : ℝ, σ x ∈ reals) (x : ℝ) : σ x = x := by
  choose f h using hs
  let g : ℝ →+* ℝ :=
    { toFun := f
      map_one' := Complex.ofReal_injective (by rw [h,Complex.ofReal_one,map_one])
      map_zero' := Complex.ofReal_injective (by rw [h,Complex.ofReal_zero,map_zero])
      map_mul' := fun a b => Complex.ofReal_injective (by
        change (f (a*b):ℂ) = ↑(f a * f b)
        rw [h,Complex.ofReal_mul,Complex.ofReal_mul,h,h,map_mul])
      map_add' := fun a b => Complex.ofReal_injective (by
        change (f (a+b):ℂ) = ↑(f a + f b)
        rw [h,Complex.ofReal_add,Complex.ofReal_add,h,h,map_add]) }
  exact (h x).symm.trans (congrArg Complex.ofReal (Real.ringHom_apply g x))

lemma rigid (hf : Differentiable ℂ F)
    (hr : Pred F (fun v : Fin 1 → ℂ => v 0 ∈ reals))
    (hi : Named F (fun _ => Complex.I)) (hs : Commutes F σ) :
    σ = RingEquiv.refl ℂ := by
  have h₁ (x : ℝ) : σ x ∈ reals :=
    (hr.invariant hf hs (fun _ => x)).mpr ⟨x,rfl⟩
  have h₂ : Pred F (fun v : Fin 1 → ℂ => Complex.I = v 0) :=
    (hi.apply (Fn.var 0)).eq (Fn.var 0)
  have h₃ : Complex.I = σ Complex.I :=
    (h₂.invariant hf hs (fun _ => Complex.I)).mpr rfl
  ext1 z
  change σ z = z
  calc
    σ z = σ (↑z.re + ↑z.im * Complex.I) := congrArg σ (Complex.re_add_im z).symm
    _ = z := by rw [map_add,map_mul,fixes_reals h₁,fixes_reals h₁,← h₃,Complex.re_add_im]

lemma unique_commuting (hf : Differentiable ℂ F)
    (hr : Pred F (fun v : Fin 1 → ℂ => v 0 ∈ reals))
    (hi : Named F (fun _ => Complex.I)) :
    #{σ : ℂ ≃+* ℂ // Commutes F σ} = 1 := by
  let _ : Nonempty {σ : ℂ ≃+* ℂ // Commutes F σ} :=
    ⟨RingEquiv.refl ℂ,fun _ => ⟨Iff.rfl,fun _ => rfl⟩⟩
  let _ : Subsingleton {σ : ℂ ≃+* ℂ // Commutes F σ} :=
    ⟨fun x y => Subtype.ext ((rigid hf hr hi x.property).trans (rigid hf hr hi y.property).symm)⟩
  exact Cardinal.mk_eq_one _

end

section

open OMA.S_mo_200265 Cardinal

/-- There is one entire function whose graph expansion defines the
integers and the reals without parameters and is rigid. -/
theorem counterexample :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      Pred F (fun v : Fin 1 → ℂ => v 0 ∈ integers) ∧
      Pred F (fun v : Fin 1 → ℂ => v 0 ∈ reals) ∧
      #{σ : ℂ ≃+* ℂ // Commutes F σ} = 1 := by
  obtain ⟨C,D,h⟩ := synchronized
  let l : List (ℂ → ℂ) := [intSin,fun _ => Complex.I,
    fun z => (C.A z).1,fun z => (C.A z).2,fun z => (C.B z).1,fun z => (C.B z).2,
    fun z => (D.A z).1,fun z => (D.A z).2,fun z => (D.B z).1,fun z => (D.B z).2]
  have hs : Differentiable ℂ intSin :=
    Complex.differentiable_sin.comp (differentiable_id.mul (differentiable_const _))
  have hd : ∀ f ∈ l, Differentiable ℂ f := by
    simp only [l,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨hs,differentiable_const _,C.ha.fst,C.ha.snd,C.hb.fst,C.hb.snd,
      D.ha.fst,D.ha.snd,D.hb.fst,D.hb.snd⟩
  obtain ⟨F,hf,hn⟩ := encode_list l hd
  have h₁ := hn F (named_self hf)
  simp only [l,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at h₁
  obtain ⟨hz,hi,a,b,c,d,e,f,g,k⟩ := h₁
  have hc : C.Readable F := ⟨a,b,c,d⟩
  have hd' : D.Readable F := ⟨e,f,g,k⟩
  have hr := def_real hc hd' hz h (Fn.var (0 : Fin 1))
  exact ⟨F,hf,def_int hz (Fn.var 0),hr,unique_commuting hf hr hi⟩

theorem refutation :
    ¬ (∀ F : ℂ → ℂ, MeromorphicNFOn F Set.univ →
      DefinableIn F (Set.range ((↑) : ℤ → ℂ)) →
        ¬ DefinableIn F (Set.range ((↑) : ℝ → ℂ)) ∧
          #{σ : ℂ ≃+* ℂ // Commutes F σ} = (2 : Cardinal) ^ (2 : Cardinal) ^ ℵ₀) := by
  obtain ⟨F,hf,hz,hr,_⟩ := counterexample
  intro h
  exact (h F (AnalyticOnNhd.meromorphicNFOn (fun z _ => hf.analyticAt z))
    (Pred.params hz)).1 (Pred.params hr)

end

end
end EntireCode

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_200265.main) := by
  exact EntireCode.refutation
