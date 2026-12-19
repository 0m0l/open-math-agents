import OMAReductions.R_opg_c_r_stability_conjecture_R1

/-!
# Periodic density and fixed-iterate hyperbolicity

Topological conjugacy transports the periodic and nonwandering sets.
A uniformly contracting iterate and a common bound at one step
give the full exponential estimates on the invariant tangent splitting.

Credit: @pRizz.
-/

namespace StabilityBlocks
open Function Set OMA.S_opg_c_r_stability_conjecture

private theorem conj_iterate {X Y : Type} (h : X → Y) (f : X → X) (g : Y → Y)
    (hc : ∀ x, h (f x)=g (h x)) (n : ℕ) (x : X) :
    h ((f^[n]) x)=(g^[n]) (h x) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterate_succ_apply',hc,ih]

private theorem inverse_conj {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) (f : X → X) (g : Y → Y) (hc : ∀ x, h (f x)=g (h x)) (y : Y) :
    h.symm (g y) = f (h.symm y) := by
  apply h.injective
  rw [h.apply_symm_apply,hc,h.apply_symm_apply]

theorem periodic_image {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) (f : X → X) (g : Y → Y) (hc : ∀ x, h (f x)=g (h x)) :
    h '' periodic f = periodic g := by
  ext y
  constructor
  · rintro ⟨x,⟨n,hn,hx⟩,rfl⟩
    exact ⟨n,hn,(conj_iterate h f g hc n x).symm.trans (congrArg h hx)⟩
  · rintro ⟨n,hn,hy⟩
    refine ⟨h.symm y,⟨n,hn,?_⟩,h.apply_symm_apply _⟩
    exact (conj_iterate h.symm g f (inverse_conj h f g hc) n y).symm.trans (congrArg h.symm hy)

private theorem nonwandering_maps {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) (f : X → X) (g : Y → Y) (hc : ∀ x, h (f x)=g (h x))
    {x : X} (hx : x ∈ nonwandering f) : h x ∈ nonwandering g := by
  intro U hU hxU
  obtain ⟨n,hn,y,hy,hy'⟩ := hx (h ⁻¹' U) (hU.preimage h.continuous) hxU
  refine ⟨n,hn,h y,hy,?_⟩
  rw [← conj_iterate h f g hc]
  exact hy'

theorem nonwandering_image {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) (f : X → X) (g : Y → Y) (hc : ∀ x, h (f x)=g (h x)) :
    h '' nonwandering f = nonwandering g := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact nonwandering_maps h f g hc hx
  · intro hy
    exact ⟨h.symm y,nonwandering_maps h.symm g f (inverse_conj h f g hc) hy,h.apply_symm_apply _⟩

theorem nonwandering_invariant {M : Type} [TopologicalSpace M] (h : M ≃ₜ M) :
    MapsTo h (nonwandering h) (nonwandering h) ∧
      MapsTo h.symm (nonwandering h) (nonwandering h) := by
  have hcomm : ∀ x, h (h x)=h (h x) := fun _ => rfl
  exact ⟨fun _ hx => nonwandering_maps h h h hcomm hx,
    fun _ hx => nonwandering_maps h.symm h h (inverse_conj h h h hcomm) hx⟩

theorem isClosed_nonwandering {X : Type} [TopologicalSpace X] (f : X → X) :
    IsClosed (nonwandering f) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  change ¬ (∀ U : Set X, IsOpen U → x ∈ U →
    ∃ n : ℕ, 0<n ∧ ∃ y ∈ U, (f^[n]) y ∈ U) at hx
  push Not at hx
  obtain ⟨U,hU,hxU,hw⟩ := hx
  refine Filter.mem_of_superset (hU.mem_nhds hxU) ?_
  intro y hy
  change y ∈ nonwandering f → False
  intro h
  obtain ⟨n,hn,z,hz,hz'⟩ := h U hU hy
  exact hw n hn z hz hz'

theorem isCompact_nonwandering {X : Type} [TopologicalSpace X] [CompactSpace X]
    (f : X → X) : IsCompact (nonwandering f) := (isClosed_nonwandering f).isCompact

theorem closure_periodic_subset {X : Type} [TopologicalSpace X] (f : X → X) :
    closure (periodic f) ⊆ nonwandering f := by
  apply closure_minimal _ (isClosed_nonwandering f)
  rintro x ⟨n,hn,hx⟩ U hU hxU
  exact ⟨n,hn,x,hxU,by rwa [hx]⟩

theorem periodic_density_conj {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) (f : X → X) (g : Y → Y) (hc : ∀ x, h (f x)=g (h x))
    (hg : nonwandering g ⊆ closure (periodic g)) :
    closure (periodic f) = nonwandering f := by
  have he := (closure_periodic_subset g).antisymm hg
  apply Set.image_injective.mpr h.injective
  rw [h.image_closure,periodic_image h f g hc,nonwandering_image h f g hc,he]

theorem stable_periodic_density {d e : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Space d) M] {r : ℕ∞} (A : AmbientModel d e M)
    (f : Diffeomorphism d M r) (hst : IsStructurallyStable A f)
    (hnear : ∀ (order : ℕ) (ε : ℝ), (order:ℕ∞)≤r → 0<ε →
      ∃ g : Diffeomorphism d M r, A.Close order ε f.equiv g.equiv ∧
        nonwandering g.equiv ⊆ closure (periodic g.equiv)) :
    closure (periodic f.equiv) = nonwandering f.equiv := by
  obtain ⟨order,ε,hr,hε,hst⟩ := hst
  obtain ⟨g,hclose,hg⟩ := hnear order ε hr hε
  obtain ⟨h,hconj⟩ := hst g hclose
  exact periodic_density_conj h f.equiv g.equiv hconj hg

end StabilityBlocks

namespace StabilityBlocks
open Function Set

theorem block_rate {theta : ℝ} {k : ℕ} (htheta₀ : 0<theta) (htheta₁ : theta<1) (hk : 0<k) :
    ∃ ρ : ℝ, 0<ρ ∧ ρ<1 ∧ ρ^k=theta := by
  let ρ : ℝ := theta^((k:ℝ)⁻¹)
  have hk' : 0<(k:ℝ) := by exact_mod_cast hk
  have hpos := inv_pos.mpr hk'
  refine ⟨ρ,Real.rpow_pos_of_pos htheta₀ _,?_,?_⟩
  · exact Real.rpow_lt_one htheta₀.le htheta₁ hpos
  · change (theta^((k:ℝ)⁻¹))^k=theta
    rw [← Real.rpow_natCast,← Real.rpow_mul htheta₀.le,inv_mul_cancel₀ hk'.ne',Real.rpow_one]

/-- A one-step bound and a contraction at one fixed positive iteration
imply exponential contraction whenever a forward-invariant subspace is used. -/
theorem exponential_of_block {X V : Type*}
    (f : X → X) (K : Set X) (ν : X → V → ℝ) (U : X → Set V)
    (D : ℕ → X → V → V) (hf : MapsTo f K K)
    (hν : ∀ x v, 0≤ν x v) (hzero : ∀ x v, D 0 x v=v)
    (hcomp : ∀ i j x v, D (i+j) x v=D j ((f^[i]) x) (D i x v))
    (hU : ∀ x∈K, ∀ v∈U x, D 1 x v ∈ U (f x))
    {B theta ρ : ℝ} {k : ℕ} (hk : 0<k) (hB : 1≤B)
    (hρ₀ : 0<ρ) (hρ₁ : ρ≤1) (hpow : ρ^k=theta)
    (hstep : ∀ x∈K, ∀ v∈U x, ν (f x) (D 1 x v)≤B*ν x v)
    (hblock : ∀ x∈K, ∀ v∈U x, ν ((f^[k]) x) (D k x v)≤theta*ν x v) :
    ∀ n x, x∈K → ∀ v∈U x, ν ((f^[n]) x) (D n x v)≤(B^k/theta)*ρ^n*ν x v := by
  have htheta : 0<theta := hpow ▸ pow_pos hρ₀ _
  have hK (n : ℕ) : MapsTo (f^[n]) K K := hf.iterate n
  have hmem (n : ℕ) (x : X) (hx : x∈K) (v : V) (hv : v∈U x) :
      D n x v ∈ U ((f^[n]) x) := by
    induction n with
    | zero => simpa only [hzero,iterate_zero,id_eq] using hv
    | succ n ih =>
      rw [iterate_succ_apply',hcomp n 1]
      exact hU _ (hK n hx) _ ih
  have remainder (n : ℕ) (x : X) (hx : x∈K) (v : V) (hv : v∈U x) :
      ν ((f^[n]) x) (D n x v)≤B^n*ν x v := by
    induction n with
    | zero => simp [hzero]
    | succ n ih =>
      rw [iterate_succ_apply',hcomp n 1]
      calc
        _ ≤ B*ν ((f^[n]) x) (D n x v) := hstep _ (hK n hx) _ (hmem n x hx v hv)
        _ ≤ B*(B^n*ν x v) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ = _ := by rw [pow_succ]; ring
  let C := B^k/theta
  have hC : 0<C := by dsimp [C]; positivity
  have hCB : C*theta=B^k := div_mul_cancel₀ _ htheta.ne'
  intro n x hx v hv
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n<k
    · have hρ : theta≤ρ^n := by
        rw [← hpow]
        exact pow_le_pow_of_le_one hρ₀.le hρ₁ hs.le
      calc
        _ ≤ B^n*ν x v := remainder n x hx v hv
        _ ≤ B^k*ν x v := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB hs.le) (hν _ _)
        _ = C*theta*ν x v := by rw [hCB]
        _ ≤ C*ρ^n*ν x v := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ hC.le) (hν _ _)
    · let m := n-k
      have hm : m+k=n := Nat.sub_add_cancel (le_of_not_gt hs)
      have hm_lt : m<n := by omega
      have hrec := ih m hm_lt
      calc
        _ = ν ((f^[k]) ((f^[m]) x)) (D k ((f^[m]) x) (D m x v)) := by
          rw [← hm,hcomp,add_comm m k,iterate_add_apply]
        _ ≤ theta*ν ((f^[m]) x) (D m x v) := hblock _ (hK m hx) _ (hmem m x hx v hv)
        _ ≤ theta*(C*ρ^m*ν x v) := mul_le_mul_of_nonneg_left hrec htheta.le
        _ = _ := by
          change theta*(C*ρ^m*ν x v)=C*ρ^n*ν x v
          rw [← hpow,← hm,pow_add]
          ring

end StabilityBlocks

namespace StabilityBlocks

open Function Set Manifold OMA.S_opg_c_r_stability_conjecture
open scoped ContDiff Manifold

private theorem mdiff_iterate {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Space d) M] [IsManifold (Model d) 1 M]
    {g : M → M} (hg : MDifferentiable (Model d) (Model d) g) (n : ℕ) :
    MDifferentiable (Model d) (Model d) (g^[n]) := by
  induction n with
  | zero => exact mdifferentiable_id
  | succ n ih =>
    have he : g^[n+1] = g ∘ g^[n] := by funext x; rw [iterate_succ_apply']; rfl
    rw [he]
    exact hg.comp ih

private theorem derivative_iterate_comp {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Space d) M] [IsManifold (Model d) 1 M]
    {g : M → M} (hg : MDifferentiable (Model d) (Model d) g)
    (i j : ℕ) (x : M) (v : Space d) :
    mfderiv (Model d) (Model d) (g^[i+j]) x v =
      mfderiv (Model d) (Model d) (g^[j]) ((g^[i]) x)
        (mfderiv (Model d) (Model d) (g^[i]) x v) := by
  rw [Nat.add_comm i j,iterate_add]
  exact mfderiv_comp_apply x (mdiff_iterate hg j _) (mdiff_iterate hg i _) v

private theorem inverse_mfderiv_apply {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Space d) M] [IsManifold (Model d) 1 M] {r : ℕ∞}
    (f : Diffeomorphism d M r) (hr : r ≠ 0) (x : M) (v : Space d) :
    mfderiv (Model d) (Model d) (f.equiv.symm : M→M) (f.equiv x)
      (mfderiv (Model d) (Model d) (f.equiv : M→M) x v)=v := by
  have hcomp := mfderiv_comp_apply x (f.smoothInverse.mdifferentiableAt (by simpa using hr))
    (f.smooth.mdifferentiableAt (by simpa using hr)) v
  have hid : (f.equiv.symm : M→M) ∘ (f.equiv : M→M) = id := by
    funext y
    exact f.equiv.symm_apply_apply y
  rw [hid,mfderiv_id] at hcomp
  exact hcomp.symm

/-- A continuous invariant splitting with one bounded step and one
strictly contracting iterate in each time direction is uniformly hyperbolic. -/
theorem hyperbolic_of_fixed_iterate {d e : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Space d) M] [IsManifold (Model d) 1 M] {r : ℕ∞}
    (A : AmbientModel d e M) (f : Diffeomorphism d M r) (hr : r ≠ 0)
    (K : Set M) (hforward : MapsTo f.equiv K K) (hbackward : MapsTo f.equiv.symm K K)
    (s u : (x : M) → Submodule ℝ (TangentSpace (Model d) x))
    (hs : ContinuousOn (fun x => A.tangentProjection x (s x)) K)
    (hu : ContinuousOn (fun x => A.tangentProjection x (u x)) K)
    (hinv : ∀ x∈K, IsCompl (s x) (u x) ∧
      (s x).map (mfderiv (Model d) (Model d) (f.equiv : M→M) x).toLinearMap =
        s (f.equiv x) ∧
      (u x).map (mfderiv (Model d) (Model d) (f.equiv : M→M) x).toLinearMap =
        u (f.equiv x))
    (k : ℕ) (B theta : ℝ) (hk : 0<k) (hB : 1≤B) (htheta₀ : 0<theta) (htheta₁ : theta<1)
    (hbnd : ∀ n : ℕ, n=1 ∨ n=k → ∀ x∈K,
      (∀ v∈s x, A.tangentNorm ((f.equiv^[n]) x)
        (mfderiv (Model d) (Model d) (f.equiv^[n]) x v) ≤
          (if n=k then theta else B)*A.tangentNorm x v) ∧
      (∀ v∈u x, A.tangentNorm ((f.equiv.symm^[n]) x)
        (mfderiv (Model d) (Model d) (f.equiv.symm^[n]) x v) ≤
          (if n=k then theta else B)*A.tangentNorm x v)) :
    UniformlyHyperbolic A f K := by
  let forward : M→M := f.equiv
  let backward : M→M := f.equiv.symm
  let D (g : M→M) (n : ℕ) (x : M) (v : Space d) : Space d :=
    mfderiv (Model d) (Model d) (g^[n]) x v
  let ν (x : M) (v : Space d) : ℝ := A.tangentNorm x v
  let S (x : M) : Set (Space d) := (s x : Set (TangentSpace (Model d) x))
  let U (x : M) : Set (Space d) := (u x : Set (TangentSpace (Model d) x))
  have hν (x : M) (v : Space d) : 0≤ν x v := norm_nonneg _
  have hzero (g : M→M) (x : M) (v : Space d) : D g 0 x v=v := by
    change mfderiv (Model d) (Model d) id x v = v
    rw [mfderiv_id]
    rfl
  have hcomp (g : M→M) (hg : MDifferentiable (Model d) (Model d) g)
      (i j : ℕ) (x : M) (v : Space d) :
      D g (i+j) x v = D g j ((g^[i]) x) (D g i x v) :=
    derivative_iterate_comp hg i j x v
  have hS (x : M) (hx : x∈K) (v : Space d) (hv : v∈S x) :
      D forward 1 x v ∈ S (forward x) := by
    have hfmem : (mfderiv (Model d) (Model d) forward x v) ∈
        (s x).map (mfderiv (Model d) (Model d) forward x).toLinearMap :=
      Submodule.mem_map.mpr ⟨v,hv,rfl⟩
    have hin := (hinv x hx).2.1
    change (s x).map (mfderiv (Model d) (Model d) forward x).toLinearMap =
      s (forward x) at hin
    rw [hin] at hfmem
    exact hfmem
  have hU (x : M) (hx : x∈K) (v : Space d) (hv : v∈U x) :
      D backward 1 x v ∈ U (backward x) := by
    obtain ⟨y,rfl⟩ := f.equiv.surjective x
    have hby : backward (f.equiv y)=y := f.equiv.symm_apply_apply y
    have hy : y∈K := by
      rw [← hby]
      exact hbackward hx
    have hin := (hinv y hy).2.2
    let vT : TangentSpace (Model d) (f.equiv y) := v
    have hmem : vT ∈
        (u y).map (mfderiv (Model d) (Model d) forward y).toLinearMap := by
      rw [hin]
      exact hv
    have hmap := Submodule.mem_map (f := (mfderiv (Model d) (Model d) forward y).toLinearMap)
      (p := u y) (x := vT)
    obtain ⟨w,hw,he⟩ := hmap.mp hmem
    have heq : D backward 1 (f.equiv y) v = (w : Space d) := by
      have he' : mfderiv (Model d) (Model d) forward y w=v := he
      have ht := congrArg
        (fun v' : TangentSpace (Model d) (f.equiv y) =>
          mfderiv (Model d) (Model d) backward (f.equiv y) v') he'
      exact ht.symm.trans (inverse_mfderiv_apply f hr y w)
    rw [heq,hby]
    exact hw
  have one_le (n : ℕ) : (if n=k then theta else B) ≤ B := by split <;> linarith
  have sone (x : M) (hx : x∈K) (v : Space d) (hv : v∈S x) :
      ν (forward x) (D forward 1 x v) ≤ B*ν x v :=
    ((hbnd 1 (Or.inl rfl) x hx).1 v hv).trans
      (mul_le_mul_of_nonneg_right (one_le 1) (hν _ _))
  have uone (x : M) (hx : x∈K) (v : Space d) (hv : v∈U x) :
      ν (backward x) (D backward 1 x v) ≤ B*ν x v :=
    ((hbnd 1 (Or.inl rfl) x hx).2 v hv).trans
      (mul_le_mul_of_nonneg_right (one_le 1) (hν _ _))
  have sk (x : M) (hx : x∈K) (v : Space d) (hv : v∈S x) :
      ν ((forward^[k]) x) (D forward k x v) ≤ theta*ν x v := by
    have hh := (hbnd k (Or.inr rfl) x hx).1 v hv
    rw [if_pos (rfl : k=k)] at hh
    exact hh
  have uk (x : M) (hx : x∈K) (v : Space d) (hv : v∈U x) :
      ν ((backward^[k]) x) (D backward k x v) ≤ theta*ν x v := by
    have hh := (hbnd k (Or.inr rfl) x hx).2 v hv
    rw [if_pos (rfl : k=k)] at hh
    exact hh
  obtain ⟨ρ,hρ₀,hρ₁,hρk⟩ := block_rate htheta₀ htheta₁ hk
  have hstable := exponential_of_block forward K ν S (D forward) hforward hν (hzero forward)
    (hcomp forward (f.smooth.mdifferentiable (by simpa using hr))) hS hk hB hρ₀ hρ₁.le hρk sone sk
  have hunstable := exponential_of_block backward K ν U (D backward) hbackward hν (hzero backward)
    (hcomp backward (f.smoothInverse.mdifferentiable (by simpa using hr))) hU hk hB hρ₀ hρ₁.le hρk uone uk
  refine ⟨s,u,hs,hu,hinv,B^k/theta,ρ,by positivity,hρ₀,hρ₁,?_⟩
  intro n x hx
  exact ⟨hstable n x hx,hunstable n x hx⟩

end StabilityBlocks

namespace OMA.R_opg_c_r_stability_conjecture_R1_H2_R1

open Function Manifold OMA.S_opg_c_r_stability_conjecture StabilityBlocks
open scoped ContDiff Manifold

/-- Approximate a stable map by one with periodic points dense in its nonwandering set. -/
def H1 : Prop :=
  ∀ (d e : ℕ), 1≤d → d+1≤e →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
      [ChartedSpace (Space d) M] [IsManifold (Model d) ∞ M],
    ∀ (A : AmbientModel d e M) (r : ℕ∞), 2≤r →
      ∀ f : Diffeomorphism d M r, IsStructurallyStable A f →
      ∀ (order : ℕ) (ε : ℝ), (order:ℕ∞)≤r → 0<ε →
        ∃ g : Diffeomorphism d M r, A.Close order ε f.equiv g.equiv ∧
          nonwandering g.equiv ⊆ closure (periodic g.equiv)

/-- Construct the splitting and certify just one step and one contracting block. -/
def H2 : Prop :=
  ∀ (d e : ℕ), 1≤d → d+1≤e →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
      [ChartedSpace (Space d) M] [IsManifold (Model d) ∞ M],
    ∀ (A : AmbientModel d e M) (r : ℕ∞), 2≤r →
      ∀ f : Diffeomorphism d M r, IsStructurallyStable A f →
      let K := nonwandering f.equiv
      let F : M→M := f.equiv
      let G : M→M := f.equiv.symm
      ∃ s u : (x : M) → Submodule ℝ (TangentSpace (Model d) x),
        ContinuousOn (fun x => A.tangentProjection x (s x)) K ∧
        ContinuousOn (fun x => A.tangentProjection x (u x)) K ∧
        (∀ x∈K, IsCompl (s x) (u x) ∧
          (s x).map (mfderiv (Model d) (Model d) F x).toLinearMap = s (F x) ∧
          (u x).map (mfderiv (Model d) (Model d) F x).toLinearMap = u (F x)) ∧
        ∃ (k : ℕ) (B theta : ℝ), 0<k ∧ 1≤B ∧ 0<theta ∧ theta<1 ∧
          ∀ n : ℕ, n=1 ∨ n=k → ∀ x∈K,
            (∀ v∈s x, A.tangentNorm ((F^[n]) x)
              (mfderiv (Model d) (Model d) (F^[n]) x v) ≤
                (if n=k then theta else B)*A.tangentNorm x v) ∧
            (∀ v∈u x, A.tangentNorm ((G^[n]) x)
              (mfderiv (Model d) (Model d) (G^[n]) x v) ≤
                (if n=k then theta else B)*A.tangentNorm x v)

theorem main : H1 → H2 → OMA.R_opg_c_r_stability_conjecture_R1.H2 := by
  intro h₁ h₂ d e hd he M _ _ _ _ _ _ A r hr f hst
  have hdense := stable_periodic_density A f hst (h₁ d e hd he M A r hr f hst)
  obtain ⟨s,u,hs,hu,hinv,k,B,theta,hk,hB,hθ₀,hθ₁,hbnd⟩ :=
    h₂ d e hd he M A r hr f hst
  let g : M ≃ₜ M := ⟨f.equiv,f.smooth.continuous,f.smoothInverse.continuous⟩
  have hG := nonwandering_invariant g
  have hr0 : r≠0 := by
    intro h
    rw [h] at hr
    norm_num at hr
  exact ⟨hdense,hyperbolic_of_fixed_iterate A f hr0 _ hG.1 hG.2 s u hs hu hinv
    k B theta hk hB hθ₀ hθ₁ hbnd⟩

end OMA.R_opg_c_r_stability_conjecture_R1_H2_R1
