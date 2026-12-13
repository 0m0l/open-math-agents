import OMAStatements.S_mo_283414
import Mathlib

/-!
An elementary comparison proof of the estimate from Huai-Dong Cao,
https://doi.org/10.1007/BF01389058 . Taylor's formula orders the two
complex Hessians at a maximum of a difference. Positivity orders their
logarithmic determinants. A strict time barrier then gives comparison
on compact time slabs. Applying comparison first to constant-in-space
barriers and then to time translates bounds every forward difference
quotient by the supremum of the absolute forcing.
-/

noncomputable section
namespace OMA.S_mo_283414.Proof
open Matrix Unitary
open scoped ComplexOrder MatrixOrder

theorem det_plus_one {n : ℕ} {D : Mat n} (hd : D.PosSemidef) :
    1 ≤ (1+D).det := by
  classical
  let U := hd.isHermitian.eigenvectorUnitary
  let eigen := hd.isHermitian.eigenvalues
  have conjdet (P : Mat n) : (conjStarAlgAut ℂ _ U P).det = P.det := by
    rw [conjStarAlgAut_apply, det_mul_comm, ← Matrix.mul_assoc, coe_star_mul_self, one_mul]
  have hD : D = conjStarAlgAut ℂ _ U (diagonal (fun i => (eigen i : ℂ))) :=
    hd.isHermitian.spectral_theorem
  have hdg : (1 : Mat n)+diagonal (fun i => (eigen i : ℂ)) =
      diagonal (fun i => 1+(eigen i : ℂ)) := by
    ext i j
    by_cases h : i=j <;> simp [h, Matrix.one_apply, Matrix.diagonal_apply]
  calc
    (1 : ℂ) ≤ ∏ i, (1+(eigen i : ℂ))  := by
      have h : (1:ℝ) ≤ ∏ i, (1+eigen i) :=
        Finset.one_le_prod fun i _ => by simpa [eigen] using hd.eigenvalues_nonneg i
      exact_mod_cast h
    _ = (1+D).det := by
      rw [hD, ← map_one (conjStarAlgAut ℂ _ U), ← map_add, conjdet, hdg, det_diagonal]

theorem det_monotone {n : ℕ} {A B : Mat n} (ha : A.PosDef) (hd : (B-A).PosSemidef) :
    A.det.re ≤ B.det.re := by
  classical
  let D := B-A
  let C := CFC.sqrt D
  have hD : 0 ≤ D := hd.nonneg
  have hC : Cᴴ = C := (CFC.sqrt_nonneg D).posSemidef.isHermitian.eq
  have hsq : C*Cᴴ = D := by rw [hC, ← sq]; exact CFC.sq_sqrt D
  have hA := ha.posSemidef.inv.conjTranspose_mul_mul_same C
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr ha.det_pos.ne'
  have he : B = A*(1 + (A⁻¹*C)*Cᴴ) := by
    rw [mul_add, mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hu, one_mul, hsq]
    dsimp [D]; abel
  have step : 1 ≤ (1 + (A⁻¹*C)*Cᴴ).det := by
    rw [Matrix.det_one_add_mul_comm, ← Matrix.mul_assoc]
    exact det_plus_one hA
  have cmp : A.det ≤ B.det := by
    rw [he, det_mul]
    exact le_mul_of_one_le_right ha.det_pos.le step
  exact cmp.1
end OMA.S_mo_283414.Proof
end

noncomputable section
namespace OMA.S_mo_283414.Proof
open Set Filter
open scoped Topology

theorem comparison {M : Type*} [TopologicalSpace M] [CompactSpace M] {b : ℝ} (hb : 0 ≤ b)
    (w : ℝ → M → ℝ) (rate : ℝ → M → ℝ) (bound : ℝ)
    (hc : ContinuousOn (fun p : ℝ × M => w p.1 p.2) (Icc 0 b ×ˢ univ))
    (hi : ∀ x, w 0 x ≤ bound)
    (hd : ∀ s ∈ Ioc 0 b, ∀ x, HasDerivAt (fun r => w r x) (rate s x) s)
    (hm : ∀ s ∈ Ioc 0 b, ∀ x, (∀ y, w s y ≤ w s x) → rate s x ≤ 0) :
    ∀ x, w b x ≤ bound := by
  intro x
  by_contra! h
  have hb' : 0 < b := lt_of_le_of_ne hb (by rintro rfl; exact (hi x).not_gt h)
  let e := (w b x-bound)/(2*b)
  have he : 0 < e := div_pos (sub_pos.mpr h) (by linarith)
  have hend : bound < w b x-e*b := by
    dsimp [e]; field_simp; nlinarith
  let f := fun p : ℝ × M => w p.1 p.2-e*p.1
  let K : Set (ℝ × M) := Icc 0 b ×ˢ univ
  have hK : IsCompact K := isCompact_Icc.prod isCompact_univ
  have hn : (b,x) ∈ K := ⟨⟨hb,le_rfl⟩,mem_univ _⟩
  have hf : ContinuousOn f K := hc.sub (continuous_const.mul continuous_fst).continuousOn
  obtain ⟨⟨s,z⟩,hp,hmax⟩ := hK.exists_isMaxOn ⟨_,hn⟩ hf
  have hz : bound < w s z-e*s := hend.trans_le (hmax hn)
  have hs : s ∈ Ioc 0 b := ⟨lt_of_le_of_ne hp.1.1 (by intro hh; subst s; simp at hz; exact (hi z).not_gt hz),hp.1.2⟩
  have hzmax (y : M) : w s y ≤ w s z := by
    have := hmax (a := (s,y)) (show (s,y) ∈ K from ⟨hp.1,mem_univ _⟩)
    dsimp [f] at this; linarith
  have right : rate s z-e < 0 := by linarith [hm s hs z hzmax]
  have deriv := (hd s hs z).sub ((hasDerivAt_id s).const_mul e)
  have lim := (hasDerivAt_iff_tendsto_slope_left_right.mp deriv).1
  have result : 0 ≤ rate s z - e*1 := ge_of_tendsto lim (by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hs.1)] with r hr hpos
    have H := hmax (a := (r,z)) (show (r,z) ∈ K from ⟨⟨le_of_lt hpos, (le_of_lt hr).trans hs.2⟩,mem_univ _⟩)
    dsimp [f] at H
    rw [slope_def_field]
    apply (div_nonneg_iff).2 (Or.inr ⟨_,sub_nonpos.mpr (le_of_lt hr)⟩)
    exact sub_nonpos.mpr H)
  linarith
end OMA.S_mo_283414.Proof
end

noncomputable section
namespace OMA.S_mo_283414.Proof
open Set Filter Matrix
open scoped Topology ComplexOrder

def diskQuotient {M : Type*} (p : ℂ → M) (u : M → ℝ) (h : ℝ) : ℝ :=
  (u (p h) + u (p (-h)) + u (p (Complex.I*h)) + u (p (-(Complex.I*h))) -
    4*u (p 0)) / (4*h^2)

def HasLevi {M : Type*} {n : ℕ} (disk : M → Vec n → ℂ → M)
    (u : M → ℝ) (x : M) (H : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ v, Tendsto (diskQuotient (disk x v) u) (𝓝[>] 0) (𝓝 (quad H v))

theorem levi_comparison {M : Type*} {n : ℕ} (disk : M → Vec n → ℂ → M)
    (base : ∀ x v, disk x v 0 = x) {u v : M → ℝ} {x : M}
    {H K G : Matrix (Fin n) (Fin n) ℂ}
    (hu : HasLevi disk u x H) (hv : HasLevi disk v x K)
    (pu : (G+H).PosDef) (pv : (G+K).PosDef)
    (hm : ∀ y, u y-v y ≤ u x-v x) : ((G+K)-(G+H)).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨pv.isHermitian.sub pu.isHermitian, fun z => ?_⟩
  have cmp : quad H z ≤ quad K z := le_of_tendsto_of_tendsto (hu z) (hv z) (by
    filter_upwards with h
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [base]
    linarith [hm (disk x z h),hm (disk x z (-h)),hm (disk x z (Complex.I*h)),
      hm (disk x z (-(Complex.I*h)))])
  have hu' := pu.posSemidef.dotProduct_mulVec_nonneg z
  have hv' := pv.posSemidef.dotProduct_mulVec_nonneg z
  rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
  constructor
  · simpa [quad,Matrix.add_mulVec,dotProduct_add] using cmp
  · exact hu'.2.symm.trans hv'.2
end OMA.S_mo_283414.Proof
end

noncomputable section
namespace OMA.S_mo_283414.Proof
open Set Filter
open scoped Topology

theorem symmetricTaylor {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) :
    Tendsto (fun h => (f h+f (-h)-2*f 0)/h^2) (𝓝[>] 0) (𝓝 (iteratedDeriv 2 f 0)) := by
  obtain ⟨U,hU,hfU⟩ := hf.contDiffOn (m:=2) le_rfl (by simp)
  obtain ⟨a,b,⟨ha,hb⟩,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
  let V := Ioo a b
  have h0 : (0:ℝ) ∈ V := ⟨ha,hb⟩
  have hV : V ∈ 𝓝 (0:ℝ) := Ioo_mem_nhds ha hb
  have hh := (taylor_isLittleO (n:=2) (convex_Ioo a b) h0 (hfU.mono hab)).tendsto_div_nhds_zero
  rw [nhdsWithin_eq_nhds.mpr hV] at hh
  have expan (h : ℝ) : taylorWithinEval f 2 V 0 h =
      f 0 + h*deriv f 0 + (h^2/2)*iteratedDeriv 2 f 0 := by
    have d2 : iteratedDerivWithin 2 f V 0 = iteratedDeriv 2 f 0 :=
      iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioo.uniqueDiffOn hf h0
    rw [taylor_within_apply]
    simp [Finset.sum_range_succ, Nat.factorial, d2,smul_eq_mul,derivWithin_of_mem_nhds hV]
    <;> ring_nf <;> simp
  let R := fun h : ℝ => (f h-(f 0+h*deriv f 0+(h^2/2)*iteratedDeriv 2 f 0))/h^2
  have hR : Tendsto R (𝓝 0) (𝓝 0) := by
    change Tendsto (fun h => (f h-taylorWithinEval f 2 V 0 h)/(h-0)^2) _ _ at hh
    simpa only [R,expan, sub_zero] using hh
  have hm : Tendsto (fun h : ℝ => -h) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_neg.continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have sum := ((hR.mono_left nhdsWithin_le_nhds).add (hR.comp hm)).add_const (iteratedDeriv 2 f 0)
  rw [zero_add,zero_add] at sum
  apply sum.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  change R h+R (-h)+_ = _
  dsimp [R]; field_simp [ne_of_gt (show 0<h from hh)]; ring

theorem diskTaylor {M : Type*} (p : ℂ → M) (u : M → ℝ)
    (fr : ContDiffAt ℝ 2 (fun t : ℝ => u (p t)) 0)
    (fi : ContDiffAt ℝ 2 (fun t : ℝ => u (p (Complex.I*t))) 0) :
    Tendsto (diskQuotient p u) (𝓝[>] 0)
      (𝓝 ((iteratedDeriv 2 (fun t : ℝ => u (p t)) 0 +
        iteratedDeriv 2 (fun t : ℝ => u (p (Complex.I*t))) 0)/4)) := by
  apply ((symmetricTaylor fr).add (symmetricTaylor fi) |>.div_const 4).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  simp only [Function.comp_apply,Complex.ofReal_neg,Complex.ofReal_zero,mul_zero,
    mul_neg,diskQuotient]
  field_simp [ne_of_gt (show 0<h from hh)]; ring
end OMA.S_mo_283414.Proof
end

noncomputable section
namespace OMA.S_mo_283414.Proof
open Set Filter Matrix
open scoped Topology

theorem classical_limit {M : Type*} {n : ℕ} {disk : M → Vec n → ℂ → M}
    {u : M → ℝ} {x : M} {H : Matrix (Fin n) (Fin n) ℂ}
    (hu : ClassicalLevi disk u x H) : HasLevi disk u x H := by
  intro v
  obtain ⟨hr,hi,h⟩ := hu v
  rw [h]; exact diskTaylor (disk x v) u hr hi

theorem classical_constant {M : Type*} {n : ℕ} (disk : M → Vec n → ℂ → M)
    (k : ℝ) (x : M) : ClassicalLevi disk (fun _ => k) x 0 := by
  intro v
  exact ⟨contDiffAt_const,contDiffAt_const,by simp [quad,iteratedDeriv_succ,deriv_const]⟩
end OMA.S_mo_283414.Proof
end

noncomputable section
namespace OMA.S_mo_283414.Proof
open Set Filter Matrix
open scoped Topology Manifold ComplexOrder

theorem disk_center {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Vec n) M]
    (x : M) (v : Vec n) : complexDisk x v 0 = x := by
  simp [complexDisk, (chartAt (Vec n) x).left_inv (mem_chart_source _ _)]

def linearFlow {n : ℕ} {M : Type*} [TopologicalSpace M] (disk : M → Vec n → ℂ → M)
    (g : M → Matrix (Fin n) (Fin n) ℂ) (hg : ∀ x, (g x).PosDef) (T k : ℝ) :
    Flow disk g (fun _ => k) T where
  value s _ := k*s
  velocity _ _ := k
  levi _ _ := 0
  continuous := (continuous_const.mul continuous_fst).continuousOn
  derivative s _ _ := by simpa using ((hasDerivAt_id s).const_mul k).hasDerivWithinAt (s := Ici 0)
  second s _ x := classical_constant disk (k*s) x
  positive _ _ x := by simpa using hg x
  equation _ _ x := by simp
end OMA.S_mo_283414.Proof
end

noncomputable section
namespace OMA.S_mo_283414.Proof
open Set Filter Matrix
open scoped Topology ComplexOrder
variable {M : Type*} [TopologicalSpace M] [CompactSpace M] {n : ℕ}
    {disk : M → Vec n → ℂ → M} {g : M → Mat n} {T : ℝ} {f k : M → ℝ}


theorem flow_comparison (base : ∀ x v, disk x v 0=x)
    (u : Flow disk g f T) (v : Flow disk g k T)
    (order : ∀ x, f x ≤ k x) {a c b B : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hb : 0 ≤ b) (hba : b+a<T) (hbc : b+c<T)
    (initial : ∀ x, u.value a x-v.value c x ≤ B) :
    ∀ x, u.value (b+a) x-v.value (b+c) x ≤ B := by
  have inside {s e : ℝ} (hs : s∈Icc 0 b) (he : 0≤e) (ht : b+e<T) : s+e∈Ico 0 T :=
    ⟨add_nonneg hs.1 he,lt_of_le_of_lt (by linarith [hs.2]) ht⟩
  apply comparison hb (fun s x => u.value (s+a) x-v.value (s+c) x)
    (fun s x => u.velocity (s+a) x-v.velocity (s+c) x)
  · apply ContinuousOn.sub
    · exact u.continuous.comp ((continuous_fst.add continuous_const).prodMk continuous_snd).continuousOn
        (fun p hp => ⟨inside hp.1 ha hba,mem_univ _⟩)
    · exact v.continuous.comp ((continuous_fst.add continuous_const).prodMk continuous_snd).continuousOn
        (fun p hp => ⟨inside hp.1 hc hbc,mem_univ _⟩)
  · simpa using initial
  · intro s hs x
    have hu := (u.derivative _ (inside ⟨hs.1.le,hs.2⟩ ha hba) x).hasDerivAt
      (Ici_mem_nhds (by linarith [hs.1] : 0<s+a))
    have hv := (v.derivative _ (inside ⟨hs.1.le,hs.2⟩ hc hbc) x).hasDerivAt
      (Ici_mem_nhds (by linarith [hs.1] : 0<s+c))
    simpa [Function.comp_def,Pi.sub_def] using (hu.comp s ((hasDerivAt_id s).add_const a)).sub
      (hv.comp s ((hasDerivAt_id s).add_const c))
  · intro s hs x hmax
    have h1 := inside ⟨hs.1.le,hs.2⟩ ha hba
    have h2 := inside ⟨hs.1.le,hs.2⟩ hc hbc
    have hpu := u.positive _ h1 x
    have hpv := v.positive _ h2 x
    have mono := det_monotone hpu (levi_comparison disk base (classical_limit (u.second _ h1 x))
      (classical_limit (v.second _ h2 x)) hpu hpv hmax)
    have hpos : 0 < (g x+u.levi (s+a) x).det.re := (Complex.pos_iff.mp hpu.det_pos).1
    have := Real.log_le_log hpos mono
    rw [u.equation _ h1, v.equation _ h2]
    linarith [order x]
end OMA.S_mo_283414.Proof
end

noncomputable section
namespace OMA.S_mo_283414.Proof
open Set Filter Matrix
open scoped Topology Manifold ComplexOrder
variable {M : Type*} [TopologicalSpace M] [CompactSpace M] {n : ℕ}
    {disk : M → Vec n → ℂ → M} {g : M → Mat n} {T : ℝ} {f : M → ℝ}


theorem time_estimate (base : ∀ x v, disk x v 0=x)
    (u : Flow disk g f T) (hg : ∀ x, (g x).PosDef) (init : ∀ x, u.value 0 x=0)
    {C : ℝ} (hf : ∀ x, |f x| ≤ C) {s : ℝ} (hs : s∈Ico 0 T) (x : M) :
    |u.velocity s x| ≤ C := by
  let upper := linearFlow disk g hg T C
  let lower := linearFlow disk g hg T (-C)
  have zero {h : ℝ} (hh : h∈Ico 0 T) (y : M) : |u.value h y| ≤ C*h := by
    have hu := flow_comparison base u upper (fun z => (abs_le.mp (hf z)).2)
      (a:=0) (c:=0) (b:=h) (B:=0) le_rfl le_rfl hh.1
      (by simpa using hh.2) (by simpa using hh.2)
      (fun z => by simp [upper,linearFlow,init]) y
    have hl := flow_comparison base lower u (fun z => (abs_le.mp (hf z)).1)
      (a:=0) (c:=0) (b:=h) (B:=0) le_rfl le_rfl hh.1
      (by simpa using hh.2) (by simpa using hh.2)
      (fun z => by simp [lower,linearFlow,init]) y
    simp [upper,lower,linearFlow] at hu hl
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have increments {r : ℝ} (hr : s < r) (ht : r<T) :
      |u.value r x-u.value s x| ≤ C*(r-s) := by
    let h := r-s
    have hpos : 0 ≤ h := sub_nonneg.mpr hr.le
    have ht' : h<T := by dsimp [h]; linarith [hs.1]
    have eq : s+h=r := by dsimp [h]; ring
    have upper' := flow_comparison base u u (fun _ => le_rfl)
      (a:=h) (c:=0) (b:=s) hpos le_rfl hs.1 (by rwa [eq]) (by simpa using hs.2)
      (fun z => by simpa [init] using (abs_le.mp (zero ⟨hpos,ht'⟩ z)).2) x
    have lower' := flow_comparison base u u (fun _ => le_rfl)
      (a:=0) (c:=h) (b:=s) (B:=C*h) le_rfl hpos hs.1 (by simpa using hs.2) (by rwa [eq])
      (fun z => by rw [init,zero_sub]; linarith [(abs_le.mp (zero ⟨hpos,ht'⟩ z)).1]) x
    rw [eq,add_zero] at upper' lower'
    exact abs_le.mpr ⟨by dsimp [h] at lower'; linarith,upper'⟩
  have d := (u.derivative s hs x).mono (show Ioi s ⊆ Ici 0 from fun r hr => hs.1.trans hr.le)
  have lim := (hasDerivWithinAt_iff_tendsto_slope' (by simp : s ∉ Ioi s)).1 d
  apply le_of_tendsto lim.abs
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hs.2)] with r hr ht
  rw [slope_def_field,abs_div,abs_of_pos (sub_pos.mpr (show s<r from hr))]
  exact (div_le_iff₀ (sub_pos.mpr (show s<r from hr))).2 (increments hr ht)

theorem compact_bound {M : Type*} [TopologicalSpace M] [CompactSpace M] {f : M → ℝ}
    (hf : Continuous f) (x : M) : |f x| ≤ ⨆ z, |f z| := by
  apply le_ciSup _ x
  exact isCompact_range hf.abs |>.bddAbove
end OMA.S_mo_283414.Proof
end

open OMA.S_mo_283414 OMA.S_mo_283414.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_283414.main := by
  intro n M _ _ _ _ _ _ T g f u hg hf init t ht
  exact ciSup_le fun x => time_estimate disk_center u hg init (compact_bound hf) ht x
