import OMAReductions.R_Green69_green_69_R4

/-! Few ordinary lines and cubic capture. This formalizes the linear ordinary-line
case of Ben Green and Terence Tao, On sets defining few ordinary lines (2013),
Theorem 1.5, for the registered reduction by Julian Ibarz (upstream PR 179312).
The affine cubic and shear proofs below are adapted excerpts from the public proof
of Green69.green_69.variants.elekes_szabo.R1.H1 in open-math-agents.
Copyright 2026 Guillaume Baud and the Left to Solve contributors (upstream excerpts).
SPDX-License-Identifier: Apache-2.0 -/

/- ChamberSlice -/
section
/- Signed normal coordinates for an essential central plane arrangement. -/
namespace ChamberSlice
abbrev V := Fin 3 → ℝ
variable {I : Type*} [Fintype I] (L : V →ₗ[ℝ] (I → ℝ))
def cone := {x : V | ∀ i, 0 ≤ L x i}
def slice := L ⁻¹' stdSimplex ℝ I
noncomputable def theta (x : V) := ∑ i, L x i

theorem compact_convex (essential : LinearMap.ker L = ⊥) :
    IsCompact (slice L) ∧ Convex ℝ (slice L) :=
  ⟨(LinearMap.isClosedEmbedding_of_injective essential).isCompact_preimage (isCompact_stdSimplex ℝ I),
    (convex_stdSimplex ℝ I).linear_preimage L⟩

theorem theta_pos (essential : LinearMap.ker L = ⊥) {x : V} (hx : x ∈ cone L) (ne : x≠0) :
    0 < theta L x := by
  have nn := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hx i)
  apply lt_of_le_of_ne nn
  intro eq
  have z := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (fun i _ => hx i)).mp eq.symm
  apply ne
  apply (LinearMap.ker_eq_bot.mp essential)
  ext i
  simpa using z i (Finset.mem_univ _)

theorem normalize (essential : LinearMap.ker L = ⊥) {x : V} (hx : x ∈ cone L) (ne : x≠0) :
    ∃! a : ℝ, 0<a ∧ a • x ∈ slice L := by
  have pos := theta_pos L essential hx ne
  refine ⟨(theta L x)⁻¹,⟨inv_pos.mpr pos,?_,?_⟩,?_⟩
  · intro i
    simpa only [map_smul,Pi.smul_apply,smul_eq_mul] using mul_nonneg (inv_nonneg.mpr pos.le) (hx i)
  · simp only [map_smul,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
    exact inv_mul_cancel₀ pos.ne'
  · intro a h
    have sum' := h.2.2
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum] at sum'
    exact (eq_inv_of_mul_eq_one_left sum')

private theorem plane_span {x y : V} (ind : LinearIndependent ℝ ![x,y])
    (f : Module.Dual ℝ V) (nz : f≠0) (hx : f x=0) (hy : f y=0) :
    Submodule.span ℝ (Set.range ![x,y]) = f.ker := by
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact hx
    · exact hy
  · have rank := Module.Dual.finrank_ker_add_one_of_ne_zero (f := f) nz
    have three : Module.finrank ℝ V = 3 := by simp [V]
    rw [finrank_span_eq_card ind]
    simp only [Fintype.card_fin]
    omega

/-- A signed arrangement plane meeting the interior of a segment on a
supporting plane agrees with that support. -/
theorem side_support {x y : V} (hx : x ∈ slice L) (hy : y ∈ slice L) (distinct : x ≠ y)
    (f : Module.Dual ℝ V) (hf : f ≠ 0) (fx : f x=0) (fy : f y=0)
    (g : Module.Dual ℝ V) (hg : g≠0) (gx : 0≤g x) (gy : 0≤g y)
    (a b : ℝ) (ha : 0<a) (hb : 0<b) (_hab : a+b=1)
    (hit : g (a • x + b • y)=0) : g.ker = f.ker := by
  have sx := hx.2
  have sy := hy.2
  have x0 : x≠0 := by intro eq; subst x; simp at sx
  have ind := (LinearIndependent.pair_iff' (K := ℝ) (y := y) x0).mpr (by
    intro c eq
    have sz := congrArg (theta L) eq
    change (∑ i, L (c • x) i) = ∑ i, L y i at sz
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,sx,sy,mul_one] at sz
    exact distinct (by simpa [sz] using eq))
  simp only [map_add,map_smul,smul_eq_mul] at hit
  have van : g x=0 ∧ g y=0 := by
    have h₁ := mul_nonneg ha.le gx
    have h₂ := mul_nonneg hb.le gy
    exact ⟨(mul_eq_zero.mp (show a*g x=0 by linarith)).resolve_left ha.ne',
      (mul_eq_zero.mp (show b*g y=0 by linarith)).resolve_left hb.ne'⟩
  exact (plane_span ind g hg van.1 van.2).symm.trans (plane_span ind f hf fx fy)
end ChamberSlice
end

/- SphereSplit -/
section
/- Sign chambers on the actual Euclidean unit sphere in three coordinates. -/
namespace SphereSplit
open Set ChamberSlice
variable {I : Type*}
section
variable [Fintype I] [Nonempty I]
abbrev Normal := V →ₗ[ℝ] ℝ
end

section
variable [Fintype I] [Nonempty I]
noncomputable def radius (x : V) : ℝ := ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3))‖
end

section
variable [Fintype I] [Nonempty I]
noncomputable def unit (x : V) := (radius x)⁻¹ • x
end

section
variable [Fintype I] [Nonempty I]
def strict (L : V →ₗ[ℝ] (I → ℝ)) := {x : V | ∀ i, 0 < L x i}
end

section
variable [Fintype I] [Nonempty I]
def sph (S : Set V) := {x ∈ S | radius x = 1}

end

section
variable [Fintype I] [Nonempty I]
theorem rad_pos {x : V} (h : x ≠ 0) : 0 < radius x := by
  apply norm_pos_iff.mpr
  intro e; exact h (congrArg WithLp.ofLp e)

end

section
variable [Fintype I] [Nonempty I]
theorem rad_smul (a : ℝ) (x : V) : radius (a • x) = |a| * radius x := by
  exact norm_smul a (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3))

end

section
variable [Fintype I] [Nonempty I]
theorem unit_mem {S : Set V} (hom : ∀ x ∈ S, ∀ a : ℝ, 0<a → a • x ∈ S)
    {x : V} (hx : x ∈ S) (nz : x≠0) : unit x ∈ sph S := by
  have pos := rad_pos nz
  refine ⟨hom x hx _ (inv_pos.mpr pos),?_⟩
  rw [unit,rad_smul,abs_of_pos (inv_pos.mpr pos),inv_mul_cancel₀ pos.ne']

end

section
variable [Fintype I] [Nonempty I]
theorem radial_connected {S : Set V} (cv : Convex ℝ S) (nz : 0 ∉ S)
    (hom : ∀ x ∈ S, ∀ a : ℝ, 0<a → a • x ∈ S) : IsPreconnected (sph S) := by
  have image : unit '' S = sph S := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩; exact unit_mem hom hx (fun e => nz (e ▸ hx))
    · intro h; exact ⟨y,h.1,by simp [unit,h.2]⟩
  rw [← image]
  apply cv.isPreconnected.image
  have cont : Continuous radius := continuous_norm.comp (PiLp.continuous_toLp 2 _)
  exact (cont.continuousOn.inv₀ (fun x hx => (rad_pos (fun e => nz (e ▸ hx))).ne')).smul continuous_id.continuousOn

end

variable (L : V →ₗ[ℝ] (I → ℝ)) (g : Normal)
section
variable [Fintype I] [Nonempty I]
def side (b : Bool) : Set V := {x ∈ strict L | if b then 0 < g x else g x < 0}
end

section
variable [Fintype I] [Nonempty I]
def cut : Set V := {x ∈ strict L | g x=0}

end

section
variable [Fintype I]
theorem strict_open : IsOpen (strict L) := by
  have eq : strict L = ⋂ i, {x : V | 0 < L x i} := by ext; simp [strict]
  rw [eq]; apply isOpen_iInter_of_finite
  intro i; exact isOpen_lt continuous_const ((continuous_apply i).comp L.continuous_of_finiteDimensional)

end

theorem convex_strict : Convex ℝ (strict L) := by
  intro x hx y hy a b ha hb hab i
  change 0 < L (a • x + b • y) i
  simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rcases eq_or_lt_of_le ha with e|e
  · have b1 : b=1 := by linarith
    simpa [← e,b1] using hy i
  · exact add_pos_of_pos_of_nonneg (mul_pos e (hx i)) (mul_nonneg hb (hy i).le)

theorem strict_hom (x : V) (hx : x∈strict L) (a : ℝ) (ha : 0<a) : a • x ∈ strict L := by
  intro i; simpa using mul_pos ha (hx i)

section
variable [Nonempty I]
theorem strict_nz : 0 ∉ strict L := by
  intro h; have := h (Classical.arbitrary I); simp at this

end

section
variable [Nonempty I]
theorem pieces_connected : IsPreconnected (sph (strict L)) ∧ IsPreconnected (sph (cut L g)) ∧
    ∀ b, IsPreconnected (sph (side L g b)) := by
  refine ⟨radial_connected (convex_strict L) (strict_nz L) (strict_hom L),?_,?_⟩
  · apply radial_connected ((convex_strict L).inter (g.ker.convex)) (fun h => strict_nz L h.1)
    intro x hx a ha
    exact ⟨strict_hom L _ hx.1 _ ha,by change g (a • x)=0; simp [show g x = 0 from hx.2]⟩
  · intro b; cases b
    · apply radial_connected ((convex_strict L).inter ((convex_Iio (0:ℝ)).linear_preimage g)) (fun h => strict_nz L h.1)
      intro x hx a ha
      exact ⟨strict_hom L _ hx.1 _ ha,by change g (a • x)<0; simpa using mul_neg_of_pos_of_neg ha hx.2⟩
    · apply radial_connected ((convex_strict L).inter ((convex_Ioi (0:ℝ)).linear_preimage g)) (fun h => strict_nz L h.1)
      intro x hx a ha
      exact ⟨strict_hom L _ hx.1 _ ha,by change 0<g (a • x); simpa using mul_pos ha hx.2⟩

end

section
variable [Fintype I] [Nonempty I]
theorem split_iff (ng : g≠0) : (sph (cut L g)).Nonempty ↔
    (sph (side L g false)).Nonempty ∧ (sph (side L g true)).Nonempty := by
  constructor
  · rintro ⟨x,⟨hx,zero⟩,_⟩
    obtain ⟨v,hv⟩ := (LinearMap.surjective ng) (1:ℝ)
    let f (t : ℝ) := x + t • v
    have ct : Continuous f := by dsimp [f]; fun_prop
    have op := (strict_open L).preimage ct
    obtain ⟨ε,pos,ball⟩ := Metric.isOpen_iff.mp op 0 (by simpa [f] using hx)
    have near (t : ℝ) (ht : |t| < ε) : f t ∈ strict L :=
      ball (by simpa [Real.dist_eq] using ht)
    have plus := near (ε/2) (by rw [abs_of_pos (by positivity)]; linarith)
    have minus := near (-(ε/2)) (by rw [abs_neg,abs_of_pos (by positivity)]; linarith)
    have val (t : ℝ) : g (f t)=t := by simp [f,zero,hv]
    have one (b : Bool) (t : ℝ) (h : f t ∈ strict L) (sign : if b then 0<t else t<0) :
        (sph (side L g b)).Nonempty := by
      refine ⟨unit (f t),unit_mem (S := side L g b) ?_ ⟨h,by simpa [val] using sign⟩ ?_⟩
      · intro y hy a ha; refine ⟨strict_hom L _ hy.1 _ ha,?_⟩
        cases b
        · exact show g (a • y)<0 by simpa using mul_neg_of_pos_of_neg ha hy.2
        · exact show 0<g (a • y) by simpa using mul_pos ha hy.2
      · exact fun e => strict_nz L (e ▸ h)
    exact ⟨one false _ minus (by change -(ε/2)<0; linarith),one true _ plus (by change 0<ε/2; linarith)⟩
  · rintro ⟨⟨x,⟨hx,hn⟩,_⟩,⟨y,⟨hy,hp⟩,_⟩⟩
    change g x<0 at hn; change 0<g y at hp
    let a := g y/(g y-g x)
    let b := -g x/(g y-g x)
    have den : 0 < g y-g x := by linarith
    have ha : 0<a := div_pos hp den
    have hb : 0<b := div_pos (neg_pos.mpr hn) den
    have sum : a+b=1 := by dsimp [a,b]; field_simp; ring
    have hz := convex_strict L hx hy ha.le hb.le sum
    have zero : g (a • x + b • y)=0 := by simp [a,b]; field_simp; ring
    refine ⟨_,unit_mem (S := cut L g) ?_ ⟨hz,zero⟩ (fun e => strict_nz L (e ▸ hz))⟩
    intro z hz c hc
    exact ⟨strict_hom L _ hz.1 _ hc,by simp [hz.2]⟩

end

theorem one_side {T : Set V} (ht : IsPreconnected T)
    (sub : T ⊆ sph (strict L) \ sph (cut L g)) :
    T ⊆ sph (side L g false) ∨ T ⊆ sph (side L g true) := by
  have alt : T ⊆ {x | g x<0} ∪ {x | 0<g x} := by
    intro x hx
    have h := sub hx
    exact lt_or_gt_of_ne (fun eq => h.2 ⟨⟨h.1.1,eq⟩,h.1.2⟩)
  have c := g.continuous_of_finiteDimensional
  rcases IsPreconnected.subset_or_subset (isOpen_lt c continuous_const) (isOpen_lt continuous_const c)
    (Set.disjoint_left.mpr (fun {x} hx hy => (not_lt_of_gt (show g x<0 from hx)) (show 0<g x from hy))) alt ht with neg|pos
  · exact Or.inl (fun x hx => ⟨⟨(sub hx).1.1,neg hx⟩,(sub hx).1.2⟩)
  · exact Or.inr (fun x hx => ⟨⟨(sub hx).1.1,pos hx⟩,(sub hx).1.2⟩)

end SphereSplit
end

/- ChamberCount -/
section
/- Realized sign chambers and the change in their finite count. -/
namespace SphereSplit
open ChamberSlice Set Finset
variable {I : Type*} [Fintype I] [Nonempty I]
def signedForm (g : Normal) (b : Bool) : Normal := if b then g else -g
def signed (old : I → Normal) (s : I → Bool) : V →ₗ[ℝ] (I → ℝ) :=
  LinearMap.pi (fun i => signedForm (old i) (s i))

theorem alternatives (L : V →ₗ[ℝ] (I → ℝ)) (g : Normal) (ng : g≠0)
    (old : (sph (strict L)).Nonempty) : (sph (side L g false)).Nonempty ∨ (sph (side L g true)).Nonempty := by
  obtain ⟨x,hx⟩ := old
  rcases lt_trichotomy (g x) 0 with hn|hz|hp
  · exact Or.inl ⟨x,⟨hx.1,hn⟩,hx.2⟩
  · exact Or.inl (((split_iff L g ng).mp ⟨x,⟨hx.1,hz⟩,hx.2⟩).1)
  · exact Or.inr ⟨x,⟨hx.1,hp⟩,hx.2⟩

theorem unchanged (L : V →ₗ[ℝ] (I → ℝ)) (g : Normal)
    (miss : ¬ (sph (cut L g)).Nonempty) :
    ∃ b, sph (side L g b) = sph (strict L) ∧ sph (side L g (!b)) = ∅ := by
  have sub : sph (strict L) ⊆ sph (strict L) \ sph (cut L g) :=
    fun x hx => ⟨hx,fun h => miss ⟨x,h⟩⟩
  rcases one_side L g (pieces_connected L g).1 sub with neg|pos
  · refine ⟨false,Set.Subset.antisymm (fun x h => ⟨h.1.1,h.2⟩) neg,?_⟩
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact (not_lt_of_gt (show g x<0 from (neg ⟨hx.1.1,hx.2⟩).1.2)) hx.1.2
  · refine ⟨true,Set.Subset.antisymm (fun x h => ⟨h.1.1,h.2⟩) pos,?_⟩
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact (not_lt_of_gt (show 0<g x from (pos ⟨hx.1.1,hx.2⟩).1.2)) hx.1.2

noncomputable def faces (old : I → Normal) : Finset (I → Bool) := by
  classical exact univ.filter (fun s => (sph (strict (signed old s))).Nonempty)
noncomputable def crossed (old : I → Normal) (g : Normal) : Finset (I → Bool) := by
  classical exact univ.filter (fun s => (sph (cut (signed old s) g)).Nonempty)
noncomputable def inserted (old : I → Normal) (g : Normal) : Finset ((I → Bool) × Bool) := by
  classical exact univ.filter (fun sb => (sph (side (signed old sb.1) g sb.2)).Nonempty)

theorem face_increment (old : I → Normal) (g : Normal) (ng : g ≠ 0) :
    (inserted old g).card = (faces old).card + (crossed old g).card := by
  classical
  rw [inserted,faces,crossed]
  simp only [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  let L := signed old s
  have both := split_iff L g ng
  have either := alternatives L g ng
  have inc (b : Bool) : (sph (side L g b)).Nonempty → (sph (strict L)).Nonempty :=
    fun ⟨x,h⟩ => ⟨x,h.1.1,h.2⟩
  change (if (sph (side L g true)).Nonempty then 1 else 0) + _ = _ + _
  by_cases hn : (sph (side L g false)).Nonempty <;> by_cases hp : (sph (side L g true)).Nonempty
  · simp [L] at *; simp_all
  · simp [L] at *; simp_all
  · simp [L] at *; simp_all
  · simp [L] at *; simp_all

end SphereSplit
end

/- ChartInterval -/
section
/- A concrete bounded parameter interval in the affine normalized cut line. -/
namespace SphereSplit
open Set ChamberSlice
variable {I : Type*}

section
variable [Fintype I]
private theorem bounds (A B : I → ℝ) (pos : ∀ i, 0<A i)
    (hp : ∃ i, 0<B i) (hn : ∃ i, B i<0) :
    ∃ l r : ℝ, l<0 ∧ 0<r ∧ ∀ t : ℝ, (∀ i, 0<A i+t*B i) ↔ t∈Ioo l r := by
  classical
  let lower := (Finset.univ.filter (fun i => 0<B i)).image (fun i => -A i/B i)
  let upper := (Finset.univ.filter (fun i => B i<0)).image (fun i => -A i/B i)
  obtain ⟨p,hp⟩ := hp
  obtain ⟨n,hn⟩ := hn
  have lo : lower.Nonempty := ⟨_,Finset.mem_image.mpr ⟨p,by simpa using hp,rfl⟩⟩
  have hi : upper.Nonempty := ⟨_,Finset.mem_image.mpr ⟨n,by simpa using hn,rfl⟩⟩
  have iff' (t : ℝ) : (∀ i, 0<A i+t*B i) ↔ lower.max' lo<t ∧ t<upper.min' hi := by
    rw [Finset.max'_lt_iff,Finset.lt_min'_iff]
    constructor
    · intro h
      constructor
      · intro a ha
        obtain ⟨i,mem,rfl⟩ := Finset.mem_image.mp ha
        apply (div_lt_iff₀ (Finset.mem_filter.mp mem).2).mpr
        linarith [h i]
      · intro a ha
        obtain ⟨i,mem,rfl⟩ := Finset.mem_image.mp ha
        apply (lt_div_iff_of_neg (Finset.mem_filter.mp mem).2).mpr
        linarith [h i]
    · rintro ⟨a,b⟩ i
      rcases lt_trichotomy (B i) 0 with neg|zero|plus
      · have h := b _ (Finset.mem_image.mpr ⟨i,by simpa using neg,rfl⟩)
        have := (lt_div_iff_of_neg neg).mp h
        linarith
      · simpa [zero] using pos i
      · have h := a _ (Finset.mem_image.mpr ⟨i,by simpa using plus,rfl⟩)
        have := (div_lt_iff₀ plus).mp h
        linarith
  have zero := (iff' 0).mp (by simpa using pos)
  exact ⟨_,_,zero.1,zero.2,iff'⟩

end

section
variable [Fintype I] [Nonempty I]
noncomputable def height (L : V →ₗ[ℝ] (I → ℝ)) : Normal :=
  (∑ i, LinearMap.proj i : (I → ℝ) →ₗ[ℝ] ℝ).comp L

end

section
variable [Fintype I]
theorem height_apply (L : V →ₗ[ℝ] (I → ℝ)) (v : V) : height L v = ∑ i, L v i := by
  simp [height]

end

section
variable [Fintype I] [Nonempty I]
def normalizedCut (L : V →ₗ[ℝ] (I → ℝ)) (g : Normal) :=
  {v ∈ cut L g | height L v = 1}

end

section
variable [Fintype I] [Nonempty I]
theorem cut_interval (L : V →ₗ[ℝ] (I → ℝ)) (essential : L.ker=⊥) (g : Normal) (ng : g≠0)
    (hit : (sph (cut L g)).Nonempty) :
    ∃ (x u : V) (l r : ℝ), u≠0 ∧ l<0 ∧ 0<r ∧
      Function.Injective (fun t : ℝ => x+t • u) ∧
      normalizedCut L g = (fun t : ℝ => x+t • u) '' Ioo l r := by
  classical
  obtain ⟨v,⟨hv,hgv⟩,_⟩ := hit
  have nv : v≠0 := fun e => strict_nz L (e ▸ hv)
  obtain ⟨a,⟨ha,hs⟩,_⟩ := normalize L essential (fun i => (hv i).le) nv
  let x := a • v
  have hx : x∈strict L := strict_hom L v hv _ ha
  have gx : g x=0 := by simp [x,hgv]
  have θx : height L x=1 := (height_apply L x).trans hs.2
  let f := (height L).comp g.ker.subtype
  have nz : f≠0 := by
    intro e
    have h := DFunLike.congr_fun e (⟨x,gx⟩ : g.ker)
    change height L x = 0 at h
    linarith
  have rankG := Module.Dual.finrank_ker_add_one_of_ne_zero (f := g) ng
  have rankF := Module.Dual.finrank_ker_add_one_of_ne_zero (f := f) nz
  have three : Module.finrank ℝ V=3 := by simp [V]
  have one : Module.finrank ℝ f.ker=1 := by omega
  have : Nontrivial f.ker := Module.nontrivial_of_finrank_pos (by omega : 0<Module.finrank ℝ f.ker)
  obtain ⟨w,hw⟩ := exists_ne (0 : f.ker)
  let u : V := w.val.val
  have nu : u≠0 := fun z => hw (Subtype.ext (Subtype.ext z))
  have gu : g u=0 := w.val.property
  have θu : height L u=0 := w.property
  have sum0 := (height_apply L u).symm.trans θu
  have notZero : L u ≠ 0 := fun e => nu ((LinearMap.ker_eq_bot.mp essential) (e.trans L.map_zero.symm))
  have mixed (B : I → ℝ) (z : ∑ i,B i=0) (ne : B≠0) : ∃ i, B i<0 := by
    by_contra! nn
    exact ne (funext (fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => nn j)).mp z i (Finset.mem_univ _)))
  have neg := mixed _ sum0 notZero
  obtain ⟨i,hi⟩ := mixed (-(L u)) (by simpa using congrArg Neg.neg sum0) (neg_ne_zero.mpr notZero)
  have plus : ∃ i, 0<L u i := ⟨i,by simpa using hi⟩
  obtain ⟨l,r,hl,hr,test⟩ := bounds (L x) (L u) hx plus neg
  refine ⟨x,u,l,r,nu,hl,hr,?_,?_⟩
  · intro s t eq
    have e : (s-t) • u=0 := by rw [sub_smul,sub_eq_zero.mpr (add_left_cancel eq)]
    exact sub_eq_zero.mp ((smul_eq_zero.mp e).resolve_right nu)
  · ext y
    constructor
    · rintro ⟨⟨hy,gy⟩,θy⟩
      let d : g.ker := ⟨y-x,by simp [gy,gx]⟩
      let z : f.ker := ⟨d,by change height L (y-x)=0; simp [θy,θx]⟩
      obtain ⟨t,eq⟩ := (finrank_eq_one_iff_of_nonzero' w hw).mp one z
      have diff : t • u = y-x := congrArg (fun z : f.ker => z.val.val) eq
      have rep : x+t • u=y := by rw [diff]; abel
      refine ⟨t,(test t).mp ?_,rep⟩
      intro j; have h := hy j
      rw [← rep] at h
      simpa using h
    · rintro ⟨t,mem,rfl⟩
      refine ⟨⟨?_,by simp [gx,gu]⟩,by simp [θx,θu]⟩
      intro j; simpa using (test t).mpr mem j

end

end SphereSplit
end

/- CircleArcs -/
section
/- The sign cuts are precisely the connected components on the punctured circle. -/
namespace SphereSplit
open Set ChamberSlice
variable {I : Type*}
section
variable [Fintype I] [Nonempty I]
def punctured (old : I → Normal) (g : Normal) :=
  {x : V | radius x=1 ∧ g x=0 ∧ ∀ i, old i x ≠ 0}
end

section
variable [Fintype I] [Nonempty I]
noncomputable def word (old : I → Normal) (x : V) (i : I) : Bool := decide (0 < old i x)
end

section
variable [Fintype I] [Nonempty I]
def arc (old : I → Normal) (g : Normal) (s : I → Bool) := sph (cut (signed old s) g)

end

theorem strict_iff (old : I → Normal) (s : I → Bool) (x : V) :
    x∈strict (signed old s) ↔ ∀ i, if s i then 0<old i x else old i x<0 := by
  change (∀ i, 0<signedForm (old i) (s i) x) ↔ _
  simp only [signedForm]; constructor <;> intro h i <;> specialize h i <;> cases e : s i <;> simpa [e] using h

theorem arc_iff (old : I → Normal) (g : Normal) (s : I → Bool) (x : V) :
    x∈arc old g s ↔ x∈punctured old g ∧ word old x=s := by
  constructor
  · rintro ⟨⟨h,hg⟩,hr⟩
    have sg := (strict_iff old s x).mp h
    refine ⟨⟨hr,hg,?_⟩,?_⟩
    · intro i; specialize sg i; cases e : s i <;> simp [e] at sg
      · exact (show old i x<0 from sg).ne
      · exact (show 0<old i x from sg).ne'
    · funext i; specialize sg i; cases e : s i <;> simp [e] at sg
      · simp [word,not_lt.mpr (show old i x<0 from sg).le]
      · simp [word,(show 0<old i x from sg)]
  · rintro ⟨⟨hr,hg,non⟩,rfl⟩
    refine ⟨⟨(strict_iff ..).mpr ?_,hg⟩,hr⟩
    intro i; by_cases pos : 0<old i x
    · simp [word,pos]
    · simp [word,pos,lt_of_le_of_ne (le_of_not_gt pos) (non i)]

section
variable [Fintype I] [Nonempty I]
theorem component (old : I → Normal) (g : Normal) {x : V} (hx : x ∈ punctured old g) :
    connectedComponentIn (punctured old g) x = arc old g (word old x) := by
  let T := connectedComponentIn (punctured old g) x
  have sub := connectedComponentIn_subset (punctured old g) x
  have pre := isPreconnected_connectedComponentIn (F := punctured old g) (x := x)
  have mem := mem_connectedComponentIn hx
  apply Subset.antisymm
  · intro y hy; apply (arc_iff ..).mpr
    refine ⟨sub hy,?_⟩
    funext i
    have ct := (old i).continuous_of_finiteDimensional
    have alt : T ⊆ {z | old i z<0} ∪ {z | 0<old i z} := fun z hz =>
      lt_or_gt_of_ne ((sub hz).2.2 i)
    rcases IsPreconnected.subset_or_subset (isOpen_lt ct continuous_const) (isOpen_lt continuous_const ct)
      (Set.disjoint_left.mpr (fun {z} hn hp => (not_lt_of_gt (show old i z<0 from hn)) hp)) alt pre with hn|hp
    · simp [word,not_lt.mpr (show old i y<0 from hn hy).le,not_lt.mpr (show old i x<0 from hn mem).le]
    · simp [word,(show 0<old i y from hp hy),(show 0<old i x from hp mem)]
  · exact (pieces_connected (signed old (word old x)) g).2.1.subset_connectedComponentIn
      ((arc_iff ..).mpr ⟨hx,rfl⟩) (fun y h => ((arc_iff ..).mp h).1)

end

section
variable [Fintype I] [Nonempty I]
theorem spherical_interval (L : V →ₗ[ℝ] (I → ℝ)) (essential : L.ker=⊥) (g : Normal) (ng : g≠0)
    (hit : (sph (cut L g)).Nonempty) :
    ∃ (x u : V) (l r : ℝ), l<0 ∧ 0<r ∧ u≠0 ∧
      sph (cut L g) = (fun t : ℝ => unit (x+t • u)) '' Ioo l r := by
  obtain ⟨x,u,l,r,nu,hl,hr,_,eq⟩ := cut_interval L essential g ng hit
  refine ⟨x,u,l,r,hl,hr,nu,?_⟩
  ext z; constructor
  · rintro ⟨⟨hz,hg⟩,rad⟩
    have nz : z≠0 := fun e => strict_nz L (e ▸ hz)
    obtain ⟨a,⟨ha,hs⟩,_⟩ := normalize L essential (fun i => (hz i).le) nz
    have v : a • z ∈ normalizedCut L g :=
      ⟨⟨strict_hom L z hz a ha,by simp [hg]⟩,(height_apply L _).trans hs.2⟩
    obtain ⟨t,ht,rep⟩ := eq ▸ v
    change x+t • u = a • z at rep
    exact ⟨t,ht,by change unit (x+t • u) = z; rw [rep,unit,rad_smul,rad,abs_of_pos ha,mul_one,smul_smul,inv_mul_cancel₀ ha.ne',one_smul]⟩
  · rintro ⟨t,ht,rfl⟩
    have h := eq.symm ▸ (show x+t • u ∈ (fun s : ℝ => x+s • u) '' Ioo l r from ⟨t,ht,rfl⟩)
    apply unit_mem (S := cut L g) _ h.1 (fun e => strict_nz L (e ▸ h.1.1))
    intro v hv a ha
    exact ⟨strict_hom L v hv.1 a ha,by simp [hv.2]⟩

end

end SphereSplit
end

/- IntersectionRays -/
section
/- Finite, coordinate-defined ray sets. Coincident intersections are counted once. -/
namespace SphereSplit
open Set ChamberSlice Finset
def pairSet (f g : Normal) := {x : V | radius x=1 ∧ f x=0 ∧ g x=0}

theorem pair_description {f g : Normal} (nf : f≠0) (ng : g≠0) (ind : f.ker ≠ g.ker) :
    ∃ u : V, radius u=1 ∧ u≠-u ∧ pairSet f g = {u,-u} := by
  let h := g.comp f.ker.subtype
  have dim (z : Normal) (nz : z≠0) : Module.finrank ℝ z.ker=2 := by
    have a := Module.Dual.finrank_ker_add_one_of_ne_zero (f := z) nz
    have three : Module.finrank ℝ V=3 := by simp [V]
    omega
  have nh : h≠0 := by
    intro eq
    apply ind
    apply Submodule.eq_of_le_of_finrank_le _ (by rw [dim f nf,dim g ng])
    intro x hx
    exact DFunLike.congr_fun eq (⟨x,hx⟩ : f.ker)
  have dh := Module.Dual.finrank_ker_add_one_of_ne_zero (f := h) nh
  have one : Module.finrank ℝ h.ker=1 := by rw [dim f nf] at dh; omega
  have : Nontrivial h.ker := Module.nontrivial_of_finrank_pos (by omega : 0<Module.finrank ℝ h.ker)
  obtain ⟨w,nw⟩ := exists_ne (0:h.ker)
  let v : V := w.val.val
  have nv : v≠0 := fun e => nw (Subtype.ext (Subtype.ext e))
  have pv := rad_pos nv
  have fv : f v=0 := w.val.property
  have gv : g v=0 := w.property
  have norm : radius (unit v)=1 := by rw [unit,rad_smul,abs_of_pos (inv_pos.mpr pv),inv_mul_cancel₀ pv.ne']
  have uz : unit v≠0 := (smul_ne_zero (inv_ne_zero pv.ne') nv)
  refine ⟨unit v,norm,?_,?_⟩
  · intro eq; exact uz ((self_eq_neg (a := unit v)).mp eq)
  · ext x; constructor
    · rintro ⟨rx,fx,gx⟩
      let z : h.ker := ⟨⟨x,fx⟩,gx⟩
      obtain ⟨t,eq⟩ := (finrank_eq_one_iff_of_nonzero' w nw).mp one z
      have e : t • v=x := congrArg (fun w : h.ker => w.val.val) eq
      rw [← e,rad_smul] at rx
      have abs : |t|=(radius v)⁻¹ := eq_inv_of_mul_eq_one_left rx
      rcases le_total 0 t with pos|neg
      · rw [abs_of_nonneg pos] at abs
        exact Or.inl (e.symm.trans (by rw [abs]; rfl))
      · rw [abs_of_nonpos neg] at abs
        exact Or.inr (e.symm.trans (by rw [show t= -(radius v)⁻¹ by linarith,neg_smul]; rfl))
    · rintro (eq|eq)
      · change x=unit v at eq
        subst x; exact ⟨norm,by simp [unit,fv],by simp [unit,gv]⟩
      · change x= -unit v at eq
        subst x
        exact ⟨by simpa [radius] using norm,by simp [unit,fv],by simp [unit,gv]⟩

noncomputable def finitePoints (s : Set V) : Finset V := by
  classical
  exact if h : s.Finite then h.toFinset else ∅

noncomputable def rays (f g : Normal) := finitePoints (pairSet f g)

theorem mem_rays {f g : Normal} (nf : f≠0) (ng : g≠0) (ind : f.ker≠g.ker) (x : V) :
    x∈rays f g ↔ x∈pairSet f g := by
  classical
  obtain ⟨u,_,_,eq⟩ := pair_description nf ng ind
  have finite : (pairSet f g).Finite := eq ▸ (Set.toFinite _)
  simp [rays,finitePoints,finite]

theorem rays_comm (f g : Normal) : rays f g = rays g f := by
  have eq : pairSet f g = pairSet g f := by ext; simp only [pairSet,mem_ofPred_eq]; tauto
  exact congrArg finitePoints eq

noncomputable def cutRays (S : Finset Normal) (g : Normal) := S.biUnion (rays g)
noncomputable def vertices (S : Finset Normal) := by
  classical exact S.biUnion (fun f => cutRays (S.erase f) f)

theorem mem_vertices {S : Finset Normal} {x : V} : x∈vertices S ↔
    ∃ f∈S, ∃ h∈S, h≠f ∧ x∈rays f h := by
  classical simp only [vertices,cutRays,Finset.mem_biUnion,Finset.mem_erase]; tauto

noncomputable def newVertices (S : Finset Normal) (g : Normal) := cutRays S g \ vertices S

open Classical in
theorem vertex_increment (S : Finset Normal) (g : Normal) (fresh : g∉S) :
    (vertices (insert g S)).card = (vertices S).card + (newVertices S g).card := by
  classical
  have eq : vertices (insert g S) = vertices S ∪ cutRays S g := by
    ext x
    simp only [mem_vertices,Finset.mem_insert,Finset.mem_union,cutRays,Finset.mem_biUnion]
    constructor
    · rintro ⟨f,(rfl|hf),h,(rfl|hh),ne,mem⟩
      · exact False.elim (ne rfl)
      · exact Or.inr ⟨h,hh,mem⟩
      · exact Or.inr ⟨f,hf,(rays_comm _ _) ▸ mem⟩
      · exact Or.inl ⟨f,hf,h,hh,ne,mem⟩
    · rintro (⟨f,hf,h,hh,ne,mem⟩|⟨h,hh,mem⟩)
      · exact ⟨f,Or.inr hf,h,Or.inr hh,ne,mem⟩
      · exact ⟨g,Or.inl rfl,h,Or.inr hh,fun e => fresh (e ▸ hh),mem⟩
  rw [eq,← Finset.union_sdiff_self_eq_union]
  exact Finset.card_union_of_disjoint Finset.disjoint_sdiff

end SphereSplit
end

/- RestrictedSigns -/
section
/- Use a linear retraction to count sign chambers restricted to a plane. -/
namespace SphereSplit
open Set ChamberSlice
variable {I : Type*} [Fintype I] [Nonempty I]
def realizes (old : I → Normal) (s : I → Bool) (x : V) :=
  ∀ i, if s i then 0<old i x else old i x<0

theorem raw_face (old : I → Normal) (s : I → Bool) :
    s ∈ faces old ↔ ∃ x, realizes old s x := by
  classical
  simp only [faces,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨x,h⟩; exact ⟨x,(strict_iff ..).mp h.1⟩
  · rintro ⟨x,h⟩
    have hx := (strict_iff ..).mpr h
    exact ⟨_,unit_mem (strict_hom _) hx (fun e => strict_nz _ (e ▸ hx))⟩

theorem raw_cut (old : I → Normal) (g : Normal) (s : I → Bool) :
    s ∈ crossed old g ↔ ∃ x, realizes old s x ∧ g x=0 := by
  classical
  simp only [crossed,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨x,h⟩; exact ⟨x,(strict_iff ..).mp h.1.1,h.1.2⟩
  · rintro ⟨x,h,hg⟩
    have hx := (strict_iff ..).mpr h
    refine ⟨_,unit_mem (S := cut (signed old s) g) ?_ ⟨hx,hg⟩ (fun e => strict_nz _ (e ▸ hx))⟩
    intro y hy a ha; exact ⟨strict_hom _ y hy.1 a ha,by simp [hy.2]⟩

theorem cons_faces {n : Nat} [Nonempty (Fin n)] (old : Fin n → Normal) (h : Normal) :
    (faces (Fin.cons h old)).card = (inserted old h).card := by
  classical
  let e : ((Fin n → Bool) × Bool) ≃ (Fin (n+1) → Bool) :=
    (Equiv.prodComm ..).trans (Fin.consEquiv (fun _ => Bool))
  have eq : faces (Fin.cons h old) = (inserted old h).map e.toEmbedding := by
    apply Finset.ext
    intro t
    obtain ⟨⟨s,b⟩,rfl⟩ := e.surjective t
    rw [Finset.mem_map_equiv,raw_face]
    change _ ↔ (s,b) ∈ inserted old h
    simp only [inserted,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨x,hx⟩
      have hx0 := hx 0
      change (if b then 0<h x else h x<0) at hx0
      have tail : realizes old s x := fun i => by simpa [e,Fin.consEquiv] using hx i.succ
      have hy := (strict_iff ..).mpr tail
      refine ⟨_,unit_mem (S := side (signed old s) h b) ?_ ⟨hy,hx0⟩ (fun z => strict_nz _ (z ▸ hy))⟩
      intro y hY a ha
      refine ⟨strict_hom _ _ hY.1 _ ha,?_⟩
      cases b
      · exact show h (a • y)<0 by simpa using mul_neg_of_pos_of_neg ha hY.2
      · exact show 0<h (a • y) by simpa using mul_pos ha hY.2
    · rintro ⟨x,hx⟩
      refine ⟨x,?_⟩
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hx.1.2
      · simpa [e,Fin.consEquiv] using (strict_iff ..).mp hx.1.1 j
  rw [eq,Finset.card_map]

structure Retraction (g : Normal) where
  proj : V →ₗ[ℝ] V
  into (x) : g (proj x)=0
  fix (x) : g x=0 → proj x=x

theorem has_retraction (g : Normal) (ng : g≠0) : Nonempty (Retraction g) := by
  obtain ⟨v,hv⟩ := (LinearMap.surjective ng) 1
  let p := LinearMap.id (R := ℝ) (M := V) - g.smulRight v
  exact ⟨⟨p,fun x => by simp [p,hv],fun x hx => by simp [p,hx]⟩⟩

theorem projected (old : I → Normal) (g : Normal) (P : Retraction g) :
    faces (fun i => (old i).comp P.proj) = crossed old g := by
  ext s; rw [raw_face,raw_cut]
  constructor
  · rintro ⟨x,h⟩; exact ⟨P.proj x,h,P.into x⟩
  · rintro ⟨x,h,gx⟩
    exact ⟨x,by change realizes old s (P.proj x); rwa [P.fix x gx]⟩

theorem transverse {g h : Normal} (ng : g≠0) (nh : h≠0) (ind : g.ker≠h.ker) (P : Retraction g) :
    h.comp P.proj ≠ 0 := by
  intro eq
  apply ind
  apply Submodule.eq_of_le_of_finrank_le
  · intro x hx
    have z := DFunLike.congr_fun eq x
    change h (P.proj x)=0 at z
    rwa [P.fix x hx] at z
  · have a := Module.Dual.finrank_ker_add_one_of_ne_zero (f := g) ng
    have b := Module.Dual.finrank_ker_add_one_of_ne_zero (f := h) nh
    omega

end SphereSplit
end

/- CircleEnumeration -/
section
/- Count the actual connected arcs by successively adding paired antipodal rays. -/
namespace SphereSplit
open Set ChamberSlice
open Classical
variable {I : Type*}

section
variable [Fintype I] [Nonempty I]
noncomputable def marks (old : I → Normal) (g : Normal) := Finset.univ.biUnion (fun i => rays g (old i))

end

section
variable [Fintype I]
theorem mem_marks (old : I → Normal) (g : Normal) (ng : g≠0)
    (nz : ∀ i, old i≠0) (ind : ∀ i,g.ker≠(old i).ker) {x : V} :
    x ∈ marks old g ↔ radius x=1 ∧ g x=0 ∧ ∃ i, old i x=0 := by
  simp only [marks,Finset.mem_biUnion,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨a,b,c⟩ := (mem_rays ng (nz i) (ind i) x).mp h
    exact ⟨a,b,i,c⟩
  · rintro ⟨a,b,i,c⟩
    exact ⟨i,(mem_rays ng (nz i) (ind i) x).mpr ⟨a,b,c⟩⟩

end

section
variable [Fintype I] [Nonempty I]
theorem projected_cut_count (old : I → Normal) (g h : Normal) (P : Retraction g)
    (ng : g≠0) (nh : h≠0) (gh : g.ker ≠ h.ker)
    (nz : ∀ i, old i≠0) (ind : ∀ i, g.ker ≠ (old i).ker) :
    (crossed (fun i => (old i).comp P.proj) (h.comp P.proj)).card =
      (rays g h \ marks old g).card := by
  classical
  let fresh := rays g h \ marks old g
  have classify (x : V) : x∈fresh ↔ x∈punctured old g ∧ h x=0 := by
    simp only [fresh,Finset.mem_sdiff,mem_rays ng nh gh,mem_marks old g ng nz ind,
      pairSet,punctured,Set.mem_ofPred_eq]
    tauto
  have sets : crossed (fun i => (old i).comp P.proj) (h.comp P.proj) = fresh.image (word old) := by
    ext s; rw [raw_cut,Finset.mem_image]
    constructor
    · rintro ⟨x,sx,hx⟩
      have hy : P.proj x∈strict (signed old s) := (strict_iff ..).mpr sx
      have mem : unit (P.proj x) ∈ arc old g s := by
        apply unit_mem (S := cut (signed old s) g) _ ⟨hy,P.into x⟩ (fun e => strict_nz _ (e ▸ hy))
        intro y hY a ha
        exact ⟨strict_hom _ _ hY.1 _ ha,by simp [hY.2]⟩
      obtain ⟨reg,eq⟩ := (arc_iff ..).mp mem
      exact ⟨_,(classify _).mpr ⟨reg,by simp [unit,show h (P.proj x)=0 from hx]⟩,eq⟩
    · rintro ⟨x,mem,rfl⟩
      obtain ⟨reg,hx⟩ := (classify _).mp mem
      have sign := (strict_iff ..).mp (((arc_iff ..).mpr ⟨reg,rfl⟩).1.1)
      refine ⟨x,?_,?_⟩
      · change realizes old (word old x) (P.proj x); rwa [P.fix x reg.2.1]
      · change h (P.proj x)=0; rwa [P.fix x reg.2.1]
  rw [sets]
  apply Finset.card_image_of_injOn
  intro x hx y hy eq
  obtain ⟨u,_,_,pair⟩ := pair_description ng nh gh
  have binary (v : V) (hv : v∈fresh) : v=u ∨ v= -u := by
    have hit := (mem_rays ng nh gh v).mp (Finset.mem_sdiff.mp hv).1
    rw [pair] at hit
    simpa using hit
  let i := Classical.arbitrary I
  have sign := congrFun eq i
  have non := ((classify x).mp hx).1.2.2 i
  rcases binary x hx with rfl|rfl <;> rcases binary y hy with rfl|rfl <;>
    first | rfl | exfalso; simp [word] at sign non; grind

end

section
variable [Fintype I] [Nonempty I]
theorem marks_cons {n : Nat} (old : Fin n → Normal) (g h : Normal) :
    marks (Fin.cons h old) g = marks old g ∪ rays g h := by
  ext x; simp only [marks,Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_union]
  constructor
  · rintro ⟨i,hi⟩
    refine Fin.cases (fun z => Or.inr z) (fun j z => Or.inl ⟨j,z⟩) i hi
  · rintro (⟨i,hi⟩|hi)
    · exact ⟨i.succ,by simpa using hi⟩
    · exact ⟨0,hi⟩

end

section
variable [Fintype I] [Nonempty I]
theorem circle_count (n : Nat) (old : Fin (n+1) → Normal) (g : Normal) (ng : g≠0)
    (nz : ∀ i, old i≠0) (ind : ∀ i, g.ker ≠ (old i).ker) :
    (crossed old g).card = (marks old g).card := by
  classical
  obtain ⟨P⟩ := has_retraction g ng
  induction n with
  | zero =>
    let f := old 0
    have nz' := transverse ng (nz 0) (ind 0) P
    have eq : faces (fun i => (old i).comp P.proj) = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro s
      rw [raw_face]
      obtain ⟨x,hx⟩ := (LinearMap.surjective nz') (if s 0 then 1 else -1)
      refine ⟨x,?_⟩
      intro i
      have e : i=0 := by omega
      subst i
      cases e : s 0 <;> simp_all
    have rm : marks old g = rays g (old 0) := by ext x; simp [marks]
    obtain ⟨u,_,ne,pair⟩ := pair_description ng (nz 0) (ind 0)
    have rpair : rays g (old 0) = {u,-u} := by
      ext x
      rw [mem_rays ng (nz 0) (ind 0),pair]
      simp
    rw [← projected old g P,eq,rm,rpair]
    simp [ne]
  | succ n ih =>
    let tail := Fin.tail old
    let h := old 0
    have rep : Fin.cons h tail = old := Fin.cons_self_tail old
    have nzT (i : Fin (n+1)) := nz i.succ
    have indT (i : Fin (n+1)) := ind i.succ
    have enc := cons_faces (fun i => (tail i).comp P.proj) (h.comp P.proj)
    have rep' : Fin.cons (h.comp P.proj) (fun i => (tail i).comp P.proj) =
        fun i => (old i).comp P.proj := by funext i; refine Fin.cases rfl (fun j => ?_) i; rfl
    rw [rep',projected,face_increment _ _ (transverse ng (nz 0) (ind 0) P),projected,
      projected_cut_count tail g h P ng (nz 0) (ind 0) nzT indT,ih tail nzT indT] at enc
    rw [enc,← rep,marks_cons,← Finset.union_sdiff_self_eq_union,Finset.card_union_of_disjoint Finset.disjoint_sdiff]

end

section
variable [Fintype I] [Nonempty I]
theorem actual_face_increment (n : Nat) (old : Fin (n+1) → Normal) (g : Normal)
    (ng : g≠0) (nz : ∀ i, old i≠0) (ind : ∀ i, g.ker ≠ (old i).ker) :
    (faces (Fin.cons g old)).card = (faces old).card + (marks old g).card := by
  rw [cons_faces, face_increment old g ng, circle_count n old g ng nz ind]

end

end SphereSplit
end

/- CarrierEdges -/
section
namespace SphereSplit
open ChamberSlice Finset Classical
noncomputable section

/-- The normals represent distinct planes, and all define genuine great circles. -/
structure Simple (S : Finset Normal) : Prop where
  nz : ∀ f ∈ S, f ≠ 0
  sep : ∀ f ∈ S, ∀ h ∈ S, f ≠ h → f.ker ≠ h.ker

def wallList (S : Finset Normal) (i : Fin S.card) : Normal :=
  ((S.equivFin).symm i).val

theorem image_walls (S : Finset Normal) : univ.image (wallList S) = S := by
  ext f
  simp only [mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩; exact ((S.equivFin).symm i).property
  · intro hf; exact ⟨S.equivFin ⟨f,hf⟩,by simp [wallList]⟩

/-- Each realized word is one connected component on the punctured carrier. -/
def gaps (S : Finset Normal) (f : Normal) := crossed (wallList (S.erase f)) f

def edgeCount (S : Finset Normal) := ∑ f ∈ S, (gaps S f).card

theorem marks_image {n : ℕ} (L : Fin n → Normal) (f : Normal) :
    marks L f = cutRays (univ.image L) f := by
  ext x; simp [marks,cutRays]

theorem crossed_card {n : ℕ} (L : Fin n → Normal) (f : Normal) (nf : f≠0)
    (hn : 0<n) (nz : ∀ i,L i≠0) (sep : ∀ i,f.ker≠(L i).ker) :
    (crossed L f).card = (cutRays (univ.image L) f).card := by
  cases n with
  | zero => omega
  | succ n => rw [circle_count n L f nf nz sep,marks_image]

theorem gaps_card {S : Finset Normal} (simple : Simple S) {f : Normal}
    (hf : f∈S) (many : 2≤S.card) :
    (gaps S f).card = (cutRays (S.erase f) f).card := by
  let U := S.erase f
  have atIndex (i : Fin U.card) := ((U.equivFin).symm i).property
  have pos : 0<U.card := by dsimp [U]; rw [card_erase_of_mem hf]; omega
  calc
    _ = (cutRays (univ.image (wallList U)) f).card :=
      crossed_card _ f (simple.nz f hf) pos
        (fun i => simple.nz _ (mem_erase.mp (atIndex i)).2)
        (fun i => simple.sep _ hf _ (mem_erase.mp (atIndex i)).2 (mem_erase.mp (atIndex i)).1.symm)
    _ = _ := by rw [image_walls]

def gains (S : Finset Normal) (g f : Normal) := rays f g \ cutRays (S.erase f) f

theorem gain_iff {S : Finset Normal} {g f : Normal} (simple : Simple (insert g S))
    (hg : g∉S) (hf : f∈S) (x : V) :
    x∈gains S g f ↔ x∈rays f g ∧ x∉vertices S := by
  have old {k : Normal} (hk : k∈S) : k∈insert g S := mem_insert_of_mem hk
  have fg : f≠g := fun e => hg (e ▸ hf)
  have pair {j k : Normal} (hj : j∈insert g S) (hk : k∈insert g S) (ne : j≠k) :=
    mem_rays (simple.nz _ hj) (simple.nz _ hk) (simple.sep _ hj _ hk ne) x
  rw [gains,mem_sdiff]
  constructor
  · rintro ⟨hit,absent⟩
    refine ⟨hit,?_⟩
    rintro v
    obtain ⟨j,hj,k,hk,ne,hjk⟩ := mem_vertices.mp v
    obtain ⟨rx,fx,_⟩ := (pair (old hf) (mem_insert_self ..) fg).mp hit
    obtain ⟨_,jx,kx⟩ := (pair (old hj) (old hk) ne.symm).mp hjk
    apply absent
    by_cases eq : j=f
    · subst j; exact mem_biUnion.mpr ⟨k,mem_erase.mpr ⟨ne,hk⟩,hjk⟩
    · exact mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨eq,hj⟩,(pair (old hf) (old hj) (Ne.symm eq)).mpr ⟨rx,fx,jx⟩⟩
  · rintro ⟨hit,absent⟩
    refine ⟨hit,fun h => absent ?_⟩
    obtain ⟨k,hk,hx⟩ := mem_biUnion.mp h
    exact mem_vertices.mpr ⟨f,hf,k,(mem_erase.mp hk).2,(mem_erase.mp hk).1,hx⟩

theorem gain_partition {S : Finset Normal} {g : Normal} (simple : Simple (insert g S))
    (hg : g∉S) : (∑ f ∈ S, (gains S g f).card) = (newVertices S g).card := by
  have eq : S.biUnion (gains S g) = newVertices S g := by
    ext x
    simp only [newVertices,cutRays,mem_sdiff,mem_biUnion]
    constructor
    · rintro ⟨f,hf,hx⟩
      obtain ⟨hit,absent⟩ := (gain_iff simple hg hf x).mp hx
      exact ⟨⟨f,hf,(rays_comm f g) ▸ hit⟩,absent⟩
    · rintro ⟨⟨f,hf,hit⟩,absent⟩
      exact ⟨f,hf,(gain_iff simple hg hf x).mpr ⟨(rays_comm g f) ▸ hit,absent⟩⟩
  rw [← eq,card_biUnion]
  intro f hf k hk ne
  apply disjoint_left.mpr
  intro x xf xk
  obtain ⟨hit,absent⟩ := (gain_iff simple hg hf x).mp xf
  obtain ⟨hit',_⟩ := (gain_iff simple hg hk x).mp xk
  have old {j : Normal} (hj : j∈S) : j∈insert g S := mem_insert_of_mem hj
  have pair {j l : Normal} (hj : j∈insert g S) (hl : l∈insert g S) (nj : j≠l) :=
    mem_rays (simple.nz _ hj) (simple.nz _ hl) (simple.sep _ hj _ hl nj) x
  obtain ⟨rx,fx,_⟩ := (pair (old hf) (mem_insert_self ..) (fun e => hg (e ▸ hf))).mp hit
  obtain ⟨_,kx,_⟩ := (pair (old hk) (mem_insert_self ..) (fun e => hg (e ▸ hk))).mp hit'
  exact absent (mem_vertices.mpr ⟨f,hf,k,hk,ne.symm,(pair (old hf) (old hk) ne).mpr ⟨rx,fx,kx⟩⟩)

theorem edge_increment {S : Finset Normal} {g : Normal} (simple : Simple (insert g S))
    (hg : g∉S) (many : 2≤S.card) :
    edgeCount (insert g S) = edgeCount S + (newVertices S g).card + (cutRays S g).card := by
  have old : Simple S := ⟨fun _ h => simple.nz _ (mem_insert_of_mem h),
    fun _ h _ k => simple.sep _ (mem_insert_of_mem h) _ (mem_insert_of_mem k)⟩
  have many' : 2≤(insert g S).card := by rw [card_insert_of_notMem hg]; omega
  have inc (f : Normal) (hf : f∈S) :
      (gaps (insert g S) f).card = (gaps S f).card + (gains S g f).card := by
    rw [gaps_card simple (mem_insert_of_mem hf) many',gaps_card old hf many]
    have ne : f≠g := fun e => hg (e ▸ hf)
    have eq : cutRays ((insert g S).erase f) f = cutRays (S.erase f) f ∪ rays f g := by
      rw [erase_insert_of_ne ne.symm]; simp [cutRays,union_comm]
    rw [eq,← union_sdiff_self_eq_union,card_union_of_disjoint disjoint_sdiff]; rfl
  unfold edgeCount
  rw [sum_insert hg,gaps_card simple (mem_insert_self ..) many',erase_insert hg,
    sum_congr rfl inc,sum_add_distrib,gain_partition simple hg]
  omega

end
end SphereSplit
end

/- GapOrbit -/
section
namespace SphereSplit
open ChamberSlice Finset Classical Set
noncomputable section
variable {I : Type*}

section
variable [Fintype I] [Nonempty I]
def oppositeWord (s : I → Bool) := fun i => !(s i)

end

theorem opposite_twice (s : I → Bool) : oppositeWord (oppositeWord s)=s := by
  funext i; simp [oppositeWord]

section
variable [Nonempty I]
theorem opposite_free (s : I → Bool) : oppositeWord s≠s := by
  intro eq; have h := congrFun eq (Classical.arbitrary I)
  simp [oppositeWord] at h

end

section
variable [Fintype I] [Nonempty I]
theorem ray_free {x : V} (rx : radius x=1) : -x ≠ x := by
  intro eq; have z := (self_eq_neg (a:=x)).mp eq.symm
  simp [z,radius] at rx

end

theorem arc_neg (L : I → Normal) (f : Normal) (s : I → Bool) (x : V) :
    -x ∈ arc L f (oppositeWord s) ↔ x∈arc L f s := by
  change ((-x ∈ strict (signed L (oppositeWord s)) ∧ f (-x)=0) ∧ radius (-x)=1) ↔ _
  change _ ↔ ((x∈strict (signed L s) ∧ f x=0) ∧ radius x=1)
  rw [strict_iff,strict_iff]
  have cond (i : I) : (if oppositeWord s i then 0<L i (-x) else L i (-x)<0) ↔
      (if s i then 0<L i x else L i x<0) := by cases e:s i <;> simp [oppositeWord,e]
  rw [forall_congr' cond]
  simp [radius]

section
variable [Fintype I] [Nonempty I]
theorem crossed_opposite (L : I → Normal) (f : Normal) (s : I → Bool) :
    oppositeWord s∈crossed L f ↔ s∈crossed L f := by
  have mem (t) : t∈crossed L f ↔ (arc L f t).Nonempty := by simp [crossed,arc]
  rw [mem,mem]; constructor
  · rintro ⟨x,hx⟩; exact ⟨-x,(arc_neg L f s (-x)).mp (by simpa using hx)⟩
  · rintro ⟨x,hx⟩; exact ⟨-x,(arc_neg L f s x).mpr hx⟩

/- Choose the lift on the positive side of one specified old wall. -/
end

section
variable [Fintype I] [Nonempty I]
def representative (anchor : I) (s : I → Bool) := if s anchor then s else oppositeWord s

end

theorem same_orbit (anchor : I) (s t : I → Bool) :
    representative anchor s=representative anchor t ↔ s=t ∨ s=oppositeWord t := by
  constructor
  · cases a : s anchor <;> cases b : t anchor <;> simp [representative,a,b] <;>
      intro h <;> first | exact Or.inl h | exact Or.inr h |
        simpa [opposite_twice] using congrArg oppositeWord h | 
        exact Or.inl (by simpa [opposite_twice] using congrArg oppositeWord h) |
        exact Or.inr (by simpa [opposite_twice] using congrArg oppositeWord h)
  · rintro (rfl|rfl)
    · rfl
    · cases e:t anchor <;> simp [representative,opposite_twice,oppositeWord,e]

end
end SphereSplit
end

/- CarrierChart -/
section
namespace SphereSplit
open ChamberSlice Finset Classical Set
noncomputable section
variable {I : Type*} [Fintype I]

/-- In the carrier plane, h=1 is the affine chart and ±u are the two poles. -/
structure CarrierChart (f h : Normal) where
  x : V
  u : V
  fx : f x=0
  fu : f u=0
  hx : h x=1
  hu : h u=0
  nu : u≠0
  pencil (v : V) : f v=0 → h v=0 → ∃ t : ℝ,t • u=v

theorem make_chart {f h : Normal} (nf : f≠0) (nh : h≠0) (sep : f.ker≠h.ker) :
    Nonempty (CarrierChart f h) := by
  obtain ⟨P⟩ := has_retraction f nf
  obtain ⟨a,ha⟩ := LinearMap.surjective (transverse nf nh sep P) 1
  let H := h.comp f.ker.subtype
  have ne : H≠0 := by
    intro eq; have z := DFunLike.congr_fun eq (⟨P.proj a,P.into a⟩ : f.ker)
    exact one_ne_zero (ha.symm.trans z)
  have df := Module.Dual.finrank_ker_add_one_of_ne_zero (f:=f) nf
  have dh := Module.Dual.finrank_ker_add_one_of_ne_zero (f:=H) ne
  have three : Module.finrank ℝ V=3 := by simp [V]
  have one : Module.finrank ℝ H.ker=1 := by omega
  let _ : Nontrivial H.ker := Module.nontrivial_of_finrank_pos (by omega : 0<Module.finrank ℝ H.ker)
  obtain ⟨u,nu⟩ := exists_ne (0 : H.ker)
  refine ⟨⟨P.proj a,u.val.val,P.into a,u.val.property,ha,u.property,
    fun z => nu (Subtype.ext (Subtype.ext z)),?_⟩⟩
  intro v fv hv
  obtain ⟨t,ht⟩ := (finrank_eq_one_iff_of_nonzero' u nu).mp one (⟨⟨v,fv⟩,hv⟩ : H.ker)
  exact ⟨t,congrArg (fun z : H.ker => z.val.val) ht⟩

namespace CarrierChart
variable {f h : Normal} (C : CarrierChart f h)
def line (t : ℝ) := C.x+t • C.u

theorem height (t : ℝ) : h (C.line t)=1 := by simp [line,C.hx,C.hu]

theorem coord {v : V} (fv : f v=0) (hv : h v=1) : ∃ t,C.line t=v := by
  obtain ⟨t,eq⟩ := C.pencil (v-C.x) (by simp [fv,C.fx]) (by simp [hv,C.hx])
  exact ⟨t,by rw [line,eq]; abel⟩

theorem polar {v : V} (rv : radius v=1) (fv : f v=0) (hv : h v=0) :
    v=unit C.u ∨ v= -unit C.u := by
  obtain ⟨t,rfl⟩ := C.pencil v fv hv
  rw [rad_smul] at rv
  have ab := eq_inv_of_mul_eq_one_left rv
  rcases le_total 0 t with p|n
  · rw [abs_of_nonneg p] at ab; rw [ab]; exact Or.inl rfl
  · rw [abs_of_nonpos n] at ab
    exact Or.inr (by rw [show t= -(radius C.u)⁻¹ by linarith,neg_smul]; rfl)

def roots (L : I → Normal) : Finset ℝ :=
  (Finset.univ.filter (fun i => L i C.u ≠ 0)).image (fun i => -(L i C.x)/(L i C.u))

theorem eval_line (k : Normal) (t : ℝ) : k (C.line t)=k C.x+t*k C.u := by simp [line]

theorem root_iff (L : I → Normal) (nf : f≠0) (nz : ∀ i,L i≠0)
    (sep : ∀ i,f.ker≠(L i).ker) (t : ℝ) :
    t∈C.roots L ↔ ∃ i,L i (C.line t)=0 := by
  simp only [roots,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,eval_line]
  constructor
  · rintro ⟨i,ne,e⟩; exact ⟨i,by have := (div_eq_iff ne).mp e; linarith⟩
  · rintro ⟨i,z⟩
    have ne : L i C.u≠0 := by
      intro uz
      have xz : L i C.x=0 := by simpa [uz] using z
      apply sep i
      apply Submodule.eq_of_le_of_finrank_le
      · intro v fv
        obtain ⟨a,eq⟩ := C.pencil (v-h v • C.x) (by simp [C.fx,show f v=0 from fv])
          (by simp [C.hx])
        have y := congrArg (L i) eq
        simpa [uz,xz] using y.symm
      · have d := Module.Dual.finrank_ker_add_one_of_ne_zero (f:=f) nf
        have e := Module.Dual.finrank_ker_add_one_of_ne_zero (f:=L i) (nz i)
        omega
    exact ⟨i,ne,(div_eq_iff ne).mpr (by linarith)⟩

/-- Absence of a finite root means every old wall contains the common pole. -/
theorem pencil_iff (L : I → Normal) : C.roots L=∅ ↔ ∀ i,L i C.u=0 := by
  classical simp [roots,Finset.filter_eq_empty_iff]

end CarrierChart
end
end SphereSplit
end

/- SortedGaps -/
section
namespace SortedGaps
open Finset Classical
noncomputable section
variable {n : ℕ} (r : Fin n → ℝ)

def Cell (i : Fin (n+1)) (t : ℝ) := ∀ j : Fin n, if j.val < i.val then r j<t else t<r j

theorem regular {i : Fin (n+1)} {t : ℝ} (ht : Cell r i t) (j : Fin n) : t≠r j := by
  have h := ht j; split at h <;> grind

theorem unique {i k : Fin (n+1)} {t : ℝ} (hi : Cell r i t) (hk : Cell r k t) : i=k := by
  by_contra ne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne ne) with l|l
  · let j : Fin n := ⟨i.val,by omega⟩
    have a := hi j; have b := hk j
    simp [j,l] at a b; linarith
  · let j : Fin n := ⟨k.val,by omega⟩
    have a := hi j; have b := hk j
    simp [j,l] at a b; linarith

theorem locate (mono : StrictMono r) (t : ℝ) (reg : ∀ j,t≠r j) : ∃ i, Cell r i t := by
  classical
  let U := univ.filter (fun j => t<r j)
  by_cases h : U.Nonempty
  · let k := U.min' h
    have kt : t<r k := (mem_filter.mp (min'_mem U h)).2
    refine ⟨k.castSucc,fun j => ?_⟩
    by_cases e : j.val<k.val
    · simp only [Fin.val_castSucc,e,if_true]
      apply lt_of_le_of_ne _ (reg j).symm
      apply le_of_not_gt; intro z
      have := U.min'_le j (mem_filter.mpr ⟨mem_univ _,z⟩)
      exact (not_le_of_gt (show j<k from e)) this
    · simp only [Fin.val_castSucc,e,if_false]
      exact kt.trans_le (mono.monotone (show k≤j from Nat.le_of_not_gt e))
  · refine ⟨Fin.last n,fun j => ?_⟩
    simp only [Fin.val_last,j.isLt,if_true]
    apply lt_of_le_of_ne _ (reg j).symm
    exact le_of_not_gt (fun z => h ⟨j,mem_filter.mpr ⟨mem_univ _,z⟩⟩)

theorem inhabited (mono : StrictMono r) (i : Fin (n+1)) : ∃ t, Cell r i t := by
  by_cases lo : i.val=0
  · by_cases zero : n=0
    · subst n; exact ⟨0,fun j => Fin.elim0 j⟩
    let k : Fin n := ⟨0,by omega⟩
    refine ⟨r k-1,fun j => ?_⟩
    simp only [lo,Nat.not_lt_zero,if_false]
    have := mono.monotone (show k≤j from Nat.zero_le _)
    linarith
  let a : Fin n := ⟨i.val-1,by omega⟩
  by_cases hi : i.val=n
  · refine ⟨r a+1,fun j => ?_⟩
    have jl : j.val < i.val := by omega
    simp only [jl,if_true]
    have := mono.monotone (show j≤a from (by change j.val ≤ i.val-1; omega))
    linarith
  let b : Fin n := ⟨i.val,by omega⟩
  have ab := mono (show a<b from (by change i.val-1 < i.val; omega))
  refine ⟨(r a+r b)/2,fun j => ?_⟩
  by_cases e : j.val < i.val
  · simp only [e,if_true]
    have := mono.monotone (show j≤a from (by change j.val ≤ i.val-1; omega))
    linarith
  · simp only [e,if_false]
    have := mono.monotone (show b≤j from Nat.le_of_not_gt e)
    linarith

end
end SortedGaps
end

/- PhysicalSlots -/
section
namespace SphereSplit.CarrierChart
open ChamberSlice Classical Finset Set
noncomputable section
variable {I : Type*} [Fintype I] {f h : Normal} (C : CarrierChart f h) (L : I → Normal)

abbrev Slot := Fin ((C.roots L).card+1)
def root (j : Fin (C.roots L).card) : ℝ := ((C.roots L).orderIsoOfFin rfl j).val

theorem root_mono : StrictMono (C.root L) := fun _ _ ht => ((C.roots L).orderIsoOfFin rfl).strictMono ht

theorem root_range {t : ℝ} : (∃ j,C.root L j=t) ↔ t∈C.roots L := by
  constructor
  · rintro ⟨j,rfl⟩; exact ((C.roots L).orderIsoOfFin rfl j).property
  · intro ht; exact ⟨((C.roots L).orderIsoOfFin rfl).symm ⟨t,ht⟩,by simp [root]⟩

def cell := SortedGaps.Cell (C.root L)
def sample (i : C.Slot L) : ℝ := (SortedGaps.inhabited _ (C.root_mono L) i).choose
theorem sampled (i : C.Slot L) : C.cell L i (C.sample L i) :=
  (SortedGaps.inhabited _ (C.root_mono L) i).choose_spec

def label (i : C.Slot L) := word L (C.line (C.sample L i))

theorem side_test (k : Normal) {s t : ℝ} (u : k C.u≠0)
    (rs : s ≠ -(k C.x)/(k C.u)) (rt : t ≠ -(k C.x)/(k C.u)) :
    (0<k (C.line s) ↔ 0<k (C.line t)) ↔
    (-(k C.x)/(k C.u)<s ↔ -(k C.x)/(k C.u)<t) := by
  let p := -(k C.x)/(k C.u)
  have fac (a : ℝ) : k (C.line a)=(a-p)*k C.u := by
    rw [C.eval_line]; dsimp [p]; field_simp; ring
  rw [fac,fac]
  change (_ ↔ _) ↔ (p<s ↔ p<t)
  rcases lt_or_gt_of_ne u with neg|pos
  · simp [mul_pos_iff,neg,neg.not_gt]; grind
  · simp [mul_pos_iff,pos,pos.not_gt]

theorem below_iff {i : C.Slot L} {t : ℝ} (ct : C.cell L i t) (j : Fin (C.roots L).card) :
    C.root L j<t ↔ j.val < i.val := by
  have z := ct j; split at z <;> grind

theorem word_iff_cell {i : C.Slot L} {s t : ℝ} (cs : C.cell L i s)
    (regular : t∉C.roots L) : word L (C.line s)=word L (C.line t) ↔ C.cell L i t := by
  have nroot {j : I} (ne : L j C.u≠0) : -(L j C.x)/(L j C.u) ∈ C.roots L :=
    Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩,rfl⟩
  have regS {p : ℝ} (hp : p∈C.roots L) : s≠p := by
    obtain ⟨j,rfl⟩ := (C.root_range L).mpr hp
    exact SortedGaps.regular _ cs j
  constructor
  · intro eq j
    obtain ⟨k,hk,hp⟩ := Finset.mem_image.mp (((C.roots L).orderIsoOfFin rfl j).property)
    have ne := (Finset.mem_filter.mp hk).2
    change -(L k C.x)/(L k C.u) = C.root L j at hp
    have b := congrFun eq k
    have iff' : 0<L k (C.line s) ↔ 0<L k (C.line t) := by simpa [word] using b
    have sides := (C.side_test (s:=s) (t:=t) _ ne (regS (nroot ne)) (fun e => regular (e.symm ▸ nroot ne))).mp iff'
    rw [hp,C.below_iff L cs j] at sides
    have nt : t≠C.root L j := fun e => regular (e.symm ▸ ((C.roots L).orderIsoOfFin rfl j).property)
    split <;> grind
  · intro ct; funext k
    by_cases ne : L k C.u=0
    · simp [word,C.eval_line,ne]
    obtain ⟨j,hr⟩ := (C.root_range L).mpr (nroot ne)
    have q := (C.below_iff L cs j).trans (C.below_iff L ct j).symm
    rw [hr] at q
    have b := (C.side_test (s:=s) (t:=t) _ ne (regS (nroot ne)) (fun e => regular (e.symm ▸ nroot ne))).mpr q
    simpa [word] using b

theorem labels_injective : Function.Injective (C.label L) := by
  intro i j eq
  have t := C.sampled L j
  have reg : C.sample L j∉C.roots L := by
    intro z; obtain ⟨k,e⟩ := (C.root_range L).mpr z
    exact SortedGaps.regular _ t k e.symm
  exact SortedGaps.unique _ ((C.word_iff_cell L (C.sampled L i) reg).mp eq) t

theorem slot_labels (anchor : I) (ha : L anchor=h) (nf : f≠0)
    (nz : ∀ i,L i≠0) (sep : ∀ i,f.ker≠(L i).ker) (s : I → Bool) :
    (∃ i,C.label L i=s) ↔ s∈crossed L f ∧ s anchor=true := by
  let _ : Nonempty I := ⟨anchor⟩
  constructor
  · rintro ⟨i,rfl⟩
    let t := C.sample L i
    have reg (k) : L k (C.line t)≠0 := by
      intro eq
      obtain ⟨j,e⟩ := (C.root_range L).mpr ((C.root_iff L nf nz sep t).mpr ⟨k,eq⟩)
      exact SortedGaps.regular _ (C.sampled L i) j e.symm
    constructor
    · rw [raw_cut]; refine ⟨C.line t,fun k => ?_,by simp [line,C.fx,C.fu]⟩
      change (if decide (0<L k (C.line t)) then _ else _)
      by_cases pos : 0<L k (C.line t) <;> simp [pos,lt_of_le_of_ne,reg] <;> grind
    · simp [label,word,ha,C.height]
  · rintro ⟨mem,pos⟩
    obtain ⟨v,realizesV,fv⟩ := (raw_cut L f s).mp mem
    have hv : 0<h v := by simpa [ha,pos] using realizesV anchor
    let z := (h v)⁻¹ • v
    obtain ⟨t,eq⟩ := C.coord (v:=z) (by simp [z,fv]) (by simp [z,hv.ne'])
    have rz (k) : if s k then 0<L k (C.line t) else L k (C.line t)<0 := by
      rw [eq]; have b := realizesV k
      cases e:s k <;> simp [e] at b ⊢ <;> simp [z,hv,b,mul_neg_of_pos_of_neg,mul_pos]
    have reg : t∉C.roots L := by
      intro ht; obtain ⟨k,hk⟩ := (C.root_iff L nf nz sep t).mp ht
      have b := rz k; cases e:s k <;> simp [e,hk] at b
    obtain ⟨i,ht⟩ := SortedGaps.locate _ (C.root_mono L) t (fun j e => reg (e.symm ▸ ((C.roots L).orderIsoOfFin rfl j).property))
    refine ⟨i,((C.word_iff_cell L (C.sampled L i) reg).mpr ht).trans ?_⟩
    funext k; have z' := rz k; cases e:s k <;> simp [e] at z' <;> simp [word,z',not_lt.mpr (le_of_lt z')]

end
end SphereSplit.CarrierChart
end

/- GapEnds -/
section
namespace SphereSplit.CarrierChart
open ChamberSlice Classical Set
noncomputable section
variable {I : Type*} [Fintype I] [Nonempty I] {f h : Normal} (C : CarrierChart f h) (L : I → Normal)

theorem unit_scale {z : V} {a : ℝ} (ha : 0<a) : unit (a • z)=unit z := by
  simp [unit,rad_smul,abs_of_pos ha,smul_smul,ha.ne',mul_comm]

theorem whole_gap (anchor : I) (ha : L anchor=h) (nf : f≠0)
    (nz : ∀ i,L i≠0) (sep : ∀ i,f.ker≠(L i).ker) (i : C.Slot L) :
    arc L f (C.label L i) = (fun t => unit (C.line t)) '' {t | C.cell L i t} := by
  have anchorSign := ((C.slot_labels L anchor ha nf nz sep _).mp ⟨i,rfl⟩).2
  ext v; constructor
  · intro mem
    obtain ⟨reg,wd⟩ := (arc_iff ..).mp mem
    have hv : 0<h v := by
      have q := (strict_iff ..).mp mem.1.1 anchor
      simpa [ha,anchorSign] using q
    let a := (h v)⁻¹
    have ap : 0<a := inv_pos.mpr hv
    obtain ⟨t,eq⟩ := C.coord (v:=a • v) (by simp [reg.2.1]) (by simp [a,hv.ne'])
    have rt : t∉C.roots L := by
      intro z; obtain ⟨k,hk⟩ := (C.root_iff L nf nz sep t).mp z
      simpa [eq,ap.ne',reg.2.2 k] using hk
    refine ⟨t,(C.word_iff_cell L (C.sampled L i) rt).mp ?_,?_⟩
    · change C.label L i = _
      rw [← wd,eq]; funext k; simp [word,ap]
    · change unit (C.line t)=v; rw [eq,unit_scale ap]; simp [unit,reg.1]
  · rintro ⟨t,ct,rfl⟩
    have rt : t∉C.roots L := by
      intro z; obtain ⟨j,e⟩ := (C.root_range L).mpr z
      exact SortedGaps.regular _ ct j e.symm
    have nr (k) : L k (C.line t)≠0 := fun e => rt ((C.root_iff L nf nz sep t).mpr ⟨k,e⟩)
    have ne : C.line t≠0 := fun e => one_ne_zero ((C.height t).symm.trans (by simp [e]))
    apply unit_mem (S:=cut (signed L (C.label L i)) f) _ _ ne
    · intro x hx a ap; exact ⟨strict_hom _ _ hx.1 a ap,by simp [hx.2]⟩
    refine ⟨(strict_iff ..).mpr (fun k => ?_),by simp [line,C.fx,C.fu]⟩
    have eq : C.label L i=word L (C.line t) := (C.word_iff_cell L (C.sampled L i) rt).mpr ct
    rw [eq]; by_cases pos : 0<L k (C.line t) <;> simp [word,pos] <;> grind

def vec (p : ℝ × ℝ) := p.2 • C.x + p.1 • C.u
def left (i : C.Slot L) : ℝ × ℝ := Fin.cases (-1,0) (fun j => (C.root L j,1)) i
def right (i : C.Slot L) : ℝ × ℝ := Fin.lastCases (1,0) (fun j => (C.root L j,1)) i

def Weak (i : C.Slot L) (p : ℝ × ℝ) := 0≤p.2 ∧ ∀ j : Fin (C.roots L).card,
  if j.val < i.val then C.root L j*p.2≤p.1 else p.1≤C.root L j*p.2

theorem ends_weak (i : C.Slot L) : C.Weak L i (C.left L i) ∧ C.Weak L i (C.right L i) := by
  constructor
  · refine Fin.cases ?_ (fun k => ?_) i
    · simp [Weak,left]
    · simp only [Weak,left,Fin.cases_succ,zero_le_one,true_and,mul_one,Fin.val_succ]
      intro j; split
      · apply (C.root_mono L).monotone; change j.val≤k.val; omega
      · apply (C.root_mono L).monotone; change k.val≤j.val; omega
  · refine Fin.lastCases ?_ (fun k => ?_) i
    · simp [Weak,right]
    · simp only [Weak,right,Fin.lastCases_castSucc,zero_le_one,true_and,mul_one,Fin.val_castSucc]
      intro j; split
      · apply (C.root_mono L).monotone; change j.val≤k.val; omega
      · apply (C.root_mono L).monotone; change k.val≤j.val; omega

theorem weak_closure {i : C.Slot L} {p : ℝ × ℝ} (w : C.Weak L i p) (ne : C.vec p≠0) :
    unit (C.vec p) ∈ closure ((fun t => unit (C.line t)) '' {t | C.cell L i t}) := by
  let s := C.sample L i
  let A := openSegment ℝ (C.vec p) (C.line s)
  have cl : C.vec p∈closure A := segment_subset_closure_openSegment (left_mem_segment ..)
  have cont : Continuous radius := continuous_norm.comp (PiLp.continuous_toLp 2 _)
  have uc : ContinuousAt unit (C.vec p) := (cont.continuousAt.inv₀ (rad_pos ne).ne').smul continuousAt_id
  apply closure_mono _ (mem_closure_image uc cl)
  rintro _ ⟨_,⟨a,b,ap,bp,_,rfl⟩,rfl⟩
  let den := a*p.2+b
  let num := a*p.1+b*s
  have dp : 0<den := add_pos_of_nonneg_of_pos (mul_nonneg ap.le w.1) bp
  refine ⟨num/den,fun j => ?_,?_⟩
  · have z := C.sampled L i j
    have y := w.2 j
    split <;> rename_i test
    · simp [test] at y z
      apply (lt_div_iff₀ dp).mpr
      dsimp [num,den,s]; nlinarith [mul_nonneg ap.le (sub_nonneg.mpr y),mul_pos bp (sub_pos.mpr z)]
    · simp [test] at y z
      apply (div_lt_iff₀ dp).mpr
      dsimp [num,den,s]; nlinarith [mul_nonneg ap.le (sub_nonneg.mpr y),mul_pos bp (sub_pos.mpr z)]
  · have eq : den • C.line (num/den) = a • C.vec p + b • C.line s := by
      rw [line,smul_add,smul_smul,show den*(num/den)=num by field_simp]
      simp only [den,num,vec,line,add_smul,smul_add,mul_smul]; abel
    rw [← eq,unit_scale dp]

end
end SphereSplit.CarrierChart
end

/- LiftedCycle -/
section
namespace GapCycle
open SphereSplit
variable {n : ℕ}
/-- The sheet bit changes at the pole of the affine chart. -/
abbrev Lift (n : ℕ) := Bool × Fin (n+1)
def antipode (d : Lift n) : Lift n := (!d.1,d.2)
def step (d : Lift n) : Lift n :=
  Fin.lastCases (!d.1,0) (fun j => (d.1,j.succ)) d.2
def back (d : Lift n) : Lift n :=
  Fin.cases (!d.1,Fin.last n) (fun j => (d.1,j.castSucc)) d.2

theorem inverse (d : Lift n) : back (step d)=d ∧ step (back d)=d := by
  obtain ⟨s,i⟩ := d
  constructor
  · refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [step,back]
  · refine Fin.cases ?_ (fun j => ?_) i <;> simp [step,back]

theorem commute (d : Lift n) : step (antipode d)=antipode (step d) ∧
    back (antipode d)=antipode (back d) := by
  obtain ⟨s,i⟩ := d
  constructor
  · refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [step,antipode]
  · refine Fin.cases ?_ (fun j => ?_) i <;> simp [back,antipode]

/-- Within the projective carrier, straight continuation advances one slot. -/
theorem slot_next (d : Lift n) : (step d).2.val = (d.2.val+1)%(n+1) := by
  obtain ⟨s,i⟩ := d
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [step]
  · simp [step,Nat.mod_eq_of_lt (show j.val+1<n+1 by omega)]

theorem lap (s : Bool) : step^[n+1] (s,(0:Fin (n+1))) = ((!s),0) := by
  have upto (k : ℕ) (hk : k≤n) : step^[k] (s,(0:Fin (n+1)))=(s,⟨k,by omega⟩) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih (by omega)]
      let j : Fin n := ⟨k,by omega⟩
      change step (s,j.castSucc)=(s,j.succ)
      simp [step]
  rw [Function.iterate_succ_apply',upto n le_rfl]
  change step (s,Fin.last n)=_
  simp [step]

abbrev Dart (n : ℕ) := Bool × Lift n
def reverse (d : Dart n) : Dart n := (!d.1,d.2)
def nextD (d : Dart n) : Dart n := (d.1,if d.1 then step d.2 else back d.2)
def prevD (d : Dart n) : Dart n := (d.1,if d.1 then back d.2 else step d.2)
theorem reverse_next (d : Dart n) : reverse (nextD d)=prevD (reverse d) ∧ reverse (reverse d)=d := by
  obtain ⟨b,x⟩ := d; cases b <;> simp [reverse,nextD,prevD]
end GapCycle

namespace SphereSplit.CarrierChart
open ChamberSlice GapCycle Set Classical
noncomputable section
variable {I : Type*} [Fintype I] {f h : Normal} (C : CarrierChart f h) (L : I → Normal)

def chooseSheet (s : Bool) (v : V) := if s then -v else v
def startRay (d : Lift (C.roots L).card) := chooseSheet d.1 (unit (C.vec (C.left L d.2)))
def endRay (d : Lift (C.roots L).card) := chooseSheet d.1 (unit (C.vec (C.right L d.2)))

theorem incident (d : Lift (C.roots L).card) : C.startRay L (step d)=C.endRay L d := by
  obtain ⟨s,i⟩ := d
  refine Fin.lastCases ?_ (fun j => ?_) i
  · cases s <;> simp [step,startRay,endRay,chooseSheet,left,right,vec,unit,radius]
  · simp [step,startRay,endRay,left,right]

theorem antipodal_ends (d : Lift (C.roots L).card) :
    C.startRay L (antipode d)= -C.startRay L d ∧ C.endRay L (antipode d)= -C.endRay L d := by
  obtain ⟨s,i⟩ := d; cases s <;> simp [startRay,endRay,antipode,chooseSheet]

def tailRay (d : Dart (C.roots L).card) :=
  if d.1 then C.startRay L d.2 else C.endRay L d.2

theorem incident_dart (d : Dart (C.roots L).card) :
    C.tailRay L (nextD d)=C.tailRay L (reverse d) := by
  obtain ⟨s,x⟩ := d; cases s
  · simpa [tailRay,nextD,reverse,(inverse x).2] using (C.incident L (back x)).symm
  · simpa [tailRay,nextD,reverse] using C.incident L x

theorem endpoints_in_closure [Nonempty I] (anchor : I) (ha : L anchor=h) (nf : f≠0)
    (nz : ∀ i,L i≠0) (sep : ∀ i,f.ker≠(L i).ker) (i : C.Slot L) :
    unit (C.vec (C.left L i))∈closure (arc L f (C.label L i)) ∧
    unit (C.vec (C.right L i))∈closure (arc L f (C.label L i)) := by
  have nr (t : ℝ) : C.line t≠0 := fun z => one_ne_zero ((C.height t).symm.trans (by simp [z]))
  have n1 (j : Fin (C.roots L).card) : C.vec (C.root L j,1) ≠ 0 := by simpa [vec,line] using nr (C.root L j)
  rw [C.whole_gap L anchor ha nf nz sep i]
  refine ⟨C.weak_closure L (C.ends_weak L i).1 ?_,C.weak_closure L (C.ends_weak L i).2 ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) i <;> simp [left,vec,C.nu,n1,show ∀j, C.x+C.root L j • C.u≠0 from fun j => nr _]
  · refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [right,vec,C.nu,n1,show ∀j, C.x+C.root L j • C.u≠0 from fun j => nr _]

end
end SphereSplit.CarrierChart
end

/- VertexSlots -/
section
namespace SphereSplit.CarrierChart
open ChamberSlice GapCycle Classical Set
noncomputable section
variable {I : Type*} [Fintype I] {f h : Normal} (C : CarrierChart f h) (L : I → Normal)

def vertex (i : C.Slot L) := C.startRay L (false,i)

theorem vertex_zero : C.vertex L 0= -unit C.u := by simp [vertex,startRay,left,chooseSheet,vec,unit,radius]
theorem vertex_succ (j : Fin (C.roots L).card) : C.vertex L j.succ=unit (C.line (C.root L j)) := by
  simp [vertex,startRay,left,chooseSheet,vec,line]

theorem positive (t : ℝ) : 0<h (unit (C.line t)) := by
  have ne : C.line t≠0 := fun e => one_ne_zero ((C.height t).symm.trans (by simp [e]))
  simp [unit,C.height,rad_pos ne]

theorem unit_line_inj : Function.Injective (fun t => unit (C.line t)) := by
  intro s t eq
  have eqh := congrArg h eq
  simp [unit,C.height] at eqh
  have ne : C.line t≠0 := fun e => one_ne_zero ((C.height t).symm.trans (by simp [e]))
  change (radius (C.line s))⁻¹ • C.line s=(radius (C.line t))⁻¹ • C.line t at eq
  rw [eqh] at eq
  have eq' := (smul_right_injective _ (inv_ne_zero (rad_pos ne).ne')) eq
  have z : (s-t) • C.u=0 := by rw [sub_smul,sub_eq_zero.mpr (add_left_cancel eq')]
  exact sub_eq_zero.mp ((smul_eq_zero.mp z).resolve_right C.nu)

theorem vertex_orbits {i j : C.Slot L} :
    (C.vertex L i=C.vertex L j ∨ C.vertex L i= -C.vertex L j) ↔ i=j := by
  constructor
  · have zero : h (C.vertex L 0)=0 := by simp [C.vertex_zero L,unit,C.hu]
    have pos (k : Fin (C.roots L).card) : 0<h (C.vertex L k.succ) := by rw [C.vertex_succ L]; exact C.positive _
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · simp
    · rintro (e|e) <;> have q := congrArg h e <;> simp only [map_neg,zero] at q <;> linarith [pos b]
    · rintro (e|e) <;> have q := congrArg h e <;> simp only [map_neg,zero] at q <;> linarith [pos a]
    · rintro (e|e)
      · simp only [C.vertex_succ L] at e
        exact congrArg Fin.succ ((C.root_mono L).injective (C.unit_line_inj e))
      · have q := congrArg h e; rw [map_neg] at q; linarith [pos a,pos b]
  · rintro rfl; exact Or.inl rfl

theorem vertex_enumeration (anchor : I) (ha : L anchor=h) (nf : f≠0)
    (nz : ∀ i,L i≠0) (sep : ∀ i,f.ker≠(L i).ker) (v : V) :
    v∈marks L f ↔ ∃ i, v=C.vertex L i ∨ v= -C.vertex L i := by
  let _ : Nonempty I := ⟨anchor⟩
  rw [mem_marks L f nf nz sep]
  have flip (x : V) : (radius (-x)=1 ∧ f (-x)=0 ∧ ∃ i,L i (-x)=0) ↔
      (radius x=1 ∧ f x=0 ∧ ∃ i,L i x=0) := by simp [radius]
  have norm {x : V} (ne : x≠0) : radius (unit x)=1 := by
    simp [unit,rad_smul,abs_of_pos (inv_pos.mpr (rad_pos ne)),(rad_pos ne).ne']
  have positive_case {x : V} (rx : radius x=1) (fx : f x=0) (old : ∃ i,L i x=0) (hx : 0<h x) :
      ∃ i,C.vertex L i=x := by
    obtain ⟨k,hk⟩ := old
    obtain ⟨t,et⟩ := C.coord (v:=(h x)⁻¹ • x) (by simp [fx]) (by simp [hx.ne'])
    have rt := (C.root_iff L nf nz sep t).mpr ⟨k,by simp [et,hk]⟩
    obtain ⟨j,ej⟩ := (C.root_range L).mpr rt
    exact ⟨j.succ,by rw [C.vertex_succ L,ej,et,unit_scale (inv_pos.mpr hx)]; simp [unit,rx]⟩
  constructor
  · rintro ⟨rx,fx,old⟩
    rcases lt_trichotomy (h v) 0 with neg|z|pos
    · obtain ⟨r,fv,w⟩ := (flip v).mpr ⟨rx,fx,old⟩
      obtain ⟨i,eq⟩ := positive_case r fv w (by simp [neg])
      exact ⟨i,Or.inr (by simp [eq])⟩
    · rcases C.polar rx fx z with e|e
      · exact ⟨0,Or.inr (by simpa [C.vertex_zero L] using e)⟩
      · exact ⟨0,Or.inl (e.trans (C.vertex_zero L).symm)⟩
    · obtain ⟨i,eq⟩ := positive_case rx fx old pos; exact ⟨i,Or.inl eq.symm⟩
  · have mem (i : C.Slot L) : radius (C.vertex L i)=1 ∧ f (C.vertex L i)=0 ∧ ∃ k,L k (C.vertex L i)=0 := by
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [C.vertex_zero L,flip]; exact ⟨norm C.nu,by simp [unit,C.fu],anchor,by simp [ha,unit,C.hu]⟩
      · rw [C.vertex_succ L]
        obtain ⟨k,hk⟩ := (C.root_iff L nf nz sep _).mp (((C.roots L).orderIsoOfFin rfl j).property)
        change L k (C.line (C.root L j))=0 at hk
        exact ⟨norm (fun e => one_ne_zero ((C.height (C.root L j)).symm.trans (by simp [e]))),
          by simp [unit,line,C.fx,C.fu],k,by simp [unit,hk]⟩
    rintro ⟨i,rfl|rfl⟩
    · exact mem i
    · exact (flip _).mpr (mem i)

end
end SphereSplit.CarrierChart
end

/- ProjectiveIDs -/
section
namespace SphereSplit
open ChamberSlice Finset Classical GapCycle
noncomputable section

abbrev Primal := Fin 2 → ℝ
def dual (p : Primal) : Normal :=
  p 0 • LinearMap.proj 0 + p 1 • LinearMap.proj 1 - LinearMap.proj 2
theorem dual_apply (p : Primal) (v : V) : dual p v=p 0*v 0+p 1*v 1-v 2 := by simp [dual]

theorem dual_nz (p : Primal) : dual p≠0 := by
  intro e; have z := DFunLike.congr_fun e (![0,0,1] : V)
  norm_num [dual_apply] at z
  exact one_ne_zero (show (1:ℝ)=0 from z)

theorem dual_kernel_injective : Function.Injective (fun p : Primal => (dual p).ker) := by
  intro p q eq
  change (dual p).ker=(dual q).ker at eq
  have t (v : V) (z : dual p v=0) : dual q v=0 := by
    change v∈(dual q).ker; rw [← eq]; exact z
  funext i
  fin_cases i
  · have e := t ![1,0,p 0] (by simp [dual_apply]); simp [dual_apply] at e; exact (sub_eq_zero.mp e).symm
  · have e := t ![0,1,p 1] (by simp [dual_apply]); simp [dual_apply] at e; exact (sub_eq_zero.mp e).symm

/-- No affine line contains every original mark, in homogeneous coordinates. -/
def Spanning (A : Finset Primal) := ∀ v : V, (∀ p∈A,dual p v=0) → v=0

theorem dual_simple (A : Finset Primal) : Simple (A.image dual) := by
  constructor
  · rintro _ h; obtain ⟨p,_,rfl⟩ := mem_image.mp h; exact dual_nz p
  · rintro _ h _ k ne; obtain ⟨p,_,rfl⟩ := mem_image.mp h; obtain ⟨q,_,rfl⟩ := mem_image.mp k
    exact fun e => ne (congrArg dual (dual_kernel_injective e))

/-- The choice of a second wall fixes the sign of the canonical representative. -/
structure Atlas (S : Finset Normal) (f : Normal) where
  anchor : Fin (S.erase f).card
  chart : CarrierChart f (wallList (S.erase f) anchor)

namespace Atlas
variable {S : Finset Normal} {f : Normal}

theorem exists_atlas (hs : Simple S) (hf : f∈S) (many : 2≤S.card) : Nonempty (Atlas S f) := by
  have pos : 0<(S.erase f).card := by rw [card_erase_of_mem hf]; omega
  let a : Fin (S.erase f).card := ⟨0,pos⟩
  have hm := (((S.erase f).equivFin).symm a).property
  obtain ⟨C⟩ := make_chart (hs.nz f hf) (hs.nz _ (mem_erase.mp hm).2)
    (hs.sep _ hf _ (mem_erase.mp hm).2 (mem_erase.mp hm).1.symm)
  exact ⟨⟨a,C⟩⟩

variable (T : Atlas S f)
abbrev walls := wallList (S.erase f)
abbrev Slots (T : Atlas S f) := T.chart.Slot (walls (S:=S) (f:=f))

theorem physical_gap (hs : Simple S) (hf : f∈S) (s : Fin (S.erase f).card → Bool) :
    s∈gaps S f ↔ ∃! i : T.Slots,
      T.chart.label (wallList (S.erase f)) i=representative T.anchor s := by
  let _ : Nonempty (Fin (S.erase f).card) := ⟨T.anchor⟩
  let L := wallList (S.erase f)
  have atI (i) := (((S.erase f).equivFin).symm i).property
  have labels := T.chart.slot_labels L T.anchor rfl (hs.nz _ hf)
    (fun i => hs.nz _ (mem_erase.mp (atI i)).2)
    (fun i => hs.sep _ hf _ (mem_erase.mp (atI i)).2 (mem_erase.mp (atI i)).1.symm)
  have mem : representative T.anchor s∈crossed L f ↔ s∈crossed L f := by
    cases e : s T.anchor <;> simp [representative,e,crossed_opposite]
  have pos : representative T.anchor s T.anchor=true := by cases e:s T.anchor <;> simp [representative,oppositeWord,e]
  constructor
  · intro z; obtain ⟨i,hi⟩ := (labels _).mpr ⟨mem.mpr z,pos⟩
    exact ⟨i,hi,fun j hj => T.chart.labels_injective L (hj.trans hi.symm)⟩
  · rintro ⟨i,hi,_⟩; exact mem.mp ((labels _).mp ⟨i,hi⟩).1

theorem nonpencil (A : Finset Primal) (sA : Spanning A) (e : S=A.image dual) :
    (T.chart.roots (wallList (S.erase f))).Nonempty := by
  apply Finset.nonempty_iff_ne_empty.mpr
  intro empty
  have all := (T.chart.pencil_iff _).mp empty
  apply T.chart.nu
  apply sA
  intro p hp
  by_cases same : dual p=f
  · rw [same]; exact T.chart.fu
  · have mem : dual p∈S.erase f := mem_erase.mpr ⟨same,e ▸ mem_image_of_mem dual hp⟩
    let i := (S.erase f).equivFin ⟨dual p,mem⟩
    simpa [i,wallList] using all i

end Atlas

/-- Physical edge identities retain the owner even at a shared projective vertex. -/
abbrev PhysicalEdge {S : Finset Normal} (T : ∀ f : S, Atlas S f.val) := (f : S) × (T f).Slots

def edgeAt {S : Finset Normal} (T : ∀ f : S, Atlas S f.val) (f : S)
    (i : (T f).Slots) : PhysicalEdge T := ⟨f,i⟩

theorem edgeAt_owned {S : Finset Normal} (T : ∀ f : S, Atlas S f.val) (f : S) :
    Function.Injective (edgeAt T f) ∧ ∀ i,(edgeAt T f i).1=f := by
  exact ⟨fun _ _ e => (Sigma.mk.inj e).2 |> eq_of_heq,fun _ => rfl⟩

end
end SphereSplit
end

/- CarrierInterface -/
section
namespace SphereSplit
open ChamberSlice Finset Classical GapCycle
noncomputable section
variable {I : Type*} [Fintype I] {f h : Normal}

namespace CarrierChart
variable (C : CarrierChart f h) (L : I → Normal)

theorem sheet_vertex (d : Lift (C.roots L).card) :
    C.startRay L d=chooseSheet d.1 (C.vertex L d.2) := by
  obtain ⟨s,i⟩ := d; cases s <;> rfl

/-- A nonpencil carrier has at least two projective vertices. Each of its
gaps is in an open hemisphere and has projectively distinct endpoints. -/
theorem proper_ends (nonpencil : (C.roots L).Nonempty) (d : Lift (C.roots L).card) :
    C.endRay L d≠C.startRay L d ∧ C.endRay L d≠ -C.startRay L d := by
  have npos := Finset.card_pos.mpr nonpencil
  have diff : (step d).2≠d.2 := by
    obtain ⟨s,i⟩ := d
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [step,Fin.ext_iff]; omega
    · simp [step,Fin.ext_iff]
  have sep := mt (C.vertex_orbits L).mp diff
  rw [← C.incident L d,C.sheet_vertex,C.sheet_vertex]
  cases e : (step d).1 <;> cases s : d.1 <;> simp [chooseSheet] at * <;> grind

theorem hemisphere [Nonempty I] (anchor : I) (ha : L anchor=h) (nf : f≠0)
    (nz : ∀ i,L i≠0) (sep : ∀ i,f.ker≠(L i).ker) (i : C.Slot L) :
    ∀ x∈arc L f (C.label L i), 0<h x := by
  rw [C.whole_gap L anchor ha nf nz sep]; rintro _ ⟨t,_,rfl⟩; exact C.positive t

end CarrierChart

variable {S : Finset Normal} (T : ∀ f : S,Atlas S f.val)
def physicalDart (f : S) (d : Dart ((T f).chart.roots (wallList (S.erase f.val))).card) :
    PhysicalEdge T := edgeAt T f d.2.2

theorem physical_orbit (f : S) (x y : Lift ((T f).chart.roots (wallList (S.erase f.val))).card)
    (a b : Bool) : physicalDart T f (a,x)=physicalDart T f (b,y) ↔ x=y ∨ x=antipode y := by
  change edgeAt T f x.2=edgeAt T f y.2 ↔ _
  constructor
  · intro e
    have eq := (edgeAt_owned T f).1 e
    obtain ⟨s,i⟩ := x; obtain ⟨t,j⟩ := y
    change i=j at eq; subst j
    cases s <;> cases t <;> simp [antipode]
  · rintro (rfl|rfl) <;> rfl

/-- These are the slot injectivity and ownership fields used in SelectCarrier. -/
theorem select_slots (f : S) :
    let m := ((T f).chart.roots (wallList (S.erase f.val))).card+1
    let sample : ZMod m → PhysicalEdge T := fun i => edgeAt T f ⟨i.val,ZMod.val_lt i⟩
    Function.Injective sample ∧ ∀ i,(sample i).1=f := by
  dsimp only
  constructor
  · intro i j e
    have eq := (edgeAt_owned T f).1 e
    exact ZMod.val_injective _ (congrArg Fin.val eq)
  · intro i; rfl

end
end SphereSplit
end

/- MarkedBoundary -/
section
namespace SphereSplit.CarrierChart
open ChamberSlice Classical Set GapCycle
noncomputable section
variable {I : Type*} [Fintype I] [Nonempty I] {f h : Normal} (C : CarrierChart f h) (L : I → Normal)

theorem separator (j : Fin (C.roots L).card) :
    ∃ H : Normal,H C.u=1 ∧ ∀ t,H (C.line t)=t-C.root L j := by
  obtain ⟨k,hk,hp⟩ := Finset.mem_image.mp (((C.roots L).orderIsoOfFin rfl j).property)
  have ne := (Finset.mem_filter.mp hk).2
  change -(L k C.x)/(L k C.u)=C.root L j at hp
  refine ⟨(L k C.u)⁻¹ • L k,by simp [ne],fun t => ?_⟩
  simp [C.eval_line,← hp]; field_simp; ring

theorem closed_side {i : C.Slot L} {v : V}
    (cl : v∈closure ((fun t => unit (C.line t)) '' {t | C.cell L i t}))
    (H : Normal) {j : Fin (C.roots L).card} (eq : ∀ t,H (C.line t)=t-C.root L j) :
    if j.val < i.val then 0≤H v else H v≤0 := by
  have cont := H.continuous_of_finiteDimensional
  by_cases lt : j.val < i.val
  · simp only [lt,if_true]; apply closure_minimal _ (isClosed_le continuous_const cont) cl
    rintro _ ⟨t,ht,rfl⟩
    have b := ht j; simp [lt] at b
    change 0≤H (unit (C.line t))
    simp [unit,eq,mul_nonneg,inv_nonneg,radius,sub_nonneg.mpr b.le]
  · simp only [lt,if_false]; apply closure_minimal _ (isClosed_le cont continuous_const) cl
    rintro _ ⟨t,ht,rfl⟩
    have b := ht j; simp [lt] at b
    change H (unit (C.line t))≤0
    rw [unit,map_smul,smul_eq_mul,eq]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) (sub_nonpos.mpr b.le)

theorem marked_boundary (a : I) (ha : L a=h) (nf : f≠0)
    (nz : ∀ i,L i≠0) (sep : ∀ i,f.ker≠(L i).ker) (i : C.Slot L) {v : V}
    (marked : v∈marks L f) (cl : v∈closure (arc L f (C.label L i))) :
    v=C.startRay L (false,i) ∨ v=C.endRay L (false,i) := by
  rw [C.whole_gap L a ha nf nz sep] at cl
  have cone {j : Fin (C.roots L).card} (H : Normal) (eq : ∀ t,H (C.line t)=t-C.root L j) :=
    C.closed_side L cl H eq
  have hv : 0≤h v := by
    apply closure_minimal _ (isClosed_le continuous_const h.continuous_of_finiteDimensional) cl
    rintro _ ⟨t,_,rfl⟩; exact (C.positive t).le
  obtain ⟨k,orb⟩ := (C.vertex_enumeration L a ha nf nz sep v).mp marked
  revert orb
  refine Fin.cases ?_ (fun j => ?_) k
  · rw [C.vertex_zero L]; rintro (e|e)
    · have iz : i.val=0 := by
        by_contra nn
        let j : Fin (C.roots L).card := ⟨0,by omega⟩
        obtain ⟨H,hu,eq⟩ := C.separator L j
        have z := cone H eq
        simp [j,show 0 < i.val by omega,e,unit,hu,(rad_pos C.nu).not_ge] at z
      have ei : i=0 := Fin.ext iz
      subst i; exact Or.inl (e.trans (C.vertex_zero L).symm)
    · rw [neg_neg] at e
      have iz : i.val=(C.roots L).card := by
        by_contra nn
        let j : Fin (C.roots L).card := ⟨i.val,by omega⟩
        obtain ⟨H,hu,eq⟩ := C.separator L j
        have z := cone H eq
        simp [j,e,unit,hu,(rad_pos C.nu).not_ge] at z
      have ei : i=Fin.last _ := Fin.ext iz
      subst i; right; simpa [endRay,chooseSheet,right,vec] using e
  · rw [C.vertex_succ L]; rintro (e|e)
    · have rel : j.val=i.val ∨ j.val+1=i.val := by
        by_contra nn
        have scale : 0<(radius (C.line (C.root L j)))⁻¹ :=
          inv_pos.mpr (rad_pos (fun z => one_ne_zero ((C.height (C.root L j)).symm.trans (by simp [z]))))
        rcases lt_or_ge j.val i.val with lt|ge
        · let k : Fin (C.roots L).card := ⟨j.val+1,by omega⟩
          obtain ⟨H,_,eq⟩ := C.separator L k
          have z := cone H eq
          have kk : k.val < i.val := by dsimp [k]; omega
          simp only [kk,if_true,e,unit,map_smul,smul_eq_mul,eq] at z
          exact (not_le_of_gt (C.root_mono L (show j<k by change j.val < j.val+1; omega)))
            (sub_nonneg.mp ((mul_nonneg_iff_of_pos_left scale).mp z))
        · let k : Fin (C.roots L).card := ⟨i.val,by omega⟩
          obtain ⟨H,_,eq⟩ := C.separator L k
          have z := cone H eq
          simp only [k,lt_irrefl,if_false,e,unit,map_smul,smul_eq_mul,eq] at z
          exact (not_le_of_gt (C.root_mono L (show k<j by change i.val < j.val; omega)))
            (sub_nonpos.mp (le_of_not_gt (fun q => (not_lt_of_ge z) (mul_pos scale q))))
      rcases rel with ht|ht
      · have ei : i=j.castSucc := Fin.ext ht.symm
        subst i; right; simpa [endRay,chooseSheet,right,vec,line] using e
      · have ei : i=j.succ := Fin.ext ht.symm
        subst i; left; exact e.trans (C.vertex_succ L j).symm
    · rw [e,map_neg] at hv; linarith [C.positive (C.root L j)]
end
end SphereSplit.CarrierChart
end

/- TangentStar -/
section
namespace SphereSplit.Tangent
open ChamberSlice Finset Classical GapCycle
noncomputable section

def perpendicular (v : V) : Normal := ∑ i, v i • LinearMap.proj i

theorem self_pos {v : V} (hv : radius v=1) : 0<perpendicular v v := by
  have ne : v≠0 := by intro e; simp [e,radius] at hv
  obtain ⟨i,hi⟩ : ∃ i,v i≠0 := by simpa [funext_iff] using ne
  simp only [perpendicular,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul]
  exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨i,mem_univ _,mul_self_pos.mpr hi⟩

theorem normal_ne {v : V} (hv : radius v=1) : perpendicular v≠0 :=
  fun e => (self_pos hv).ne' (DFunLike.congr_fun e v)

theorem separates {v : V} (hv : radius v=1) {g : Normal} (atV : g v=0) :
    (perpendicular v).ker≠g.ker := by
  intro eq; have z : v∈(perpendicular v).ker := eq ▸ (show v∈g.ker from atV)
  exact (self_pos hv).ne' z

theorem pair_antipodes {f g : Normal} (nf : f≠0) (ng : g≠0) (sep : f.ker≠g.ker)
    {v w : V} (hv : v∈pairSet f g) (hw : w∈pairSet f g) : w=v ∨ w= -v := by
  obtain ⟨u,_,_,eq⟩ := pair_description nf ng sep
  rw [eq] at hv hw
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hv hw
  rcases hv with rfl|rfl <;> rcases hw with rfl|rfl <;> simp

theorem two_per_wall {f g : Normal} (nf : f≠0) (ng : g≠0) (sep : f.ker≠g.ker) :
    (rays f g).card=2 := by
  obtain ⟨u,_,ne,eq⟩ := pair_description nf ng sep
  have pair : rays f g={u,-u} := by ext x; rw [mem_rays nf ng sep,eq]; simp
  simp [pair,ne]

theorem disjoint_directions {v : V} (hv : radius v=1) {f g : Normal}
    (nf : f≠0) (ng : g≠0) (sep : f.ker≠g.ker) (fv : f v=0) (gv : g v=0) :
    Disjoint (rays (perpendicular v) f) (rays (perpendicular v) g) := by
  apply disjoint_left.mpr; intro w wf wg
  obtain ⟨rw',tw,fw⟩ := (mem_rays (normal_ne hv) nf (separates hv fv) w).mp wf
  obtain ⟨_,_,gw⟩ := (mem_rays (normal_ne hv) ng (separates hv gv) w).mp wg
  rcases pair_antipodes nf ng sep ⟨hv,fv,gv⟩ ⟨rw',fw,gw⟩ with rfl|rfl <;>
    simp [map_neg,(self_pos hv).ne'] at tw

def incident (S : Finset Normal) (v : V) := S.filter (fun f => f v=0)

theorem star_size (S : Finset Normal) (hs : Simple S) {v : V} (hv : radius v=1) :
    (cutRays (incident S v) (perpendicular v)).card = 2*(incident S v).card := by
  rw [cutRays,card_biUnion]
  · calc
      _ = ∑ _ ∈ incident S v, 2 := sum_congr rfl (fun f hf =>
        two_per_wall (normal_ne hv) (hs.nz _ (mem_filter.mp hf).1) (separates hv (mem_filter.mp hf).2))
      _ = _ := by simp [Nat.mul_comm]
  · intro f hf g hg ne
    obtain ⟨ff,fv⟩ := mem_filter.mp hf
    obtain ⟨gg,gv⟩ := mem_filter.mp hg
    exact disjoint_directions hv (hs.nz f ff) (hs.nz g gg) (hs.sep f ff g gg ne) fv gv

theorem slot_visit {n : ℕ} (s : Bool) (i : Fin (n+1)) :
    step^[i.val] (s,(0:Fin (n+1)))=(s,i) := by
  obtain ⟨k,hk⟩ := i; induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih (by omega)]
    let j : Fin n := ⟨k,by omega⟩
    change step (s,j.castSucc)=(s,j.succ); simp [step]

theorem opposite_at_half {n : ℕ} (d : Lift n) : step^[n+1] d=antipode d := by
  obtain ⟨s,i⟩ := d
  calc
    _ = step^[n+1] (step^[i.val] (s,(0 : Fin (n+1)))) := by rw [slot_visit]
    _ = step^[i.val] (step^[n+1] (s,(0 : Fin (n+1)))) := by rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
    _ = _ := by rw [lap,slot_visit]; rfl

end
end SphereSplit.Tangent
end

/- RadialOrder -/
section
namespace SphereSplit.Tangent
open ChamberSlice GapCycle Classical
noncomputable section

def volume (v a b : V) := (Matrix.of ![v,a,b]).det

theorem volume_eval (v a b : V) : volume v a b =
    v 0*a 1*b 2 - v 0*a 2*b 1 - v 1*a 0*b 2 + v 1*a 2*b 0 +
      v 2*a 0*b 1 - v 2*a 1*b 0 := by
  unfold volume; rw [Matrix.det_fin_three]; rfl

theorem volume_smul (v a b : V) (s t : ℝ) :
    volume v (s • a) (t • b)=s*t*volume v a b := by simp [volume_eval] <;> ring

theorem volume_flip (v a b : V) : volume v b a= -volume v a b := by simp [volume_eval] <;> ring

theorem volume_ne {v : V} (hv : radius v=1) {h : Normal} (C : CarrierChart (perpendicular v) h) :
    volume v C.x C.u≠0 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![v,C.x,C.u]
  have independent : LinearIndependent ℝ M.row := by
    rw [Fintype.linearIndependent_iff]
    intro c rel i
    rw [Fin.sum_univ_three] at rel
    change c 0 • v + c 1 • C.x + c 2 • C.u=0 at rel
    have z := congrArg (perpendicular v) rel
    simp [C.fx,C.fu,(self_pos hv).ne'] at z
    have y := congrArg h rel
    simp [z,C.hx,C.hu] at y
    simp [z,y,C.nu] at rel
    fin_cases i <;> assumption
  exact isUnit_iff_ne_zero.mp (((Matrix.isUnit_iff_isUnit_det M).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp independent)))

def flipped {f h : Normal} (C : CarrierChart f h) : CarrierChart f h where
  x := C.x
  u := -C.u
  fx := C.fx
  fu := by simp [C.fu]
  hx := C.hx
  hu := by simp [C.hu]
  nu := neg_ne_zero.mpr C.nu
  pencil w fw hw := by obtain ⟨t,e⟩ := C.pencil w fw hw; exact ⟨-t,by simpa using e⟩

theorem oriented_chart {v : V} (hv : radius v=1) {h : Normal} (nh : h≠0) (atV : h v=0) :
    ∃ C : CarrierChart (perpendicular v) h, 0<volume v C.x C.u := by
  obtain ⟨C⟩ := make_chart (normal_ne hv) nh (separates hv atV)
  rcases lt_or_gt_of_ne (volume_ne hv C) with neg|pos
  · refine ⟨flipped C,?_⟩
    change 0<volume v C.x (-C.u)
    rw [show -C.u=(-1:ℝ) • C.u by simp,← one_smul ℝ C.x,volume_smul]; linarith
  · exact ⟨C,pos⟩

variable {I : Type*} [Fintype I] {v : V} {h : Normal} (C : CarrierChart (perpendicular v) h)
    (L : I → Normal)

theorem raw_compare (s t : ℝ) :
    volume v (C.line s) (C.line t) = (t-s)*volume v C.x C.u := by
  simp [CarrierChart.line,volume_eval]; ring

theorem pole_compare (t : ℝ) :
    volume v (-C.u) (C.line t) = volume v C.x C.u := by
  simp [CarrierChart.line,volume_eval]; ring

theorem compare_slots (orient : 0<volume v C.x C.u) (i j : C.Slot L) :
    0<volume v (C.vertex L i) (C.vertex L j) ↔ i<j := by
  have nr (s : ℝ) : C.line s≠0 := fun z => one_ne_zero ((C.height s).symm.trans (by simp [z]))
  have norm (x y : V) (nx : x≠0) (ny : y≠0) :
      0<volume v (unit x) (unit y) ↔ 0<volume v x y := by
    rw [unit,unit,volume_smul,mul_pos_iff_of_pos_left (mul_pos (inv_pos.mpr (rad_pos nx)) (inv_pos.mpr (rad_pos ny)))]
  have pole : -unit C.u=unit (-C.u) := by simp [unit,radius]
  refine Fin.cases ?_ (fun p => ?_) i <;> refine Fin.cases ?_ (fun q => ?_) j
  · have z := volume_flip v (C.vertex L 0) (C.vertex L 0); simp; linarith
  · rw [C.vertex_zero,C.vertex_succ,pole,norm _ _ (neg_ne_zero.mpr C.nu) (nr _),pole_compare]
    simp [orient]
  · rw [volume_flip,C.vertex_zero,C.vertex_succ,pole]
    have pos := (norm _ _ (neg_ne_zero.mpr C.nu) (nr (C.root L p))).mpr
      (show 0<volume v (-C.u) (C.line (C.root L p)) by rw [pole_compare]; exact orient)
    simp [pos.not_gt]
  · rw [C.vertex_succ,C.vertex_succ,norm _ _ (nr _) (nr _),raw_compare,mul_pos_iff_of_pos_right orient,sub_pos]
    exact (C.root_mono L).lt_iff_lt.trans Fin.succ_lt_succ_iff.symm

/-- False sheet precedes true sheet, then determinant orders each half. -/
theorem comparator (orient : 0<volume v C.x C.u) (a b : Lift (C.roots L).card) :
    ((a.1=false ∧ b.1=true) ∨ (a.1=b.1 ∧ 0<volume v (C.startRay L a) (C.startRay L b))) ↔
      ((a.1=false ∧ b.1=true) ∨ (a.1=b.1 ∧ a.2<b.2)) := by
  obtain ⟨s,i⟩ := a; obtain ⟨t,j⟩ := b
  have nn (x y : V) : volume v (-x) (-y)=volume v x y := by simp [volume_eval] <;> ring
  cases s <;> cases t <;> simp [C.sheet_vertex,CarrierChart.chooseSheet,nn,compare_slots C L orient]

end
end SphereSplit.Tangent
end

/- OrderedStar -/
section
namespace SphereSplit.Tangent
open ChamberSlice Finset Classical GapCycle
noncomputable section

abbrev walls (S : Finset Normal) (v : V) := wallList (incident S v)
abbrev Idx (S : Finset Normal) (v : V) := Fin (incident S v).card

theorem wall_data {S : Finset Normal} (hs : Simple S) (v : V) (i : Idx S v) :
    walls S v i∈S ∧ walls S v i v=0 ∧ walls S v i≠0 := by
  obtain ⟨mem,z⟩ := mem_filter.mp (((incident S v).equivFin).symm i).property
  exact ⟨mem,z,hs.nz _ mem⟩

structure Star (S : Finset Normal) (v : V) where
  anchor : Idx S v
  chart : CarrierChart (perpendicular v) (walls S v anchor)
  positive : 0<volume v chart.x chart.u

theorem exists_star {S : Finset Normal} (hs : Simple S) {v : V} (hv : radius v=1)
    (marked : v∈vertices S) : Nonempty (Star S v) := by
  obtain ⟨f,hf,g,hg,ne,hit⟩ := mem_vertices.mp marked
  obtain ⟨_,fv,_⟩ := (mem_rays (hs.nz _ hf) (hs.nz _ hg) (hs.sep _ hf _ hg ne.symm) v).mp hit
  let a := (incident S v).equivFin ⟨f,mem_filter.mpr ⟨hf,fv⟩⟩
  have h := wall_data hs v a
  obtain ⟨C,o⟩ := oriented_chart hv h.2.2 h.2.1
  exact ⟨⟨a,C,o⟩⟩

namespace Star
variable {S : Finset Normal} {v : V} (T : Star S v)
abbrev dirs := Lift (T.chart.roots (walls S v)).card
def ray (d : T.dirs) := T.chart.startRay (walls S v) d

theorem bijection (hs : Simple S) (hv : radius v=1) :
    Set.BijOn T.ray Set.univ (↑(cutRays (incident S v) (perpendicular v)) : Set V) := by
  let C := T.chart
  let L := walls S v
  have enum (x : V) : x∈cutRays (incident S v) (perpendicular v) ↔
      ∃ i,x=C.vertex L i ∨ x= -C.vertex L i := by
    have e := C.vertex_enumeration L T.anchor rfl (normal_ne hv) (fun i => (wall_data hs v i).2.2)
      (fun i => separates hv (wall_data hs v i).2.1) x
    rwa [marks_image,image_walls] at e
  have field (i) := (enum (C.vertex L i)).mpr ⟨i,Or.inl rfl⟩
  have radial (i) : radius (C.vertex L i)=1 := by
    obtain ⟨f,hf,hx⟩ := mem_biUnion.mp (field i)
    obtain ⟨h,atV⟩ := mem_filter.mp hf
    exact ((mem_rays (normal_ne hv) (hs.nz _ h) (separates hv atV) _).mp hx).1
  have formula (s : Bool) (i : C.Slot L) : T.ray (s,i)=if s then -C.vertex L i else C.vertex L i :=
    C.sheet_vertex L _
  constructor
  · rintro ⟨s,i⟩ _; change _∈cutRays _ _; rw [enum,formula]; cases s <;> exact ⟨i,by simp⟩
  constructor
  · rintro ⟨s,i⟩ _ ⟨t,j⟩ _ eq
    rw [formula,formula] at eq
    have ij : i=j := (C.vertex_orbits L).mp (by
      cases s <;> cases t <;> simp only [Bool.false_eq_true,if_false,if_true,neg_inj] at eq
      · exact Or.inl eq
      · exact Or.inr eq
      · exact Or.inr (neg_eq_iff_eq_neg.mp eq)
      · exact Or.inl eq)
    subst j; have ne := ray_free (radial i)
    cases s <;> cases t <;> simp only [Bool.false_eq_true,if_false,if_true] at eq <;> first | rfl | exact False.elim (ne eq) | exact False.elim (ne eq.symm)
  · intro x hx; obtain ⟨i,h|h⟩ := (enum x).mp hx
    · exact ⟨(false,i),Set.mem_univ _,by simpa [formula] using h.symm⟩
    · exact ⟨(true,i),Set.mem_univ _,by simpa [formula] using h.symm⟩

theorem count_and_opposite (hs : Simple S) (hv : radius v=1) (d : T.dirs) :
    Fintype.card T.dirs=2*(incident S v).card ∧
    T.ray (step^[(incident S v).card] d)= -T.ray d := by
  have bij := T.bijection hs hv
  have card : Fintype.card T.dirs = (cutRays (incident S v) (perpendicular v)).card := by
    rw [← card_univ]
    exact Finset.card_bij (fun d _ => T.ray d) (fun d _ => bij.1 (Set.mem_univ d))
      (fun a _ b _ => bij.2.1 (Set.mem_univ a) (Set.mem_univ b))
      (fun x hx => by obtain ⟨d,_,hd⟩ := bij.2.2 hx; exact ⟨d,mem_univ _,hd⟩)
  rw [star_size S hs hv] at card
  refine ⟨card,?_⟩
  change Fintype.card (Bool × Fin ((T.chart.roots (walls S v)).card+1))=_ at card
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at card
  have half : (incident S v).card=(T.chart.roots (walls S v)).card+1 := by omega
  exact (congrArg (fun m : ℕ => T.ray (step^[m] d)) half).trans
    ((congrArg T.ray (opposite_at_half d)).trans (T.chart.antipodal_ends _ d).1)

end Star
end
end SphereSplit.Tangent
end

/- ChamberGerms -/
section
namespace SphereSplit.Tangent
open ChamberSlice Classical Set Filter Topology
noncomputable section

def Face (S : Finset Normal) (s : Normal → Bool) :=
  {x : V | radius x=1 ∧ ∀ g∈S, 0<signedForm g (s g) x}

def Off (S : Finset Normal) (v : V) (s : Normal → Bool) :=
  ∀ g∈S,g v≠0 → 0<signedForm g (s g) v

def sector (S : Finset Normal) (v : V) (s : Normal → Bool) :=
  arc (walls S v) (perpendicular v) (fun i => s (walls S v i))

theorem sector_test (S : Finset Normal) (v w : V) (s : Normal → Bool) :
    w∈sector S v s ↔ radius w=1 ∧ perpendicular v w=0 ∧
      ∀ g∈S,g v=0 → 0<signedForm g (s g) w := by
  change ((∀ i,0<signedForm _ _ w) ∧ _) ∧ _ ↔ _
  constructor
  · rintro ⟨⟨pos,t⟩,r⟩; refine ⟨r,t,?_⟩
    intro g hg z; have m : g∈incident S v := Finset.mem_filter.mpr ⟨hg,z⟩
    simpa [walls,wallList] using pos ((incident S v).equivFin ⟨g,m⟩)
  · rintro ⟨r,t,p⟩; refine ⟨⟨fun i => ?_,t⟩,r⟩
    have m := Finset.mem_filter.mp (((incident S v).equivFin).symm i).property
    exact p _ m.1 m.2

/-- A common open neighborhood where all walls missing the vertex keep their signs. -/
def collar (S : Finset Normal) (v : V) := {x : V |
  ∀ g∈S,g v≠0 → 0<signedForm g (decide (0<g v)) x}

theorem collar_open (S : Finset Normal) (v : V) : IsOpen (collar S v) := by
  have eq : collar S v = ⋂ g ∈ S.filter (fun g => g v≠0),
      {x : V | 0<signedForm g (decide (0<g v)) x} := by ext; simp [collar]
  rw [eq]; apply isOpen_biInter_finset; intro g _
  exact isOpen_lt continuous_const (signedForm ..).continuous_of_finiteDimensional

theorem in_collar (S : Finset Normal) (v : V) : v∈collar S v := by
  intro g _ ne; by_cases p : 0<g v <;> simp [signedForm,p] <;> grind

theorem off_equal {S : Finset Normal} {v x : V} (hx : x∈collar S v) (s : Normal → Bool)
    {g : Normal} (hg : g∈S) (ne : g v≠0) :
    0<signedForm g (s g) x ↔ 0<signedForm g (s g) v := by
  have z := hx g hg ne
  by_cases p : 0<g v <;> cases b : s g <;> simp [signedForm,p] at z ⊢ <;> grind

theorem normalized_sign (g : Normal) {x : V} (ne : x≠0) :
    0<g (unit x) ↔ 0<g x := by simp [unit,rad_pos ne]

theorem normalized_radius {x : V} (ne : x≠0) : radius (unit x)=1 := by
  simp [unit,rad_smul,abs_of_pos (inv_pos.mpr (rad_pos ne)),(rad_pos ne).ne']

/-- Exact chamber membership throughout the collar, for positive radial steps. -/
theorem wedge_iff {S : Finset Normal} {v w : V} (hv : radius v=1)
    (hw : radius w=1) (tan : perpendicular v w=0) (t : ℝ) (pos : 0<t)
    (near : v+t • w∈collar S v) (s : Normal → Bool) :
    unit (v+t • w)∈Face S s ↔ Off S v s ∧ w∈sector S v s := by
  have ne : v+t • w≠0 := by
    intro eq; have z := congrArg (perpendicular v) eq
    simp [tan,(self_pos hv).ne'] at z
  have inc (g : Normal) (gv : g v=0) :
      0<signedForm g (s g) (unit (v+t • w)) ↔ 0<signedForm g (s g) w := by
    rw [normalized_sign _ ne]
    cases e:s g <;> simp [signedForm,gv,pos,mul_neg_iff,pos.not_gt]
  rw [sector_test]
  constructor
  · rintro ⟨_,all⟩
    exact ⟨fun g hg z => (off_equal near s hg z).mp ((normalized_sign _ ne).mp (all g hg)),
      hw,tan,fun g hg z => (inc g z).mp (all g hg)⟩
  · rintro ⟨off,_,_,all⟩
    refine ⟨normalized_radius ne,fun g hg => ?_⟩
    by_cases z : g v=0
    · exact (inc g z).mpr (all g hg z)
    · exact (normalized_sign _ ne).mpr ((off_equal near s hg z).mpr (off g hg z))

theorem near_along (S : Finset Normal) (v w : V) :
    ∀ᶠ t : ℝ in 𝓝 0,v+t • w∈collar S v := by
  have cont : Continuous (fun t : ℝ => v+t • w) := by fun_prop
  exact cont.continuousAt.preimage_mem_nhds ((collar_open S v).mem_nhds (by simpa using in_collar S v))

theorem incident_faces {S : Finset Normal} (hs : Simple S) {v : V} (hv : radius v=1)
    (T : Star S v) (s : Normal → Bool) :
    v∈closure (Face S s) ↔ Off S v s ∧ (sector S v s).Nonempty := by
  constructor
  · intro cl
    have off : Off S v s := by
      intro g hg ne
      have weak : 0 ≤ signedForm g (s g) v := closure_minimal (fun x hx => (hx.2 g hg).le)
        (isClosed_le continuous_const (signedForm g (s g)).continuous_of_finiteDimensional) cl
      cases b : s g <;> simp [signedForm,b] at weak ⊢ <;> grind
    obtain ⟨x,hx⟩ := ((closure_nonempty_iff).mp ⟨v,cl⟩)
    let w := x - (perpendicular v x / perpendicular v v) • v
    have tan : perpendicular v w=0 := by simp [w,div_mul_cancel₀ _ (self_pos hv).ne']
    have test (g : Normal) (hg : g∈S) (gv : g v=0) : 0<signedForm g (s g) w := by
      have p := hx.2 g hg; cases b:s g <;> simpa [signedForm,b,w,gv] using p
    have a := wall_data hs v T.anchor
    have ne : w≠0 := by intro eq; have p := test _ a.1 a.2.1; simp [eq] at p
    exact ⟨off,unit w,(sector_test ..).mpr ⟨normalized_radius ne,by simp [unit,tan],
      fun g hg z => (normalized_sign _ ne).mpr (test g hg z)⟩⟩
  · rintro ⟨off,w,sec⟩
    obtain ⟨hw,tan,_⟩ := (sector_test ..).mp sec
    have event : ∀ᶠ t : ℝ in 𝓝[>] 0,unit (v+t • w)∈Face S s := by
      filter_upwards [(near_along S v w).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t near pos
      exact (wedge_iff hv hw tan t pos near s).mpr ⟨off,sec⟩
    have contR : Continuous radius := continuous_norm.comp (PiLp.continuous_toLp 2 _)
    have contU : ContinuousAt unit v := (contR.continuousAt.inv₀ (by rw [hv]; norm_num)).smul continuousAt_id
    have path : Tendsto (fun t : ℝ => v+t • w) (𝓝[>] 0) (𝓝 v) := by
      have c : Continuous (fun t : ℝ => v+t • w) := by fun_prop
      simpa using (c.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
    have cv := contU.tendsto.comp path
    have z := mem_closure_of_tendsto cv event
    simpa [unit,hv] using z

end
end SphereSplit.Tangent
end

/- SectorTurns -/
section
namespace SphereSplit.Tangent.Star
open ChamberSlice GapCycle Classical Set
noncomputable section
variable {S : Finset Normal} {v : V} (T : Star S v)

/-- Choose the first half by anchor height, including just its initial pole. -/
def firstHalf (w : V) := 0<walls S v T.anchor w ∨
  (walls S v T.anchor w=0 ∧ 0<volume v w T.chart.x)

theorem sheet_test (d : T.dirs) : T.firstHalf (T.ray d) ↔ d.1=false := by
  let C := T.chart
  let L := walls S v
  let h := L T.anchor
  have start0 : C.vertex L 0= -unit C.u := C.vertex_zero L
  have p0 : 0<volume v (-unit C.u) C.x := by
    have eq := volume_smul v C.u C.x (-(radius C.u)⁻¹) 1
    simp only [one_smul,mul_one,neg_smul] at eq
    rw [show -unit C.u= -((radius C.u)⁻¹ • C.u) from rfl,eq,volume_flip]
    nlinarith [mul_pos (inv_pos.mpr (rad_pos C.nu)) T.positive]
  have negvol (w : V) : volume v (-w) C.x= -volume v w C.x := by simp [volume_eval]; ring
  obtain ⟨s,i⟩ := d
  change (0<h (C.startRay L (s,i)) ∨ h (C.startRay L (s,i))=0 ∧ 0<volume v (C.startRay L (s,i)) C.x) ↔ _
  rw [C.sheet_vertex L]
  refine Fin.cases ?_ (fun j => ?_) i
  · have hz : h (C.vertex L 0)=0 := by simp [start0,unit,show h C.u=0 from C.hu]
    have pv : 0<volume v (C.vertex L 0) C.x := start0 ▸ p0
    cases s <;> simp [CarrierChart.chooseSheet,hz,negvol,pv,pv.not_gt]
  · have pos : 0<h (C.vertex L j.succ) := by rw [C.vertex_succ]; exact C.positive _
    cases s <;> simp [CarrierChart.chooseSheet,pos,pos.ne',pos.not_gt]

def label (d : T.dirs) (i : Idx S v) :=
  if d.1 then !(T.chart.label (walls S v) d.2 i) else T.chart.label (walls S v) d.2 i

def wedge (d : T.dirs) := arc (walls S v) (perpendicular v) (T.label d)

theorem sector_index (hs : Simple S) (hv : radius v=1) {s : Normal → Bool}
    (hit : (sector S v s).Nonempty) : ∃ d : T.dirs, sector S v s = T.wedge d := by
  let C := T.chart
  let L := walls S v
  let _ : Nonempty (Idx S v) := ⟨T.anchor⟩
  let a := T.anchor
  let b := fun i => s (L i)
  have mem : b∈crossed L (perpendicular v) := by simpa [crossed,arc,sector,L,b] using hit
  have labels := C.slot_labels L a rfl (normal_ne hv) (fun i => (wall_data hs v i).2.2)
    (fun i => separates hv (wall_data hs v i).2.1)
  by_cases e : b a=true
  · obtain ⟨i,ei⟩ := (labels b).mpr ⟨mem,e⟩
    exact ⟨(false,i),congrArg (arc L (perpendicular v)) ei.symm⟩
  · have pos : oppositeWord b a=true := by simp [oppositeWord,e]
    obtain ⟨i,ei⟩ := (labels _).mpr ⟨(crossed_opposite ..).mpr mem,pos⟩
    have back := congrArg oppositeWord ei
    rw [opposite_twice] at back
    exact ⟨(true,i),congrArg (arc L (perpendicular v)) back.symm⟩

theorem neg_arc_closure {J : Type*} (L : J → Normal) (f : Normal) (b : J → Bool) (w : V) :
    w∈closure (arc L f (oppositeWord b)) ↔ -w∈closure (arc L f b) := by
  have eq : (Homeomorph.neg V) ⁻¹' arc L f b=arc L f (oppositeWord b) := by
    ext x; change -x∈arc L f b ↔ x∈arc L f (oppositeWord b)
    simpa using (arc_neg L f b (-x)).symm
  rw [← eq,← (Homeomorph.neg V).preimage_closure]
  rfl

/-- Among all marked tangent directions, exactly the current and next ray
belong to the closure of this angular chamber. -/
theorem adjacent_iff (hs : Simple S) (hv : radius v=1) (d : T.dirs) {w : V}
    (marked : w∈cutRays (incident S v) (perpendicular v)) :
    w∈closure (T.wedge d) ↔ w=T.ray d ∨ w=T.ray (step d) := by
  let C := T.chart
  let L := walls S v
  let _ : Nonempty (Idx S v) := ⟨T.anchor⟩
  have eq : marks L (perpendicular v)=cutRays (incident S v) (perpendicular v) := by
    rw [marks_image,image_walls]
  have mr : w∈marks L (perpendicular v) := eq ▸ marked
  have neg : -w∈marks L (perpendicular v) := by
    have iff' (x : V) := mem_marks (x:=x) L (perpendicular v) (normal_ne hv) (fun i => (wall_data hs v i).2.2)
      (fun i => separates hv (wall_data hs v i).2.1)
    rw [iff'] at mr ⊢; simpa [radius] using mr
  have positive (i : C.Slot L) {x} (m : x∈marks L (perpendicular v)) :
      x∈closure (arc L (perpendicular v) (C.label L i)) ↔
      x=C.startRay L (false,i) ∨ x=C.endRay L (false,i) := by
    refine ⟨C.marked_boundary L T.anchor rfl (normal_ne hv) (fun j => (wall_data hs v j).2.2)
      (fun j => separates hv (wall_data hs v j).2.1) i m,?_⟩
    have ends := C.endpoints_in_closure L T.anchor rfl (normal_ne hv) (fun j => (wall_data hs v j).2.2)
      (fun j => separates hv (wall_data hs v j).2.1) i
    rintro (rfl|rfl); exact ends.1; exact ends.2
  obtain ⟨b,i⟩ := d
  change _ ↔ w=C.startRay L (b,i) ∨ w=C.startRay L (step (b,i))
  rw [C.incident L]
  cases b
  · exact positive i mr
  · change w∈closure (arc L _ (oppositeWord _)) ↔ _
    rw [neg_arc_closure,positive i neg]
    have ends := C.antipodal_ends L (false,i)
    change C.startRay L (true,i)=_ ∧ C.endRay L (true,i)=_ at ends
    rw [ends.1,ends.2]; simp [neg_eq_iff_eq_neg]

end
end SphereSplit.Tangent.Star
end

/- EdgeTurn -/
section
namespace SphereSplit.Tangent
open ChamberSlice Classical Set Filter Topology GapCycle
noncomputable section

def patch (S : Finset Normal) (s : Normal → Bool) (f : Normal) :=
  {x∈Face S s | f x=0}

theorem weak_closure {S : Finset Normal} {s : Normal → Bool} {f : Normal} {v : V}
    (hv : radius v=1) (fv : f v=0) (weak : ∀ g∈S,0 ≤ signedForm g (s g) v)
    (hit : (patch S s f).Nonempty) : v∈closure (patch S s f) := by
  by_cases empty : S=∅
  · subst S; exact subset_closure (show v∈patch ∅ s f from ⟨⟨hv,by simp⟩,fv⟩)
  obtain ⟨x,hx⟩ := hit
  have ne : v≠0 := by intro e; simp [e,radius] at hv
  let A := openSegment ℝ v x
  have cl : v∈closure A := segment_subset_closure_openSegment (left_mem_segment ..)
  have cr : Continuous radius := continuous_norm.comp (PiLp.continuous_toLp 2 _)
  have cu : ContinuousAt unit v := (cr.continuousAt.inv₀ (rad_pos ne).ne').smul continuousAt_id
  have eq : unit v=v := by simp [unit,hv]
  rw [← eq]; apply closure_mono _ (mem_closure_image cu cl)
  rintro _ ⟨_,⟨a,b,ap,bp,_,rfl⟩,rfl⟩
  let z := a • v+b • x
  have p (g) (hg : g∈S) : 0<signedForm g (s g) z := by
    simp only [z,map_add,map_smul,smul_eq_mul]
    exact add_pos_of_nonneg_of_pos (mul_nonneg ap.le (weak g hg)) (mul_pos bp (hx.1.2 g hg))
  obtain ⟨g,hg⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  have nz : z≠0 := by intro zero; have pp := p g hg; simp [zero] at pp
  exact ⟨⟨normalized_radius nz,fun g hg => (normalized_sign _ nz).mpr (p g hg)⟩,
      by simp [unit,z,fv,hx.2]⟩

def sideEdge (S : Finset Normal) (s : Normal → Bool) (f : Normal) :=
  patch (S.erase f) s f

def projection (v x : V) := x-(perpendicular v x / perpendicular v v) • v

theorem projected_tangent {v : V} (hv : radius v=1) (x : V) :
    perpendicular v (projection v x)=0 := by simp [projection,div_mul_cancel₀ _ (self_pos hv).ne']

theorem preserves {g : Normal} {v : V} (gv : g v=0) (x : V) :
    g (projection v x)=g x := by simp [projection,gv]

theorem edge_weak {S : Finset Normal} {s : Normal → Bool} {f : Normal} {v : V}
    (cl : v∈closure (sideEdge S s f)) :
    f v=0 ∧ ∀g∈S, g≠f → 0 ≤ signedForm g (s g) v := by
  refine ⟨closure_minimal (fun _ hx => hx.2) (isClosed_eq f.continuous_of_finiteDimensional continuous_const) cl,?_⟩
  intro g hg ne
  exact closure_minimal (fun _ hx => (hx.1.2 g (Finset.mem_erase.mpr ⟨ne,hg⟩)).le)
    (isClosed_le continuous_const (signedForm g (s g)).continuous_of_finiteDimensional) cl

theorem sector_patch (S : Finset Normal) (v : V) (s : Normal → Bool) :
    sector S v s = patch (incident S v) s (perpendicular v) := by
  ext w; rw [sector_test]
  simp only [patch,Face,incident,Finset.mem_filter,Set.mem_setOf_eq]; tauto

/-- The physical carrier interval supplies its own outgoing unit tangent at
either endpoint. The adjoining chamber supplies the adjacent pair of rays. -/
theorem edge_turn {S : Finset Normal} (hs : Simple S) {s : Normal → Bool}
    (realized : (Face S s).Nonempty) {f : Normal} (hf : f∈S) {x v : V}
    (interior : x∈sideEdge S s f) (cl : v∈closure (sideEdge S s f)) (hv : radius v=1)
    (marked : v∈vertices S) (T : Star S v) :
    let w := unit (projection v x)
    (∀ᶠ t : ℝ in 𝓝[>] 0,unit (v+t • w)∈sideEdge S s f) ∧
      ∃ d : T.dirs, sector S v s=T.wedge d ∧ (w=T.ray d ∨ w=T.ray (step d)) := by
  obtain ⟨fv,weak⟩ := edge_weak cl
  have weakAll (g) (hg : g∈S) : 0 ≤ signedForm g (s g) v := by
    by_cases eq : g=f
    · subst g; cases e:s f <;> simp [signedForm,fv,e]
    · exact weak g hg eq
  have eq0 : patch S s 0=Face S s := by ext; simp [patch]
  have faceCl := weak_closure hv (show (0:Normal) v=0 by simp) weakAll (eq0 ▸ realized)
  rw [eq0] at faceCl
  obtain ⟨off,nonempty⟩ := (incident_faces hs hv T s).mp faceCl
  obtain ⟨j,hj,k,hk,ne,hits⟩ := mem_vertices.mp marked
  obtain ⟨_,jv,kv⟩ := (mem_rays (hs.nz _ hj) (hs.nz _ hk) (hs.sep _ hj _ hk ne.symm) v).mp hits
  have other : ∃ l∈S,l≠f ∧ l v=0 := by by_cases eq : j=f; exact ⟨k,hk,eq ▸ ne,kv⟩; exact ⟨j,hj,eq,jv⟩
  let z := projection v x
  have pos (g) (hg : g∈S) (neq : g≠f) (gv : g v=0) : 0<signedForm g (s g) z := by
    change 0<signedForm g (s g) (projection v x)
    rw [preserves (g:=signedForm g (s g)) (by cases b:s g <;> simp [signedForm,gv,b])]
    exact interior.1.2 _ (Finset.mem_erase.mpr ⟨neq,hg⟩)
  obtain ⟨l,hl,nl,lv⟩ := other
  have nz : z≠0 := by intro e; have q := pos l hl nl lv; simp [e] at q
  let w := unit z
  have rw' : radius w=1 := normalized_radius nz
  have fw : f w=0 := by simp [w,unit,z,preserves fv,interior.2]
  have tw : perpendicular v w=0 := by simp [w,unit,z,projected_tangent hv]
  have wpos (g) (hg : g∈S) (neq : g≠f) (gv : g v=0) := (normalized_sign _ nz).mpr (pos g hg neq gv)
  constructor
  · filter_upwards [(near_along S v w).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t near tpos
    have tp : 0<t := tpos
    have vn : v+t • w≠0 := by
      intro eq; have q := congrArg (perpendicular v) eq; simp [tw,(self_pos hv).ne'] at q
    refine ⟨⟨normalized_radius vn,fun g hm => (normalized_sign _ vn).mpr ?_⟩,by change f ((radius (v+t • w))⁻¹ • (v+t • w))=0; simp [fv,fw]⟩
    obtain ⟨neq,hg⟩ := Finset.mem_erase.mp hm
    by_cases gv : g v=0
    · have y := wpos g hg neq gv
      have z0 : signedForm g (s g) v=0 := by cases b:s g <;> simp [signedForm,b,gv]
      simpa [map_add,map_smul,z0,tp] using (mul_pos tp y)
    · exact (off_equal near s hg gv).mpr (off g hg gv)
  · obtain ⟨d,de⟩ := T.sector_index hs hv nonempty
    refine ⟨d,de,(T.adjacent_iff hs hv d ?_).mp ?_⟩
    · exact Finset.mem_biUnion.mpr ⟨f,Finset.mem_filter.mpr ⟨hf,fv⟩,
        (mem_rays (normal_ne hv) (hs.nz f hf) (separates hv fv) w).mpr ⟨rw',tw,fw⟩⟩
    · rw [← de,sector_patch]
      apply weak_closure rw' tw _ ((sector_patch S v s) ▸ nonempty)
      intro g hm; obtain ⟨hg,gv⟩ := Finset.mem_filter.mp hm
      by_cases eq : g=f
      · subst g; cases e:s f <;> simp [signedForm,fw,e]
      · exact (wpos g hg eq gv).le

end
end SphereSplit.Tangent
end

/- FaceStep -/
section
namespace SphereSplit.Tangent
open ChamberSlice Classical GapCycle Set Filter Topology
noncomputable section

theorem physical_edge (S : Finset Normal) (s : Normal → Bool) (f : Normal) :
    sideEdge S s f=arc (wallList (S.erase f)) f (fun i => s (wallList (S.erase f) i)) := by
  ext x
  change ((radius x=1 ∧ ∀ g∈S.erase f,0<signedForm g (s g) x) ∧ f x=0) ↔
    ((∀ i,0<signedForm _ _ x) ∧ f x=0) ∧ radius x=1
  constructor
  · rintro ⟨⟨r,all⟩,z⟩; exact ⟨⟨fun i => all _ (((S.erase f).equivFin).symm i).property,z⟩,r⟩
  · rintro ⟨⟨all,z⟩,r⟩; refine ⟨⟨r,fun g hg => ?_⟩,z⟩
    simpa [wallList] using all ((S.erase f).equivFin ⟨g,hg⟩)

theorem both_sides {S : Finset Normal} {f : Normal} (nf : f≠0)
    (s : Normal → Bool) {x : V} (hx : x∈sideEdge S s f) : (Face S s).Nonempty := by
  let b := signedForm f (s f)
  have nb : b≠0 := by cases e:s f <;> simp [b,signedForm,e,nf]
  obtain ⟨u,hu⟩ := LinearMap.surjective nb 1
  have atX : b x=0 := by cases e:s f <;> simp [b,signedForm,e,hx.2]
  have ev : ∀ᶠ t : ℝ in 𝓝[>] 0,0<t ∧ x+t • u∈collar S x :=
    by filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)), (near_along S x u).filter_mono nhdsWithin_le_nhds] with t ht h using ⟨ht,h⟩
  obtain ⟨t,tp,near⟩ := ev.exists
  have bz : 0<b (x+t • u) := by simpa [atX,hu] using tp
  have nz : x+t • u≠0 := by intro e; simp [e] at bz
  refine ⟨unit (x+t • u),normalized_radius nz,fun g hg => (normalized_sign _ nz).mpr ?_⟩
  by_cases eq : g=f
  · subst g; exact bz
  · have p := hx.1.2 g (Finset.mem_erase.mpr ⟨eq,hg⟩)
    have ne : g x≠0 := by intro z; cases e:s g <;> simp [signedForm,e,z] at p
    exact (off_equal near s hg ne).mpr p

theorem step_ne {n : ℕ} (d : Lift n) : step d≠d := by
  obtain ⟨b,i⟩ := d
  refine Fin.lastCases ?_ (fun j => ?_) i
  · cases b <;> simp [step]
  · simp [step,Fin.ext_iff]

/-- With the incident face fixed, there is a unique other marked germ on
its boundary. It is the successor or the predecessor of the reversed incoming germ. -/
theorem unique_exit {S : Finset Normal} (hs : Simple S) {s : Normal → Bool}
    {f : Normal} (hf : f∈S) {x v : V} (hx : x∈sideEdge S s f)
    (cl : v∈closure (sideEdge S s f)) (hv : radius v=1) (marked : v∈vertices S)
    (T : Star S v) (incoming : T.dirs) (ray : T.ray incoming=unit (projection v x)) :
    ∃! outgoing : T.dirs, outgoing≠incoming ∧ T.ray outgoing∈closure (sector S v s) ∧
      (outgoing=step incoming ∨ outgoing=back incoming) := by
  have geom := edge_turn hs (both_sides (hs.nz _ hf) s hx) hf hx cl hv marked T
  obtain ⟨d,sectorEq,atEnd⟩ := geom.2
  rw [← ray] at atEnd
  have bij := T.bijection hs hv
  have inj : Function.Injective T.ray := fun _ _ => bij.2.1 (Set.mem_univ _) (Set.mem_univ _)
  have boundary (j : T.dirs) : T.ray j∈closure (sector S v s) ↔ j=d ∨ j=step d := by
    rw [sectorEq,T.adjacent_iff hs hv d (bij.1 (Set.mem_univ j)),inj.eq_iff,inj.eq_iff]
  rcases atEnd with e|e
  · have eq := inj e; subst incoming
    refine ⟨step d,⟨step_ne _,(boundary _).mpr (Or.inr rfl),Or.inl rfl⟩,?_⟩
    rintro j ⟨ne,cl',_⟩; exact ((boundary _).mp cl').resolve_left ne
  · have eq := inj e; subst incoming
    refine ⟨d,⟨(step_ne _).symm,(boundary _).mpr (Or.inl rfl),Or.inr (inverse d).1.symm⟩,?_⟩
    rintro j ⟨ne,cl',_⟩; exact ((boundary _).mp cl').resolve_right ne

/-- The incoming ID used by unique_exit exists uniquely for the actual edge. -/
theorem incoming_exists {S : Finset Normal} (hs : Simple S) {s : Normal → Bool}
    {f : Normal} (hf : f∈S) {x v : V} (hx : x∈sideEdge S s f)
    (cl : v∈closure (sideEdge S s f)) (hv : radius v=1) (marked : v∈vertices S)
    (T : Star S v) : ∃! j : T.dirs,T.ray j=unit (projection v x) := by
  obtain ⟨d,_,e⟩ := (edge_turn hs (both_sides (hs.nz _ hf) s hx) hf hx cl hv marked T).2
  have inj : Function.Injective T.ray := fun _ _ => (T.bijection hs hv).2.1 (Set.mem_univ _) (Set.mem_univ _)
  rcases e with e|e
  · exact ⟨d,e.symm,fun j z => inj (z.trans e)⟩
  · exact ⟨step d,e.symm,fun j z => inj (z.trans e)⟩

end
end SphereSplit.Tangent
end

/- FollowGerm -/
section
namespace SphereSplit.Tangent
open ChamberSlice Classical Set Filter Topology GapCycle
noncomputable section

theorem germ_owner {S : Finset Normal} (hs : Simple S) {v : V} (hv : radius v=1)
    (T : Star S v) (j : T.dirs) :
    ∃! f, f∈S ∧ f v=0 ∧ f (T.ray j)=0 := by
  have mark := (T.bijection hs hv).1 (Set.mem_univ j)
  obtain ⟨f,hf,hit⟩ := Finset.mem_biUnion.mp (show T.ray j∈cutRays (incident S v) _ from mark)
  obtain ⟨mem,fv⟩ := Finset.mem_filter.mp hf
  have ⟨rw',tw,fw⟩ := (mem_rays (normal_ne hv) (hs.nz _ mem) (separates hv fv) _).mp hit
  refine ⟨f,⟨mem,fv,fw⟩,?_⟩
  rintro g ⟨hg,gv,gw⟩; by_contra neq
  have dis := disjoint_directions hv (hs.nz _ hg) (hs.nz _ mem) (hs.sep _ hg _ mem neq) gv fv
  exact Finset.disjoint_left.mp dis ((mem_rays (normal_ne hv) (hs.nz _ hg) (separates hv gv) _).mpr ⟨rw',tw,gw⟩) hit

theorem boundary_germ_edge {S : Finset Normal} (hs : Simple S) {v : V} (hv : radius v=1)
    (T : Star S v) (s : Normal → Bool) (faceCl : v∈closure (Face S s)) (j : T.dirs)
    (boundary : T.ray j∈closure (sector S v s)) :
    ∃ f∈S, f v=0 ∧ f (T.ray j)=0 ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0,unit (v+t • T.ray j)∈sideEdge S s f := by
  obtain ⟨f,⟨hf,fv,fw⟩,only⟩ := germ_owner hs hv T j
  let w := T.ray j
  have mark := (T.bijection hs hv).1 (Set.mem_univ j)
  obtain ⟨g,gi,z⟩ := Finset.mem_biUnion.mp (show w∈cutRays (incident S v) _ from mark)
  obtain ⟨gm,gv⟩ := Finset.mem_filter.mp gi
  obtain ⟨_,tw,_⟩ := (mem_rays (normal_ne hv) (hs.nz _ gm) (separates hv gv) _).mp z
  have off := ((incident_faces hs hv T s).mp faceCl).1
  refine ⟨f,hf,fv,fw,?_⟩
  filter_upwards [(near_along S v w).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t near tpos
  have tp : 0<t := tpos
  have vn : v+t • w≠0 := by
    intro eq; have q := congrArg (perpendicular v) eq; simp [tw,(self_pos hv).ne'] at q
  refine ⟨⟨normalized_radius vn,fun k hm => (normalized_sign _ vn).mpr ?_⟩,?_⟩
  · obtain ⟨neq,hk⟩ := Finset.mem_erase.mp hm
    by_cases kv : k v=0
    · have strict : k w≠0 := fun kw => neq (only k ⟨hk,kv,kw⟩)
      have weak : 0 ≤ signedForm k (s k) w := by
        apply closure_minimal (fun x hx => (((sector_test S v x s).mp hx).2.2 k hk kv).le)
          (isClosed_le continuous_const (signedForm k (s k)).continuous_of_finiteDimensional) boundary
      have p : 0<signedForm k (s k) w := lt_of_le_of_ne weak (by cases b:s k <;> simp [signedForm,b,strict,Ne.symm strict])
      have zero : signedForm k (s k) v=0 := by cases b:s k <;> simp [signedForm,b,kv]
      simpa [map_add,map_smul,zero] using (mul_pos tp p)
    · exact (off_equal near s hk kv).mpr (off k hk kv)
  · change f ((radius (v+t • w))⁻¹ • (v+t • w))=0; simp [fv,show f w=0 from fw]

/-- One face-labelled boundary step, including the physical outgoing edge. -/
theorem follow_face {S : Finset Normal} (hs : Simple S) {s : Normal → Bool}
    {f : Normal} (hf : f∈S) {x v : V} (hx : x∈sideEdge S s f)
    (cl : v∈closure (sideEdge S s f)) (hv : radius v=1) (marked : v∈vertices S)
    (T : Star S v) :
    ∃ incoming outgoing : T.dirs, T.ray incoming=unit (projection v x) ∧ outgoing≠incoming ∧
    (outgoing=step incoming ∨ outgoing=back incoming) ∧
    T.ray outgoing∈closure (sector S v s) ∧
    (∀ j, j≠incoming → T.ray j∈closure (sector S v s) → j=outgoing) ∧
    ∃ g∈S, g v=0 ∧ g (T.ray outgoing)=0 ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0,unit (v+t • T.ray outgoing)∈sideEdge S s g := by
  obtain ⟨i,ray,_⟩ := incoming_exists hs hf hx cl hv marked T
  obtain ⟨o,⟨diff,end',next⟩,_⟩ := unique_exit hs hf hx cl hv marked T i ray
  obtain ⟨d,de,atEnd⟩ := (edge_turn hs (both_sides (hs.nz _ hf) s hx) hf hx cl hv marked T).2
  have bij := T.bijection hs hv
  have inj : Function.Injective T.ray := fun _ _ => bij.2.1 (Set.mem_univ _) (Set.mem_univ _)
  have pair (j : T.dirs) : T.ray j∈closure (sector S v s) ↔ j=d ∨ j=step d := by
    rw [de,T.adjacent_iff hs hv d (bij.1 (Set.mem_univ j)),inj.eq_iff,inj.eq_iff]
  have ie : i=d ∨ i=step d := by rwa [← ray,inj.eq_iff,inj.eq_iff] at atEnd
  have oe := (pair o).mp end'
  refine ⟨i,o,ray,diff,next,end',fun j ne jc => ?_,?_⟩
  · have je := (pair j).mp jc; grind
  · have eq0 : patch S s 0=Face S s := by ext; simp [patch]
    obtain ⟨fv,weak⟩ := edge_weak cl
    have weakAll (g) (hg : g∈S) : 0 ≤ signedForm g (s g) v := by
      by_cases eq : g=f
      · subst g; cases e:s f <;> simp [signedForm,e,fv]
      · exact weak g hg eq
    have fc := weak_closure hv (show (0:Normal) v=0 by simp) weakAll (eq0 ▸ both_sides (hs.nz _ hf) s hx)
    rw [eq0] at fc
    exact boundary_germ_edge hs hv T s fc o end'

end
end SphereSplit.Tangent
end

/- OrientedTurn -/
section
namespace SphereSplit.Tangent.Star
open ChamberSlice Classical Set GapCycle
noncomputable section
variable {S : Finset Normal} {v : V} (T : Star S v)

/-- A direction strictly inside the wedge is left of its first germ and
right of its last germ, for the outward orientation at v. -/
theorem left_of_start (hs : Simple S) (hv : radius v=1) (d : T.dirs) {z : V}
    (interior : z∈T.wedge d) :
    0<volume v (T.ray d) z ∧ 0<volume v z (T.ray (step d)) := by
  let C := T.chart
  let L := walls S v
  let _ : Nonempty (Idx S v) := ⟨T.anchor⟩
  have norm (x y : V) (nx : x≠0) (ny : y≠0) :
      0<volume v (unit x) (unit y) ↔ 0<volume v x y := by
    rw [unit,unit,volume_smul,mul_pos_iff_of_pos_left (mul_pos (inv_pos.mpr (rad_pos nx)) (inv_pos.mpr (rad_pos ny)))]
  have nz (t : ℝ) : C.line t≠0 := fun e => one_ne_zero ((C.height t).symm.trans (by simp [e]))
  have first (i : C.Slot L) (t : ℝ) (ct : C.cell L i t) :
      0<volume v (C.startRay L (false,i)) (unit (C.line t)) := by
    revert ct; refine Fin.cases ?_ (fun j => ?_) i
    · intro _; change 0<volume v (C.vertex L 0) _
      rw [C.vertex_zero,show -unit C.u=unit (-C.u) by simp [unit,radius],norm _ _ (neg_ne_zero.mpr C.nu) (nz _),pole_compare]
      exact T.positive
    · intro ct; change 0<volume v (C.vertex L j.succ) _
      rw [C.vertex_succ,norm _ _ (nz _) (nz _),raw_compare]
      exact mul_pos (sub_pos.mpr ((C.below_iff L ct j).mpr (by simp))) T.positive
  have last (i : C.Slot L) (t : ℝ) (ct : C.cell L i t) :
      0<volume v (unit (C.line t)) (C.endRay L (false,i)) := by
    revert ct; refine Fin.lastCases ?_ (fun j => ?_) i
    · intro _; simp only [CarrierChart.endRay,CarrierChart.chooseSheet,CarrierChart.right,Fin.lastCases_last,
        Bool.false_eq_true,if_false,CarrierChart.vec,zero_smul,one_smul,zero_add]
      rw [norm _ _ (nz _) C.nu]
      have eq : volume v (C.line t) C.u=volume v C.x C.u := by simp [volume_eval,CarrierChart.line]; ring
      rw [eq]; exact T.positive
    · intro ct; simp only [CarrierChart.endRay,CarrierChart.chooseSheet,CarrierChart.right,Fin.lastCases_castSucc,
        Bool.false_eq_true,if_false,CarrierChart.vec,one_smul]
      change 0<volume v (unit (C.line t)) (unit (C.line (C.root L j)))
      rw [norm _ _ (nz _) (nz _),raw_compare]
      have upper := ct j; simp at upper
      exact mul_pos (sub_pos.mpr upper) T.positive
  have positive (i : C.Slot L) {w : V} (hw : w∈arc L (perpendicular v) (C.label L i)) :
      0<volume v (C.startRay L (false,i)) w ∧ 0<volume v w (C.endRay L (false,i)) := by
    rw [C.whole_gap L T.anchor rfl (normal_ne hv) (fun j => (wall_data hs v j).2.2)
      (fun j => separates hv (wall_data hs v j).2.1)] at hw
    obtain ⟨t,ct,rfl⟩ := hw; exact ⟨first i t ct,last i t ct⟩
  obtain ⟨b,i⟩ := d
  change 0<volume v (C.startRay L (b,i)) z ∧ 0<volume v z (C.startRay L (step (b,i)))
  rw [C.incident L]; cases b
  · exact positive i interior
  · change z∈arc L (perpendicular v) (oppositeWord (C.label L i)) at interior
    have neg := positive i ((arc_neg L (perpendicular v) (C.label L i) (-z)).mp (by simpa using interior))
    have ends := C.antipodal_ends L (false,i)
    change C.startRay L (true,i)=_ ∧ C.endRay L (true,i)=_ at ends
    rw [ends.1,ends.2]
    simpa [volume_eval] using neg

/-- The determinant selects a specific rotation, with no arbitrary choice of exit. -/
theorem turn_rule (hs : Simple S) (hv : radius v=1) (d : T.dirs) {z : V} (hz : z∈T.wedge d)
    (incoming : T.dirs) (touch : incoming=d ∨ incoming=step d) :
    (if 0<volume v (T.ray incoming) z then step incoming else back incoming) =
      (if incoming=d then step d else d) := by
  obtain ⟨left,right⟩ := T.left_of_start hs hv d hz
  rcases touch with rfl|rfl
  · simp [left]
  · have neg : volume v (T.ray (step d)) z<0 := by rw [volume_flip]; exact neg_neg_of_pos right
    simp [neg.not_gt,step_ne,(inverse d).1]

end
end SphereSplit.Tangent.Star
end

/- AcrossEdge -/
section
namespace SphereSplit.Tangent
open ChamberSlice Classical GapCycle Set
noncomputable section
variable {I : Type*} [Fintype I] {f h : Normal} (C : CarrierChart f h) (L : I → Normal)

theorem transverse_volume {y : V} (fy : f y≠0) : volume C.x C.u y≠0 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![C.x,C.u,y]
  have independent : LinearIndependent ℝ M.row := by
    rw [Fintype.linearIndependent_iff]
    intro c rel i; rw [Fin.sum_univ_three] at rel
    change c 0 • C.x + c 1 • C.u + c 2 • y=0 at rel
    have z := congrArg f rel; simp [C.fx,C.fu,fy] at z
    have a := congrArg h rel; simp [z,C.hx,C.hu] at a
    simp [z,a,C.nu] at rel
    fin_cases i <;> assumption
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp independent))

theorem across_endpoints (i : C.Slot L) {t : ℝ} (inside : C.cell L i t) (b : Bool)
    {y : V} (fy : f y≠0) :
    let x := CarrierChart.chooseSheet b (unit (C.line t))
    volume (C.startRay L (b,i)) x y * volume (C.endRay L (b,i)) x y < 0 := by
  let D := volume C.x C.u y
  have nn := transverse_volume C fy
  have calcV (p : ℝ × ℝ) :
      volume (C.vec p) (C.line t) y=(p.2*t-p.1)*D := by
    simp [D,CarrierChart.vec,CarrierChart.line,volume_eval]; ring
  have left (j : C.Slot L) (ct : C.cell L j t) :
      0<(C.left L j).2*t-(C.left L j).1 := by
    revert ct; refine Fin.cases ?_ (fun r => ?_) j
    · simp [CarrierChart.left]
    · intro z; simpa [CarrierChart.left] using (C.below_iff L z r).mpr (by simp)
  have right (j : C.Slot L) (ct : C.cell L j t) :
      (C.right L j).2*t-(C.right L j).1<0 := by
    revert ct; refine Fin.lastCases ?_ (fun r => ?_) j
    · simp [CarrierChart.right]
    · intro z; have lt := z r; simpa [CarrierChart.right] using lt
  have neg : volume (C.vec (C.left L i)) (C.line t) y *
      volume (C.vec (C.right L i)) (C.line t) y < 0 := by
    rw [calcV,calcV]
    have z := mul_neg_of_pos_of_neg (left i inside) (right i inside)
    have nD : D≠0 := nn
    nlinarith [mul_neg_of_neg_of_pos z (sq_pos_of_ne_zero nD)]
  have scale (a z : V) : volume (unit a) (unit z) y=
      ((radius a)⁻¹*(radius z)⁻¹)*volume a z y := by simp [unit,volume_eval]; ring
  have nu (a : V) (ne : volume a (C.line t) y≠0) : 0<(radius a)⁻¹ :=
    inv_pos.mpr (rad_pos (fun z => ne (by simp [z,volume_eval])))
  have pn : 0<(radius (C.line t))⁻¹ := inv_pos.mpr (rad_pos (fun z =>
    one_ne_zero ((C.height t).symm.trans (by simp [z]))))
  have p := mul_pos (mul_pos (nu _ (left_ne_zero_of_mul (ne_of_lt neg))) pn)
    (mul_pos (nu _ (right_ne_zero_of_mul (ne_of_lt neg))) pn)
  have neg' : volume (unit (C.vec (C.left L i))) (unit (C.line t)) y *
      volume (unit (C.vec (C.right L i))) (unit (C.line t)) y < 0 := by
    rw [scale,scale]; nlinarith [mul_neg_of_pos_of_neg p neg]
  have same (a z : V) : volume (-a) (-z) y=volume a z y := by simp [volume_eval]
  cases b <;> simpa [CarrierChart.startRay,CarrierChart.endRay,CarrierChart.chooseSheet,same] using neg'

theorem projection_sign {v x y : V} (nx : projection v x≠0) (ny : projection v y≠0) :
    0<volume v (unit (projection v x)) (unit (projection v y)) ↔ 0<volume v x y := by
  rw [unit,unit,volume_smul,mul_pos_iff_of_pos_left (mul_pos (inv_pos.mpr (rad_pos nx)) (inv_pos.mpr (rad_pos ny)))]
  have cancel (a b : ℝ) : volume v (x-a • v) (y-b • v)=volume v x y := by simp [volume_eval]; ring
  rw [projection,projection,cancel]

/-- The normalized projection of a point of an incident chamber is inside
its tangent wedge; it can be used as the witness in the rotation test. -/
theorem face_direction {S : Finset Normal} (hs : Simple S) {v y : V} (hv : radius v=1)
    (T : Star S v) (s : Normal → Bool) (hy : y∈Face S s) :
    unit (projection v y)∈sector S v s := by
  have p (g : Normal) (hg : g∈S) (gv : g v=0) : 0<signedForm g (s g) (projection v y) := by
    rw [preserves (g:=signedForm g (s g)) (by cases b:s g <;> simp [signedForm,b,gv])]
    exact hy.2 _ hg
  have a := wall_data hs v T.anchor
  have ne : projection v y≠0 := by intro eq; have z := p _ a.1 a.2.1; simp [eq] at z
  exact (sector_test ..).mpr ⟨normalized_radius ne,by simp [unit,projected_tangent hv],
    fun g hg gv => (normalized_sign _ ne).mpr (p g hg gv)⟩

end
end SphereSplit.Tangent
end

/- PhysicalRotation -/
section
namespace SphereSplit.Tangent
open ChamberSlice Classical Set Filter Topology GapCycle
noncomputable section

/-- For an incoming physical edge and a point y inside the specified face,
the determinant chooses the unique outgoing physical boundary germ. -/
theorem physical_rotation {S : Finset Normal} (hs : Simple S) {s : Normal → Bool}
    {f : Normal} (hf : f∈S) {x v y : V} (hx : x∈sideEdge S s f) (hy : y∈Face S s)
    (cl : v∈closure (sideEdge S s f)) (hv : radius v=1) (marked : v∈vertices S)
    (T : Star S v) :
    ∃ incoming : T.dirs, T.ray incoming=unit (projection v x) ∧
    let outgoing := if 0<volume v x y then step incoming else back incoming
    outgoing≠incoming ∧ T.ray outgoing∈closure (sector S v s) ∧
    (∀ j, j≠incoming → T.ray j∈closure (sector S v s) → j=outgoing) ∧
    ∃ g∈S, g v=0 ∧ g (T.ray outgoing)=0 ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0,unit (v+t • T.ray outgoing)∈sideEdge S s g := by
  obtain ⟨i,o,ray,diff,_,boundary,unique,edge⟩ := follow_face hs hf hx cl hv marked T
  obtain ⟨d,de,atEnd⟩ := (edge_turn hs ⟨y,hy⟩ hf hx cl hv marked T).2
  have bij := T.bijection hs hv
  have inj : Function.Injective T.ray := fun _ _ => bij.2.1 (Set.mem_univ _) (Set.mem_univ _)
  have ie : i=d ∨ i=step d := by rwa [← ray,inj.eq_iff,inj.eq_iff] at atEnd
  have oe : o=d ∨ o=step d := by
    rwa [de,T.adjacent_iff hs hv d (bij.1 (Set.mem_univ o)),inj.eq_iff,inj.eq_iff] at boundary
  have sec := face_direction hs hv T s hy
  have ny : projection v y≠0 := by
    intro eq; have r := ((sector_test ..).mp sec).1; simp [eq,unit,radius] at r
  have nx : projection v x≠0 := by
    intro eq
    obtain ⟨g,hg,z⟩ := Finset.mem_biUnion.mp (show T.ray i∈cutRays (incident S v) _ from bij.1 (Set.mem_univ i))
    obtain ⟨gm,gv⟩ := Finset.mem_filter.mp hg
    have r := ((mem_rays (normal_ne hv) (hs.nz _ gm) (separates hv gv) _).mp z).1
    simp [ray,eq,unit,radius] at r
  rw [de] at sec
  have rule := T.turn_rule hs hv d sec i ie
  simp only [ray,projection_sign nx ny] at rule
  have chosen : (if i=d then step d else d)=o := by
    split <;> grind
  refine ⟨i,ray,?_⟩
  dsimp only
  rw [rule,chosen]
  exact ⟨diff,boundary,unique,edge⟩

end
end SphereSplit.Tangent
end

/- RadialPolygon -/
section
namespace SphereSplit.Polygon
open ChamberSlice Set Classical
noncomputable section
variable {I : Type*} [Fintype I] [Nonempty I]

/-- Strict feasibility at a point of height one, and essential signed normals. -/
structure Data (L : V →ₗ[ℝ] (I → ℝ)) where
  essential : L.ker=⊥
  p : V
  inside : ∀ i,0<L p i
  level : height L p=1

variable {L : V →ₗ[ℝ] (I → ℝ)} (P : Data L)
abbrev Dir (L : V →ₗ[ℝ] (I → ℝ)) := (height L).ker
def boundary (L : V →ₗ[ℝ] (I → ℝ)) := {x∈slice L | ∃ i,L x i=0}
def spherical (L : V →ₗ[ℝ] (I → ℝ)) := {x : V | radius x=1 ∧ x∈cone L ∧ ∃ i,L x i=0}
namespace Data
def score (d : Dir L) (i : I) := -(L d.val i)/(L P.p i)
def gauge (d : Dir L) := Finset.univ.sup' Finset.univ_nonempty (P.score d)
def exitPoint (d : Dir L) := P.p+(P.gauge d)⁻¹ • d.val

theorem gauge_property (d : Dir L) :
    (∀ i,P.score d i≤P.gauge d) ∧ ∃ i,P.gauge d=P.score d i := by
  exact ⟨fun i => Finset.le_sup' _ (Finset.mem_univ i),
    by obtain ⟨i,_,e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (P.score d); exact ⟨i,e⟩⟩

theorem gauge_pos {d : Dir L} (nd : d≠0) : 0<P.gauge d := by
  by_contra! neg
  have nn : d.val∈cone L := by
    intro i; have h := ((P.gauge_property d).1 i).trans neg
    change -(L d.val i)/L P.p i≤0 at h
    have := (div_le_iff₀ (P.inside i)).mp h; linarith
  have nz : d.val≠0 := fun e => nd (Subtype.ext e)
  have pos := theta_pos L P.essential nn nz
  have z := d.property
  change height L d.val=0 at z
  rw [height_apply] at z; exact pos.ne' z

theorem exit_boundary {d : Dir L} (nd : d≠0) : P.exitPoint d∈boundary L := by
  have pos := P.gauge_pos nd
  have ev (i) : L (P.exitPoint d) i = L P.p i + (P.gauge d)⁻¹ * L d.val i := by simp [exitPoint]
  have bound (i) := (div_le_iff₀ (P.inside i)).mp ((P.gauge_property d).1 i)
  refine ⟨⟨fun i => ?_,?_⟩,?_⟩
  · rw [ev]; apply nonneg_of_mul_nonneg_right (a:=P.gauge d) _ pos
    rw [mul_add,← mul_assoc,mul_inv_cancel₀ pos.ne',one_mul]; linarith [bound i]
  · change (∑ i,L (P.exitPoint d) i)=1; rw [← height_apply]
    simp [exitPoint,P.level,show height L d.val=0 from d.property]
  · obtain ⟨i,e⟩ := (P.gauge_property d).2
    have b := (eq_div_iff (P.inside i).ne').mp e
    refine ⟨i,?_⟩; rw [ev,← mul_right_inj' pos.ne',mul_zero,mul_add,← mul_assoc,mul_inv_cancel₀ pos.ne',one_mul]
    linarith

theorem hit_parameter {d : Dir L} {t : ℝ} (tp : 0<t) (hit : P.p+t • d.val∈boundary L) :
    P.gauge d=t⁻¹ := by
  obtain ⟨⟨nn,_⟩,i,zi⟩ := hit
  have ev (j) : L (P.p+t • d.val) j=L P.p j+t*L d.val j := by simp
  apply le_antisymm
  · apply Finset.sup'_le; intro j _
    apply (div_le_iff₀ (P.inside j)).mpr
    apply (mul_le_mul_iff_right₀ tp).mp
    rw [← mul_assoc,mul_inv_cancel₀ tp.ne',one_mul]
    have := nn j; rw [ev] at this; linarith
  · apply le_trans _ ((P.gauge_property d).1 i)
    apply (le_div_iff₀ (P.inside i)).mpr
    apply (mul_le_mul_iff_right₀ tp).mp
    rw [← mul_assoc,mul_inv_cancel₀ tp.ne',one_mul]
    rw [ev] at zi; linarith

def delta (x : boundary L) : Dir L :=
  ⟨x.val-P.p,by
    change height L (x.val-P.p)=0
    rw [map_sub,P.level,height_apply]; exact sub_eq_zero.mpr x.property.1.2⟩

theorem delta_ne (x : boundary L) : P.delta x≠0 := by
  intro eq
  have e : x.val=P.p := sub_eq_zero.mp (congrArg Subtype.val eq : x.val-P.p=0)
  obtain ⟨i,z⟩ := x.property.2; rw [e] at z; exact (P.inside i).ne' z

def direction (x : boundary L) : Dir L := ‖P.delta x‖⁻¹ • P.delta x

theorem direction_unit (x : boundary L) : ‖P.direction x‖=1 := by
  have pos := norm_pos_iff.mpr (P.delta_ne x)
  rw [direction,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),inv_mul_cancel₀ pos.ne']

theorem exit_direction (x : boundary L) : P.exitPoint (P.direction x)=x.val := by
  have pos := norm_pos_iff.mpr (P.delta_ne x)
  have e : P.p+‖P.delta x‖ • (P.direction x).val=x.val := by
    change P.p+‖P.delta x‖ • (‖P.delta x‖⁻¹ • (x.val-P.p))=x.val
    rw [smul_smul,mul_inv_cancel₀ pos.ne',one_smul]; abel
  have g := P.hit_parameter pos (e ▸ x.property)
  simpa [exitPoint,g] using e

theorem direction_exit {d : Dir L} (hd : ‖d‖=1) :
    P.direction ⟨P.exitPoint d,P.exit_boundary (by intro e; simp [e] at hd)⟩=d := by
  have nd : d≠0 := by intro e; simp [e] at hd
  have pos := P.gauge_pos nd
  have e : P.delta ⟨P.exitPoint d,P.exit_boundary nd⟩=(P.gauge d)⁻¹ • d :=
    Subtype.ext (by simp [delta,exitPoint])
  simp [direction,e,norm_smul,hd,abs_of_pos pos,smul_smul,pos.ne']

theorem gauge_cont : Continuous P.gauge := by
  unfold gauge
  apply Continuous.finset_sup'_apply
  intro i _; exact ((continuous_apply i |>.comp (L.continuous_of_finiteDimensional.comp continuous_subtype_val)).neg).div_const _

def circle_boundary : Metric.sphere (0 : Dir L) 1 ≃ₜ boundary L where
  toFun d := ⟨P.exitPoint d.val,P.exit_boundary (by intro e; have h := d.property; simp [e] at h)⟩
  invFun x := ⟨P.direction x,by simpa [Metric.mem_sphere] using P.direction_unit x⟩
  left_inv d := Subtype.ext (P.direction_exit (by simpa [Metric.mem_sphere] using d.property))
  right_inv x := Subtype.ext (P.exit_direction x)
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_const.add
    have c : Continuous (fun d : Metric.sphere (0 : Dir L) 1 => (P.gauge d.val)⁻¹) :=
      (P.gauge_cont.comp continuous_subtype_val).inv₀ (fun d => (P.gauge_pos (by intro eq; have h := d.property; simp [eq] at h)).ne')
    exact c.smul (continuous_subtype_val.comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    have cd : Continuous P.delta := (continuous_subtype_val.sub continuous_const).subtype_mk _
    exact (cd.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (P.delta_ne x))).smul cd

theorem boundary_connected (P : Data L) : IsConnected (boundary L) := by
  have nz : height L≠0 := by intro e; have p := P.level; simp [e] at p
  have rank := Module.Dual.finrank_ker_add_one_of_ne_zero (f:=height L) nz
  have three : Module.finrank ℝ V=3 := by simp [V]
  have con := isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by change 1<Module.finrank ℝ (height L).ker; omega)) (0:Dir L) (by norm_num : (0:ℝ)≤1)
  let _ : ConnectedSpace (Metric.sphere (0:Dir L) 1) := isConnected_iff_connectedSpace.mp con
  exact isConnected_iff_connectedSpace.mpr (P.circle_boundary.surjective.connectedSpace P.circle_boundary.continuous)

end Data
end
end SphereSplit.Polygon
end

/- ChamberPolygon -/
section
namespace SphereSplit.Polygon
open ChamberSlice Tangent Classical Set
noncomputable section

def essential (S : Finset Normal) := ∀ x : V,(∀ f∈S,f x=0) → x=0
def coords (S : Finset Normal) (s : Normal → Bool) := signed (fun f : S => f.val) (fun f => s f.val)
def rim (S : Finset Normal) (s : Normal → Bool) := closure (Face S s) \ Face S s

theorem coords_essential {S : Finset Normal} (span : essential S) (s : Normal → Bool) :
    (coords S s).ker=⊥ := by
  apply le_antisymm _ bot_le; intro x e; change x=0; apply span; intro f hf
  have z := congrFun (show coords S s x=0 from e) (⟨f,hf⟩ : S)
  change signedForm f (s f) x=0 at z; cases b:s f <;> simpa [signedForm,b] using z

theorem closed_face {S : Finset Normal} {s : Normal → Bool} (realized : (Face S s).Nonempty) {x : V} :
    x∈closure (Face S s) ↔ radius x=1 ∧ ∀ f∈S,0 ≤ signedForm f (s f) x := by
  constructor
  · intro h
    have cr : Continuous radius := continuous_norm.comp (PiLp.continuous_toLp 2 _)
    refine ⟨closure_minimal (fun z hz => hz.1) (isClosed_eq cr continuous_const) h,?_⟩
    intro f hf; exact closure_minimal (fun z hz => (hz.2 f hf).le)
      (isClosed_le continuous_const (signedForm f (s f)).continuous_of_finiteDimensional) h
  · rintro ⟨r,w⟩
    have eq : patch S s 0=Face S s := by ext; simp [patch]
    exact eq ▸ weak_closure r (show (0:Normal) x=0 by simp) w (eq ▸ realized)

theorem rim_eq {S : Finset Normal} {s : Normal → Bool} (realized : (Face S s).Nonempty) :
    rim S s=spherical (coords S s) := by
  ext x
  change (x∈closure (Face S s) ∧ ¬(radius x=1 ∧ ∀ f∈S,0<signedForm f (s f) x)) ↔
    radius x=1 ∧ (∀ f : S,0 ≤ signedForm f.val (s f.val) x) ∧ ∃ f : S,signedForm f.val (s f.val) x=0
  rw [closed_face realized]; constructor
  · rintro ⟨⟨r,w⟩,no⟩
    obtain ⟨f,hf,bad⟩ := not_forall.mp (fun all => no ⟨r,all⟩) |>.imp (fun f h => by simpa using h)
    exact ⟨r,fun f => w _ f.property,⟨f,hf⟩,le_antisymm bad (w f hf)⟩
  · rintro ⟨r,w,f,z⟩
    exact ⟨⟨r,fun g hg => w ⟨g,hg⟩⟩,fun p => (p.2 f f.property).ne' z⟩

variable {I : Type*} [Fintype I] {L : V →ₗ[ℝ] (I → ℝ)}

theorem radial_slice (ker : L.ker=⊥) :
    unit '' boundary L=spherical L := by
  ext w; constructor
  · rintro ⟨x,⟨hx,i,z⟩,rfl⟩
    have ne : x≠0 := by intro e; have t := hx.2; simp [e] at t
    have p := inv_pos.mpr (rad_pos ne)
    exact ⟨normalized_radius ne,fun j => by simpa [unit] using mul_nonneg p.le (hx.1 j),i,by simp [unit,z]⟩
  · rintro ⟨r,wk,i,z⟩
    have ne : w≠0 := by intro e; simp [e,radius] at r
    obtain ⟨a,⟨pos,mem⟩,_⟩ := normalize L ker wk ne
    exact ⟨a • w,⟨mem,i,by simp [z]⟩,by rw [CarrierChart.unit_scale pos]; simp [unit,r]⟩

theorem radial_injective : Set.InjOn unit (slice L) := by
  intro x hx y hy eq
  have ex := congrArg (height L) eq
  have xh : height L x=1 := (height_apply L x).trans hx.2
  have yh : height L y=1 := (height_apply L y).trans hy.2
  simp [unit,xh,yh] at ex
  have ne : y≠0 := fun e => one_ne_zero (yh.symm.trans (by simp [e]))
  change (radius x)⁻¹ • x=(radius y)⁻¹ • y at eq
  rw [ex] at eq; exact smul_right_injective _ (inv_ne_zero (rad_pos ne).ne') eq

theorem data_exists {S : Finset Normal} (span : essential S) {s : Normal → Bool}
    (realized : (Face S s).Nonempty) : Nonempty (Data (coords S s)) := by
  obtain ⟨v,rv,pos⟩ := realized
  let L := coords S s
  have nz : v≠0 := by intro e; simp [e,radius] at rv
  obtain ⟨a,⟨ap,mem⟩,_⟩ := normalize L (coords_essential span s) (fun i => (pos _ i.property).le) nz
  exact ⟨⟨coords_essential span s,a • v,fun i => by rw [map_smul]; exact mul_pos ap (pos _ i.property),
    (height_apply L _).trans mem.2⟩⟩

theorem rim_connected {S : Finset Normal} (span : essential S) {s : Normal → Bool}
    (realized : (Face S s).Nonempty) : IsConnected (rim S s) := by
  have sn : S.Nonempty := by
    by_contra! e
    have z := span (fun _ => 1) (by simp [e])
    exact one_ne_zero (congrFun z 0)
  let _ : Nonempty S := sn.to_subtype
  obtain ⟨P⟩ := data_exists span realized
  rw [rim_eq realized,← radial_slice (coords_essential span s)]
  apply P.boundary_connected.image
  have cr : Continuous radius := continuous_norm.comp (PiLp.continuous_toLp 2 _)
  exact (cr.continuousOn.inv₀ (fun x hx => (rad_pos (by
    intro e; have t := hx.1.2; simp [e] at t)).ne')).smul continuous_id.continuousOn

end
end SphereSplit.Polygon
end

/- SideEnds -/
section
namespace SphereSplit.Polygon
open ChamberSlice Tangent GapCycle Classical Set Finset
noncomputable section

theorem carrier_marks {S : Finset Normal} (hs : Simple S) {f : Normal} (hf : f∈S) (x : V) :
    x∈cutRays (S.erase f) f ↔ x∈vertices S ∧ f x=0 := by
  constructor
  · rintro m; obtain ⟨g,hg,z⟩ := Finset.mem_biUnion.mp m
    obtain ⟨ne,gm⟩ := Finset.mem_erase.mp hg
    exact ⟨mem_vertices.mpr ⟨f,hf,g,gm,ne,z⟩,((mem_rays (hs.nz _ hf) (hs.nz _ gm) (hs.sep _ hf _ gm ne.symm) x).mp z).2.1⟩
  · rintro ⟨m,fx⟩
    obtain ⟨g,hg,k,hk,ne,z⟩ := mem_vertices.mp m
    obtain ⟨r,gx,kx⟩ := (mem_rays (hs.nz _ hg) (hs.nz _ hk) (hs.sep _ hg _ hk ne.symm) x).mp z
    have other : ∃ l∈S,l≠f ∧ l x=0 := by by_cases e:g=f; exact ⟨k,hk,e ▸ ne,kx⟩; exact ⟨g,hg,e,gx⟩
    obtain ⟨l,hl,lf,lx⟩ := other
    exact Finset.mem_biUnion.mpr ⟨l,Finset.mem_erase.mpr ⟨lf,hl⟩,
      (mem_rays (hs.nz _ hf) (hs.nz _ hl) (hs.sep _ hf _ hl lf.symm) x).mpr ⟨r,fx,lx⟩⟩

theorem side_pair {S : Finset Normal} (hs : Simple S) (span : essential S) (many : 2≤S.card)
    {s : Normal → Bool} {f : Normal} (hf : f∈S) (openSide : (sideEdge S s f).Nonempty) :
    ∃ a b : V,a≠b ∧ {x | x∈vertices S ∧ x∈closure (sideEdge S s f)}={a,b} := by
  obtain ⟨A⟩ := Atlas.exists_atlas hs hf many
  let L := wallList (S.erase f)
  let C := A.chart
  let c := fun i => s (L i)
  let _ : Nonempty (Fin (S.erase f).card) := ⟨A.anchor⟩
  have atI (i) := (((S.erase f).equivFin).symm i).property
  have nz (i) := hs.nz _ (Finset.mem_erase.mp (atI i)).2
  have sep (i) := hs.sep _ hf _ (Finset.mem_erase.mp (atI i)).2 (Finset.mem_erase.mp (atI i)).1.symm
  have count : (C.roots L).Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr; intro empty
    have all := (C.pencil_iff L).mp empty
    apply C.nu; apply span; intro g hg; by_cases eq : g=f
    · rw [eq]; exact C.fu
    · have mem := Finset.mem_erase.mpr ⟨eq,hg⟩
      simpa [L,wallList] using all ((S.erase f).equivFin ⟨g,mem⟩)
  have bridge : sideEdge S s f=arc L f c := physical_edge S s f
  have marksEq : marks L f=cutRays (S.erase f) f := by rw [marks_image,image_walls]
  have mr (x : V) : x∈marks L f ↔ x∈vertices S ∧ f x=0 := marksEq ▸ carrier_marks hs hf x
  have goalEq : {x | x∈vertices S ∧ x∈closure (sideEdge S s f)}={x | x∈marks L f ∧ x∈closure (arc L f c)} := by
    ext x; simp only [mem_setOf_eq,mr,← bridge]
    exact ⟨fun z => ⟨⟨z.1,(edge_weak z.2).1⟩,z.2⟩,fun z => ⟨z.1.1,z.2⟩⟩
  rw [goalEq]
  have hit : c∈crossed L f := by simpa [crossed,arc] using (bridge ▸ openSide : (arc L f c).Nonempty)
  have pos (i : C.Slot L) :
      ∃ a b : V,a≠b ∧ {x | x∈marks L f ∧ x∈closure (arc L f (C.label L i))}={a,b} := by
    let d : Lift (C.roots L).card := (false,i)
    have m (e : Lift (C.roots L).card) : C.startRay L e∈marks L f := by
      rw [C.vertex_enumeration L A.anchor rfl (hs.nz _ hf) nz sep,C.sheet_vertex]
      cases e.1 <;> exact ⟨e.2,by simp [CarrierChart.chooseSheet]⟩
    have ends := C.endpoints_in_closure L A.anchor rfl (hs.nz _ hf) nz sep i
    refine ⟨C.startRay L d,C.endRay L d,(C.proper_ends L count d).1.symm,?_⟩
    ext x; simp only [mem_setOf_eq,Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx,cl⟩; exact C.marked_boundary L A.anchor rfl (hs.nz _ hf) nz sep i hx cl
    · rintro (rfl|rfl)
      · exact ⟨m d,ends.1⟩
      · exact ⟨C.incident L d ▸ m (step d),ends.2⟩
  have labels := C.slot_labels L A.anchor rfl (hs.nz _ hf) nz sep
  by_cases plus : c A.anchor=true
  · obtain ⟨i,eq⟩ := (labels c).mpr ⟨hit,plus⟩; rw [← eq]; exact pos i
  · have plus' : oppositeWord c A.anchor=true := by simp [oppositeWord,plus]
    obtain ⟨i,eq⟩ := (labels _).mpr ⟨(crossed_opposite ..).mpr hit,plus'⟩
    obtain ⟨a,b,ne,ends⟩ := pos i
    have opp : oppositeWord (C.label L i)=c := by rw [eq,opposite_twice]
    refine ⟨-a,-b,(fun e => ne (neg_inj.mp e)),?_⟩
    ext x; change (x∈marks L f ∧ x∈closure (arc L f c)) ↔ _
    rw [← opp,Star.neg_arc_closure]
    have neg : x∈marks L f ↔ -x∈marks L f := by
      simp [mem_marks L f (hs.nz _ hf) nz sep,radius]
    rw [neg]; change -x∈{y | y∈marks L f ∧ y∈closure (arc L f (C.label L i))} ↔ _
    rw [ends]; simp [neg_eq_iff_eq_neg]

end
end SphereSplit.Polygon
end

/- CornerSides -/
section
namespace SphereSplit.Polygon
open ChamberSlice Tangent Classical Set Filter Topology GapCycle
noncomputable section

def sides (S : Finset Normal) (s : Normal → Bool) := S.filter (fun f => (sideEdge S s f).Nonempty)
def corners (S : Finset Normal) (s : Normal → Bool) := (vertices S).filter (fun v => v∈closure (Face S s))

theorem side_in_rim {S : Finset Normal} {s : Normal → Bool} (realized : (Face S s).Nonempty)
    {f : Normal} (hf : f∈S) : closure (sideEdge S s f) ⊆ rim S s := by
  intro x cl
  obtain ⟨fx,other⟩ := edge_weak cl
  have r : radius x=1 := closure_minimal (fun _ h => h.1.1)
    (isClosed_eq (continuous_norm.comp (PiLp.continuous_toLp 2 _)) continuous_const) cl
  have z : signedForm f (s f) x=0 := by cases e:s f <;> simp [signedForm,e,fx]
  refine ⟨(closed_face realized).mpr ⟨r,fun g hg => ?_⟩,fun p => (p.2 f hf).ne' z⟩
  by_cases eq:g=f
  · subst g; exact z.ge
  · exact other g hg eq

theorem germ_closure {S : Finset Normal} (hs : Simple S) {v : V} (hv : radius v=1)
    (T : Star S v) {s : Normal → Bool} (faceCl : v∈closure (Face S s)) {j : T.dirs}
    (bound : T.ray j∈closure (sector S v s)) :
    ∃ f∈sides S s,f v=0 ∧ f (T.ray j)=0 ∧ v∈closure (sideEdge S s f) := by
  obtain ⟨f,hf,fv,fw,ev⟩ := boundary_germ_edge hs hv T s faceCl j bound
  have cr : Continuous radius := continuous_norm.comp (PiLp.continuous_toLp 2 _)
  have cu : ContinuousAt unit v := (cr.continuousAt.inv₀ (by rw [hv]; norm_num)).smul continuousAt_id
  have path : Tendsto (fun t : ℝ => v+t • T.ray j) (𝓝[>] 0) (𝓝 v) := by
    have c : Continuous (fun t : ℝ => v+t • T.ray j) := by fun_prop
    simpa using (c.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨t,ht⟩ := ev.exists
  exact ⟨f,Finset.mem_filter.mpr ⟨hf,_,ht⟩,fv,fw,by simpa [unit,hv] using mem_closure_of_tendsto (cu.tendsto.comp path) ev⟩

theorem corner_pair {S : Finset Normal} (hs : Simple S) {s : Normal → Bool}
    (realized : (Face S s).Nonempty) {v : V} (corner : v∈corners S s) :
    ∃ p q : Normal,p≠q ∧ {f | f∈sides S s ∧ v∈closure (sideEdge S s f)}={p,q} := by
  obtain ⟨mark,faceCl⟩ := Finset.mem_filter.mp corner
  have hv := ((closed_face realized).mp faceCl).1
  obtain ⟨T⟩ := exists_star hs hv mark
  obtain ⟨d,de⟩ := T.sector_index hs hv ((incident_faces hs hv T s).mp faceCl).2
  have bij := T.bijection hs hv
  have inj : Function.Injective T.ray := fun _ _ => bij.2.1 (Set.mem_univ _) (Set.mem_univ _)
  have which (j : T.dirs) : T.ray j∈closure (sector S v s) ↔ j=d ∨ j=step d := by
    rw [de,T.adjacent_iff hs hv d (bij.1 (Set.mem_univ j)),inj.eq_iff,inj.eq_iff]
  obtain ⟨p,hp,pv,pr,pc⟩ := germ_closure hs hv T faceCl ((which d).mpr (Or.inl rfl))
  obtain ⟨q,hq,qv,qr,qc⟩ := germ_closure hs hv T faceCl ((which (step d)).mpr (Or.inr rfl))
  have rayData (j : T.dirs) : radius (T.ray j)=1 ∧ perpendicular v (T.ray j)=0 := by
    obtain ⟨g,hg,hit⟩ := Finset.mem_biUnion.mp (show T.ray j∈cutRays (incident S v) _ from bij.1 (Set.mem_univ j))
    obtain ⟨gm,gv⟩ := Finset.mem_filter.mp hg
    have z := (mem_rays (normal_ne hv) (hs.nz _ gm) (separates hv gv) _).mp hit
    exact ⟨z.1,z.2.1⟩
  have ne : p≠q := by
    intro eq; subst q
    have z := pair_antipodes (normal_ne hv) (hs.nz _ (Finset.mem_filter.mp hp).1) (separates hv pv)
      (v:=T.ray d) (w:=T.ray (step d)) ⟨(rayData d).1,(rayData d).2,pr⟩
      ⟨(rayData _).1,(rayData _).2,qr⟩
    obtain ⟨a,ha,b,hb,ab,meet⟩ := mem_vertices.mp mark
    obtain ⟨_,av,bv⟩ := (mem_rays (hs.nz _ ha) (hs.nz _ hb) (hs.sep _ ha _ hb ab.symm) v).mp meet
    have k : 1<(incident S v).card := Finset.one_lt_card.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,av⟩,b,Finset.mem_filter.mpr ⟨hb,bv⟩,ab.symm⟩
    have size := (T.count_and_opposite hs hv d).1
    simp only [Star.dirs, Lift,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at size
    rcases z with z|z
    · exact step_ne d (inj z)
    · have zz : step d=antipode d := inj (z.trans (T.chart.antipodal_ends _ d).1.symm)
      obtain ⟨sheet,i⟩ := d
      have nz : 0<(T.chart.roots (walls S v)).card := by omega
      revert zz; refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [step,antipode,Fin.ext_iff]; omega
      · simp [step,antipode]
  refine ⟨p,q,ne,?_⟩
  ext f; simp only [Set.mem_ofPred_eq,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨hf,cl⟩
    obtain ⟨fm,x,hx⟩ := Finset.mem_filter.mp hf
    obtain ⟨i,ray,_⟩ := incoming_exists hs fm hx cl hv mark T
    obtain ⟨dd,hd,atEnd⟩ := (edge_turn hs realized fm hx cl hv mark T).2
    have ie : T.ray i∈closure (sector S v s) := by
      rw [hd,T.adjacent_iff hs hv dd (bij.1 (Set.mem_univ i)),ray]; exact atEnd
    have fv := (edge_weak cl).1
    have fw : f (T.ray i)=0 := by rw [ray]; simp [unit,preserves fv,hx.2]
    have uniq := germ_owner hs hv T i
    rcases (which i).mp ie with rfl|e
    · exact Or.inl (uniq.unique ⟨fm,fv,fw⟩ ⟨(Finset.mem_filter.mp hp).1,pv,pr⟩)
    · subst i; exact Or.inr (uniq.unique ⟨fm,fv,fw⟩ ⟨(Finset.mem_filter.mp hq).1,qv,qr⟩)
  · rintro (rfl|rfl); exact ⟨hp,pc⟩; exact ⟨hq,qc⟩

theorem rim_cover {S : Finset Normal} (hs : Simple S) {s : Normal → Bool}
    (realized : (Face S s).Nonempty) {v : V} (bv : v∈rim S s) :
    ∃ f∈sides S s,v∈closure (sideEdge S s f) := by
  by_cases marked : v∈vertices S
  · obtain ⟨p,q,_,eq⟩ := corner_pair hs realized (Finset.mem_filter.mpr ⟨marked,bv.1⟩)
    have m : p∈{f | f∈sides S s ∧ v∈closure (sideEdge S s f)} := by rw [eq]; simp
    exact ⟨p,m.1,m.2⟩
  obtain ⟨r,weak⟩ := (closed_face realized).mp bv.1
  have active : ∃ f∈S,f v=0 := by
    by_contra! no
    apply bv.2
    exact ⟨r,fun f hf => lt_of_le_of_ne (weak f hf) (by cases b:s f <;> simp [signedForm,b,(no f hf),Ne.symm (no f hf)])⟩
  obtain ⟨f,hf,fv⟩ := active
  have edge : v∈sideEdge S s f := by
    refine ⟨⟨r,fun g gm => ?_⟩,fv⟩
    obtain ⟨ne,hg⟩ := Finset.mem_erase.mp gm
    have gv : g v≠0 := fun z => marked (mem_vertices.mpr ⟨f,hf,g,hg,ne,
      (mem_rays (hs.nz _ hf) (hs.nz _ hg) (hs.sep _ hf _ hg ne.symm) v).mpr ⟨r,fv,z⟩⟩)
    exact lt_of_le_of_ne (weak g hg) (by cases b:s g <;> simp [signedForm,b,gv,Ne.symm gv])
  exact ⟨f,Finset.mem_filter.mpr ⟨hf,v,edge⟩,subset_closure edge⟩

end
end SphereSplit.Polygon
end

/- IncidenceCycle -/
section
namespace SphereSplit.Polygon
open ChamberSlice Tangent Classical Set SimpleGraph
noncomputable section

abbrev Node (S : Finset Normal) (s : Normal → Bool) := (sides S s) ⊕ (corners S s)
def relation {S : Finset Normal} {s : Normal → Bool} : Node S s → Node S s → Prop
  | .inl f,.inr v => v.val∈closure (sideEdge S s f.val)
  | .inr v,.inl f => v.val∈closure (sideEdge S s f.val)
  | _,_ => False

def graph (S : Finset Normal) (s : Normal → Bool) : SimpleGraph (Node S s) where
  Adj := relation
  symm := ⟨fun a b => by cases a <;> cases b <;> exact id⟩
  loopless := ⟨fun a => by cases a <;> exact id⟩

def piece {S : Finset Normal} {s : Normal → Bool} : Node S s → Set V
  | .inl f => closure (sideEdge S s f.val)
  | .inr v => {v.val}

theorem piece_data {S : Finset Normal} {s : Normal → Bool} (realized : (Face S s).Nonempty)
    (i : Node S s) : IsClosed (piece i) ∧ (piece i).Nonempty ∧ piece i⊆rim S s := by
  cases i with
  | inl f => obtain ⟨mem,hit⟩ := Finset.mem_filter.mp f.property
             exact ⟨isClosed_closure,hit.mono subset_closure,side_in_rim realized mem⟩
  | inr v =>
    obtain ⟨marked,cl⟩ := Finset.mem_filter.mp v.property
    obtain ⟨f,hf,g,hg,ne,m⟩ := mem_vertices.mp marked
    have fv : f v.val=0 := by
      by_contra z
      have : pairSet f g ⊆ {x | f x=0} := fun x hx => hx.2.1
      by_cases finite : (pairSet f g).Finite
      · have hit : v.val∈pairSet f g := by simpa [rays,finitePoints,finite] using m
        exact z (this hit)
      · simp [rays,finitePoints,finite] at m
    refine ⟨isClosed_singleton,singleton_nonempty _,singleton_subset_iff.mpr ⟨cl,?_⟩⟩
    intro p; have z := p.2 f hf; cases b:s f <;> simp [signedForm,b,fv] at z

theorem overlap {S : Finset Normal} (hs : Simple S) {s : Normal → Bool}
    (realized : (Face S s).Nonempty) (a b : Node S s) {x : V} (ha : x∈piece a) (hb : x∈piece b) :
    (graph S s).Reachable a b := by
  cases a with
  | inr v =>
    change x=v.val at ha; subst x
    cases b with
    | inl g => exact (show (graph S s).Adj (.inr v) (.inl g) from hb).reachable
    | inr u => have e : v=u := Subtype.ext (show v.val=u.val from hb); subst u; rfl
  | inl f =>
    cases b with
    | inr v =>
      change x=v.val at hb; subst x; exact (show (graph S s).Adj (.inl f) (.inr v) from ha).reachable
    | inl g =>
      by_cases eq:f=g
      · subst g; rfl
      obtain ⟨hf,_⟩ := Finset.mem_filter.mp f.property
      obtain ⟨hg,_⟩ := Finset.mem_filter.mp g.property
      have ne : f.val≠g.val := fun e => eq (Subtype.ext e)
      have rim' := side_in_rim realized hf ha
      have rx := ((closed_face realized).mp rim'.1).1
      have mark := mem_vertices.mpr ⟨f.val,hf,g.val,hg,ne.symm,
        (mem_rays (hs.nz _ hf) (hs.nz _ hg) (hs.sep _ hf _ hg ne) x).mpr
          ⟨rx,(edge_weak ha).1,(edge_weak hb).1⟩⟩
      let v : corners S s := ⟨x,Finset.mem_filter.mpr ⟨mark,rim'.1⟩⟩
      exact (show (graph S s).Adj (.inl f) (.inr v) from ha).reachable.trans
        (show (graph S s).Adj (.inr v) (.inl g) from hb).reachable

theorem reachable {S : Finset Normal} (hs : Simple S) (span : essential S) {s : Normal → Bool}
    (realized : (Face S s).Nonempty) (a b : Node S s) : (graph S s).Reachable a b := by
  classical
  let R := fun n => (graph S s).Reachable a n
  let U := ⋃ n ∈ Finset.univ.filter R, piece n
  let W := ⋃ n ∈ Finset.univ.filter (fun i => ¬R i), piece n
  have test (P : Node S s → Prop) [DecidablePred P] (x : V) :
      x∈⋃ n ∈ Finset.univ.filter P,piece n ↔ ∃ n,P n ∧ x∈piece n := by simp
  have closed (P : Node S s → Prop) [DecidablePred P] : IsClosed (⋃ n ∈ Finset.univ.filter P,piece n) :=
    (Finset.univ.filter P).finite_toSet.isClosed_biUnion (fun n _ => (piece_data realized n).1)
  have cover : rim S s⊆U∪W := by
    intro x hx; obtain ⟨f,hf,cl⟩ := rim_cover hs realized hx
    let n : Node S s := .inl ⟨f,hf⟩
    by_cases r : R n
    · exact Or.inl ((test _ _).mpr ⟨n,r,cl⟩)
    · exact Or.inr ((test _ _).mpr ⟨n,r,cl⟩)
  have dis : rim S s ∩ (U∩W)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨_,u,w⟩
    obtain ⟨i,ri,xi⟩ := (test _ _).mp u
    obtain ⟨j,rj,xj⟩ := (test _ _).mp w
    exact rj (ri.trans (overlap hs realized i j xi xj))
  obtain ⟨x,hx⟩ := (piece_data realized a).2.1
  obtain ⟨y,hy⟩ := (piece_data realized b).2.1
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp (rim_connected span realized).2 U W (closed _) (closed _) cover dis with all|all
  · obtain ⟨i,ri,yi⟩ := (test _ _).mp (all ((piece_data realized b).2.2 hy))
    exact ri.trans (overlap hs realized i b yi hy)
  · obtain ⟨j,no,xj⟩ := (test _ _).mp (all ((piece_data realized a).2.2 hx))
    exact False.elim (no (overlap hs realized a j hx xj))

private theorem lift_pair {α : Type*} (A : Finset α) (P : α → Prop) {x y : α} (ne : x≠y)
    (pair : {z | z∈A ∧ P z}={x,y}) :
    ∃ a b : A,a≠b ∧ ∀ z : A,P z.val ↔ z=a ∨ z=b := by
  have eq (z) : z∈A ∧ P z ↔ z=x ∨ z=y := Set.ext_iff.mp pair z
  let a : A := ⟨x,((eq x).mpr (Or.inl rfl)).1⟩
  let b : A := ⟨y,((eq y).mpr (Or.inr rfl)).1⟩
  exact ⟨a,b,fun e => ne (congrArg Subtype.val e),fun z => by
    simpa [a,b,Subtype.ext_iff,z.property] using eq z.val⟩

theorem two_neighbors {S : Finset Normal} (hs : Simple S) (span : essential S) (many : 2≤S.card)
    {s : Normal → Bool} (realized : (Face S s).Nonempty) (i : Node S s) :
    ∃ a b : Node S s,a≠b ∧ (graph S s).neighborSet i={a,b} := by
  cases i with
  | inl f =>
    obtain ⟨hf,hit⟩ := Finset.mem_filter.mp f.property
    obtain ⟨x,y,ne,pa⟩ := side_pair hs span many hf hit
    have eq : {z | z∈corners S s ∧ z∈closure (sideEdge S s f.val)}={x,y} := by
      rw [← pa]; ext z; simp only [corners,Finset.mem_filter,Set.mem_ofPred_eq]; constructor
      · exact fun h => ⟨h.1.1,h.2⟩
      · exact fun h => ⟨⟨h.1,(side_in_rim realized hf h.2).1⟩,h.2⟩
    obtain ⟨a,b,ab,inc⟩ := lift_pair _ _ ne eq
    refine ⟨.inr a,.inr b,fun h => ab (Sum.inr.inj h),?_⟩
    ext n; cases n with
    | inl e => simp [graph,relation,SimpleGraph.neighborSet]
    | inr v => simpa [graph,relation,SimpleGraph.neighborSet] using inc v
  | inr v =>
    obtain ⟨x,y,ne,eq⟩ := corner_pair hs realized v.property
    obtain ⟨a,b,ab,inc⟩ := lift_pair _ _ ne eq
    refine ⟨.inl a,.inl b,fun h => ab (Sum.inl.inj h),?_⟩
    ext n; cases n with
    | inr z => simp [graph,relation,SimpleGraph.neighborSet]
    | inl f => simpa [graph,relation,SimpleGraph.neighborSet] using inc f

theorem one_cycle {S : Finset Normal} (hs : Simple S) (span : essential S) (many : 2≤S.card)
    {s : Normal → Bool} (realized : (Face S s).Nonempty) :
    ∃ (a : Node S s) (walk : (graph S s).Walk a a),
      walk.IsCycle ∧ walk.toSubgraph.verts=Set.univ := by
  classical
  obtain ⟨x,hx⟩ := (rim_connected span realized).1
  obtain ⟨f,hf,_⟩ := rim_cover hs realized hx
  let a : Node S s := .inl ⟨f,hf⟩
  have cyc : (graph S s).IsCycles := by
    intro i _; obtain ⟨u,v,ne,eq⟩ := two_neighbors hs span many realized i; rw [eq]; simp [ne]
  obtain ⟨u,v,_,eq⟩ := two_neighbors hs span many realized a
  let c := (graph S s).connectedComponentMk a
  have ca : a∈c.supp := rfl
  obtain ⟨w,hw,all⟩ := cyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp ca (by rw [eq]; exact ⟨u,Or.inl rfl⟩)
  refine ⟨a,w,hw,all.trans (Set.eq_univ_iff_forall.mpr (fun n => ?_))⟩
  exact Quot.sound (reachable hs span realized n a)

end
end SphereSplit.Polygon
end

/- PhysicalCircuit -/
section
namespace SphereSplit.Polygon
open ChamberSlice Tangent Classical Set SimpleGraph GapCycle
noncomputable section

def advance {n : ℕ} (i : Fin n) : Fin n :=
  if h:i.val+1<n then ⟨i.val+1,h⟩ else ⟨0,by omega⟩

theorem no_return {n : ℕ} (len : 3≤n) (i : Fin n) : advance (advance i)≠i := by
  intro eq; have e := congrArg Fin.val eq
  have val {j : Fin n} : (advance j).val = if j.val+1<n then j.val+1 else 0 := by
    by_cases h : j.val+1<n <;> simp [advance,h]
  change (advance (advance i)).val=i.val at e
  simp only [val] at e
  split at e <;> (try split at *) <;> omega

/-- An enumeration of the actual incidence graph with cyclic adjacency. -/
structure Circuit (S : Finset Normal) (s : Normal → Bool) where
  n : ℕ
  len : 3≤n
  order : Fin n ≃ Node S s
  adj (i : Fin n) : (graph S s).Adj (order i) (order (advance i))

theorem circuit_exists {S : Finset Normal} (hs : Simple S) (span : essential S) (many : 2≤S.card)
    {s : Normal → Bool} (realized : (Face S s).Nonempty) : Nonempty (Circuit S s) := by
  classical
  obtain ⟨a,w,cycle,full⟩ := one_cycle hs span many realized
  have len := cycle.three_le_length
  let enumerate := fun i : Fin w.length => w.getVert i.val
  have inj : Function.Injective enumerate := fun i j eq => Fin.ext
    (cycle.getVert_injOn' (show i.val≤w.length-1 by omega) (show j.val≤w.length-1 by omega) eq)
  have surj : Function.Surjective enumerate := by
    intro b
    have support : b∈w.support := w.mem_verts_toSubgraph.mp (full ▸ Set.mem_univ b)
    obtain ⟨k,eq,le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp support
    rcases le.eq_or_lt with h|h
    · subst k; exact ⟨⟨0,by omega⟩,by simpa [enumerate] using eq⟩
    · exact ⟨⟨k,h⟩,eq⟩
  refine ⟨⟨w.length,len,Equiv.ofBijective enumerate ⟨inj,surj⟩,fun i => ?_⟩⟩
  change (graph S s).Adj (w.getVert i.val) (w.getVert (advance i).val)
  have hadj :=  w.adj_getVert_succ i.isLt
  by_cases h : i.val+1<w.length
  · simpa [advance,h] using hadj
  · have eq : i.val+1=w.length := by omega
    simpa [advance,h,eq] using hadj

theorem sector_ray {S : Finset Normal} (hs : Simple S) {s : Normal → Bool} {v x : V}
    (T : Star S v) (hv : radius v=1) (marked : v∈vertices S) {g : Normal} (hg : g∈S)
    (hx : x∈sideEdge S s g) (cl : v∈closure (sideEdge S s g)) :
    ∃ j : T.dirs, T.ray j=unit (projection v x) ∧ T.ray j∈closure (sector S v s) ∧ g (T.ray j)=0 := by
  obtain ⟨j,ray,_⟩ := incoming_exists hs hg hx cl hv marked T
  obtain ⟨d,de,ends⟩ := (edge_turn hs (both_sides (hs.nz _ hg) s hx) hg hx cl hv marked T).2
  refine ⟨j,ray,?_,?_⟩
  · rw [de,T.adjacent_iff hs hv d ((T.bijection hs hv).1 (Set.mem_univ j)),ray]; exact ends
  · have gv := (edge_weak cl).1; rw [ray]; simp [unit,preserves gv,hx.2]

/-- The circuit's next physical side has precisely the germ selected by the
determinant rule; the comparison holds at the wraparound as well. -/
theorem follows_rotation {S : Finset Normal} (hs : Simple S) {s : Normal → Bool}
    (B : Circuit S s) (i : Fin B.n) {f g : sides S s} {v : corners S s}
    (prev : B.order i=.inl f) (here : B.order (advance i)=.inr v)
    (next : B.order (advance (advance i))=.inl g) {x z y : V}
    (hx : x∈sideEdge S s f.val) (hz : z∈sideEdge S s g.val) (hy : y∈Face S s)
    (T : Star S v.val) :
    ∃ incoming : T.dirs, T.ray incoming=unit (projection v.val x) ∧
      T.ray (if 0<volume v.val x y then step incoming else back incoming)=unit (projection v.val z) := by
  have fc := B.adj i; rw [prev,here] at fc
  have gc := B.adj (advance i); rw [here,next] at gc
  have cf : v.val∈closure (sideEdge S s f.val) := fc
  have cg : v.val∈closure (sideEdge S s g.val) := gc
  have diff : g.val≠f.val := by
    intro e
    have eq : g=f := Subtype.ext e
    exact no_return B.len i (B.order.injective (next.trans ((congrArg Sum.inl eq).trans prev.symm)))
  obtain ⟨mark,cl⟩ := Finset.mem_filter.mp v.property
  have hv := ((closed_face ⟨y,hy⟩).mp cl).1
  have hf := (Finset.mem_filter.mp f.property).1
  have hg := (Finset.mem_filter.mp g.property).1
  obtain ⟨j,ray,bb,zero⟩ := sector_ray hs T hv mark hg hz cg
  obtain ⟨a,ar,_,_,unique,_⟩ := physical_rotation hs hf hx hy cf hv mark T
  have distinct : j≠a := by
    intro e; subst j
    have fv := (edge_weak cf).1
    have fz : f.val (T.ray a)=0 := by rw [ar]; simp [unit,preserves fv,hx.2]
    exact diff ((germ_owner hs hv T a).unique ⟨hg,(edge_weak cg).1,zero⟩ ⟨hf,fv,fz⟩)
  exact ⟨a,ar,by rw [← unique j distinct bb,ray]⟩

end
end SphereSplit.Polygon
end

/- FacePeriod -/
section
namespace SphereSplit.Polygon
open ChamberSlice Tangent Classical Set
noncomputable section

/-- Normalizing the entire height-one polygon gives the closed spherical chamber. -/
theorem normalized_chamber {S : Finset Normal} (span : essential S) {s : Normal → Bool}
    (realized : (Face S s).Nonempty) :
    unit '' slice (coords S s) = closure (Face S s) := by
  ext w
  rw [closed_face realized]
  constructor
  · rintro ⟨x,hx,rfl⟩
    have ne : x≠0 := by intro e; have t := hx.2; simp [e] at t
    refine ⟨normalized_radius ne,fun f hf => ?_⟩
    have h : 0 ≤ signedForm f (s f) x := hx.1 ⟨f,hf⟩
    simpa [unit] using mul_nonneg (inv_pos.mpr (rad_pos ne)).le h
  · rintro ⟨r,wk⟩
    have ne : w≠0 := by intro e; simp [e,radius] at r
    obtain ⟨a,⟨pos,mem⟩,_⟩ := normalize (coords S s) (coords_essential span s)
      (fun i => wk _ i.property) ne
    exact ⟨a • w,mem,by rw [CarrierChart.unit_scale pos]; simp [unit,r]⟩

/-- The antipodal quotient never identifies two different points of this chamber. -/
theorem excludes_antipode {S : Finset Normal} (span : essential S) {s : Normal → Bool}
    (realized : (Face S s).Nonempty) {v : V} (h : v∈closure (Face S s)) :
    -v∉closure (Face S s) := by
  intro opp
  obtain ⟨r,w⟩ := (closed_face realized).mp h
  obtain ⟨_,o⟩ := (closed_face realized).mp opp
  have zero := span v (by
    intro f hf
    have a := w f hf
    have b := o f hf
    rw [map_neg] at b
    have z : signedForm f (s f) v=0 := by linarith
    cases e : s f <;> simpa [signedForm,e] using z)
  simp [zero,radius] at r

def Circuit.atTime {S : Finset Normal} {s : Normal → Bool} (B : Circuit S s) (t : ℕ) :
    Node S s := B.order ⟨t % B.n,Nat.mod_lt _ (by have := B.len; omega)⟩

theorem Circuit.same_time {S : Finset Normal} {s : Normal → Bool} (B : Circuit S s) (t u : ℕ) :
    B.atTime t=B.atTime u ↔ t%B.n=u%B.n := by
  change B.order _=B.order _ ↔ _
  rw [B.order.injective.eq_iff]
  exact Fin.ext_iff

theorem Circuit.first_return {S : Finset Normal} {s : Normal → Bool} (B : Circuit S s) (t : ℕ) :
    B.atTime t=B.atTime 0 ↔ B.n ∣ t := by
  rw [B.same_time,Nat.zero_mod,Nat.dvd_iff_mod_eq_zero]

/-- A shared carrier identifies side nodes, and unit representatives of a
projective corner differ by at most sign. -/
def sameProjected {S : Finset Normal} {s : Normal → Bool} : Node S s → Node S s → Prop
  | .inl f,.inl g => f.val=g.val
  | .inr v,.inr w => v.val=w.val ∨ v.val=-w.val
  | _,_ => False

theorem projected_iff {S : Finset Normal} (span : essential S) {s : Normal → Bool}
    (realized : (Face S s).Nonempty) (a b : Node S s) : sameProjected a b ↔ a=b := by
  cases a with
  | inl f =>
    cases b with
    | inl g => exact ⟨fun e => congrArg Sum.inl (Subtype.ext e), fun e => congrArg Subtype.val (Sum.inl.inj e)⟩
    | inr w => simp [sameProjected]
  | inr v =>
    cases b with
    | inl g => simp [sameProjected]
    | inr w =>
      constructor
      · intro h
        rcases h with e|e
        · exact congrArg Sum.inr (Subtype.ext e)
        · have bad := (Finset.mem_filter.mp v.property).2
          rw [e] at bad
          exact False.elim (excludes_antipode span realized (Finset.mem_filter.mp w.property).2 bad)
      · intro eq; cases eq; exact Or.inl rfl

theorem Circuit.projected_return {S : Finset Normal} (span : essential S) {s : Normal → Bool}
    (realized : (Face S s).Nonempty) (B : Circuit S s) (t : ℕ) :
    sameProjected (B.atTime t) (B.atTime 0) ↔ B.n ∣ t := by
  rw [projected_iff span realized,B.first_return]

theorem Circuit.time_adj {S : Finset Normal} {s : Normal → Bool} (B : Circuit S s) (t : ℕ) :
    (graph S s).Adj (B.atTime t) (B.atTime (t+1)) := by
  have pos : 0<B.n := by have := B.len; omega
  let i : Fin B.n := ⟨t%B.n,Nat.mod_lt _ pos⟩
  have eq : (advance i).val=(t+1)%B.n := by
    rw [← Nat.mod_add_mod]
    by_cases h : t%B.n+1<B.n
    · simp [advance,i,h,Nat.mod_eq_of_lt h]
    · have last : t%B.n+1=B.n := by have := Nat.mod_lt t pos; omega
      simp [advance,i,last]
  have hadj := B.adj i
  rw [show advance i=⟨(t+1)%B.n,Nat.mod_lt _ pos⟩ from Fin.ext eq] at hadj
  exact hadj

end
end SphereSplit.Polygon
end

/- SignedDarts -/
section
namespace SphereSplit.SignedDarts
open ChamberSlice Tangent SphereSplit.Polygon Set Classical
noncomputable section
variable {S : Finset Normal} {s : Normal → Bool}

structure Data (S : Finset Normal) (s : Normal → Bool) : Prop where
  simple : Simple S
  span : essential S
  many : 2≤S.card
  realized : (Face S s).Nonempty

abbrev F (S : Finset Normal) (s : Normal → Bool) := ↥(sides S s)
abbrev C (S : Finset Normal) (s : Normal → Bool) := ↥(corners S s)
def meets (f : F S s) (v : C S s) := v.val∈closure (sideEdge S s f.val)

/-- A boundary dart selected by its actual side and its starting endpoint. -/
structure Dart (S : Finset Normal) (s : Normal → Bool) where
  side : F S s
  tail : C S s
  onSide : meets side tail

theorem Dart.ext {x y : Dart S s} (h₁ : x.side = y.side) (h₂ : x.tail = y.tail) : x = y := by
  cases x
  cases y
  congr

private theorem other_neighbor (H : Data S s) {a b : Node S s} (adj : (graph S s).Adj a b) :
    ∃! c, (graph S s).Adj a c ∧ c≠b := by
  obtain ⟨x,y,ne,p⟩ := two_neighbors H.simple H.span H.many H.realized a
  have mem (c : Node S s) : (graph S s).Adj a c ↔ c=x ∨ c=y := by
    change c∈(graph S s).neighborSet a ↔ _; rw [p]; simp
  simp only [mem] at adj ⊢
  rcases adj with rfl|rfl
  · exact ⟨y,⟨Or.inr rfl,ne.symm⟩,fun z h => h.1.resolve_left h.2⟩
  · exact ⟨x,⟨Or.inl rfl,ne⟩,fun z h => h.1.resolve_right h.2⟩

theorem other_end (H : Data S s) (d : Dart S s) : ∃! w : C S s, meets d.side w ∧ w≠d.tail := by
  obtain ⟨z,p,uniq⟩ := other_neighbor H (a:=.inl d.side) (b:=.inr d.tail) d.onSide
  cases z with
  | inl f => exact False.elim p.1
  | inr w =>
    refine ⟨w,⟨p.1,fun e => p.2 (congrArg Sum.inr e)⟩,fun v h => ?_⟩
    exact Sum.inr.inj (uniq (.inr v) ⟨h.1,fun e => h.2 (Sum.inr.inj e)⟩)

theorem other_side (H : Data S s) (d : Dart S s) : ∃! g : F S s, meets g d.tail ∧ g≠d.side := by
  obtain ⟨z,p,uniq⟩ := other_neighbor H (a:=.inr d.tail) (b:=.inl d.side) d.onSide
  cases z with
  | inr v => exact False.elim p.1
  | inl g =>
    refine ⟨g,⟨p.1,fun e => p.2 (congrArg Sum.inl e)⟩,fun f h => ?_⟩
    exact Sum.inl.inj (uniq (.inl f) ⟨h.1,fun e => h.2 (Sum.inl.inj e)⟩)

def flip (H : Data S s) (d : Dart S s) : Dart S s :=
  ⟨d.side,(other_end H d).exists.choose,(other_end H d).exists.choose_spec.1⟩

def turn (H : Data S s) (d : Dart S s) : Dart S s :=
  ⟨(other_side H d).exists.choose,d.tail,(other_side H d).exists.choose_spec.1⟩

theorem flip_iff (H : Data S s) (a b : Dart S s) :
    flip H a=b ↔ b.side=a.side ∧ b.tail≠a.tail := by
  constructor
  · rintro rfl; exact ⟨rfl,(other_end H a).exists.choose_spec.2⟩
  · intro h; apply Dart.ext
    · exact h.1.symm
    · exact (other_end H a).unique (other_end H a).exists.choose_spec ⟨h.1 ▸ b.onSide,h.2⟩

theorem turn_iff (H : Data S s) (a b : Dart S s) :
    turn H a=b ↔ b.tail=a.tail ∧ b.side≠a.side := by
  constructor
  · rintro rfl; exact ⟨rfl,(other_side H a).exists.choose_spec.2⟩
  · intro h; apply Dart.ext
    · exact (other_side H a).unique (other_side H a).exists.choose_spec ⟨h.1 ▸ b.onSide,h.2⟩
    · exact h.1.symm

theorem involutions (H : Data S s) (d : Dart S s) :
    flip H (flip H d)=d ∧ turn H (turn H d)=d :=
  ⟨(flip_iff ..).mpr ⟨rfl,(other_end H d).exists.choose_spec.2.symm⟩,
   (turn_iff ..).mpr ⟨rfl,(other_side H d).exists.choose_spec.2.symm⟩⟩

def owner (f : F S s) : S := ⟨f.val,(Finset.mem_filter.mp f.property).1⟩
variable (T : ∀ f : S, Atlas S f.val)

theorem actual_slot (hs : Simple S) (f : F S s) :
    ∃! i : (T (owner f)).Slots, (T (owner f)).chart.label (wallList (S.erase f.val)) i =
      representative (T (owner f)).anchor (fun k => s (wallList (S.erase f.val) k)) := by
  classical
  apply ((T (owner f)).physical_gap hs (owner f).property _).mp
  have h := (Finset.mem_filter.mp f.property).2
  rw [physical_edge] at h
  unfold gaps crossed
  rw [Finset.mem_filter]
  refine ⟨?_,h⟩
  exact @Finset.mem_univ _ (@Pi.instFintype _ _ (fun a b => Classical.propDecidable (a=b))
    (Fin.fintype _) (fun _ => Bool.fintype)) _

def edgeID (hs : Simple S) (f : F S s) : PhysicalEdge T :=
  edgeAt T (owner f) (actual_slot T hs f).exists.choose

def observe (hs : Simple S) (d : Dart S s) : PhysicalEdge T × V :=
  (edgeID T hs d.side,d.tail.val)

theorem edge_injective (hs : Simple S) : Function.Injective (edgeID (s:=s) T hs) :=
  fun _ _ e => Subtype.ext (congrArg (fun p : PhysicalEdge T => p.1.val) e)

theorem observe_injective (hs : Simple S) : Function.Injective (observe (s:=s) T hs) :=
  fun _ _ e => Dart.ext ((edge_injective T hs) (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))

end
end SphereSplit.SignedDarts
end

/- CircuitEmbedding -/
section
namespace SphereSplit.SignedDarts
open ChamberSlice Tangent SphereSplit.Polygon Set Classical
noncomputable section
variable {S : Finset Normal} {s : Normal → Bool} (B : Circuit S s)

/-- The corner and the immediately following side select a traversal direction. -/
structure Position (B : Circuit S s) where
  i : Fin B.n
  v : C S s
  f : F S s
  hv : B.order i=.inr v
  hf : B.order (advance i)=.inl f

theorem index_inj : Function.Injective (Position.i (B:=B)) := by
  rintro ⟨i,v,f,hv,hf⟩ ⟨j,w,g,hw,hg⟩ e
  dsimp only at e; subst j
  cases Sum.inr.inj (hv.symm.trans hw); cases Sum.inl.inj (hf.symm.trans hg); rfl

def embed (p : Position B) : Dart S s :=
  ⟨p.f,p.v,by have h := B.adj p.i; rw [p.hv,p.hf] at h; exact h⟩

theorem embed_injective : Function.Injective (embed B) := by
  intro a b e; apply index_inj B; apply B.order.injective
  rw [a.hv,b.hv]; exact congrArg Sum.inr (congrArg Dart.tail e)

theorem departing (i : Fin B.n) {v : C S s} (eq : B.order i=.inr v) :
    ∃ f : F S s, B.order (advance i)=.inl f := by
  have h := B.adj i; rw [eq] at h
  cases e : B.order (advance i) with
  | inl f => exact ⟨f,rfl⟩
  | inr w => rw [e] at h; exact False.elim h

def from_corner (i : Fin B.n) {v : C S s} (eq : B.order i=.inr v) : Position B :=
  ⟨i,v,(departing B i eq).choose,eq,(departing B i eq).choose_spec⟩

theorem arriving (p : Position B) : ∃ w : C S s, B.order (advance (advance p.i))=.inr w := by
  have h := B.adj (advance p.i); rw [p.hf] at h
  cases e : B.order (advance (advance p.i)) with
  | inr v => exact ⟨v,rfl⟩
  | inl f => rw [e] at h; exact False.elim h

def forward (p : Position B) : Position B :=
  from_corner B _ (arriving B p).choose_spec

theorem traverse (H : Data S s) (p : Position B) :
    turn H (flip H (embed B p))=embed B (forward B p) := by
  let q := forward B p
  have qi : q.i=advance (advance p.i) := rfl
  have adj := B.adj (advance p.i)
  rw [p.hf,← qi,q.hv] at adj
  let mid : Dart S s := ⟨p.f,q.v,adj⟩
  have ends : q.v≠p.v := by
    intro e; exact no_return B.len p.i (B.order.injective (by rw [← qi,q.hv,p.hv,e]))
  have distinct : q.f≠p.f := by
    intro e; exact no_return B.len (advance p.i) (B.order.injective (by rw [← qi,q.hf,p.hf,e]))
  have cross : flip H (embed B p)=mid := (flip_iff ..).mpr ⟨rfl,ends⟩
  rw [cross]; exact (turn_iff ..).mpr ⟨rfl,distinct⟩

theorem advance_surj {n : ℕ} : Function.Surjective (@advance n) := by
  intro j; by_cases h : j.val=0
  · refine ⟨⟨n-1,by omega⟩,Fin.ext ?_⟩; simp [advance,show ¬ (n-1+1<n) by omega,h]
  · refine ⟨⟨j.val-1,by omega⟩,Fin.ext ?_⟩
    simp [advance,show j.val-1+1=j.val by omega,j.isLt]

theorem covers (f : F S s) : ∃ p : Position B,(embed B p).side=f := by
  let j := B.order.symm (.inl f)
  obtain ⟨i,eq⟩ := advance_surj j
  have hf : B.order (advance i)=.inl f := eq ▸ B.order.apply_symm_apply _
  have adj := B.adj i; rw [hf] at adj
  cases e : B.order i with
  | inr v => exact ⟨⟨i,v,f,e,hf⟩,rfl⟩
  | inl g => rw [e] at adj; exact False.elim adj

/-- The circuit sends each physical side to exactly one directed boundary dart. -/
theorem one_per_side : Function.Bijective (fun p : Position B => (embed B p).side) := by
  refine ⟨?_,covers B⟩
  intro p q h
  have e : advance p.i=advance q.i := B.order.injective (p.hf.trans ((congrArg Sum.inl h).trans q.hf.symm))
  have inj := (Finite.injective_iff_surjective (f:=@advance B.n)).mpr advance_surj
  exact index_inj B (inj e)

theorem germ_commutes (H : Data S s) (p : Position B) {x z y : V}
    (hx : x∈sideEdge S s p.f.val) (hz : z∈sideEdge S s (forward B p).f.val)
    (hy : y∈Face S s) (T : Star S (forward B p).v.val) :
    ∃ a : T.dirs, T.ray a=unit (projection (forward B p).v.val x) ∧
      T.ray (if 0<volume (forward B p).v.val x y then GapCycle.step a else GapCycle.back a)=
        unit (projection (forward B p).v.val z) :=
  follows_rotation H.simple B (advance p.i) p.hf (forward B p).hv (forward B p).hf hx hz hy T

end
end SphereSplit.SignedDarts
end

/- GermConjugacy -/
section
namespace SphereSplit.SignedDarts
open ChamberSlice Tangent SphereSplit.Polygon Set Classical GapCycle
noncomputable section
variable {S : Finset Normal} {s : Normal → Bool}

abbrev Field (S : Finset Normal) := ∀ v : vertices S,Star S v.val
abbrev Germ {S : Finset Normal} (K : Field S) := (v : vertices S) × (K v).dirs

theorem field_exists (hs : Simple S) : Nonempty (Field S) := by
  refine ⟨fun v => (exists_star hs ?_ v.property).some⟩
  obtain ⟨f,hf,g,hg,ne,atV⟩ := mem_vertices.mp v.property
  exact ((mem_rays (hs.nz _ hf) (hs.nz _ hg) (hs.sep _ hf _ hg ne.symm) _).mp atV).1

def mark (v : C S s) : vertices S := ⟨v.val,(Finset.mem_filter.mp v.property).1⟩
def sample (f : F S s) : V := (Finset.mem_filter.mp f.property).2.choose
theorem sampled (f : F S s) : sample f∈sideEdge S s f.val := (Finset.mem_filter.mp f.property).2.choose_spec
theorem radial (H : Data S s) (v : C S s) : radius v.val=1 :=
  ((closed_face H.realized).mp (Finset.mem_filter.mp v.property).2).1

variable (H : Data S s) (K : Field S)

theorem local_index (H : Data S s) (K : Field S) (d : Dart S s) : ∃! j : (K (mark d.tail)).dirs,
    (K (mark d.tail)).ray j=unit (projection d.tail.val (sample d.side)) :=
  incoming_exists H.simple (owner d.side).property (sampled _) d.onSide
    (radial H _) (mark d.tail).property _

def germ (d : Dart S s) : Germ K := ⟨mark d.tail,(local_index H K d).exists.choose⟩
def rayOf (a : Germ K) := (K a.1).ray a.2

theorem owns (d : Dart S s) :
    d.side.val∈S ∧ d.side.val d.tail.val=0 ∧ d.side.val (rayOf K (germ H K d))=0 := by
  have fv := (edge_weak d.onSide).1
  refine ⟨(owner d.side).property,fv,?_⟩
  change d.side.val ((K (mark d.tail)).ray (local_index H K d).exists.choose)=0
  rw [(local_index H K d).exists.choose_spec]
  simp [unit,preserves fv,(sampled d.side).2]

theorem germ_injective : Function.Injective (germ H K) := by
  intro a b e
  have v : a.tail=b.tail := Subtype.ext (congrArg (fun z : Germ K => z.1.val) e)
  apply Dart.ext _ v
  have oa := owns H K a
  have ob := owns H K b
  rw [← v,← e] at ob
  exact Subtype.ext ((germ_owner H.simple (radial H _) (K (mark a.tail)) (germ H K a).2).unique oa ob)

def leftStep (g : Germ K) : Germ K := ⟨g.1,step g.2⟩
def rightStep (g : Germ K) : Germ K := ⟨g.1,back g.2⟩

/-- On a fixed face the determinant selects one of the two ambient star turns. -/
theorem turn_on_star (d : Dart S s) {y : V} (hy : y∈Face S s) :
    germ H K (turn H d) =
      (if 0<volume d.tail.val (sample d.side) y then leftStep K else rightStep K) (germ H K d) := by
  let v := d.tail
  let T := K (mark v)
  let a := (local_index H K d).exists.choose
  let o := (local_index H K (turn H d)).exists.choose
  let g := (turn H d).side
  have hv := radial H v
  have gv := (edge_weak (turn H d).onSide).1
  obtain ⟨j,rj,cl,_⟩ := sector_ray H.simple T hv (mark v).property (owner g).property
    (sampled g) (turn H d).onSide
  have sameJ : j=o := (local_index H K (turn H d)).unique rj (local_index H K (turn H d)).exists.choose_spec
  obtain ⟨i,ri,_,_,uq,_⟩ := physical_rotation H.simple (owner d.side).property (sampled d.side)
    hy d.onSide hv (mark v).property T
  have sameI : i=a := (local_index H K d).unique ri (local_index H K d).exists.choose_spec
  have distinct : j≠i := by
    intro e
    have eq : germ H K (turn H d)=germ H K d :=
      congrArg (Sigma.mk (mark v)) (sameJ.symm.trans (e.trans sameI))
    exact (other_side H d).exists.choose_spec.2 (congrArg Dart.side (germ_injective H K eq))
  have result := uq j distinct cl
  rw [sameJ,sameI] at result
  by_cases h : 0<volume d.tail.val (sample d.side) y
  · rw [if_pos h] at result ⊢
    exact congrArg (Sigma.mk (mark v)) result
  · rw [if_neg h] at result ⊢
    exact congrArg (Sigma.mk (mark v)) result

theorem star_conjugacy (B : Circuit S s) (p : Position B) {y : V} (hy : y∈Face S s) :
    let incoming := flip H (embed B p)
    germ H K (embed B (forward B p)) =
      (if 0<volume incoming.tail.val (sample incoming.side) y then leftStep K else rightStep K)
        (germ H K incoming) := by
  rw [← traverse B H p]; exact turn_on_star H K _ hy

end
end SphereSplit.SignedDarts
end

/- SignedPeriod -/
section
namespace SphereSplit.SignedDarts
open ChamberSlice Tangent SphereSplit.Polygon Set Classical
noncomputable section
variable {S : Finset Normal} {s : Normal → Bool} (B : Circuit S s)

theorem corner_bij : Function.Bijective (Position.v (B:=B)) := by
  refine ⟨fun {a b} h => index_inj B (B.order.injective (a.hv.trans ((congrArg Sum.inr h).trans b.hv.symm))),?_⟩
  intro v
  exact ⟨from_corner B (B.order.symm (.inr v)) (B.order.apply_symm_apply _),rfl⟩

theorem exact_length : B.n=2*(sides S s).card := by
  have e := (Equiv.ofBijective _ (one_per_side B)).symm.trans (Equiv.ofBijective _ (corner_bij B))
  have card := Fintype.card_congr e
  have len := Fintype.card_congr B.order
  simp only [Fintype.card_fin,Fintype.card_sum,Fintype.card_coe] at len card
  omega

theorem advance_value {n : ℕ} (i : Fin n) : (advance i).val=(i.val+1)%n := by
  by_cases h : i.val+1<n
  · simp [advance,h,Nat.mod_eq_of_lt h]
  · have last : i.val+1=n := by omega
    simp [advance,h,last]

theorem forward_index (p : Position B) (k : ℕ) :
    (((forward B)^[k] p).i).val=(p.i.val+2*k)%B.n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt p.i.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change (advance (advance _)).val=_
    rw [advance_value,advance_value,ih]
    simp only [Nat.mod_add_mod]
    congr 1

theorem slot_period (p : Position B) (k : ℕ) :
    (forward B)^[k] p=p ↔ (sides S s).card ∣ k := by
  rw [← (index_inj B).eq_iff,← Fin.val_inj,forward_index]
  conv_lhs => rhs; rw [← Nat.mod_eq_of_lt p.i.isLt]
  change (p.i.val+2*k ≡ p.i.val [MOD B.n]) ↔ _
  rw [show (p.i.val+2*k ≡ p.i.val [MOD B.n]) ↔ (p.i.val ≡ p.i.val+2*k [MOD B.n]) from ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩,Nat.modEq_iff_dvd' (by omega),Nat.add_sub_cancel_left,exact_length B]
  exact Nat.mul_dvd_mul_iff_left (by decide : 0<2)

theorem iterates (H : Data S s) (p : Position B) (k : ℕ) :
    (turn H ∘ flip H)^[k] (embed B p)=embed B ((forward B)^[k] p) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]; exact traverse B H _

theorem physical_period (H : Data S s) (T : ∀ f : S,Atlas S f.val) (K : Field S)
    (p : Position B) (k : ℕ) :
    let d := (turn H ∘ flip H)^[k] (embed B p)
    (d=embed B p ↔ (sides S s).card ∣ k) ∧
    (edgeID T H.simple d.side=edgeID T H.simple (embed B p).side ↔ (sides S s).card ∣ k) ∧
    (germ H K d=germ H K (embed B p) ↔ (sides S s).card ∣ k) := by
  dsimp only; rw [iterates B H]
  have sides_inj := (one_per_side B).1
  exact ⟨(embed_injective B).eq_iff.trans (slot_period B p k),
    (edge_injective T H.simple).eq_iff.trans (sides_inj.eq_iff.trans (slot_period B p k)),
    (germ_injective H K).eq_iff.trans ((embed_injective B).eq_iff.trans (slot_period B p k))⟩

end
end SphereSplit.SignedDarts
end

/- CrossingSign -/
section
namespace SphereSplit.SignedDarts
open ChamberSlice Tangent SphereSplit.Polygon Set Classical GapCycle
noncomputable section
variable {S : Finset Normal} {s : Normal → Bool}

private theorem chart_sign {I : Type*} [Fintype I] [Nonempty I] {f h : Normal} (C : CarrierChart f h)
    (L : I → Normal) (a : I) (ha : L a=h) (nf : f≠0) (nz : ∀ i,L i≠0)
    (sep : ∀ i,f.ker≠(L i).ker) (c : I → Bool) {v w x y : V}
    (mv : v∈marks L f) (mw : w∈marks L f) (cv : v∈closure (arc L f c))
    (cw : w∈closure (arc L f c)) (xx : x∈arc L f c) (ne : w≠v) (fy : f y≠0) :
    volume v x y * volume w x y < 0 := by
  have pos (i : C.Slot L) {u z b : V} (mu : u∈marks L f) (mz : z∈marks L f)
      (cu : u∈closure (arc L f (C.label L i))) (cz : z∈closure (arc L f (C.label L i)))
      (bi : b∈arc L f (C.label L i)) (distinct : z≠u) : volume u b y*volume z b y<0 := by
    obtain ⟨t,ct,rfl⟩ := C.whole_gap L a ha nf nz sep i ▸ bi
    have hh := across_endpoints C L i ct false fy
    change volume (C.startRay L (false,i)) (unit (C.line t)) y *
      volume (C.endRay L (false,i)) (unit (C.line t)) y <0 at hh
    rcases C.marked_boundary L a ha nf nz sep i mu cu with hv|hv <;>
      rcases C.marked_boundary L a ha nf nz sep i mz cz with hw|hw <;>
      first | exact False.elim (distinct (hw.trans hv.symm)) | simpa [hv,hw,mul_comm] using hh
  have hit (word : I → Bool) : word∈crossed L f ↔ (arc L f word).Nonempty := by
    classical simp [crossed,arc]
  have labels := C.slot_labels L a ha nf nz sep
  by_cases plus : c a=true
  · obtain ⟨i,eq⟩ := (labels c).mpr ⟨(hit c).mpr ⟨x,xx⟩,plus⟩
    rw [← eq] at cv cw xx; exact pos i mv mw cv cw xx ne
  · obtain ⟨i,eq⟩ := (labels (oppositeWord c)).mpr ⟨(crossed_opposite ..).mpr ((hit c).mpr ⟨x,xx⟩),
      by simp [oppositeWord,plus]⟩
    have opp : oppositeWord (C.label L i)=c := by rw [eq,opposite_twice]
    rw [← opp,Star.neg_arc_closure] at cv cw
    have nx : -x∈arc L f (C.label L i) := (arc_neg L f _ (-x)).mp (by simpa [opp] using xx)
    have negMark (u : V) : -u∈marks L f ↔ u∈marks L f := by simp [mem_marks L f nf nz sep,radius]
    have z := pos i ((negMark _).mpr mv) ((negMark _).mpr mw) cv cw nx (fun e => ne (neg_inj.mp e))
    simpa [volume_eval] using z

theorem crossing_sign (H : Data S s) (d : Dart S s) {y : V} (hy : y∈Face S s) :
    volume d.tail.val (sample d.side) y * volume (flip H d).tail.val (sample d.side) y < 0 := by
  let f := d.side.val
  have hf : f∈S := (owner d.side).property
  obtain ⟨A⟩ := Atlas.exists_atlas H.simple hf H.many
  let L := wallList (S.erase f)
  let c := fun i => s (L i)
  let _ : Nonempty (Fin (S.erase f).card) := ⟨A.anchor⟩
  have mem (i) := (((S.erase f).equivFin).symm i).property
  have nz (i) := H.simple.nz _ (Finset.mem_erase.mp (mem i)).2
  have sep (i) := H.simple.sep _ hf _ (Finset.mem_erase.mp (mem i)).2 (Finset.mem_erase.mp (mem i)).1.symm
  have mr (u : V) : u∈marks L f ↔ u∈vertices S ∧ f u=0 := by
    rw [marks_image,image_walls]; exact carrier_marks H.simple hf u
  have e : sideEdge S s f=arc L f c := physical_edge S s f
  have cl (z : Dart S s) (eq : z.side=d.side) : z.tail.val∈closure (sideEdge S s f) := by change meets d.side z.tail; rw [← eq]; exact z.onSide
  have cv := cl d rfl
  have cw := cl (flip H d) rfl
  have fy : f y≠0 := by intro z; have t := hy.2 f hf; cases b:s f <;> simp [signedForm,b,z] at t
  exact chart_sign A.chart L A.anchor rfl (H.simple.nz _ hf) nz sep c
    ((mr _).mpr ⟨(mark _).property,(edge_weak cv).1⟩)
    ((mr _).mpr ⟨(mark _).property,(edge_weak cw).1⟩)
    (e ▸ cv) (e ▸ cw) (e ▸ sampled d.side)
    (fun z => (other_end H d).exists.choose_spec.2 (Subtype.ext z)) fy

end
end SphereSplit.SignedDarts
end

/- FixedTurn -/
section
namespace SphereSplit.SignedDarts
open ChamberSlice Tangent SphereSplit.Polygon Set Classical GapCycle
noncomputable section
variable {S : Finset Normal} {s : Normal → Bool}

private def ord {n : ℕ} (d : Lift n) := (if d.1 then n+1 else 0)+d.2.val
private theorem ord_step {n : ℕ} (d : Lift n) :
    ord (step d)=(ord d+1)%(2*(n+1)) := by
  obtain ⟨b,i⟩ := d
  refine Fin.lastCases ?_ (fun j => ?_) i
  · cases b
    · simp [ord,step,Fin.val_last,Nat.mod_eq_of_lt (show n+1<2*(n+1) by omega)]
    · simp [ord,step,Fin.val_last,show n+1+n+1=2*(n+1) by omega]
  · cases b <;> simp [ord,step,Fin.val_succ] <;>
      rw [Nat.mod_eq_of_lt (by omega)] <;> omega

private theorem separate {n : ℕ} (hn : 0<n) (d : Lift n) : step d≠back d := by
  intro h
  have eq : step (step d)=d := (congrArg step h).trans (inverse d).2
  have z := congrArg ord eq
  change ord (step (step d))=ord d at z
  rw [ord_step,ord_step,Nat.mod_add_mod] at z
  have bound : ord d<2*(n+1) := by unfold ord; split <;> omega
  have div := (Nat.modEq_iff_dvd' (show ord d≤ord d+1+1 by omega)).mp
      (show ord d ≡ ord d+1+1 [MOD 2*(n+1)] from (Nat.mod_eq_of_lt bound).trans z.symm)
  rw [show ord d+1+1-ord d=2 by omega] at div
  have := Nat.le_of_dvd (by decide : 0<2) div
  omega

theorem turns_distinct (K : Field S) (hs : Simple S) (g : Germ K) : leftStep K g≠rightStep K g := by
  rcases g with ⟨v,i⟩
  obtain ⟨f,hf,h,hh,ne,both⟩ := mem_vertices.mp v.property
  obtain ⟨r,fv,hv⟩ := (mem_rays (hs.nz _ hf) (hs.nz _ hh) (hs.sep _ hf _ hh ne.symm) _).mp both
  have many : 1<(incident S v.val).card :=
    Finset.one_lt_card.mpr ⟨h,Finset.mem_filter.mpr ⟨hh,hv⟩,f,Finset.mem_filter.mpr ⟨hf,fv⟩,ne⟩
  let T := K v
  have card := (T.count_and_opposite hs r i).1
  change Fintype.card (Bool × Fin ((T.chart.roots (Tangent.walls S v.val)).card+1))=_ at card
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at card
  exact fun eq => separate (by omega : 0<(T.chart.roots (Tangent.walls S v.val)).card) i
    (eq_of_heq (Sigma.mk.inj eq).2)

theorem sign_turn (H : Data S s) (K : Field S) (d : Dart S s) {y : V} (hy : y∈Face S s) :
    (0<volume (turn H d).tail.val (sample (turn H d).side) y) ↔
      ¬ 0<volume d.tail.val (sample d.side) y := by
  let a := germ H K d
  let b := germ H K (turn H d)
  have p := turn_on_star H K d hy
  have q := turn_on_star H K (turn H d) hy
  rw [(involutions H d).2] at q
  have lr (z : Germ K) : leftStep K (rightStep K z)=z ∧ rightStep K (leftStep K z)=z :=
    ⟨congrArg (Sigma.mk z.1) (inverse z.2).2,congrArg (Sigma.mk z.1) (inverse z.2).1⟩
  by_cases u : 0<volume d.tail.val (sample d.side) y <;>
    by_cases w : 0<volume (turn H d).tail.val (sample (turn H d).side) y
  · rw [if_pos u] at p; rw [if_pos w] at q
    exact False.elim (turns_distinct K H.simple a (p.symm.trans (((congrArg (rightStep K) q).trans (lr b).2).symm)))
  · simp [u,w]
  · simp [u,w]
  · rw [if_neg u] at p; rw [if_neg w] at q
    exact False.elim (turns_distinct K H.simple a (((congrArg (leftStep K) q).trans (lr b).1).trans p))

def hand (H : Data S s) (y : V) (d : Dart S s) : Bool :=
  decide (0<volume (flip H d).tail.val (sample d.side) y)

theorem hand_invariant (H : Data S s) (K : Field S) (d : Dart S s) {y : V} (hy : y∈Face S s) :
    hand H y (turn H (flip H d))=hand H y d := by
  let a := flip H d
  let b := turn H a
  have cross := crossing_sign H b hy
  have toggle := sign_turn H K a hy
  change (0<volume b.tail.val (sample b.side) y) ↔ ¬0<volume a.tail.val (sample a.side) y at toggle
  unfold hand; change decide (0<volume (flip H b).tail.val (sample b.side) y)=
    decide (0<volume a.tail.val (sample a.side) y)
  congr 1; apply propext
  rcases mul_neg_iff.mp cross with ⟨pos,neg⟩|⟨neg,pos⟩ <;> grind

theorem fixed_handed_step (H : Data S s) (K : Field S) (B : Circuit S s) (p : Position B)
    {y : V} (hy : y∈Face S s) (k : ℕ) :
    let d := (turn H ∘ flip H)^[k] (embed B p)
    germ H K (turn H (flip H d)) =
      (if hand H y (embed B p) then leftStep K else rightStep K) (germ H K (flip H d)) := by
  have stable (j : ℕ) : hand H y ((turn H ∘ flip H)^[j] (embed B p))=hand H y (embed B p) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply']; exact (hand_invariant H K _ hy).trans ih
  dsimp only
  rw [← stable k]
  let d := (turn H ∘ flip H)^[k] (embed B p)
  change germ H K (turn H (flip H d)) = (if hand H y d then leftStep K else rightStep K) _
  have h := turn_on_star H K (flip H d) hy
  change germ H K (turn H (flip H d)) = (if 0<volume (flip H d).tail.val (sample d.side) y then leftStep K else rightStep K) _ at h
  by_cases z : 0<volume (flip H d).tail.val (sample d.side) y
  · simpa [hand,z] using h
  · simpa [hand,z] using h

end
end SphereSplit.SignedDarts
end

/- SharedReversal -/
section
namespace SphereSplit.SignedDarts
open ChamberSlice Tangent SphereSplit.Polygon Set Classical Filter Topology
noncomputable section
variable {S : Finset Normal} {s t : Normal → Bool} (K : Field S)

def arcOf (d : Dart S s) := sideEdge S s d.side.val

theorem along (H : Data S s) (d : Dart S s) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,unit ((germ H K d).1.val+r • rayOf K (germ H K d))∈arcOf d := by
  have h := (edge_turn H.simple H.realized (owner d.side).property (sampled d.side) d.onSide
    (radial H _) (mark d.tail).property (K (mark d.tail))).1
  change ∀ᶠ r : ℝ in 𝓝[>] 0,unit (d.tail.val+r • (K (mark d.tail)).ray
      (local_index H K d).exists.choose)∈arcOf d
  rw [(local_index H K d).exists.choose_spec]; exact h

theorem same_origin (H : Data S s) (G : Data S t) (a : Dart S s) (b : Dart S t)
    (eq : germ H K a=germ G K b) :
    a.tail.val=b.tail.val ∧ a.side.val=b.side.val ∧ arcOf a=arcOf b := by
  have v := congrArg (fun z : Germ K => z.1.val) eq
  change a.tail.val=b.tail.val at v
  have oa := owns H K a
  have ob := owns G K b
  rw [← v,← eq] at ob
  have f := (germ_owner H.simple (radial H _) (K (mark a.tail)) (germ H K a).2).unique oa ob
  refine ⟨v,f,?_⟩
  have left := along K H a; rw [eq] at left
  obtain ⟨r,ha,hb⟩ := (left.and (along K G b)).exists
  have signs (g : Normal) (hg : g∈S.erase a.side.val) : s g=t g := by
    have pa := ha.1.2 g hg
    have pb := hb.1.2 g (f ▸ hg)
    cases x:s g <;> cases y:t g <;> simp [signedForm,x,y] at pa pb ⊢ <;> linarith
  unfold arcOf sideEdge patch Face
  rw [← f]
  ext x
  simp only [Set.mem_setOf_eq]
  constructor <;> rintro ⟨⟨rad,pos⟩,zero⟩ <;> refine ⟨⟨rad,fun g hg => ?_⟩,zero⟩
  · rw [← signs g hg]; exact pos g hg
  · rw [signs g hg]; exact pos g hg

private theorem samples_eq (a : Dart S s) (b : Dart S t) (eq : arcOf a=arcOf b) :
    sample a.side=sample b.side := by
  let choose (u : {U : Set V // U.Nonempty}) := u.property.choose
  exact congrArg choose (Subtype.ext eq : (⟨arcOf a,(Finset.mem_filter.mp a.side.property).2⟩ :
    {U : Set V // U.Nonempty})=⟨arcOf b,(Finset.mem_filter.mp b.side.property).2⟩)

theorem reversed_endpoint (H : Data S s) (G : Data S t) (a : Dart S s) (b : Dart S t)
    (eq : germ H K a=germ G K b) : (flip H a).tail.val=(flip G b).tail.val := by
  obtain ⟨v,_,ar⟩ := same_origin K H G a b eq
  have fc : (flip G b).tail.val∈closure (arcOf a) := ar ▸ (flip G b).onSide
  let w : C S s := ⟨(flip G b).tail.val,Finset.mem_filter.mpr ⟨(mark _).property,
    (side_in_rim H.realized (owner a.side).property fc).1⟩⟩
  apply congrArg Subtype.val (show (flip H a).tail=w from ?_)
  apply (other_end H a).unique (other_end H a).exists.choose_spec
  refine ⟨fc,?_⟩
  intro h; apply (other_end G b).exists.choose_spec.2
  exact Subtype.ext ((congrArg Subtype.val h).trans v)

theorem germ_ext (hs : Simple S) (a b : Germ K) (v : a.1.val=b.1.val)
    (eq : rayOf K a=rayOf K b) : a=b := by
  obtain ⟨v₁,j⟩ := a; obtain ⟨v₂,k⟩ := b
  have e : v₁=v₂ := Subtype.ext v; subst v₂
  obtain ⟨f,hf,g,hg,ne,z⟩ := mem_vertices.mp v₁.property
  have hv := ((mem_rays (hs.nz _ hf) (hs.nz _ hg) (hs.sep _ hf _ hg ne.symm) _).mp z).1
  exact congrArg (Sigma.mk v₁) (((K v₁).bijection hs hv).2.1 (Set.mem_univ j) (Set.mem_univ k) eq)

/-- Reversal defined by the physical open gap agrees across any two realized signed faces. -/
theorem reversal_agrees (H : Data S s) (G : Data S t) (a : Dart S s) (b : Dart S t)
    (eq : germ H K a=germ G K b) : germ H K (flip H a)=germ G K (flip G b) := by
  have v := reversed_endpoint K H G a b eq
  have x := samples_eq a b (same_origin K H G a b eq).2.2
  apply germ_ext K H.simple _ _ v
  have r (u : Normal → Bool) (U : Data S u) (z : Dart S u) :
      rayOf K (germ U K (flip U z))=unit (projection (flip U z).tail.val (sample z.side)) :=
    (local_index U K (flip U z)).exists.choose_spec
  rw [r,r,v,x]

end
end SphereSplit.SignedDarts
end

/- GlobalGerms -/
section
namespace SphereSplit.SignedDarts
open ChamberSlice Tangent SphereSplit.Polygon Set Classical GapCycle
noncomputable section
variable {S : Finset Normal} {s : Normal → Bool} (K : Field S)

theorem in_sector (H : Data S s) (d : Dart S s) :
    rayOf K (germ H K d)∈closure (sector S d.tail.val s) := by
  obtain ⟨j,r,cl,_⟩ := sector_ray H.simple (K (mark d.tail)) (radial H _) (mark d.tail).property
    (owner d.side).property (sampled d.side) d.onSide
  have e := (local_index H K d).unique r (local_index H K d).exists.choose_spec
  rw [e] at cl; exact cl

/-- Every star direction is represented by a dart of an actual realized chamber. -/
theorem exhaust (hs : Simple S) (span : essential S) (many : 2≤S.card) (z : Germ K) :
    ∃ (s : Normal → Bool) (H : Data S s) (d : Dart S s),germ H K d=z := by
  classical
  obtain ⟨v,j⟩ := z
  let T := K v
  obtain ⟨f,hf,g,hg,ne,z⟩ := mem_vertices.mp v.property
  have hv := ((mem_rays (hs.nz _ hf) (hs.nz _ hg) (hs.sep _ hf _ hg ne.symm) _).mp z).1
  let I := incident S v.val
  let s : Normal → Bool := fun n => if h:n∈I then T.label j (I.equivFin ⟨n,h⟩) else decide (0<n v.val)
  have sec : sector S v.val s=T.wedge j := by
    apply congrArg (arc (Tangent.walls S v.val) (perpendicular v.val))
    funext i
    simp [s,Tangent.walls,wallList,I]
  have bij := T.bijection hs hv
  have marked := bij.1 (Set.mem_univ j)
  have boundary : T.ray j∈closure (sector S v.val s) := by
    rw [sec]; exact (T.adjacent_iff hs hv j marked).mpr (Or.inl rfl)
  have cl : v.val∈closure (Face S s) := by
    apply (incident_faces hs hv T s).mpr
    refine ⟨?_,closure_nonempty_iff.mp ⟨_,boundary⟩⟩
    intro g hg nz
    have no : g∉I := fun e => nz (Finset.mem_filter.mp e).2
    simpa [s,no] using (in_collar S v.val g hg nz)
  let H : Data S s := ⟨hs,span,many,closure_nonempty_iff.mp ⟨_,cl⟩⟩
  let w : C S s := ⟨v.val,Finset.mem_filter.mpr ⟨v.property,cl⟩⟩
  obtain ⟨f,mem,_,_,onSide⟩ := germ_closure hs hv T cl boundary
  let a : Dart S s := ⟨⟨f,mem⟩,w,onSide⟩
  let b := turn H a
  have options (d : Dart S s) (e : d.tail=w) :
      germ H K d=⟨v,j⟩ ∨ germ H K d=⟨v,step j⟩ := by
    have tail_eq : (germ H K d).1.val=v.val := congrArg (fun q : C S s => q.val) e
    have m := in_sector K H d
    rw [show d.tail.val=v.val from congrArg Subtype.val e,sec] at m
    have inMarks : rayOf K (germ H K d)∈cutRays (incident S v.val) (perpendicular v.val) := by
      have h := ((K (germ H K d).1).bijection hs (radial H d.tail)).1 (Set.mem_univ (germ H K d).2)
      rw [← tail_eq]; exact h
    rcases (T.adjacent_iff hs hv j inMarks).mp m with h|h
    · exact Or.inl (germ_ext K hs _ _ tail_eq h)
    · exact Or.inr (germ_ext K hs _ _ tail_eq h)
  rcases options a rfl with e|e
  · exact ⟨s,H,a,e⟩
  rcases options b rfl with h|h
  · exact ⟨s,H,b,h⟩
  exact False.elim ((other_side H a).exists.choose_spec.2
    (congrArg Dart.side (germ_injective H K (h.trans e.symm))))

structure Arrangement (S : Finset Normal) : Prop where
  simple : Simple S
  span : essential S
  many : 2≤S.card

variable (A : Arrangement S)

theorem reverse_unique (K : Field S) (A : Arrangement S) (z : Germ K) : ∃! w : Germ K,
    ∃ (s : Normal → Bool) (H : Data S s) (d : Dart S s), germ H K d=z ∧ germ H K (flip H d)=w := by
  obtain ⟨s,H,d,e⟩ := exhaust K A.simple A.span A.many z
  refine ⟨germ H K (flip H d),⟨s,H,d,e,rfl⟩,?_⟩
  rintro w ⟨t,G,b,h,rfl⟩
  exact reversal_agrees K G H b d (h.trans e.symm)

def reverseG (z : Germ K) : Germ K := (reverse_unique K A z).exists.choose

theorem reverse_germ (H : Data S s) (d : Dart S s) :
    reverseG K A (germ H K d)=germ H K (flip H d) :=
  (reverse_unique K A _).unique (reverse_unique K A _).exists.choose_spec ⟨s,H,d,rfl,rfl⟩

theorem reverse_twice (z : Germ K) : reverseG K A (reverseG K A z)=z := by
  obtain ⟨s,H,d,rfl⟩ := exhaust K A.simple A.span A.many z
  rw [reverse_germ,reverse_germ,(involutions H d).1]

end
end SphereSplit.SignedDarts
end

/- RayWords -/
section
/- Local equations of the oriented dart system. Word constructors append
one turn or one crossing on the right. No lattice transitions are premises. -/
namespace TwoEdge

inductive Word
  | origin
  | r (w : Word)
  | a (w : Word)
deriving DecidableEq, Inhabited

namespace Word
def crossings : Word → Nat
  | .origin => 0
  | .r w => w.crossings
  | .a w => w.crossings + 1

def turns (w : Word) (n : Nat) := Word.r^[n] w
def face (w : Word) := (Word.r ∘ Word.a)^[3] w
def move (w : Word) (d : Fin 6) := ((w.turns d.val).a).turns ((9-d.val)%6)
end Word

structure Ribbon (D V : Type*) where
  turn : Equiv.Perm D
  flip : Equiv.Perm D
  flip_flip (d : D) : flip (flip d) = d
  tail : D → V
  turn_tail (d : D) : tail (turn d) = tail d
  valence : V → Nat
  star_period (d : D) : turn^[(valence (tail d))] d = d
  perimeter : D → Nat
  face_period (d : D) : (turn ∘ flip)^[(perimeter d)] d = d

variable {D V : Type*}
namespace Ribbon
variable (M : Ribbon D V)
def read (z : D) : Word → D
  | .origin => z
  | .r w => M.turn (read z w)
  | .a w => M.flip (read z w)

def ray (z : D) (d : Fin 6) := M.turn^[d.val] z
def step (z : D) (d : Fin 6) := M.turn^[((9-d.val)%6)] (M.flip (M.ray z d))

theorem read_turns (z : D) (w : Word) (n : Nat) :
    M.read z (w.turns n) = M.turn^[n] (M.read z w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change M.read z (Word.r^[(n+1)] w) = _
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact congrArg M.turn ih

theorem read_move (z : D) (w : Word) (d : Fin 6) :
    M.read z (w.move d) = M.step (M.read z w) d := by
  rw [Word.move, M.read_turns]
  change M.turn^[_] (M.flip (M.read z (w.turns d.val))) = _
  rw [M.read_turns]; rfl

theorem tail_turns (z : D) (n : Nat) : M.tail (M.turn^[n] z) = M.tail z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', M.turn_tail, ih]

theorem tail_step (z : D) (d : Fin 6) : M.tail (M.step z d) = M.tail (M.flip (M.ray z d)) :=
  M.tail_turns _ _

/-- Walk length counts crossings, regardless of turns at either end. -/
inductive Reach (o : V) : Nat → V → Prop
  | here : Reach o 0 o
  | cross {n : Nat} (d : D) : Reach o n (M.tail d) → Reach o (n+1) (M.tail (M.flip d))

theorem read_reach (z : D) (w : Word) :
    M.Reach (M.tail z) w.crossings (M.tail (M.read z w)) := by
  induction w with
  | origin => exact .here
  | r w ih => simpa only [read,Word.crossings,M.turn_tail] using ih
  | a w ih => exact .cross _ ih

structure Good (d : D) : Prop where
  start : M.valence (M.tail d) = 6
  finish : M.valence (M.tail (M.flip d)) = 6
  leftFace : M.perimeter d = 3
  rightFace : M.perimeter (M.flip d) = 3

def GoodStar (o : V) := ∀ (d : D) (n : Nat), n ≤ 1 → M.Reach o n (M.tail d) → M.Good d
def ReallyGood (d : D) := M.GoodStar (M.tail d) ∧ M.GoodStar (M.tail (M.flip d))

theorem degree_read {z : D} (h : M.GoodStar (M.tail z)) (w : Word) (hw : w.crossings ≤ 2) :
    M.valence (M.tail (M.read z w)) = 6 := by
  induction w with
  | origin => exact (h z 0 (by decide) .here).start
  | r w ih => simpa only [read,M.turn_tail] using ih hw
  | a w =>
    exact (h _ _ (by change w.crossings+1 ≤ 2 at hw; omega) (M.read_reach z w)).finish

end Ribbon

/-- Elementary equalities in a two-crossing ball; the ground certificate
can derive word equalities only by the rules below. -/
inductive Der : Word → Word → Prop
  | val (w : Word) : w.crossings ≤ 2 → Der (w.turns 6) w
  | tri (w : Word) : w.crossings ≤ 1 → Der w.face w
  | rev (w : Word) : Der w.a.a w
  | refl (w : Word) : Der w w
  | symm {u v : Word} : Der u v → Der v u
  | trans {u v w} : Der u v → Der v w → Der u w
  | turn {u v : Word} : Der u v → Der u.r v.r
  | cross {u v : Word} : Der u v → Der u.a v.a
  | unturn {u v : Word} : Der u.r v.r → Der u v
  | uncross {u v : Word} : Der u.a v.a → Der u v

theorem Der.sound {u v : Word} (e : Der u v) (M : Ribbon D V) (z : D)
    (h : M.GoodStar (M.tail z)) : M.read z u = M.read z v := by
  induction e with
  | val w hw => rw [M.read_turns, ← M.degree_read h w hw]; exact M.star_period _
  | tri w hw =>
    have hp := (h _ _ hw (M.read_reach z w)).leftFace
    have eq := M.face_period (M.read z w)
    rw [hp] at eq
    exact eq
  | rev w => exact M.flip_flip _
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | turn _ ih => exact congrArg M.turn ih
  | cross _ ih => exact congrArg M.flip ih
  | unturn _ ih => exact M.turn.injective ih
  | uncross _ ih => exact M.flip.injective ih

end TwoEdge
end

/- ArrangementRibbon -/
section
namespace SphereSplit.SignedDarts
open ChamberSlice Tangent SphereSplit.Polygon Set Classical GapCycle Function
noncomputable section
variable {S : Finset Normal} {s : Normal → Bool} (K : Field S) (A : Arrangement S)

def rotation : Equiv.Perm (Germ K) :=
  ⟨leftStep K,rightStep K,fun z => congrArg (Sigma.mk z.1) (inverse z.2).1,
    fun z => congrArg (Sigma.mk z.1) (inverse z.2).2⟩

def chosenRot (positive : Bool) := if positive then rotation K else (rotation K).symm

theorem full_star (pos : Bool) (z : Germ K) :
    (chosenRot K pos : Germ K → Germ K)^[Fintype.card (K z.1).dirs] z=z := by
  let v := z.1
  let T := K v
  have lift_iter (i : T.dirs) (n : ℕ) :
      (rotation K : Germ K → Germ K)^[n] ⟨v,i⟩=⟨v,step^[n] i⟩ := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',iterate_succ_apply',ih]; rfl
  have left : (rotation K : Germ K → Germ K)^[Fintype.card T.dirs] z=z := by
    rw [show z=⟨v,z.2⟩ from rfl,lift_iter]
    apply congrArg (Sigma.mk v)
    simp only [Star.dirs,Lift,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,two_mul]
    rw [iterate_add_apply,opposite_at_half,opposite_at_half]
    exact Prod.ext (Bool.not_not _) rfl
  cases pos with
  | true => exact left
  | false =>
    have eq := ((rotation K).left_inv.iterate (Fintype.card T.dirs)) z
    change ((rotation K).symm : Germ K → Germ K)^[Fintype.card T.dirs] (((rotation K) : Germ K → Germ K)^[Fintype.card T.dirs] z)=z at eq
    rw [left] at eq; exact eq

def faceMap (pos : Bool) := (chosenRot K pos) ∘ reverseG K A

/-- One lifted ribbon for each global orientation of the tangent stars. -/
def ribbon (pos : Bool) : TwoEdge.Ribbon (Germ K) (vertices S) where
  turn := chosenRot K pos
  flip := ⟨reverseG K A,reverseG K A,reverse_twice K A,reverse_twice K A⟩
  flip_flip := reverse_twice K A
  tail z := z.1
  turn_tail z := by cases pos <;> rfl
  valence v := Fintype.card (K v).dirs
  star_period := full_star K pos
  perimeter z := minimalPeriod (faceMap K A pos) z
  face_period _ := iterate_minimalPeriod

theorem valence_eq (pos : Bool) (z : Germ K) :
    (ribbon K A pos).valence z.1=2*(incident S z.1.val).card := by
  obtain ⟨f,hf,g,hg,ne,zv⟩ := mem_vertices.mp z.1.property
  have hv := ((mem_rays (A.simple.nz _ hf) (A.simple.nz _ hg) (A.simple.sep _ hf _ hg ne.symm) _).mp zv).1
  exact ((K z.1).count_and_opposite A.simple hv z.2).1

theorem ribbon_orbit (H : Data S s) (B : Circuit S s) (p : Position B) {y : V} (hy : y∈Face S s) (k : ℕ) :
    let M := ribbon K A (hand H y (embed B p))
    (M.turn ∘ M.flip)^[k] (germ H K (embed B p))=germ H K (embed B ((forward B)^[k] p)) := by
  let b := hand H y (embed B p)
  let M := ribbon K A b
  change (M.turn ∘ M.flip)^[k] _=_
  rw [← iterates B H]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply',iterate_succ_apply',ih]
    let d := (turn H ∘ flip H)^[k] (embed B p)
    change (chosenRot K b) (reverseG K A (germ H K d))=germ H K (turn H (flip H d))
    rw [reverse_germ]
    have step_eq := fixed_handed_step H K B p hy k
    change germ H K (turn H (flip H d))=(if b then leftStep K else rightStep K) _ at step_eq
    have choose (c : Bool) (z : Germ K) : chosenRot K c z=(if c then leftStep K else rightStep K) z := by cases c <;> rfl
    rw [choose]; exact step_eq.symm

theorem ribbon_first_return (H : Data S s) (B : Circuit S s) (p : Position B) {y : V} (hy : y∈Face S s)
    (k : ℕ) :
    let M := ribbon K A (hand H y (embed B p))
    (M.turn ∘ M.flip)^[k] (germ H K (embed B p))=germ H K (embed B p) ↔ (sides S s).card ∣ k := by
  dsimp only; rw [ribbon_orbit K A H B p hy,(germ_injective H K).eq_iff,(embed_injective B).eq_iff]
  exact slot_period B p k

theorem perimeter_eq (H : Data S s) (B : Circuit S s) (p : Position B) {y : V} (hy : y∈Face S s) :
    (ribbon K A (hand H y (embed B p))).perimeter (germ H K (embed B p))=(sides S s).card := by
  let M := ribbon K A (hand H y (embed B p))
  let z := germ H K (embed B p)
  apply Nat.dvd_antisymm
  · exact (show IsPeriodicPt (M.turn ∘ M.flip) (sides S s).card z from
      (ribbon_first_return K A H B p hy _).mpr dvd_rfl).minimalPeriod_dvd
  · exact (ribbon_first_return K A H B p hy _).mp (M.face_period z)

end
end SphereSplit.SignedDarts
end

/- RibbonReadout -/
section
namespace SphereSplit.SignedDarts
open ChamberSlice Tangent SphereSplit.Polygon Set Classical Function
noncomputable section
variable {S : Finset Normal} {s t : Normal → Bool} (K : Field S) (A : Arrangement S)
variable (T : ∀ f : S,Atlas S f.val)

private theorem same_ID (hs : Simple S) (a : F S s) (b : F S t) (eq : a.val=b.val)
    (e : sideEdge S s a.val=sideEdge S t b.val) : edgeID T hs a=edgeID T hs b := by
  obtain ⟨f,hf⟩ := a; obtain ⟨g,hg⟩ := b
  change f=g at eq; subst g
  let a : F S s := ⟨f,hf⟩
  let b : F S t := ⟨f,hg⟩
  have inside := sampled a
  have also : sample a∈sideEdge S t f := e ▸ inside
  have signs (k : Normal) (hk : k∈S.erase f) : s k=t k := by
    have p := inside.1.2 k hk; have q := also.1.2 k hk
    cases u:s k <;> cases v:t k <;> simp [signedForm,u,v] at p q ⊢ <;> linarith
  have word : (fun j => s (wallList (S.erase f) j))=(fun j => t (wallList (S.erase f) j)) :=
    funext fun j => signs _ (((S.erase f).equivFin).symm j).property
  apply congrArg (edgeAt T (owner a))
  apply (T (owner a)).chart.labels_injective (wallList (S.erase f))
  have u := (actual_slot T hs a).exists.choose_spec
  have v := (actual_slot T hs b).exists.choose_spec
  exact u.trans ((congrArg (representative (T (owner a)).anchor) word).trans v.symm)

theorem id_unique (K : Field S) (A : Arrangement S) (T : ∀ f : S, Atlas S f.val) (z : Germ K) : ∃! e : PhysicalEdge T, ∃ (s : Normal → Bool) (H : Data S s)
    (d : Dart S s),germ H K d=z ∧ edgeID T H.simple d.side=e := by
  obtain ⟨s,H,a,atA⟩ := exhaust K A.simple A.span A.many z
  refine ⟨_,⟨s,H,a,atA,rfl⟩,?_⟩
  rintro e ⟨t,G,b,atB,rfl⟩
  have agree := same_origin K G H b a (atB.trans atA.symm)
  exact same_ID T A.simple _ _ agree.2.1 agree.2.2

def physicalID (z : Germ K) : PhysicalEdge T := (id_unique K A T z).exists.choose

theorem physical_germ (H : Data S s) (d : Dart S s) :
    physicalID K A T (germ H K d)=edgeID T H.simple d.side :=
  (id_unique K A T _).unique (id_unique K A T _).exists.choose_spec ⟨s,H,d,rfl,rfl⟩

/-- Every visited side embeds into genuine lifted grid darts. The Ribbon face
word commutes with advancing two incidence ticks and physical gap IDs first
return after exactly the number of sides. -/
theorem grid_bridge (H : Data S s) (B : Circuit S s) (p : Position B) {y : V} (hy : y∈Face S s) :
    let M := ribbon K A (hand H y (embed B p))
    let J := fun q : Position B => germ H K (embed B q)
    Function.Injective J ∧ (∀ k : ℕ,(M.turn ∘ M.flip)^[k] (J p)=J ((forward B)^[k] p)) ∧
    (∀ q,physicalID K A T (J q)=edgeID T H.simple q.f) ∧
    (∀ k : ℕ,physicalID K A T ((M.turn ∘ M.flip)^[k] (J p))=physicalID K A T (J p) ↔
      (sides S s).card ∣ k) ∧ M.perimeter (J p)=(sides S s).card := by
  refine ⟨(germ_injective H K).comp (embed_injective B),ribbon_orbit K A H B p hy,
    fun q => physical_germ K A T H _,?_,perimeter_eq K A H B p hy⟩
  intro k
  rw [ribbon_orbit K A H B p hy,physical_germ,physical_germ,(edge_injective T H.simple).eq_iff]
  exact (one_per_side B).1.eq_iff.trans (slot_period B p k)

end
end SphereSplit.SignedDarts
end

/- ChamberConjugacy -/
section
namespace SphereSplit.SignedDarts
open ChamberSlice Tangent SphereSplit.Polygon Set Classical Function
noncomputable section
variable {S : Finset Normal} {s : Normal → Bool}

theorem visit_all (B : Circuit S s) (p q : Position B) :
    ∃ k : Fin (sides S s).card,(forward B)^[k.val] p=q := by
  let e := (Equiv.ofBijective _ (one_per_side B)).trans (sides S s).equivFin
  let visit := fun k : Fin (sides S s).card => (forward B)^[k.val] p
  have per : minimalPeriod (forward B) p=(sides S s).card :=
    Nat.dvd_antisymm (show IsPeriodicPt (forward B) (sides S s).card p from (slot_period B p _).mpr dvd_rfl).minimalPeriod_dvd
      ((slot_period B p _).mp iterate_minimalPeriod)
  have inj : Function.Injective visit := fun i j h => Fin.ext
    ((iterate_eq_iterate_iff_of_lt_minimalPeriod (show i.val < minimalPeriod (forward B) p by rw [per]; exact i.isLt) (show j.val < minimalPeriod (forward B) p by rw [per]; exact j.isLt)).mp h)
  exact (Finite.injective_iff_surjective_of_equiv e.symm).mp inj q

theorem uniform_hand (H : Data S s) (K : Field S) (B : Circuit S s) (p q : Position B)
    {y : V} (hy : y∈Face S s) : hand H y (embed B p)=hand H y (embed B q) := by
  obtain ⟨k,rfl⟩ := visit_all B p q
  rw [← iterates B H]
  generalize k.val=n
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hand_invariant H K _ hy).symm

theorem inputs_exist (H : Data S s) :
    Nonempty (Field S) ∧ Nonempty (∀ f : S,Atlas S f.val) ∧ ∃ B : Circuit S s, Nonempty (Position B) := by
  obtain ⟨B⟩ := circuit_exists H.simple H.span H.many H.realized
  refine ⟨field_exists H.simple,⟨fun f => (Atlas.exists_atlas H.simple f.property H.many).some⟩,B,?_⟩
  let i : Fin B.n := ⟨0,by have := B.len; omega⟩
  cases e : B.order i with
  | inl f => obtain ⟨p,_⟩ := covers B f; exact ⟨p⟩
  | inr v => exact ⟨from_corner B i e⟩

theorem antipodal_volume (v x y : V) : volume (-v) (-x) (-y)= -volume v x y := by
  simp [volume_eval]; ring

/-- A single choice of handedness gives an equivariant embedding of the
whole signed chamber circuit into the literal grid Ribbon on lifted germs. -/
theorem chamber_conjugacy (H : Data S s) (K : Field S) (T : ∀ f : S,Atlas S f.val)
    (B : Circuit S s) (base : Position B) {y : V} (hy : y∈Face S s) :
    let A : Arrangement S := ⟨H.simple,H.span,H.many⟩
    let M := ribbon K A (hand H y (embed B base))
    let J := fun p : Position B => germ H K (embed B p)
    Function.Injective J ∧
    (∀ p, (M.turn ∘ M.flip) (J p)=J (forward B p)) ∧
    (∀ p, M.perimeter (J p)=(sides S s).card) ∧
    (∀ p, physicalID K A T (J p)=edgeID T H.simple p.f) ∧
    (∀ p k, physicalID K A T ((M.turn ∘ M.flip)^[k] (J p))=physicalID K A T (J p) ↔
      (sides S s).card ∣ k) := by
  let A : Arrangement S := ⟨H.simple,H.span,H.many⟩
  dsimp only
  refine ⟨(germ_injective H K).comp (embed_injective B),?_,?_,fun p => physical_germ K A T H _,?_⟩
  · intro p; rw [uniform_hand H K B base p hy]; exact ribbon_orbit K A H B p hy 1
  · intro p; rw [uniform_hand H K B base p hy]; exact perimeter_eq K A H B p hy
  · intro p k; rw [uniform_hand H K B base p hy]; exact (grid_bridge K A T H B p hy).2.2.2.1 k

end
end SphereSplit.SignedDarts
end

/- HexCertificate -/
section
/- Generated proof terms for one ball. Every fact is a derivation in RayWords. -/
namespace TwoEdge

private abbrev walk0 := Word.origin
private abbrev walk1 := Word.a walk0
private abbrev walk2 := Word.r walk0
private abbrev walk3 := Word.a walk1
private abbrev walk4 := Word.r walk1
private abbrev walk5 := Word.a walk2
private abbrev walk6 := Word.r walk2
private abbrev walk7 := Word.a walk4
private abbrev walk8 := Word.r walk4
private abbrev walk9 := Word.a walk5
private abbrev walk10 := Word.r walk5
private abbrev walk11 := Word.a walk6
private abbrev walk12 := Word.r walk6
private abbrev walk13 := Word.a walk7
private abbrev walk14 := Word.r walk7
private abbrev walk15 := Word.r walk8
private abbrev walk16 := Word.a walk10
private abbrev walk17 := Word.r walk10
private abbrev walk18 := Word.a walk11
private abbrev walk19 := Word.r walk11
private abbrev walk20 := Word.a walk12
private abbrev walk21 := Word.r walk12
private abbrev walk22 := Word.a walk14
private abbrev walk23 := Word.r walk14
private abbrev walk24 := Word.a walk15
private abbrev walk25 := Word.r walk15
private abbrev walk26 := Word.a walk16
private abbrev walk27 := Word.r walk16
private abbrev walk28 := Word.a walk17
private abbrev walk29 := Word.r walk17
private abbrev walk30 := Word.a walk19
private abbrev walk31 := Word.r walk19
private abbrev walk32 := Word.a walk20
private abbrev walk33 := Word.r walk20
private abbrev walk34 := Word.a walk21
private abbrev walk35 := Word.r walk21
private abbrev walk36 := Word.a walk22
private abbrev walk37 := Word.r walk22
private abbrev walk38 := Word.r walk23
private abbrev walk39 := Word.a walk24
private abbrev walk40 := Word.r walk24
private abbrev walk41 := Word.a walk25
private abbrev walk42 := Word.r walk25
private abbrev walk43 := Word.a walk27
private abbrev walk44 := Word.r walk27
private abbrev walk45 := Word.a walk28
private abbrev walk46 := Word.r walk28
private abbrev walk47 := Word.a walk29
private abbrev walk48 := Word.r walk29
private abbrev walk49 := Word.r walk30
private abbrev walk50 := Word.a walk31
private abbrev walk51 := Word.r walk31
private abbrev walk52 := Word.r walk32
private abbrev walk53 := Word.a walk33
private abbrev walk54 := Word.r walk33
private abbrev walk55 := Word.a walk34
private abbrev walk56 := Word.r walk34
private abbrev walk57 := Word.a walk35
private abbrev walk58 := Word.r walk35
private abbrev walk59 := Word.r walk38
private abbrev walk60 := Word.a walk40
private abbrev walk61 := Word.r walk40
private abbrev walk62 := Word.a walk41
private abbrev walk63 := Word.r walk41
private abbrev walk64 := Word.a walk42
private abbrev walk65 := Word.r walk42
private abbrev walk66 := Word.a walk43
private abbrev walk67 := Word.r walk43
private abbrev walk68 := Word.r walk44
private abbrev walk69 := Word.r walk46
private abbrev walk70 := Word.a walk47
private abbrev walk71 := Word.r walk47
private abbrev walk72 := Word.a walk48
private abbrev walk73 := Word.r walk48
private abbrev walk74 := Word.a walk49
private abbrev walk75 := Word.r walk49
private abbrev walk76 := Word.a walk50
private abbrev walk77 := Word.r walk50
private abbrev walk78 := Word.a walk51
private abbrev walk79 := Word.r walk51
private abbrev walk80 := Word.a walk52
private abbrev walk81 := Word.r walk52
private abbrev walk82 := Word.r walk53
private abbrev walk83 := Word.a walk54
private abbrev walk84 := Word.r walk54
private abbrev walk85 := Word.a walk56
private abbrev walk86 := Word.r walk56
private abbrev walk87 := Word.a walk57
private abbrev walk88 := Word.r walk57
private abbrev walk89 := Word.r walk58
private abbrev walk90 := Word.r walk59
private abbrev walk91 := Word.a walk60
private abbrev walk92 := Word.r walk60
private abbrev walk93 := Word.r walk61
private abbrev walk94 := Word.a walk63
private abbrev walk95 := Word.r walk63
private abbrev walk96 := Word.r walk64
private abbrev walk97 := Word.a walk65
private abbrev walk98 := Word.r walk65
private abbrev walk99 := Word.r walk68
private abbrev walk100 := Word.r walk69
private abbrev walk101 := Word.a walk71
private abbrev walk102 := Word.r walk71
private abbrev walk103 := Word.a walk72
private abbrev walk104 := Word.r walk72
private abbrev walk105 := Word.a walk73
private abbrev walk106 := Word.r walk73
private abbrev walk107 := Word.a walk74
private abbrev walk108 := Word.r walk74
private abbrev walk109 := Word.r walk75
private abbrev walk110 := Word.r walk77
private abbrev walk111 := Word.a walk78
private abbrev walk112 := Word.r walk78
private abbrev walk113 := Word.a walk79
private abbrev walk114 := Word.r walk79
private abbrev walk115 := Word.a walk80
private abbrev walk116 := Word.r walk80
private abbrev walk117 := Word.r walk81
private abbrev walk118 := Word.a walk82
private abbrev walk119 := Word.r walk82
private abbrev walk120 := Word.a walk83
private abbrev walk121 := Word.r walk83
private abbrev walk122 := Word.a walk84
private abbrev walk123 := Word.r walk84
private abbrev walk124 := Word.r walk85
private abbrev walk125 := Word.r walk86
private abbrev walk126 := Word.a walk88
private abbrev walk127 := Word.r walk88
private abbrev walk128 := Word.r walk90
private abbrev walk129 := Word.a walk92
private abbrev walk130 := Word.r walk93
private abbrev walk131 := Word.a walk94
private abbrev walk132 := Word.r walk94
private abbrev walk133 := Word.r walk95
private abbrev walk134 := Word.a walk96
private abbrev walk135 := Word.r walk96
private abbrev walk136 := Word.r walk97
private abbrev walk137 := Word.a walk98
private abbrev walk138 := Word.r walk98
private abbrev walk139 := Word.r walk99
private abbrev walk140 := Word.r walk100
private abbrev walk141 := Word.a walk101
private abbrev walk142 := Word.r walk101
private abbrev walk143 := Word.r walk102
private abbrev walk144 := Word.a walk104
private abbrev walk145 := Word.r walk104
private abbrev walk146 := Word.r walk105
private abbrev walk147 := Word.a walk106
private abbrev walk148 := Word.r walk106
private abbrev walk149 := Word.a walk108
private abbrev walk150 := Word.r walk110
private abbrev walk151 := Word.a walk112
private abbrev walk152 := Word.r walk112
private abbrev walk153 := Word.a walk113
private abbrev walk154 := Word.r walk113
private abbrev walk155 := Word.a walk114
private abbrev walk156 := Word.r walk114
private abbrev walk157 := Word.a walk116
private abbrev walk158 := Word.r walk117
private abbrev walk159 := Word.a walk118
private abbrev walk160 := Word.r walk118
private abbrev walk161 := Word.r walk121
private abbrev walk162 := Word.a walk122
private abbrev walk163 := Word.r walk122
private abbrev walk164 := Word.a walk123
private abbrev walk165 := Word.r walk123
private abbrev walk166 := Word.a walk124
private abbrev walk167 := Word.r walk125
private abbrev walk168 := Word.a walk126
private abbrev walk169 := Word.r walk127
private abbrev walk170 := Word.r walk129
private abbrev walk171 := Word.r walk130
private abbrev walk172 := Word.a walk132
private abbrev walk173 := Word.r walk133
private abbrev walk174 := Word.a walk134
private abbrev walk175 := Word.r walk134
private abbrev walk176 := Word.r walk135
private abbrev walk177 := Word.a walk136
private abbrev walk178 := Word.r walk136
private abbrev walk179 := Word.r walk137
private abbrev walk180 := Word.a walk138
private abbrev walk181 := Word.r walk138
private abbrev walk182 := Word.r walk139
private abbrev walk183 := Word.r walk140
private abbrev walk184 := Word.a walk142
private abbrev walk185 := Word.r walk143
private abbrev walk186 := Word.a walk144
private abbrev walk187 := Word.r walk144
private abbrev walk188 := Word.r walk145
private abbrev walk189 := Word.a walk146
private abbrev walk190 := Word.r walk146
private abbrev walk191 := Word.r walk147
private abbrev walk192 := Word.a walk148
private abbrev walk193 := Word.r walk148
private abbrev walk194 := Word.a walk149
private abbrev walk195 := Word.r walk150
private abbrev walk196 := Word.a walk151
private abbrev walk197 := Word.r walk151
private abbrev walk198 := Word.r walk152
private abbrev walk199 := Word.r walk153
private abbrev walk200 := Word.a walk154
private abbrev walk201 := Word.r walk154
private abbrev walk202 := Word.r walk155
private abbrev walk203 := Word.a walk156
private abbrev walk204 := Word.a walk157
private abbrev walk205 := Word.r walk157
private abbrev walk206 := Word.r walk158
private abbrev walk207 := Word.r walk161
private abbrev walk208 := Word.r walk162
private abbrev walk209 := Word.a walk163
private abbrev walk210 := Word.r walk163
private abbrev walk211 := Word.a walk164
private abbrev walk212 := Word.r walk164
private abbrev walk213 := Word.a walk165
private abbrev walk214 := Word.r walk165
private abbrev walk215 := Word.a walk166
private abbrev walk216 := Word.r walk166
private abbrev walk217 := Word.r walk167
private abbrev walk218 := Word.r walk169
private abbrev walk219 := Word.a walk171
private abbrev walk220 := Word.r walk171
private abbrev walk221 := Word.a walk172
private abbrev walk222 := Word.r walk172
private abbrev walk223 := Word.a walk173
private abbrev walk224 := Word.r walk173
private abbrev walk225 := Word.a walk175
private abbrev walk226 := Word.r walk176
private abbrev walk227 := Word.a walk177
private abbrev walk228 := Word.r walk177
private abbrev walk229 := Word.a walk179
private abbrev walk230 := Word.r walk179
private abbrev walk231 := Word.a walk180
private abbrev walk232 := Word.r walk180
private abbrev walk233 := Word.r walk183
private abbrev walk234 := Word.a walk184
private abbrev walk235 := Word.r walk184
private abbrev walk236 := Word.r walk185
private abbrev walk237 := Word.a walk187
private abbrev walk238 := Word.r walk187
private abbrev walk239 := Word.r walk188
private abbrev walk240 := Word.a walk189
private abbrev walk241 := Word.r walk189
private abbrev walk242 := Word.r walk190
private abbrev walk243 := Word.a walk191
private abbrev walk244 := Word.r walk191
private abbrev walk245 := Word.r walk192
private abbrev walk246 := Word.r walk195
private abbrev walk247 := Word.a walk197
private abbrev walk248 := Word.r walk197
private abbrev walk249 := Word.r walk198
private abbrev walk250 := Word.r walk199
private abbrev walk251 := Word.a walk200
private abbrev walk252 := Word.r walk200
private abbrev walk253 := Word.r walk201
private abbrev walk254 := Word.a walk202
private abbrev walk255 := Word.r walk202
private abbrev walk256 := Word.r walk203
private abbrev walk257 := Word.r walk206
private abbrev walk258 := Word.r walk207
private abbrev walk259 := Word.r walk208
private abbrev walk260 := Word.a walk209
private abbrev walk261 := Word.r walk209
private abbrev walk262 := Word.r walk210
private abbrev walk263 := Word.a walk212
private abbrev walk264 := Word.r walk212
private abbrev walk265 := Word.r walk213
private abbrev walk266 := Word.a walk217
private abbrev walk267 := Word.r walk217
private abbrev walk268 := Word.a walk218
private abbrev walk269 := Word.r walk218
private abbrev walk270 := Word.r walk219
private abbrev walk271 := Word.a walk220
private abbrev walk272 := Word.r walk220
private abbrev walk273 := Word.r walk223
private abbrev walk274 := Word.a walk224
private abbrev walk275 := Word.r walk224
private abbrev walk276 := Word.a walk225
private abbrev walk277 := Word.r walk225
private abbrev walk278 := Word.r walk226
private abbrev walk279 := Word.a walk228
private abbrev walk280 := Word.r walk229
private abbrev walk281 := Word.r walk230
private abbrev walk282 := Word.a walk232
private abbrev walk283 := Word.r walk232
private abbrev walk284 := Word.a walk236
private abbrev walk285 := Word.r walk236
private abbrev walk286 := Word.a walk237
private abbrev walk287 := Word.r walk237
private abbrev walk288 := Word.r walk238
private abbrev walk289 := Word.a walk239
private abbrev walk290 := Word.r walk239
private abbrev walk291 := Word.a walk241
private abbrev walk292 := Word.r walk242
private abbrev walk293 := Word.a walk243
private abbrev walk294 := Word.r walk243
private abbrev walk295 := Word.r walk244
private abbrev walk296 := Word.a walk245
private abbrev walk297 := Word.r walk245
private abbrev walk298 := Word.r walk246
private abbrev walk299 := Word.a walk247
private abbrev walk300 := Word.r walk247
private abbrev walk301 := Word.r walk248
private abbrev walk302 := Word.r walk249
private abbrev walk303 := Word.r walk250
private abbrev walk304 := Word.a walk252
private abbrev walk305 := Word.r walk252
private abbrev walk306 := Word.r walk253
private abbrev walk307 := Word.a walk254
private abbrev walk308 := Word.r walk254
private abbrev walk309 := Word.r walk255
private abbrev walk310 := Word.a walk256
private abbrev walk311 := Word.r walk256
private abbrev walk312 := Word.r walk258
private abbrev walk313 := Word.r walk259
private abbrev walk314 := Word.a walk261
private abbrev walk315 := Word.r walk261
private abbrev walk316 := Word.r walk262
private abbrev walk317 := Word.a walk263
private abbrev walk318 := Word.r walk263
private abbrev walk319 := Word.r walk264
private abbrev walk320 := Word.a walk265
private abbrev walk321 := Word.r walk265
private abbrev walk322 := Word.r walk266
private abbrev walk323 := Word.a walk267
private abbrev walk324 := Word.r walk267
private abbrev walk325 := Word.r walk268
private abbrev walk326 := Word.a walk269
private abbrev walk327 := Word.r walk269
private abbrev walk328 := Word.a walk272
private abbrev walk329 := Word.a walk275
private abbrev walk330 := Word.r walk275
private abbrev walk331 := Word.r walk278
private abbrev walk332 := Word.a walk279
private abbrev walk333 := Word.r walk279
private abbrev walk334 := Word.a walk280
private abbrev walk335 := Word.r walk281
private abbrev walk336 := Word.r walk282
private abbrev walk337 := Word.r walk283
private abbrev walk338 := Word.a walk285
private abbrev walk339 := Word.r walk285
private abbrev walk340 := Word.a walk290
private abbrev walk341 := Word.r walk290
private abbrev walk342 := Word.a walk291
private abbrev walk343 := Word.r walk291
private abbrev walk344 := Word.r walk292
private abbrev walk345 := Word.a walk294
private abbrev walk346 := Word.r walk295
private abbrev walk347 := Word.a walk296
private abbrev walk348 := Word.r walk296
private abbrev walk349 := Word.r walk297
private abbrev walk350 := Word.a walk302
private abbrev walk351 := Word.r walk302
private abbrev walk352 := Word.a walk304
private abbrev walk353 := Word.r walk304
private abbrev walk354 := Word.a walk306
private abbrev walk355 := Word.r walk306
private abbrev walk356 := Word.a walk308
private abbrev walk357 := Word.r walk309
private abbrev walk358 := Word.a walk310
private abbrev walk359 := Word.r walk310
private abbrev walk360 := Word.r walk311
private abbrev walk361 := Word.r walk312
private abbrev walk362 := Word.a walk314
private abbrev walk363 := Word.r walk314
private abbrev walk364 := Word.r walk316
private abbrev walk365 := Word.a walk318
private abbrev walk366 := Word.r walk319
private abbrev walk367 := Word.a walk320
private abbrev walk368 := Word.r walk320
private abbrev walk369 := Word.r walk321
private abbrev walk370 := Word.a walk322
private abbrev walk371 := Word.r walk322
private abbrev walk372 := Word.r walk323
private abbrev walk373 := Word.a walk324
private abbrev walk374 := Word.r walk324
private abbrev walk375 := Word.a walk325
private abbrev walk376 := Word.r walk325
private abbrev walk377 := Word.r walk326
private abbrev walk378 := Word.a walk327
private abbrev walk379 := Word.r walk327
private abbrev walk380 := Word.r walk328
private abbrev walk381 := Word.r walk329
private abbrev walk382 := Word.a walk330
private abbrev walk383 := Word.a walk334
private abbrev walk384 := Word.r walk334
private abbrev walk385 := Word.r walk335
private abbrev walk386 := Word.a walk336
private abbrev walk387 := Word.r walk337
private abbrev walk388 := Word.r walk338
private abbrev walk389 := Word.a walk339
private abbrev walk390 := Word.r walk340
private abbrev walk391 := Word.a walk341
private abbrev walk392 := Word.r walk344
private abbrev walk393 := Word.a walk345
private abbrev walk394 := Word.r walk345
private abbrev walk395 := Word.r walk346
private abbrev walk396 := Word.a walk348
private abbrev walk397 := Word.r walk349
private abbrev walk398 := Word.r walk350
private abbrev walk399 := Word.a walk351
private abbrev walk400 := Word.r walk354
private abbrev walk401 := Word.a walk355
private abbrev walk402 := Word.r walk355
private abbrev walk403 := Word.a walk356
private abbrev walk404 := Word.r walk356
private abbrev walk405 := Word.r walk357
private abbrev walk406 := Word.a walk359
private abbrev walk407 := Word.r walk360
private abbrev walk408 := Word.a walk364
private abbrev walk409 := Word.r walk364
private abbrev walk410 := Word.a walk365
private abbrev walk411 := Word.r walk365
private abbrev walk412 := Word.r walk366
private abbrev walk413 := Word.a walk368
private abbrev walk414 := Word.r walk369
private abbrev walk415 := Word.a walk370
private abbrev walk416 := Word.r walk370
private abbrev walk417 := Word.r walk371
private abbrev walk418 := Word.a walk372
private abbrev walk419 := Word.r walk372
private abbrev walk420 := Word.r walk373
private abbrev walk421 := Word.a walk374
private abbrev walk422 := Word.r walk374
private abbrev walk423 := Word.a walk375
private abbrev walk424 := Word.r walk375
private abbrev walk425 := Word.r walk376
private abbrev walk426 := Word.a walk377
private abbrev walk427 := Word.r walk377
private abbrev walk428 := Word.r walk378
private abbrev walk429 := Word.a walk379
private abbrev walk430 := Word.r walk379
private abbrev walk431 := Word.r walk380
private abbrev walk432 := Word.r walk381
private abbrev walk433 := Word.r walk382
private abbrev walk434 := Word.r walk385
private abbrev walk435 := Word.a walk386
private abbrev walk436 := Word.r walk386
private abbrev walk437 := Word.r walk387
private abbrev walk438 := Word.r walk388
private abbrev walk439 := Word.r walk389
private abbrev walk440 := Word.r walk390
private abbrev walk441 := Word.r walk391
private abbrev walk442 := Word.r walk395
private abbrev walk443 := Word.a walk396
private abbrev walk444 := Word.r walk396
private abbrev walk445 := Word.r walk397
private abbrev walk446 := Word.r walk398
private abbrev walk447 := Word.r walk399
private abbrev walk448 := Word.r walk400
private abbrev walk449 := Word.r walk401
private abbrev walk450 := Word.r walk405
private abbrev walk451 := Word.a walk406
private abbrev walk452 := Word.r walk406
private abbrev walk453 := Word.r walk407
private abbrev walk454 := Word.r walk408
private abbrev walk455 := Word.a walk412
private abbrev walk456 := Word.r walk412
private abbrev walk457 := Word.a walk413
private abbrev walk458 := Word.r walk413
private abbrev walk459 := Word.r walk414
private abbrev walk460 := Word.a walk416
private abbrev walk461 := Word.r walk417
private abbrev walk462 := Word.a walk418
private abbrev walk463 := Word.r walk418
private abbrev walk464 := Word.r walk419
private abbrev walk465 := Word.a walk421
private abbrev walk466 := Word.r walk421
private abbrev walk467 := Word.a walk422
private abbrev walk468 := Word.r walk422
private abbrev walk469 := Word.a walk424
private abbrev walk470 := Word.r walk425
private abbrev walk471 := Word.a walk426
private abbrev walk472 := Word.r walk426
private abbrev walk473 := Word.r walk427
private abbrev walk474 := Word.a walk428
private abbrev walk475 := Word.a walk430
private abbrev walk476 := Word.r walk430
private abbrev walk477 := Word.r walk431
private abbrev walk478 := Word.r walk432
private abbrev walk479 := Word.r walk433
private abbrev walk480 := Word.a walk437
private abbrev walk481 := Word.r walk437
private abbrev walk482 := Word.r walk438
private abbrev walk483 := Word.r walk439
private abbrev walk484 := Word.r walk440
private abbrev walk485 := Word.r walk441
private abbrev walk486 := Word.r walk445
private abbrev walk487 := Word.r walk446
private abbrev walk488 := Word.r walk447
private abbrev walk489 := Word.r walk448
private abbrev walk490 := Word.r walk449
private abbrev walk491 := Word.r walk453
private abbrev walk492 := Word.r walk454
private abbrev walk493 := Word.r walk455
private abbrev walk494 := Word.a walk456
private abbrev walk495 := Word.r walk456
private abbrev walk496 := Word.r walk459
private abbrev walk497 := Word.r walk460
private abbrev walk498 := Word.r walk461
private abbrev walk499 := Word.a walk463
private abbrev walk500 := Word.r walk466
private abbrev walk501 := Word.a walk467
private abbrev walk502 := Word.r walk467
private abbrev walk503 := Word.a walk468
private abbrev walk504 := Word.r walk468
private abbrev walk505 := Word.r walk469
private abbrev walk506 := Word.r walk470
private abbrev walk507 := Word.a walk472
private abbrev walk508 := Word.r walk473
private abbrev walk509 := Word.a walk474
private abbrev walk510 := Word.r walk474
private abbrev walk511 := Word.a walk475
private abbrev walk512 := Word.r walk475
private abbrev walk513 := Word.a walk476
private abbrev walk514 := Word.r walk476
private abbrev walk515 := Word.r walk477
private abbrev walk516 := Word.r walk478
private abbrev walk517 := Word.r walk479
private abbrev walk518 := Word.r walk480
private abbrev walk519 := Word.a walk481
private abbrev walk520 := Word.r walk481
private abbrev walk521 := Word.r walk482
private abbrev walk522 := Word.r walk483
private abbrev walk523 := Word.r walk484
private abbrev walk524 := Word.r walk485
private abbrev walk525 := Word.r walk487
private abbrev walk526 := Word.r walk488
private abbrev walk527 := Word.r walk489
private abbrev walk528 := Word.r walk490
private abbrev walk529 := Word.r walk492
private abbrev walk530 := Word.r walk493
private abbrev walk531 := Word.r walk494
private abbrev walk532 := Word.a walk495
private abbrev walk533 := Word.r walk495
private abbrev walk534 := Word.r walk498
private abbrev walk535 := Word.a walk499
private abbrev walk536 := Word.r walk499
private abbrev walk537 := Word.r walk500
private abbrev walk538 := Word.a walk502
private abbrev walk539 := Word.r walk502
private abbrev walk540 := Word.a walk503
private abbrev walk541 := Word.r walk503
private abbrev walk542 := Word.r walk506
private abbrev walk543 := Word.a walk507
private abbrev walk544 := Word.r walk507
private abbrev walk545 := Word.r walk508
private abbrev walk546 := Word.a walk510
private abbrev walk547 := Word.r walk512
private abbrev walk548 := Word.a walk513
private abbrev walk549 := Word.r walk513
private abbrev walk550 := Word.r walk515
private abbrev walk551 := Word.r walk516
private abbrev walk552 := Word.r walk517
private abbrev walk553 := Word.r walk518
private abbrev walk554 := Word.r walk519
private abbrev walk555 := Word.a walk520
private abbrev walk556 := Word.r walk520
private abbrev walk557 := Word.r walk521
private abbrev walk558 := Word.r walk522
private abbrev walk559 := Word.r walk523
private abbrev walk560 := Word.r walk524
private abbrev walk561 := Word.r walk525
private abbrev walk562 := Word.r walk526
private abbrev walk563 := Word.r walk527
private abbrev walk564 := Word.r walk528
private abbrev walk565 := Word.r walk529
private abbrev walk566 := Word.r walk530
private abbrev walk567 := Word.r walk531
private abbrev walk568 := Word.r walk532
private abbrev walk569 := Word.r walk533
private abbrev walk570 := Word.r walk537
private abbrev walk571 := Word.a walk538
private abbrev walk572 := Word.r walk538
private abbrev walk573 := Word.r walk539
private abbrev walk574 := Word.a walk541
private abbrev walk575 := Word.r walk541
private abbrev walk576 := Word.r walk545
private abbrev walk577 := Word.a walk546
private abbrev walk578 := Word.r walk546
private abbrev walk579 := Word.r walk547
private abbrev walk580 := Word.a walk549
private abbrev walk581 := Word.r walk549
private abbrev walk582 := Word.a walk556
private abbrev walk583 := Word.r walk569
private abbrev walk584 := Word.r walk570
private abbrev walk585 := Word.a walk572
private abbrev walk586 := Word.r walk573
private abbrev walk587 := Word.a walk574
private abbrev walk588 := Word.r walk574
private abbrev walk589 := Word.r walk575
private abbrev walk590 := Word.r walk579
private abbrev walk591 := Word.a walk580
private abbrev walk592 := Word.r walk580
private abbrev walk593 := Word.r walk581
private abbrev walk594 := Word.a walk582
private abbrev walk595 := Word.r walk582
private abbrev walk596 := Word.a walk583
private abbrev walk597 := Word.r walk584
private abbrev walk598 := Word.a walk585
private abbrev walk599 := Word.r walk585
private abbrev walk600 := Word.r walk586
private abbrev walk601 := Word.a walk588
private abbrev walk602 := Word.r walk589
private abbrev walk603 := Word.r walk590
private abbrev walk604 := Word.a walk592
private abbrev walk605 := Word.r walk593
private abbrev walk606 := Word.r walk595
private abbrev walk607 := Word.r walk596
private abbrev walk608 := Word.a walk600
private abbrev walk609 := Word.r walk600
private abbrev walk610 := Word.a walk601
private abbrev walk611 := Word.r walk601
private abbrev walk612 := Word.a walk602
private abbrev walk613 := Word.r walk602
private abbrev walk614 := Word.r walk603
private abbrev walk615 := Word.a walk604
private abbrev walk616 := Word.r walk604
private abbrev walk617 := Word.r walk605
private abbrev walk618 := Word.r walk606
private abbrev walk619 := Word.r walk607
private abbrev walk620 := Word.r walk608
private abbrev walk621 := Word.a walk609
private abbrev walk622 := Word.r walk609
private abbrev walk623 := Word.r walk612
private abbrev walk624 := Word.a walk613
private abbrev walk625 := Word.r walk613
private abbrev walk626 := Word.a walk617
private abbrev walk627 := Word.r walk617
private abbrev walk628 := Word.r walk618
private abbrev walk629 := Word.r walk619
private abbrev walk630 := Word.r walk620
private abbrev walk631 := Word.r walk621
private abbrev walk632 := Word.a walk622
private abbrev walk633 := Word.r walk623
private abbrev walk634 := Word.r walk624
private abbrev walk635 := Word.a walk625
private abbrev walk636 := Word.r walk625
private abbrev walk637 := Word.r walk626
private abbrev walk638 := Word.a walk627
private abbrev walk639 := Word.r walk627
private abbrev walk640 := Word.r walk628
private abbrev walk641 := Word.r walk629
private abbrev walk642 := Word.r walk630
private abbrev walk643 := Word.r walk631
private abbrev walk644 := Word.r walk632
private abbrev walk645 := Word.r walk633
private abbrev walk646 := Word.r walk634
private abbrev walk647 := Word.r walk635
private abbrev walk648 := Word.a walk636
private abbrev walk649 := Word.r walk637
private abbrev walk650 := Word.r walk638
private abbrev walk651 := Word.a walk639

abbrev Local := Fin 19
abbrev Dir := Fin 6
abbrev Pos := ℤ × ℤ
def delta : Dir → Pos := ![(1,0), (0,1), (-1,1), (-1,0), (0,-1), (1,-1)]
def localPos (x : Local) : Pos := (#[(0,0), (1,0), (0,1), (-1,1), (-1,0), (0,-1), (1,-1), (2,0), (1,1), (2,-1), (0,2), (-1,2), (-2,2), (-2,1), (-2,0), (-1,-1), (0,-2), (1,-2), (2,-2)] : Array Pos)[x.val]!
set_option maxRecDepth 8192 in
def path (x : Local) : Word := (#[(walk0), (walk15), (walk17), (walk19), (walk20), (walk217), (walk218), (walk93), (walk95), (walk387), (walk102), (walk104), (walk112), (walk113), (walk122), (walk412), (walk600), (walk602), (walk605)] : Array Word)[x.val]!
def localNext (x : Local) (d : Dir) : Nat := (#[#[1, 2, 3, 4, 5, 6], #[7, 8, 2, 0, 6, 9], #[8, 10, 11, 3, 0, 1], #[2, 11, 12, 13, 4, 0], #[0, 3, 13, 14, 15, 5], #[6, 0, 4, 15, 16, 17], #[9, 1, 0, 5, 17, 18], #[19, 19, 8, 1, 9, 19], #[19, 19, 10, 2, 1, 7], #[19, 7, 1, 6, 18, 19], #[19, 19, 19, 11, 2, 8], #[10, 19, 19, 12, 3, 2], #[11, 19, 19, 19, 13, 3], #[3, 12, 19, 19, 14, 4], #[4, 13, 19, 19, 19, 15], #[5, 4, 14, 19, 19, 16], #[17, 5, 15, 19, 19, 19], #[18, 6, 5, 16, 19, 19], #[19, 9, 6, 17, 19, 19]] : Array (Array Nat)).getD x.val #[] |>.getD d.val 99
set_option maxRecDepth 8192 in
theorem short_path : ∀ x, (path x).crossings ≤ 2 := by decide
set_option maxRecDepth 8192 in
theorem local_lookup : ∀ (x y : Local) (d : Dir), localPos x + delta d = localPos y → localNext x d = y.val := by decide

private theorem e16 : Der (walk15) (walk15) := Der.refl (walk15)
private theorem e17 : Der (walk17) (walk17) := Der.refl (walk17)
private theorem e18 : Der (walk19) (walk19) := Der.refl (walk19)
private theorem e19 : Der (walk20) (walk20) := Der.refl (walk20)
private theorem e20 : Der (walk217) (walk217) := Der.refl (walk217)
private theorem e21 : Der (walk218) (walk218) := Der.refl (walk218)
private theorem e22 : Der (walk93) (walk93) := Der.refl (walk93)
private theorem e23 : Der (walk95) (walk95) := Der.refl (walk95)
private theorem e24 : Der (walk333) (walk65) := Der.tri (walk65) (by decide)
private theorem e25 : Der (walk65) (walk333) := Der.symm e24
private theorem e26 : Der (walk42) (walk279) := Der.unturn e25
private theorem e27 : Der (walk64) (walk332) := Der.cross e26
private theorem e28 : Der (walk332) (walk228) := Der.rev (walk228)
private theorem e29 : Der (walk64) (walk228) := Der.trans e27 e28
private theorem e30 : Der (walk227) (walk136) := Der.rev (walk136)
private theorem e31 : Der (walk65) (walk1) := Der.val (walk1) (by decide)
private theorem e32 : Der (walk1) (walk65) := Der.symm e31
private theorem e33 : Der (walk3) (walk97) := Der.cross e32
private theorem e34 : Der (walk97) (walk3) := Der.symm e33
private theorem e35 : Der (walk3) (walk0) := Der.rev (walk0)
private theorem e36 : Der (walk97) (walk0) := Der.trans e34 e35
private theorem e37 : Der (walk136) (walk2) := Der.turn e36
private theorem e38 : Der (walk227) (walk2) := Der.trans e30 e37
private theorem e39 : Der (walk9) (walk2) := Der.rev (walk2)
private theorem e40 : Der (walk2) (walk9) := Der.symm e39
private theorem e41 : Der (walk227) (walk9) := Der.trans e38 e40
private theorem e42 : Der (walk177) (walk5) := Der.uncross e41
private theorem e43 : Der (walk228) (walk10) := Der.turn e42
private theorem e44 : Der (walk64) (walk10) := Der.trans e29 e43
private theorem e45 : Der (walk96) (walk17) := Der.turn e44
private theorem e46 : Der (walk128) (walk7) := Der.val (walk7) (by decide)
private theorem e47 : Der (walk98) (walk4) := Der.val (walk4) (by decide)
private theorem e48 : Der (walk4) (walk98) := Der.symm e47
private theorem e49 : Der (walk7) (walk137) := Der.cross e48
private theorem e50 : Der (walk128) (walk137) := Der.trans e46 e49
private theorem e51 : Der (walk434) (walk137) := Der.val (walk137) (by decide)
private theorem e52 : Der (walk137) (walk434) := Der.symm e51
private theorem e53 : Der (walk128) (walk434) := Der.trans e50 e52
private theorem e54 : Der (walk90) (walk385) := Der.unturn e53
private theorem e55 : Der (walk385) (walk90) := Der.symm e54
private theorem e56 : Der (walk13) (walk4) := Der.rev (walk4)
private theorem e57 : Der (walk384) (walk98) := Der.tri (walk98) (by decide)
private theorem e58 : Der (walk98) (walk384) := Der.symm e57
private theorem e59 : Der (walk4) (walk384) := Der.trans e48 e58
private theorem e60 : Der (walk1) (walk334) := Der.unturn e59
private theorem e61 : Der (walk383) (walk280) := Der.rev (walk280)
private theorem e62 : Der (walk280) (walk383) := Der.symm e61
private theorem e63 : Der (walk3) (walk383) := Der.cross e60
private theorem e64 : Der (walk383) (walk3) := Der.symm e63
private theorem e65 : Der (walk280) (walk3) := Der.trans e62 e64
private theorem e66 : Der (walk280) (walk97) := Der.trans e65 e33
private theorem e67 : Der (walk67) (walk2) := Der.tri (walk2) (by decide)
private theorem e68 : Der (walk2) (walk67) := Der.symm e67
private theorem e69 : Der (walk136) (walk67) := Der.trans e37 e68
private theorem e70 : Der (walk97) (walk43) := Der.unturn e69
private theorem e71 : Der (walk280) (walk43) := Der.trans e66 e70
private theorem e72 : Der (walk334) (walk66) := Der.cross e71
private theorem e73 : Der (walk1) (walk66) := Der.trans e60 e72
private theorem e74 : Der (walk66) (walk27) := Der.rev (walk27)
private theorem e75 : Der (walk1) (walk27) := Der.trans e73 e74
private theorem e76 : Der (walk148) (walk10) := Der.val (walk10) (by decide)
private theorem e77 : Der (walk10) (walk148) := Der.symm e76
private theorem e78 : Der (walk16) (walk192) := Der.cross e77
private theorem e79 : Der (walk27) (walk245) := Der.turn e78
private theorem e80 : Der (walk1) (walk245) := Der.trans e75 e79
private theorem e81 : Der (walk347) (walk245) := Der.rev (walk245)
private theorem e82 : Der (walk245) (walk347) := Der.symm e81
private theorem e83 : Der (walk1) (walk347) := Der.trans e80 e82
private theorem e84 : Der (walk0) (walk296) := Der.uncross e83
private theorem e85 : Der (walk296) (walk0) := Der.symm e84
private theorem e86 : Der (walk58) (walk0) := Der.val (walk0) (by decide)
private theorem e87 : Der (walk0) (walk58) := Der.symm e86
private theorem e88 : Der (walk296) (walk58) := Der.trans e85 e87
private theorem e89 : Der (walk327) (walk57) := Der.val (walk57) (by decide)
private theorem e90 : Der (walk57) (walk327) := Der.symm e89
private theorem e91 : Der (walk87) (walk378) := Der.cross e90
private theorem e92 : Der (walk378) (walk87) := Der.symm e91
private theorem e93 : Der (walk87) (walk35) := Der.rev (walk35)
private theorem e94 : Der (walk378) (walk35) := Der.trans e92 e93
private theorem e95 : Der (walk428) (walk58) := Der.turn e94
private theorem e96 : Der (walk58) (walk428) := Der.symm e95
private theorem e97 : Der (walk296) (walk428) := Der.trans e88 e96
private theorem e98 : Der (walk509) (walk428) := Der.rev (walk428)
private theorem e99 : Der (walk428) (walk509) := Der.symm e98
private theorem e100 : Der (walk296) (walk509) := Der.trans e97 e99
private theorem e101 : Der (walk245) (walk474) := Der.uncross e100
private theorem e102 : Der (walk1) (walk474) := Der.trans e80 e101
private theorem e103 : Der (walk576) (walk326) := Der.val (walk326) (by decide)
private theorem e104 : Der (walk578) (walk327) := Der.tri (walk327) (by decide)
private theorem e105 : Der (walk327) (walk578) := Der.symm e104
private theorem e106 : Der (walk269) (walk546) := Der.unturn e105
private theorem e107 : Der (walk326) (walk577) := Der.cross e106
private theorem e108 : Der (walk576) (walk577) := Der.trans e103 e107
private theorem e109 : Der (walk577) (walk510) := Der.rev (walk510)
private theorem e110 : Der (walk576) (walk510) := Der.trans e108 e109
private theorem e111 : Der (walk545) (walk474) := Der.unturn e110
private theorem e112 : Der (walk474) (walk545) := Der.symm e111
private theorem e113 : Der (walk1) (walk545) := Der.trans e102 e112
private theorem e114 : Der (walk4) (walk576) := Der.turn e113
private theorem e115 : Der (walk13) (walk576) := Der.trans e56 e114
private theorem e116 : Der (walk13) (walk326) := Der.trans e115 e103
private theorem e117 : Der (walk7) (walk269) := Der.uncross e116
private theorem e118 : Der (walk128) (walk269) := Der.trans e46 e117
private theorem e119 : Der (walk90) (walk218) := Der.unturn e118
private theorem e120 : Der (walk385) (walk218) := Der.trans e55 e119
private theorem e121 : Der (walk387) (walk387) := Der.refl (walk387)
private theorem e122 : Der (walk220) (walk24) := Der.val (walk24) (by decide)
private theorem e123 : Der (walk222) (walk25) := Der.tri (walk25) (by decide)
private theorem e124 : Der (walk25) (walk222) := Der.symm e123
private theorem e125 : Der (walk15) (walk172) := Der.unturn e124
private theorem e126 : Der (walk24) (walk221) := Der.cross e125
private theorem e127 : Der (walk220) (walk221) := Der.trans e122 e126
private theorem e128 : Der (walk221) (walk132) := Der.rev (walk132)
private theorem e129 : Der (walk220) (walk132) := Der.trans e127 e128
private theorem e130 : Der (walk171) (walk94) := Der.unturn e129
private theorem e131 : Der (walk219) (walk131) := Der.cross e130
private theorem e132 : Der (walk131) (walk63) := Der.rev (walk63)
private theorem e133 : Der (walk219) (walk63) := Der.trans e131 e132
private theorem e134 : Der (walk275) (walk41) := Der.val (walk41) (by decide)
private theorem e135 : Der (walk41) (walk275) := Der.symm e134
private theorem e136 : Der (walk62) (walk25) := Der.rev (walk25)
private theorem e137 : Der (walk25) (walk62) := Der.symm e136
private theorem e138 : Der (walk62) (walk329) := Der.cross e135
private theorem e139 : Der (walk25) (walk329) := Der.trans e137 e138
private theorem e140 : Der (walk329) (walk62) := Der.symm e138
private theorem e141 : Der (walk329) (walk25) := Der.trans e140 e136
private theorem e142 : Der (walk381) (walk42) := Der.turn e141
private theorem e143 : Der (walk277) (walk42) := Der.tri (walk42) (by decide)
private theorem e144 : Der (walk42) (walk277) := Der.symm e143
private theorem e145 : Der (walk381) (walk277) := Der.trans e142 e144
private theorem e146 : Der (walk329) (walk225) := Der.unturn e145
private theorem e147 : Der (walk25) (walk225) := Der.trans e139 e146
private theorem e148 : Der (walk41) (walk276) := Der.cross e147
private theorem e149 : Der (walk275) (walk276) := Der.trans e134 e148
private theorem e150 : Der (walk276) (walk175) := Der.rev (walk175)
private theorem e151 : Der (walk275) (walk175) := Der.trans e149 e150
private theorem e152 : Der (walk224) (walk134) := Der.unturn e151
private theorem e153 : Der (walk274) (walk174) := Der.cross e152
private theorem e154 : Der (walk174) (walk96) := Der.rev (walk96)
private theorem e155 : Der (walk274) (walk96) := Der.trans e153 e154
private theorem e156 : Der (walk274) (walk17) := Der.trans e155 e45
private theorem e157 : Der (walk45) (walk17) := Der.rev (walk17)
private theorem e158 : Der (walk17) (walk45) := Der.symm e157
private theorem e159 : Der (walk274) (walk45) := Der.trans e156 e158
private theorem e160 : Der (walk224) (walk28) := Der.uncross e159
private theorem e161 : Der (walk275) (walk46) := Der.turn e160
private theorem e162 : Der (walk41) (walk46) := Der.trans e135 e161
private theorem e163 : Der (walk63) (walk69) := Der.turn e162
private theorem e164 : Der (walk219) (walk69) := Der.trans e133 e163
private theorem e165 : Der (walk270) (walk100) := Der.turn e164
private theorem e166 : Der (walk100) (walk270) := Der.symm e165
private theorem e167 : Der (walk270) (walk95) := Der.turn e133
private theorem e168 : Der (walk100) (walk95) := Der.trans e166 e167
private theorem e169 : Der (walk102) (walk102) := Der.refl (walk102)
private theorem e170 : Der (walk104) (walk104) := Der.refl (walk104)
private theorem e171 : Der (walk394) (walk106) := Der.tri (walk106) (by decide)
private theorem e172 : Der (walk106) (walk394) := Der.symm e171
private theorem e173 : Der (walk73) (walk345) := Der.unturn e172
private theorem e174 : Der (walk105) (walk393) := Der.cross e173
private theorem e175 : Der (walk393) (walk294) := Der.rev (walk294)
private theorem e176 : Der (walk105) (walk294) := Der.trans e174 e175
private theorem e177 : Der (walk293) (walk191) := Der.rev (walk191)
private theorem e178 : Der (walk106) (walk5) := Der.val (walk5) (by decide)
private theorem e179 : Der (walk5) (walk106) := Der.symm e178
private theorem e180 : Der (walk9) (walk147) := Der.cross e179
private theorem e181 : Der (walk147) (walk9) := Der.symm e180
private theorem e182 : Der (walk147) (walk2) := Der.trans e181 e39
private theorem e183 : Der (walk191) (walk6) := Der.turn e182
private theorem e184 : Der (walk293) (walk6) := Der.trans e177 e183
private theorem e185 : Der (walk18) (walk6) := Der.rev (walk6)
private theorem e186 : Der (walk6) (walk18) := Der.symm e185
private theorem e187 : Der (walk293) (walk18) := Der.trans e184 e186
private theorem e188 : Der (walk243) (walk11) := Der.uncross e187
private theorem e189 : Der (walk294) (walk19) := Der.turn e188
private theorem e190 : Der (walk105) (walk19) := Der.trans e176 e189
private theorem e191 : Der (walk136) (walk9) := Der.trans e37 e40
private theorem e192 : Der (walk136) (walk147) := Der.trans e191 e180
private theorem e193 : Der (walk442) (walk147) := Der.val (walk147) (by decide)
private theorem e194 : Der (walk147) (walk442) := Der.symm e193
private theorem e195 : Der (walk136) (walk442) := Der.trans e192 e194
private theorem e196 : Der (walk97) (walk395) := Der.unturn e195
private theorem e197 : Der (walk395) (walk97) := Der.symm e196
private theorem e198 : Der (walk395) (walk3) := Der.trans e197 e34
private theorem e199 : Der (walk395) (walk0) := Der.trans e198 e35
private theorem e200 : Der (walk182) (walk16) := Der.val (walk16) (by decide)
private theorem e201 : Der (walk182) (walk192) := Der.trans e200 e78
private theorem e202 : Der (walk486) (walk192) := Der.val (walk192) (by decide)
private theorem e203 : Der (walk192) (walk486) := Der.symm e202
private theorem e204 : Der (walk182) (walk486) := Der.trans e201 e203
private theorem e205 : Der (walk139) (walk445) := Der.unturn e204
private theorem e206 : Der (walk99) (walk397) := Der.unturn e205
private theorem e207 : Der (walk397) (walk99) := Der.symm e206
private theorem e208 : Der (walk26) (walk10) := Der.rev (walk10)
private theorem e209 : Der (walk10) (walk26) := Der.symm e208
private theorem e210 : Der (walk64) (walk26) := Der.trans e44 e209
private theorem e211 : Der (walk42) (walk16) := Der.uncross e210
private theorem e212 : Der (walk381) (walk16) := Der.trans e142 e211
private theorem e213 : Der (walk16) (walk182) := Der.symm e200
private theorem e214 : Der (walk381) (walk182) := Der.trans e212 e213
private theorem e215 : Der (walk329) (walk139) := Der.unturn e214
private theorem e216 : Der (walk25) (walk139) := Der.trans e139 e215
private theorem e217 : Der (walk15) (walk99) := Der.unturn e216
private theorem e218 : Der (walk99) (walk15) := Der.symm e217
private theorem e219 : Der (walk397) (walk15) := Der.trans e207 e218
private theorem e220 : Der (walk331) (walk64) := Der.val (walk64) (by decide)
private theorem e221 : Der (walk331) (walk332) := Der.trans e220 e27
private theorem e222 : Der (walk331) (walk228) := Der.trans e221 e28
private theorem e223 : Der (walk278) (walk177) := Der.unturn e222
private theorem e224 : Der (walk278) (walk5) := Der.trans e223 e42
private theorem e225 : Der (walk278) (walk106) := Der.trans e224 e179
private theorem e226 : Der (walk341) (walk72) := Der.val (walk72) (by decide)
private theorem e227 : Der (walk72) (walk341) := Der.symm e226
private theorem e228 : Der (walk103) (walk391) := Der.cross e227
private theorem e229 : Der (walk391) (walk103) := Der.symm e228
private theorem e230 : Der (walk103) (walk48) := Der.rev (walk48)
private theorem e231 : Der (walk391) (walk48) := Der.trans e229 e230
private theorem e232 : Der (walk441) (walk73) := Der.turn e231
private theorem e233 : Der (walk485) (walk106) := Der.turn e232
private theorem e234 : Der (walk106) (walk485) := Der.symm e233
private theorem e235 : Der (walk278) (walk485) := Der.trans e225 e234
private theorem e236 : Der (walk285) (walk47) := Der.val (walk47) (by decide)
private theorem e237 : Der (walk47) (walk285) := Der.symm e236
private theorem e238 : Der (walk70) (walk338) := Der.cross e237
private theorem e239 : Der (walk338) (walk70) := Der.symm e238
private theorem e240 : Der (walk70) (walk29) := Der.rev (walk29)
private theorem e241 : Der (walk338) (walk29) := Der.trans e239 e240
private theorem e242 : Der (walk388) (walk48) := Der.turn e241
private theorem e243 : Der (walk48) (walk103) := Der.symm e230
private theorem e244 : Der (walk388) (walk103) := Der.trans e242 e243
private theorem e245 : Der (walk388) (walk391) := Der.trans e244 e228
private theorem e246 : Der (walk438) (walk441) := Der.turn e245
private theorem e247 : Der (walk482) (walk485) := Der.turn e246
private theorem e248 : Der (walk485) (walk482) := Der.symm e247
private theorem e249 : Der (walk278) (walk482) := Der.trans e235 e248
private theorem e250 : Der (walk331) (walk521) := Der.turn e249
private theorem e251 : Der (walk521) (walk331) := Der.symm e250
private theorem e252 : Der (walk444) (walk148) := Der.tri (walk148) (by decide)
private theorem e253 : Der (walk148) (walk444) := Der.symm e252
private theorem e254 : Der (walk106) (walk396) := Der.unturn e253
private theorem e255 : Der (walk278) (walk396) := Der.trans e225 e254
private theorem e256 : Der (walk443) (walk348) := Der.rev (walk348)
private theorem e257 : Der (walk348) (walk443) := Der.symm e256
private theorem e258 : Der (walk177) (walk106) := Der.trans e42 e179
private theorem e259 : Der (walk177) (walk396) := Der.trans e258 e254
private theorem e260 : Der (walk227) (walk443) := Der.cross e259
private theorem e261 : Der (walk443) (walk227) := Der.symm e260
private theorem e262 : Der (walk348) (walk227) := Der.trans e257 e261
private theorem e263 : Der (walk348) (walk136) := Der.trans e262 e30
private theorem e264 : Der (walk348) (walk2) := Der.trans e263 e37
private theorem e265 : Der (walk348) (walk9) := Der.trans e264 e40
private theorem e266 : Der (walk348) (walk147) := Der.trans e265 e180
private theorem e267 : Der (walk108) (walk6) := Der.tri (walk6) (by decide)
private theorem e268 : Der (walk6) (walk108) := Der.symm e267
private theorem e269 : Der (walk191) (walk108) := Der.trans e183 e268
private theorem e270 : Der (walk147) (walk74) := Der.unturn e269
private theorem e271 : Der (walk348) (walk74) := Der.trans e266 e270
private theorem e272 : Der (walk396) (walk107) := Der.cross e271
private theorem e273 : Der (walk278) (walk107) := Der.trans e255 e272
private theorem e274 : Der (walk107) (walk49) := Der.rev (walk49)
private theorem e275 : Der (walk278) (walk49) := Der.trans e273 e274
private theorem e276 : Der (walk331) (walk75) := Der.turn e275
private theorem e277 : Der (walk521) (walk75) := Der.trans e251 e276
private theorem e278 : Der (walk557) (walk109) := Der.turn e277
private theorem e279 : Der (walk109) (walk557) := Der.symm e278
private theorem e280 : Der (walk331) (walk524) := Der.turn e235
private theorem e281 : Der (walk521) (walk524) := Der.trans e251 e280
private theorem e282 : Der (walk557) (walk560) := Der.turn e281
private theorem e283 : Der (walk109) (walk560) := Der.trans e279 e282
private theorem e284 : Der (walk524) (walk331) := Der.symm e280
private theorem e285 : Der (walk524) (walk64) := Der.trans e284 e220
private theorem e286 : Der (walk524) (walk332) := Der.trans e285 e27
private theorem e287 : Der (walk524) (walk228) := Der.trans e286 e28
private theorem e288 : Der (walk524) (walk10) := Der.trans e287 e43
private theorem e289 : Der (walk524) (walk148) := Der.trans e288 e77
private theorem e290 : Der (walk560) (walk193) := Der.turn e289
private theorem e291 : Der (walk109) (walk193) := Der.trans e283 e290
private theorem e292 : Der (walk193) (walk17) := Der.val (walk17) (by decide)
private theorem e293 : Der (walk109) (walk17) := Der.trans e291 e292
private theorem e294 : Der (walk48) (walk391) := Der.trans e243 e228
private theorem e295 : Der (walk343) (walk73) := Der.tri (walk73) (by decide)
private theorem e296 : Der (walk73) (walk343) := Der.symm e295
private theorem e297 : Der (walk441) (walk343) := Der.trans e232 e296
private theorem e298 : Der (walk391) (walk291) := Der.unturn e297
private theorem e299 : Der (walk48) (walk291) := Der.trans e294 e298
private theorem e300 : Der (walk72) (walk342) := Der.cross e299
private theorem e301 : Der (walk341) (walk342) := Der.trans e226 e300
private theorem e302 : Der (walk342) (walk241) := Der.rev (walk241)
private theorem e303 : Der (walk341) (walk241) := Der.trans e301 e302
private theorem e304 : Der (walk290) (walk189) := Der.unturn e303
private theorem e305 : Der (walk340) (walk240) := Der.cross e304
private theorem e306 : Der (walk240) (walk146) := Der.rev (walk146)
private theorem e307 : Der (walk340) (walk146) := Der.trans e305 e306
private theorem e308 : Der (walk146) (walk31) := Der.turn e190
private theorem e309 : Der (walk340) (walk31) := Der.trans e307 e308
private theorem e310 : Der (walk76) (walk31) := Der.rev (walk31)
private theorem e311 : Der (walk31) (walk76) := Der.symm e310
private theorem e312 : Der (walk340) (walk76) := Der.trans e309 e311
private theorem e313 : Der (walk290) (walk50) := Der.uncross e312
private theorem e314 : Der (walk341) (walk77) := Der.turn e313
private theorem e315 : Der (walk72) (walk77) := Der.trans e227 e314
private theorem e316 : Der (walk104) (walk110) := Der.turn e315
private theorem e317 : Der (walk110) (walk104) := Der.symm e316
private theorem e318 : Der (walk112) (walk112) := Der.refl (walk112)
private theorem e319 : Der (walk113) (walk113) := Der.refl (walk113)
private theorem e320 : Der (walk450) (walk155) := Der.val (walk155) (by decide)
private theorem e321 : Der (walk452) (walk156) := Der.tri (walk156) (by decide)
private theorem e322 : Der (walk156) (walk452) := Der.symm e321
private theorem e323 : Der (walk114) (walk406) := Der.unturn e322
private theorem e324 : Der (walk155) (walk451) := Der.cross e323
private theorem e325 : Der (walk450) (walk451) := Der.trans e320 e324
private theorem e326 : Der (walk451) (walk359) := Der.rev (walk359)
private theorem e327 : Der (walk450) (walk359) := Der.trans e325 e326
private theorem e328 : Der (walk405) (walk310) := Der.unturn e327
private theorem e329 : Der (walk358) (walk256) := Der.rev (walk256)
private theorem e330 : Der (walk11) (walk149) := Der.cross e268
private theorem e331 : Der (walk149) (walk11) := Der.symm e330
private theorem e332 : Der (walk156) (walk11) := Der.val (walk11) (by decide)
private theorem e333 : Der (walk11) (walk156) := Der.symm e332
private theorem e334 : Der (walk149) (walk156) := Der.trans e331 e333
private theorem e335 : Der (walk194) (walk203) := Der.cross e334
private theorem e336 : Der (walk203) (walk194) := Der.symm e335
private theorem e337 : Der (walk194) (walk108) := Der.rev (walk108)
private theorem e338 : Der (walk203) (walk108) := Der.trans e336 e337
private theorem e339 : Der (walk203) (walk6) := Der.trans e338 e267
private theorem e340 : Der (walk256) (walk12) := Der.turn e339
private theorem e341 : Der (walk358) (walk12) := Der.trans e329 e340
private theorem e342 : Der (walk32) (walk12) := Der.rev (walk12)
private theorem e343 : Der (walk12) (walk32) := Der.symm e342
private theorem e344 : Der (walk358) (walk32) := Der.trans e341 e343
private theorem e345 : Der (walk310) (walk20) := Der.uncross e344
private theorem e346 : Der (walk405) (walk20) := Der.trans e328 e345
private theorem e347 : Der (walk108) (walk194) := Der.symm e337
private theorem e348 : Der (walk191) (walk194) := Der.trans e269 e347
private theorem e349 : Der (walk191) (walk203) := Der.trans e348 e335
private theorem e350 : Der (walk491) (walk203) := Der.val (walk203) (by decide)
private theorem e351 : Der (walk203) (walk491) := Der.symm e350
private theorem e352 : Der (walk191) (walk491) := Der.trans e349 e351
private theorem e353 : Der (walk147) (walk453) := Der.unturn e352
private theorem e354 : Der (walk453) (walk147) := Der.symm e353
private theorem e355 : Der (walk453) (walk9) := Der.trans e354 e181
private theorem e356 : Der (walk453) (walk2) := Der.trans e355 e39
private theorem e357 : Der (walk89) (walk2) := Der.val (walk2) (by decide)
private theorem e358 : Der (walk2) (walk89) := Der.symm e357
private theorem e359 : Der (walk453) (walk89) := Der.trans e356 e358
private theorem e360 : Der (walk407) (walk58) := Der.unturn e359
private theorem e361 : Der (walk407) (walk0) := Der.trans e360 e86
private theorem e362 : Der (walk178) (walk191) := Der.turn e192
private theorem e363 : Der (walk178) (walk6) := Der.trans e362 e183
private theorem e364 : Der (walk178) (walk108) := Der.trans e363 e268
private theorem e365 : Der (walk178) (walk194) := Der.trans e364 e347
private theorem e366 : Der (walk178) (walk203) := Der.trans e365 e335
private theorem e367 : Der (walk256) (walk32) := Der.trans e340 e343
private theorem e368 : Der (walk257) (walk32) := Der.val (walk32) (by decide)
private theorem e369 : Der (walk32) (walk257) := Der.symm e368
private theorem e370 : Der (walk256) (walk257) := Der.trans e367 e369
private theorem e371 : Der (walk203) (walk206) := Der.unturn e370
private theorem e372 : Der (walk178) (walk206) := Der.trans e366 e371
private theorem e373 : Der (walk136) (walk158) := Der.unturn e372
private theorem e374 : Der (walk158) (walk136) := Der.symm e373
private theorem e375 : Der (walk158) (walk2) := Der.trans e374 e37
private theorem e376 : Der (walk158) (walk89) := Der.trans e375 e358
private theorem e377 : Der (walk395) (walk58) := Der.trans e199 e87
private theorem e378 : Der (walk395) (walk428) := Der.trans e377 e96
private theorem e379 : Der (walk346) (walk378) := Der.unturn e378
private theorem e380 : Der (walk346) (walk87) := Der.trans e379 e92
private theorem e381 : Der (walk346) (walk35) := Der.trans e380 e93
private theorem e382 : Der (walk267) (walk34) := Der.val (walk34) (by decide)
private theorem e383 : Der (walk34) (walk267) := Der.symm e382
private theorem e384 : Der (walk55) (walk323) := Der.cross e383
private theorem e385 : Der (walk323) (walk55) := Der.symm e384
private theorem e386 : Der (walk55) (walk21) := Der.rev (walk21)
private theorem e387 : Der (walk323) (walk21) := Der.trans e385 e386
private theorem e388 : Der (walk372) (walk35) := Der.turn e387
private theorem e389 : Der (walk35) (walk372) := Der.symm e388
private theorem e390 : Der (walk346) (walk372) := Der.trans e381 e389
private theorem e391 : Der (walk395) (walk419) := Der.turn e390
private theorem e392 : Der (walk419) (walk395) := Der.symm e391
private theorem e393 : Der (walk419) (walk97) := Der.trans e392 e197
private theorem e394 : Der (walk419) (walk3) := Der.trans e393 e34
private theorem e395 : Der (walk419) (walk0) := Der.trans e394 e35
private theorem e396 : Der (walk419) (walk58) := Der.trans e395 e87
private theorem e397 : Der (walk464) (walk89) := Der.turn e396
private theorem e398 : Der (walk89) (walk464) := Der.symm e397
private theorem e399 : Der (walk158) (walk464) := Der.trans e376 e398
private theorem e400 : Der (walk117) (walk419) := Der.unturn e399
private theorem e401 : Der (walk117) (walk395) := Der.trans e400 e392
private theorem e402 : Der (walk117) (walk97) := Der.trans e401 e197
private theorem e403 : Der (walk117) (walk3) := Der.trans e402 e34
private theorem e404 : Der (walk117) (walk0) := Der.trans e403 e35
private theorem e405 : Der (walk392) (walk105) := Der.val (walk105) (by decide)
private theorem e406 : Der (walk392) (walk393) := Der.trans e405 e174
private theorem e407 : Der (walk392) (walk294) := Der.trans e406 e175
private theorem e408 : Der (walk344) (walk243) := Der.unturn e407
private theorem e409 : Der (walk160) (walk12) := Der.tri (walk12) (by decide)
private theorem e410 : Der (walk12) (walk160) := Der.symm e409
private theorem e411 : Der (walk256) (walk160) := Der.trans e340 e410
private theorem e412 : Der (walk203) (walk118) := Der.unturn e411
private theorem e413 : Der (walk191) (walk118) := Der.trans e349 e412
private theorem e414 : Der (walk243) (walk159) := Der.cross e413
private theorem e415 : Der (walk344) (walk159) := Der.trans e408 e414
private theorem e416 : Der (walk159) (walk82) := Der.rev (walk82)
private theorem e417 : Der (walk344) (walk82) := Der.trans e415 e416
private theorem e418 : Der (walk392) (walk119) := Der.turn e417
private theorem e419 : Der (walk119) (walk392) := Der.symm e418
private theorem e420 : Der (walk119) (walk105) := Der.trans e419 e405
private theorem e421 : Der (walk119) (walk393) := Der.trans e420 e174
private theorem e422 : Der (walk119) (walk294) := Der.trans e421 e175
private theorem e423 : Der (walk119) (walk19) := Der.trans e422 e189
private theorem e424 : Der (walk402) (walk113) := Der.val (walk113) (by decide)
private theorem e425 : Der (walk153) (walk79) := Der.rev (walk79)
private theorem e426 : Der (walk79) (walk153) := Der.symm e425
private theorem e427 : Der (walk199) (walk114) := Der.turn e425
private theorem e428 : Der (walk404) (walk114) := Der.tri (walk114) (by decide)
private theorem e429 : Der (walk114) (walk404) := Der.symm e428
private theorem e430 : Der (walk199) (walk404) := Der.trans e427 e429
private theorem e431 : Der (walk153) (walk356) := Der.unturn e430
private theorem e432 : Der (walk79) (walk356) := Der.trans e426 e431
private theorem e433 : Der (walk113) (walk403) := Der.cross e432
private theorem e434 : Der (walk402) (walk403) := Der.trans e424 e433
private theorem e435 : Der (walk403) (walk308) := Der.rev (walk308)
private theorem e436 : Der (walk402) (walk308) := Der.trans e434 e435
private theorem e437 : Der (walk355) (walk254) := Der.unturn e436
private theorem e438 : Der (walk401) (walk307) := Der.cross e437
private theorem e439 : Der (walk307) (walk202) := Der.rev (walk202)
private theorem e440 : Der (walk401) (walk202) := Der.trans e438 e439
private theorem e441 : Der (walk155) (walk359) := Der.trans e324 e326
private theorem e442 : Der (walk359) (walk33) := Der.turn e345
private theorem e443 : Der (walk155) (walk33) := Der.trans e441 e442
private theorem e444 : Der (walk202) (walk54) := Der.turn e443
private theorem e445 : Der (walk401) (walk54) := Der.trans e440 e444
private theorem e446 : Der (walk120) (walk54) := Der.rev (walk54)
private theorem e447 : Der (walk54) (walk120) := Der.symm e446
private theorem e448 : Der (walk401) (walk120) := Der.trans e445 e447
private theorem e449 : Der (walk355) (walk83) := Der.uncross e448
private theorem e450 : Der (walk402) (walk121) := Der.turn e449
private theorem e451 : Der (walk121) (walk402) := Der.symm e450
private theorem e452 : Der (walk121) (walk113) := Der.trans e451 e424
private theorem e453 : Der (walk122) (walk122) := Der.refl (walk122)
private theorem e454 : Der (walk412) (walk412) := Der.refl (walk412)
private theorem e455 : Der (walk204) (walk116) := Der.rev (walk116)
private theorem e456 : Der (walk116) (walk204) := Der.symm e455
private theorem e457 : Der (walk205) (walk20) := Der.tri (walk20) (by decide)
private theorem e458 : Der (walk214) (walk20) := Der.val (walk20) (by decide)
private theorem e459 : Der (walk20) (walk214) := Der.symm e458
private theorem e460 : Der (walk205) (walk214) := Der.trans e457 e459
private theorem e461 : Der (walk157) (walk165) := Der.unturn e460
private theorem e462 : Der (walk204) (walk213) := Der.cross e461
private theorem e463 : Der (walk116) (walk213) := Der.trans e456 e462
private theorem e464 : Der (walk496) (walk213) := Der.val (walk213) (by decide)
private theorem e465 : Der (walk213) (walk496) := Der.symm e464
private theorem e466 : Der (walk116) (walk496) := Der.trans e463 e465
private theorem e467 : Der (walk80) (walk459) := Der.unturn e466
private theorem e468 : Der (walk459) (walk80) := Der.symm e467
private theorem e469 : Der (walk115) (walk52) := Der.rev (walk52)
private theorem e470 : Der (walk52) (walk21) := Der.turn e342
private theorem e471 : Der (walk115) (walk21) := Der.trans e469 e470
private theorem e472 : Der (walk21) (walk55) := Der.symm e386
private theorem e473 : Der (walk115) (walk55) := Der.trans e471 e472
private theorem e474 : Der (walk80) (walk34) := Der.uncross e473
private theorem e475 : Der (walk459) (walk34) := Der.trans e468 e474
private theorem e476 : Der (walk459) (walk267) := Der.trans e475 e383
private theorem e477 : Der (walk414) (walk217) := Der.unturn e476
private theorem e478 : Der (walk36) (walk14) := Der.rev (walk14)
private theorem e479 : Der (walk14) (walk36) := Der.symm e478
private theorem e480 : Der (walk37) (walk0) := Der.tri (walk0) (by decide)
private theorem e481 : Der (walk0) (walk3) := Der.symm e35
private theorem e482 : Der (walk37) (walk3) := Der.trans e480 e481
private theorem e483 : Der (walk37) (walk97) := Der.trans e482 e33
private theorem e484 : Der (walk37) (walk395) := Der.trans e483 e196
private theorem e485 : Der (walk22) (walk346) := Der.unturn e484
private theorem e486 : Der (walk22) (walk378) := Der.trans e485 e379
private theorem e487 : Der (walk22) (walk87) := Der.trans e486 e92
private theorem e488 : Der (walk22) (walk35) := Der.trans e487 e93
private theorem e489 : Der (walk22) (walk372) := Der.trans e488 e389
private theorem e490 : Der (walk36) (walk418) := Der.cross e489
private theorem e491 : Der (walk14) (walk418) := Der.trans e479 e490
private theorem e492 : Der (walk534) (walk266) := Der.val (walk266) (by decide)
private theorem e493 : Der (walk536) (walk267) := Der.tri (walk267) (by decide)
private theorem e494 : Der (walk267) (walk536) := Der.symm e493
private theorem e495 : Der (walk217) (walk499) := Der.unturn e494
private theorem e496 : Der (walk266) (walk535) := Der.cross e495
private theorem e497 : Der (walk534) (walk535) := Der.trans e492 e496
private theorem e498 : Der (walk535) (walk463) := Der.rev (walk463)
private theorem e499 : Der (walk534) (walk463) := Der.trans e497 e498
private theorem e500 : Der (walk498) (walk418) := Der.unturn e499
private theorem e501 : Der (walk418) (walk498) := Der.symm e500
private theorem e502 : Der (walk14) (walk498) := Der.trans e491 e501
private theorem e503 : Der (walk7) (walk461) := Der.unturn e502
private theorem e504 : Der (walk128) (walk461) := Der.trans e46 e503
private theorem e505 : Der (walk90) (walk417) := Der.unturn e504
private theorem e506 : Der (walk417) (walk90) := Der.symm e505
private theorem e507 : Der (walk417) (walk218) := Der.trans e506 e119
private theorem e508 : Der (walk324) (walk56) := Der.val (walk56) (by decide)
private theorem e509 : Der (walk56) (walk324) := Der.symm e508
private theorem e510 : Der (walk85) (walk373) := Der.cross e509
private theorem e511 : Der (walk124) (walk420) := Der.turn e510
private theorem e512 : Der (walk420) (walk124) := Der.symm e511
private theorem e513 : Der (walk215) (walk124) := Der.rev (walk124)
private theorem e514 : Der (walk124) (walk215) := Der.symm e513
private theorem e515 : Der (walk420) (walk215) := Der.trans e512 e514
private theorem e516 : Der (walk216) (walk21) := Der.tri (walk21) (by decide)
private theorem e517 : Der (walk21) (walk216) := Der.symm e516
private theorem e518 : Der (walk52) (walk216) := Der.trans e470 e517
private theorem e519 : Der (walk32) (walk166) := Der.unturn e518
private theorem e520 : Der (walk256) (walk166) := Der.trans e367 e519
private theorem e521 : Der (walk310) (walk215) := Der.cross e520
private theorem e522 : Der (walk215) (walk310) := Der.symm e521
private theorem e523 : Der (walk420) (walk310) := Der.trans e515 e522
private theorem e524 : Der (walk420) (walk20) := Der.trans e523 e345
private theorem e525 : Der (walk456) (walk164) := Der.val (walk164) (by decide)
private theorem e526 : Der (walk211) (walk123) := Der.rev (walk123)
private theorem e527 : Der (walk123) (walk211) := Der.symm e526
private theorem e528 : Der (walk164) (walk456) := Der.symm e525
private theorem e529 : Der (walk211) (walk494) := Der.cross e528
private theorem e530 : Der (walk123) (walk494) := Der.trans e527 e529
private theorem e531 : Der (walk494) (walk211) := Der.symm e529
private theorem e532 : Der (walk494) (walk123) := Der.trans e531 e526
private theorem e533 : Der (walk531) (walk165) := Der.turn e532
private theorem e534 : Der (walk458) (walk165) := Der.tri (walk165) (by decide)
private theorem e535 : Der (walk165) (walk458) := Der.symm e534
private theorem e536 : Der (walk531) (walk458) := Der.trans e533 e535
private theorem e537 : Der (walk494) (walk413) := Der.unturn e536
private theorem e538 : Der (walk123) (walk413) := Der.trans e530 e537
private theorem e539 : Der (walk164) (walk457) := Der.cross e538
private theorem e540 : Der (walk456) (walk457) := Der.trans e525 e539
private theorem e541 : Der (walk457) (walk368) := Der.rev (walk368)
private theorem e542 : Der (walk456) (walk368) := Der.trans e540 e541
private theorem e543 : Der (walk412) (walk320) := Der.unturn e542
private theorem e544 : Der (walk455) (walk367) := Der.cross e543
private theorem e545 : Der (walk367) (walk265) := Der.rev (walk265)
private theorem e546 : Der (walk455) (walk265) := Der.trans e544 e545
private theorem e547 : Der (walk213) (walk204) := Der.symm e462
private theorem e548 : Der (walk213) (walk116) := Der.trans e547 e455
private theorem e549 : Der (walk116) (walk56) := Der.turn e474
private theorem e550 : Der (walk213) (walk56) := Der.trans e548 e549
private theorem e551 : Der (walk265) (walk86) := Der.turn e550
private theorem e552 : Der (walk455) (walk86) := Der.trans e546 e551
private theorem e553 : Der (walk374) (walk86) := Der.val (walk86) (by decide)
private theorem e554 : Der (walk86) (walk374) := Der.symm e553
private theorem e555 : Der (walk455) (walk374) := Der.trans e552 e554
private theorem e556 : Der (walk465) (walk374) := Der.rev (walk374)
private theorem e557 : Der (walk374) (walk465) := Der.symm e556
private theorem e558 : Der (walk455) (walk465) := Der.trans e555 e557
private theorem e559 : Der (walk412) (walk421) := Der.uncross e558
private theorem e560 : Der (walk421) (walk412) := Der.symm e559
private theorem e561 : Der (walk600) (walk600) := Der.refl (walk600)
private theorem e562 : Der (walk602) (walk602) := Der.refl (walk602)
private theorem e563 : Der (walk170) (walk15) := Der.tri (walk15) (by decide)
private theorem e564 : Der (walk15) (walk170) := Der.symm e563
private theorem e565 : Der (walk8) (walk129) := Der.unturn e564
private theorem e566 : Der (walk129) (walk8) := Der.symm e565
private theorem e567 : Der (walk138) (walk8) := Der.val (walk8) (by decide)
private theorem e568 : Der (walk8) (walk138) := Der.symm e567
private theorem e569 : Der (walk129) (walk138) := Der.trans e566 e568
private theorem e570 : Der (walk231) (walk138) := Der.rev (walk138)
private theorem e571 : Der (walk138) (walk231) := Der.symm e570
private theorem e572 : Der (walk129) (walk231) := Der.trans e569 e571
private theorem e573 : Der (walk92) (walk180) := Der.uncross e572
private theorem e574 : Der (walk481) (walk180) := Der.val (walk180) (by decide)
private theorem e575 : Der (walk180) (walk481) := Der.symm e574
private theorem e576 : Der (walk92) (walk481) := Der.trans e573 e575
private theorem e577 : Der (walk60) (walk437) := Der.unturn e576
private theorem e578 : Der (walk437) (walk60) := Der.symm e577
private theorem e579 : Der (walk4) (walk326) := Der.trans e114 e103
private theorem e580 : Der (walk8) (walk377) := Der.turn e579
private theorem e581 : Der (walk129) (walk377) := Der.trans e566 e580
private theorem e582 : Der (walk471) (walk377) := Der.rev (walk377)
private theorem e583 : Der (walk377) (walk471) := Der.symm e582
private theorem e584 : Der (walk129) (walk471) := Der.trans e581 e583
private theorem e585 : Der (walk92) (walk426) := Der.uncross e584
private theorem e586 : Der (walk542) (walk268) := Der.val (walk268) (by decide)
private theorem e587 : Der (walk544) (walk269) := Der.tri (walk269) (by decide)
private theorem e588 : Der (walk269) (walk544) := Der.symm e587
private theorem e589 : Der (walk218) (walk507) := Der.unturn e588
private theorem e590 : Der (walk268) (walk543) := Der.cross e589
private theorem e591 : Der (walk542) (walk543) := Der.trans e586 e590
private theorem e592 : Der (walk543) (walk472) := Der.rev (walk472)
private theorem e593 : Der (walk542) (walk472) := Der.trans e591 e592
private theorem e594 : Der (walk506) (walk426) := Der.unturn e593
private theorem e595 : Der (walk426) (walk506) := Der.symm e594
private theorem e596 : Der (walk92) (walk506) := Der.trans e585 e595
private theorem e597 : Der (walk60) (walk470) := Der.unturn e596
private theorem e598 : Der (walk437) (walk470) := Der.trans e578 e597
private theorem e599 : Der (walk387) (walk425) := Der.unturn e598
private theorem e600 : Der (walk425) (walk387) := Der.symm e599
private theorem e601 : Der (walk15) (walk427) := Der.turn e580
private theorem e602 : Der (walk427) (walk15) := Der.symm e601
private theorem e603 : Der (walk428) (walk0) := Der.trans e95 e86
private theorem e604 : Der (walk379) (walk88) := Der.val (walk88) (by decide)
private theorem e605 : Der (walk88) (walk379) := Der.symm e604
private theorem e606 : Der (walk126) (walk429) := Der.cross e605
private theorem e607 : Der (walk429) (walk126) := Der.symm e606
private theorem e608 : Der (walk266) (walk463) := Der.trans e496 e498
private theorem e609 : Der (walk462) (walk372) := Der.rev (walk372)
private theorem e610 : Der (walk462) (walk35) := Der.trans e609 e388
private theorem e611 : Der (walk35) (walk87) := Der.symm e93
private theorem e612 : Der (walk462) (walk87) := Der.trans e610 e611
private theorem e613 : Der (walk418) (walk57) := Der.uncross e612
private theorem e614 : Der (walk463) (walk88) := Der.turn e613
private theorem e615 : Der (walk266) (walk88) := Der.trans e608 e614
private theorem e616 : Der (walk168) (walk88) := Der.rev (walk88)
private theorem e617 : Der (walk88) (walk168) := Der.symm e616
private theorem e618 : Der (walk266) (walk168) := Der.trans e615 e617
private theorem e619 : Der (walk217) (walk126) := Der.uncross e618
private theorem e620 : Der (walk126) (walk217) := Der.symm e619
private theorem e621 : Der (walk429) (walk217) := Der.trans e607 e620
private theorem e622 : Der (walk497) (walk217) := Der.tri (walk217) (by decide)
private theorem e623 : Der (walk217) (walk497) := Der.symm e622
private theorem e624 : Der (walk167) (walk460) := Der.unturn e623
private theorem e625 : Der (walk460) (walk167) := Der.symm e624
private theorem e626 : Der (walk468) (walk167) := Der.val (walk167) (by decide)
private theorem e627 : Der (walk167) (walk468) := Der.symm e626
private theorem e628 : Der (walk460) (walk468) := Der.trans e625 e627
private theorem e629 : Der (walk540) (walk468) := Der.rev (walk468)
private theorem e630 : Der (walk468) (walk540) := Der.symm e629
private theorem e631 : Der (walk460) (walk540) := Der.trans e628 e630
private theorem e632 : Der (walk416) (walk503) := Der.uncross e631
private theorem e633 : Der (walk625) (walk503) := Der.val (walk503) (by decide)
private theorem e634 : Der (walk503) (walk625) := Der.symm e633
private theorem e635 : Der (walk416) (walk625) := Der.trans e632 e634
private theorem e636 : Der (walk370) (walk613) := Der.unturn e635
private theorem e637 : Der (walk613) (walk370) := Der.symm e636
private theorem e638 : Der (walk415) (walk322) := Der.rev (walk322)
private theorem e639 : Der (walk322) (walk127) := Der.turn e615
private theorem e640 : Der (walk415) (walk127) := Der.trans e638 e639
private theorem e641 : Der (walk430) (walk127) := Der.val (walk127) (by decide)
private theorem e642 : Der (walk127) (walk430) := Der.symm e641
private theorem e643 : Der (walk415) (walk430) := Der.trans e640 e642
private theorem e644 : Der (walk511) (walk430) := Der.rev (walk430)
private theorem e645 : Der (walk430) (walk511) := Der.symm e644
private theorem e646 : Der (walk415) (walk511) := Der.trans e643 e645
private theorem e647 : Der (walk370) (walk475) := Der.uncross e646
private theorem e648 : Der (walk613) (walk475) := Der.trans e637 e647
private theorem e649 : Der (walk614) (walk475) := Der.val (walk475) (by decide)
private theorem e650 : Der (walk475) (walk614) := Der.symm e649
private theorem e651 : Der (walk613) (walk614) := Der.trans e648 e650
private theorem e652 : Der (walk602) (walk603) := Der.unturn e651
private theorem e653 : Der (walk603) (walk602) := Der.symm e652
private theorem e654 : Der (walk605) (walk605) := Der.refl (walk605)
private theorem e655 : Der (walk24) (walk220) := Der.symm e122
private theorem e656 : Der (walk39) (walk271) := Der.cross e655
private theorem e657 : Der (walk271) (walk39) := Der.symm e656
private theorem e658 : Der (walk39) (walk15) := Der.rev (walk15)
private theorem e659 : Der (walk271) (walk15) := Der.trans e657 e658
private theorem e660 : Der (walk272) (walk40) := Der.val (walk40) (by decide)
private theorem e661 : Der (walk40) (walk272) := Der.symm e660
private theorem e662 : Der (walk60) (walk328) := Der.cross e661
private theorem e663 : Der (walk92) (walk380) := Der.turn e662
private theorem e664 : Der (walk380) (walk92) := Der.symm e663
private theorem e665 : Der (walk380) (walk180) := Der.trans e664 e573
private theorem e666 : Der (walk431) (walk232) := Der.turn e665
private theorem e667 : Der (walk477) (walk283) := Der.turn e666
private theorem e668 : Der (walk515) (walk337) := Der.turn e667
private theorem e669 : Der (walk550) (walk387) := Der.turn e668
private theorem e670 : Der (walk233) (walk28) := Der.val (walk28) (by decide)
private theorem e671 : Der (walk28) (walk233) := Der.symm e670
private theorem e672 : Der (walk224) (walk233) := Der.trans e160 e671
private theorem e673 : Der (walk173) (walk183) := Der.unturn e672
private theorem e674 : Der (walk235) (walk29) := Der.tri (walk29) (by decide)
private theorem e675 : Der (walk29) (walk235) := Der.symm e674
private theorem e676 : Der (walk17) (walk184) := Der.unturn e675
private theorem e677 : Der (walk28) (walk234) := Der.cross e676
private theorem e678 : Der (walk233) (walk234) := Der.trans e670 e677
private theorem e679 : Der (walk234) (walk142) := Der.rev (walk142)
private theorem e680 : Der (walk233) (walk142) := Der.trans e678 e679
private theorem e681 : Der (walk183) (walk101) := Der.unturn e680
private theorem e682 : Der (walk173) (walk101) := Der.trans e673 e681
private theorem e683 : Der (walk223) (walk141) := Der.cross e682
private theorem e684 : Der (walk141) (walk71) := Der.rev (walk71)
private theorem e685 : Der (walk223) (walk71) := Der.trans e683 e684
private theorem e686 : Der (walk273) (walk102) := Der.turn e685
private theorem e687 : Der (walk432) (walk65) := Der.turn e142
private theorem e688 : Der (walk65) (walk432) := Der.symm e687
private theorem e689 : Der (walk1) (walk432) := Der.trans e32 e688
private theorem e690 : Der (walk4) (walk478) := Der.turn e689
private theorem e691 : Der (walk478) (walk4) := Der.symm e690
private theorem e692 : Der (walk478) (walk98) := Der.trans e691 e48
private theorem e693 : Der (walk516) (walk138) := Der.turn e692
private theorem e694 : Der (walk138) (walk516) := Der.symm e693
private theorem e695 : Der (walk8) (walk516) := Der.trans e568 e694
private theorem e696 : Der (walk15) (walk551) := Der.turn e695
private theorem e697 : Der (walk551) (walk15) := Der.symm e696
private theorem e698 : Der (walk24) (walk132) := Der.trans e126 e128
private theorem e699 : Der (walk330) (walk63) := Der.val (walk63) (by decide)
private theorem e700 : Der (walk63) (walk330) := Der.symm e699
private theorem e701 : Der (walk94) (walk382) := Der.cross e700
private theorem e702 : Der (walk132) (walk433) := Der.turn e701
private theorem e703 : Der (walk24) (walk433) := Der.trans e698 e702
private theorem e704 : Der (walk40) (walk479) := Der.turn e703
private theorem e705 : Der (walk61) (walk517) := Der.turn e704
private theorem e706 : Der (walk93) (walk552) := Der.turn e705
private theorem e707 : Der (walk552) (walk93) := Der.symm e706
private theorem e708 : Der (walk91) (walk40) := Der.rev (walk40)
private theorem e709 : Der (walk40) (walk91) := Der.symm e708
private theorem e710 : Der (walk91) (walk480) := Der.cross e577
private theorem e711 : Der (walk40) (walk480) := Der.trans e709 e710
private theorem e712 : Der (walk61) (walk518) := Der.turn e711
private theorem e713 : Der (walk93) (walk553) := Der.turn e712
private theorem e714 : Der (walk553) (walk93) := Der.symm e713
private theorem e715 : Der (walk231) (walk519) := Der.cross e575
private theorem e716 : Der (walk519) (walk231) := Der.symm e715
private theorem e717 : Der (walk519) (walk138) := Der.trans e716 e570
private theorem e718 : Der (walk554) (walk181) := Der.turn e717
private theorem e719 : Der (walk181) (walk15) := Der.val (walk15) (by decide)
private theorem e720 : Der (walk554) (walk15) := Der.trans e718 e719
private theorem e721 : Der (walk520) (walk232) := Der.val (walk232) (by decide)
private theorem e722 : Der (walk232) (walk520) := Der.symm e721
private theorem e723 : Der (walk282) (walk555) := Der.cross e722
private theorem e724 : Der (walk555) (walk282) := Der.symm e723
private theorem e725 : Der (walk436) (walk138) := Der.tri (walk138) (by decide)
private theorem e726 : Der (walk138) (walk436) := Der.symm e725
private theorem e727 : Der (walk98) (walk386) := Der.unturn e726
private theorem e728 : Der (walk4) (walk386) := Der.trans e48 e727
private theorem e729 : Der (walk7) (walk435) := Der.cross e728
private theorem e730 : Der (walk128) (walk435) := Der.trans e46 e729
private theorem e731 : Der (walk435) (walk336) := Der.rev (walk336)
private theorem e732 : Der (walk128) (walk336) := Der.trans e730 e731
private theorem e733 : Der (walk90) (walk282) := Der.unturn e732
private theorem e734 : Der (walk282) (walk90) := Der.symm e733
private theorem e735 : Der (walk555) (walk90) := Der.trans e724 e734
private theorem e736 : Der (walk555) (walk218) := Der.trans e735 e119
private theorem e737 : Der (walk594) (walk556) := Der.rev (walk556)
private theorem e738 : Der (walk556) (walk283) := Der.val (walk283) (by decide)
private theorem e739 : Der (walk594) (walk283) := Der.trans e737 e738
private theorem e740 : Der (walk283) (walk477) := Der.symm e667
private theorem e741 : Der (walk594) (walk477) := Der.trans e739 e740
private theorem e742 : Der (walk380) (walk426) := Der.trans e664 e585
private theorem e743 : Der (walk380) (walk506) := Der.trans e742 e595
private theorem e744 : Der (walk431) (walk542) := Der.turn e743
private theorem e745 : Der (walk431) (walk268) := Der.trans e744 e586
private theorem e746 : Der (walk477) (walk325) := Der.turn e745
private theorem e747 : Der (walk594) (walk325) := Der.trans e741 e746
private theorem e748 : Der (walk423) (walk325) := Der.rev (walk325)
private theorem e749 : Der (walk325) (walk423) := Der.symm e748
private theorem e750 : Der (walk594) (walk423) := Der.trans e747 e749
private theorem e751 : Der (walk582) (walk375) := Der.uncross e750
private theorem e752 : Der (walk595) (walk424) := Der.turn e751
private theorem e753 : Der (walk505) (walk218) := Der.tri (walk218) (by decide)
private theorem e754 : Der (walk218) (walk505) := Der.symm e753
private theorem e755 : Der (walk169) (walk469) := Der.unturn e754
private theorem e756 : Der (walk469) (walk169) := Der.symm e755
private theorem e757 : Der (walk476) (walk169) := Der.val (walk169) (by decide)
private theorem e758 : Der (walk169) (walk476) := Der.symm e757
private theorem e759 : Der (walk469) (walk476) := Der.trans e756 e758
private theorem e760 : Der (walk548) (walk476) := Der.rev (walk476)
private theorem e761 : Der (walk476) (walk548) := Der.symm e760
private theorem e762 : Der (walk469) (walk548) := Der.trans e759 e761
private theorem e763 : Der (walk424) (walk513) := Der.uncross e762
private theorem e764 : Der (walk595) (walk513) := Der.trans e752 e763
private theorem e765 : Der (walk606) (walk549) := Der.turn e764
private theorem e766 : Der (walk591) (walk549) := Der.rev (walk549)
private theorem e767 : Der (walk549) (walk591) := Der.symm e766
private theorem e768 : Der (walk606) (walk591) := Der.trans e765 e767
private theorem e769 : Der (walk616) (walk476) := Der.tri (walk476) (by decide)
private theorem e770 : Der (walk476) (walk616) := Der.symm e769
private theorem e771 : Der (walk430) (walk604) := Der.unturn e770
private theorem e772 : Der (walk475) (walk615) := Der.cross e771
private theorem e773 : Der (walk614) (walk615) := Der.trans e649 e772
private theorem e774 : Der (walk615) (walk592) := Der.rev (walk592)
private theorem e775 : Der (walk614) (walk592) := Der.trans e773 e774
private theorem e776 : Der (walk603) (walk580) := Der.unturn e775
private theorem e777 : Der (walk602) (walk580) := Der.trans e652 e776
private theorem e778 : Der (walk612) (walk591) := Der.cross e777
private theorem e779 : Der (walk591) (walk612) := Der.symm e778
private theorem e780 : Der (walk606) (walk612) := Der.trans e768 e779
private theorem e781 : Der (walk618) (walk623) := Der.turn e780
private theorem e782 : Der (walk628) (walk633) := Der.turn e781
private theorem e783 : Der (walk640) (walk645) := Der.turn e782
private theorem e784 : Der (walk612) (walk549) := Der.trans e778 e766
private theorem e785 : Der (walk623) (walk581) := Der.turn e784
private theorem e786 : Der (walk633) (walk593) := Der.turn e785
private theorem e787 : Der (walk645) (walk605) := Der.turn e786
private theorem e788 : Der (walk640) (walk605) := Der.trans e783 e787
private theorem e789 : Der (walk29) (walk70) := Der.symm e240
private theorem e790 : Der (walk29) (walk338) := Der.trans e789 e238
private theorem e791 : Der (walk287) (walk48) := Der.tri (walk48) (by decide)
private theorem e792 : Der (walk48) (walk287) := Der.symm e791
private theorem e793 : Der (walk388) (walk287) := Der.trans e242 e792
private theorem e794 : Der (walk338) (walk237) := Der.unturn e793
private theorem e795 : Der (walk29) (walk237) := Der.trans e790 e794
private theorem e796 : Der (walk47) (walk286) := Der.cross e795
private theorem e797 : Der (walk285) (walk286) := Der.trans e236 e796
private theorem e798 : Der (walk286) (walk187) := Der.rev (walk187)
private theorem e799 : Der (walk285) (walk187) := Der.trans e797 e798
private theorem e800 : Der (walk236) (walk144) := Der.unturn e799
private theorem e801 : Der (walk284) (walk186) := Der.cross e800
private theorem e802 : Der (walk186) (walk104) := Der.rev (walk104)
private theorem e803 : Der (walk284) (walk104) := Der.trans e801 e802
private theorem e804 : Der (walk557) (walk193) := Der.trans e282 e290
private theorem e805 : Der (walk557) (walk17) := Der.trans e804 e292
private theorem e806 : Der (walk28) (walk142) := Der.trans e677 e679
private theorem e807 : Der (walk339) (walk71) := Der.val (walk71) (by decide)
private theorem e808 : Der (walk71) (walk339) := Der.symm e807
private theorem e809 : Der (walk101) (walk389) := Der.cross e808
private theorem e810 : Der (walk142) (walk439) := Der.turn e809
private theorem e811 : Der (walk28) (walk439) := Der.trans e806 e810
private theorem e812 : Der (walk46) (walk483) := Der.turn e811
private theorem e813 : Der (walk69) (walk522) := Der.turn e812
private theorem e814 : Der (walk100) (walk558) := Der.turn e813
private theorem e815 : Der (walk558) (walk100) := Der.symm e814
private theorem e816 : Der (walk558) (walk270) := Der.trans e815 e166
private theorem e817 : Der (walk558) (walk95) := Der.trans e816 e167
private theorem e818 : Der (walk47) (walk187) := Der.trans e796 e798
private theorem e819 : Der (walk71) (walk238) := Der.turn e818
private theorem e820 : Der (walk102) (walk288) := Der.turn e819
private theorem e821 : Der (walk288) (walk102) := Der.symm e820
private theorem e822 : Der (walk298) (walk50) := Der.val (walk50) (by decide)
private theorem e823 : Der (walk50) (walk298) := Der.symm e822
private theorem e824 : Der (walk290) (walk298) := Der.trans e313 e823
private theorem e825 : Der (walk239) (walk246) := Der.unturn e824
private theorem e826 : Der (walk300) (walk51) := Der.tri (walk51) (by decide)
private theorem e827 : Der (walk51) (walk300) := Der.symm e826
private theorem e828 : Der (walk31) (walk247) := Der.unturn e827
private theorem e829 : Der (walk50) (walk299) := Der.cross e828
private theorem e830 : Der (walk298) (walk299) := Der.trans e822 e829
private theorem e831 : Der (walk299) (walk197) := Der.rev (walk197)
private theorem e832 : Der (walk298) (walk197) := Der.trans e830 e831
private theorem e833 : Der (walk246) (walk151) := Der.unturn e832
private theorem e834 : Der (walk239) (walk151) := Der.trans e825 e833
private theorem e835 : Der (walk289) (walk196) := Der.cross e834
private theorem e836 : Der (walk196) (walk112) := Der.rev (walk112)
private theorem e837 : Der (walk289) (walk112) := Der.trans e835 e836
private theorem e838 : Der (walk390) (walk190) := Der.turn e307
private theorem e839 : Der (walk440) (walk242) := Der.turn e838
private theorem e840 : Der (walk484) (walk292) := Der.turn e839
private theorem e841 : Der (walk523) (walk344) := Der.turn e840
private theorem e842 : Der (walk559) (walk392) := Der.turn e841
private theorem e843 : Der (walk559) (walk105) := Der.trans e842 e405
private theorem e844 : Der (walk559) (walk393) := Der.trans e843 e174
private theorem e845 : Der (walk559) (walk294) := Der.trans e844 e175
private theorem e846 : Der (walk559) (walk19) := Der.trans e845 e189
private theorem e847 : Der (walk560) (walk17) := Der.trans e290 e292
private theorem e848 : Der (walk50) (walk197) := Der.trans e829 e831
private theorem e849 : Der (walk77) (walk248) := Der.turn e848
private theorem e850 : Der (walk110) (walk301) := Der.turn e849
private theorem e851 : Der (walk301) (walk110) := Der.symm e850
private theorem e852 : Der (walk301) (walk104) := Der.trans e851 e317
private theorem e853 : Der (walk351) (walk78) := Der.val (walk78) (by decide)
private theorem e854 : Der (walk111) (walk51) := Der.rev (walk51)
private theorem e855 : Der (walk51) (walk111) := Der.symm e854
private theorem e856 : Der (walk78) (walk351) := Der.symm e853
private theorem e857 : Der (walk111) (walk399) := Der.cross e856
private theorem e858 : Der (walk51) (walk399) := Der.trans e855 e857
private theorem e859 : Der (walk399) (walk111) := Der.symm e857
private theorem e860 : Der (walk399) (walk51) := Der.trans e859 e854
private theorem e861 : Der (walk447) (walk79) := Der.turn e860
private theorem e862 : Der (walk353) (walk79) := Der.tri (walk79) (by decide)
private theorem e863 : Der (walk79) (walk353) := Der.symm e862
private theorem e864 : Der (walk447) (walk353) := Der.trans e861 e863
private theorem e865 : Der (walk399) (walk304) := Der.unturn e864
private theorem e866 : Der (walk51) (walk304) := Der.trans e858 e865
private theorem e867 : Der (walk78) (walk352) := Der.cross e866
private theorem e868 : Der (walk351) (walk352) := Der.trans e853 e867
private theorem e869 : Der (walk352) (walk252) := Der.rev (walk252)
private theorem e870 : Der (walk351) (walk252) := Der.trans e868 e869
private theorem e871 : Der (walk302) (walk200) := Der.unturn e870
private theorem e872 : Der (walk350) (walk251) := Der.cross e871
private theorem e873 : Der (walk251) (walk154) := Der.rev (walk154)
private theorem e874 : Der (walk350) (walk154) := Der.trans e872 e873
private theorem e875 : Der (walk398) (walk201) := Der.turn e874
private theorem e876 : Der (walk446) (walk253) := Der.turn e875
private theorem e877 : Der (walk487) (walk306) := Der.turn e876
private theorem e878 : Der (walk525) (walk355) := Der.turn e877
private theorem e879 : Der (walk561) (walk402) := Der.turn e878
private theorem e880 : Der (walk561) (walk113) := Der.trans e879 e424
private theorem e881 : Der (walk344) (walk11) := Der.trans e408 e188
private theorem e882 : Der (walk344) (walk156) := Der.trans e881 e333
private theorem e883 : Der (walk250) (walk156) := Der.turn e427
private theorem e884 : Der (walk156) (walk250) := Der.symm e883
private theorem e885 : Der (walk344) (walk250) := Der.trans e882 e884
private theorem e886 : Der (walk447) (walk153) := Der.trans e861 e426
private theorem e887 : Der (walk488) (walk199) := Der.turn e886
private theorem e888 : Der (walk526) (walk250) := Der.turn e887
private theorem e889 : Der (walk250) (walk526) := Der.symm e888
private theorem e890 : Der (walk344) (walk526) := Der.trans e885 e889
private theorem e891 : Der (walk392) (walk562) := Der.turn e890
private theorem e892 : Der (walk562) (walk392) := Der.symm e891
private theorem e893 : Der (walk562) (walk105) := Der.trans e892 e405
private theorem e894 : Der (walk562) (walk393) := Der.trans e893 e174
private theorem e895 : Der (walk562) (walk294) := Der.trans e894 e175
private theorem e896 : Der (walk562) (walk19) := Der.trans e895 e189
private theorem e897 : Der (walk392) (walk303) := Der.turn e885
private theorem e898 : Der (walk303) (walk392) := Der.symm e897
private theorem e899 : Der (walk303) (walk105) := Der.trans e898 e405
private theorem e900 : Der (walk303) (walk393) := Der.trans e899 e174
private theorem e901 : Der (walk303) (walk294) := Der.trans e900 e175
private theorem e902 : Der (walk303) (walk19) := Der.trans e901 e189
private theorem e903 : Der (walk78) (walk252) := Der.trans e867 e869
private theorem e904 : Der (walk112) (walk305) := Der.turn e903
private theorem e905 : Der (walk305) (walk112) := Der.symm e904
private theorem e906 : Der (walk361) (walk83) := Der.val (walk83) (by decide)
private theorem e907 : Der (walk83) (walk361) := Der.symm e906
private theorem e908 : Der (walk355) (walk361) := Der.trans e449 e907
private theorem e909 : Der (walk306) (walk312) := Der.unturn e908
private theorem e910 : Der (walk363) (walk84) := Der.tri (walk84) (by decide)
private theorem e911 : Der (walk84) (walk363) := Der.symm e910
private theorem e912 : Der (walk54) (walk314) := Der.unturn e911
private theorem e913 : Der (walk83) (walk362) := Der.cross e912
private theorem e914 : Der (walk361) (walk362) := Der.trans e906 e913
private theorem e915 : Der (walk362) (walk261) := Der.rev (walk261)
private theorem e916 : Der (walk361) (walk261) := Der.trans e914 e915
private theorem e917 : Der (walk312) (walk209) := Der.unturn e916
private theorem e918 : Der (walk306) (walk209) := Der.trans e909 e917
private theorem e919 : Der (walk354) (walk260) := Der.cross e918
private theorem e920 : Der (walk260) (walk163) := Der.rev (walk163)
private theorem e921 : Der (walk354) (walk163) := Der.trans e919 e920
private theorem e922 : Der (walk400) (walk210) := Der.turn e921
private theorem e923 : Der (walk448) (walk262) := Der.turn e922
private theorem e924 : Der (walk489) (walk316) := Der.turn e923
private theorem e925 : Der (walk527) (walk364) := Der.turn e924
private theorem e926 : Der (walk563) (walk409) := Der.turn e925
private theorem e927 : Der (walk409) (walk122) := Der.val (walk122) (by decide)
private theorem e928 : Der (walk563) (walk122) := Der.trans e926 e927
private theorem e929 : Der (walk449) (walk255) := Der.turn e440
private theorem e930 : Der (walk490) (walk309) := Der.turn e929
private theorem e931 : Der (walk528) (walk357) := Der.turn e930
private theorem e932 : Der (walk564) (walk405) := Der.turn e931
private theorem e933 : Der (walk564) (walk310) := Der.trans e932 e328
private theorem e934 : Der (walk564) (walk20) := Der.trans e933 e345
private theorem e935 : Der (walk165) (walk531) := Der.symm e533
private theorem e936 : Der (walk157) (walk531) := Der.trans e461 e935
private theorem e937 : Der (walk162) (walk84) := Der.rev (walk84)
private theorem e938 : Der (walk208) (walk123) := Der.turn e937
private theorem e939 : Der (walk208) (walk211) := Der.trans e938 e527
private theorem e940 : Der (walk208) (walk494) := Der.trans e939 e529
private theorem e941 : Der (walk259) (walk531) := Der.turn e940
private theorem e942 : Der (walk531) (walk259) := Der.symm e941
private theorem e943 : Der (walk157) (walk259) := Der.trans e936 e942
private theorem e944 : Der (walk205) (walk313) := Der.turn e943
private theorem e945 : Der (walk313) (walk205) := Der.symm e944
private theorem e946 : Der (walk313) (walk20) := Der.trans e945 e457
private theorem e947 : Der (walk83) (walk261) := Der.trans e913 e915
private theorem e948 : Der (walk121) (walk315) := Der.turn e947
private theorem e949 : Der (walk315) (walk121) := Der.symm e948
private theorem e950 : Der (walk315) (walk402) := Der.trans e949 e451
private theorem e951 : Der (walk315) (walk113) := Der.trans e950 e424
private theorem e952 : Der (walk84) (walk162) := Der.symm e937
private theorem e953 : Der (walk411) (walk123) := Der.tri (walk123) (by decide)
private theorem e954 : Der (walk123) (walk411) := Der.symm e953
private theorem e955 : Der (walk208) (walk411) := Der.trans e938 e954
private theorem e956 : Der (walk162) (walk365) := Der.unturn e955
private theorem e957 : Der (walk84) (walk365) := Der.trans e952 e956
private theorem e958 : Der (walk122) (walk410) := Der.cross e957
private theorem e959 : Der (walk409) (walk410) := Der.trans e927 e958
private theorem e960 : Der (walk410) (walk318) := Der.rev (walk318)
private theorem e961 : Der (walk409) (walk318) := Der.trans e959 e960
private theorem e962 : Der (walk364) (walk263) := Der.unturn e961
private theorem e963 : Der (walk408) (walk317) := Der.cross e962
private theorem e964 : Der (walk317) (walk212) := Der.rev (walk212)
private theorem e965 : Der (walk408) (walk212) := Der.trans e963 e964
private theorem e966 : Der (walk454) (walk264) := Der.turn e965
private theorem e967 : Der (walk492) (walk319) := Der.turn e966
private theorem e968 : Der (walk529) (walk366) := Der.turn e967
private theorem e969 : Der (walk565) (walk412) := Der.turn e968
private theorem e970 : Der (walk493) (walk321) := Der.turn e546
private theorem e971 : Der (walk530) (walk369) := Der.turn e970
private theorem e972 : Der (walk566) (walk414) := Der.turn e971
private theorem e973 : Der (walk566) (walk217) := Der.trans e972 e477
private theorem e974 : Der (walk205) (walk567) := Der.turn e936
private theorem e975 : Der (walk567) (walk205) := Der.symm e974
private theorem e976 : Der (walk567) (walk20) := Der.trans e975 e457
private theorem e977 : Der (walk495) (walk212) := Der.val (walk212) (by decide)
private theorem e978 : Der (walk212) (walk495) := Der.symm e977
private theorem e979 : Der (walk263) (walk532) := Der.cross e978
private theorem e980 : Der (walk318) (walk568) := Der.turn e979
private theorem e981 : Der (walk568) (walk318) := Der.symm e980
private theorem e982 : Der (walk318) (walk410) := Der.symm e960
private theorem e983 : Der (walk568) (walk410) := Der.trans e981 e982
private theorem e984 : Der (walk410) (walk122) := Der.symm e958
private theorem e985 : Der (walk568) (walk122) := Der.trans e983 e984
private theorem e986 : Der (walk583) (walk366) := Der.val (walk366) (by decide)
private theorem e987 : Der (walk597) (walk421) := Der.val (walk421) (by decide)
private theorem e988 : Der (walk421) (walk597) := Der.symm e987
private theorem e989 : Der (walk412) (walk597) := Der.trans e559 e988
private theorem e990 : Der (walk366) (walk584) := Der.unturn e989
private theorem e991 : Der (walk583) (walk584) := Der.trans e986 e990
private theorem e992 : Der (walk422) (walk125) := Der.val (walk125) (by decide)
private theorem e993 : Der (walk125) (walk422) := Der.symm e992
private theorem e994 : Der (walk599) (walk422) := Der.tri (walk422) (by decide)
private theorem e995 : Der (walk422) (walk599) := Der.symm e994
private theorem e996 : Der (walk125) (walk599) := Der.trans e993 e995
private theorem e997 : Der (walk86) (walk585) := Der.unturn e996
private theorem e998 : Der (walk374) (walk585) := Der.trans e553 e997
private theorem e999 : Der (walk421) (walk598) := Der.cross e998
private theorem e1000 : Der (walk597) (walk598) := Der.trans e987 e999
private theorem e1001 : Der (walk598) (walk572) := Der.rev (walk572)
private theorem e1002 : Der (walk597) (walk572) := Der.trans e1000 e1001
private theorem e1003 : Der (walk584) (walk538) := Der.unturn e1002
private theorem e1004 : Der (walk583) (walk538) := Der.trans e991 e1003
private theorem e1005 : Der (walk596) (walk571) := Der.cross e1004
private theorem e1006 : Der (walk571) (walk502) := Der.rev (walk502)
private theorem e1007 : Der (walk596) (walk502) := Der.trans e1005 e1006
private theorem e1008 : Der (walk607) (walk539) := Der.turn e1007
private theorem e1009 : Der (walk619) (walk573) := Der.turn e1008
private theorem e1010 : Der (walk629) (walk586) := Der.turn e1009
private theorem e1011 : Der (walk641) (walk600) := Der.turn e1010
private theorem e1012 : Der (walk609) (walk467) := Der.val (walk467) (by decide)
private theorem e1013 : Der (walk501) (walk422) := Der.rev (walk422)
private theorem e1014 : Der (walk422) (walk501) := Der.symm e1013
private theorem e1015 : Der (walk467) (walk609) := Der.symm e1012
private theorem e1016 : Der (walk501) (walk621) := Der.cross e1015
private theorem e1017 : Der (walk422) (walk621) := Der.trans e1014 e1016
private theorem e1018 : Der (walk621) (walk501) := Der.symm e1016
private theorem e1019 : Der (walk621) (walk422) := Der.trans e1018 e1013
private theorem e1020 : Der (walk631) (walk468) := Der.turn e1019
private theorem e1021 : Der (walk611) (walk468) := Der.tri (walk468) (by decide)
private theorem e1022 : Der (walk468) (walk611) := Der.symm e1021
private theorem e1023 : Der (walk631) (walk611) := Der.trans e1020 e1022
private theorem e1024 : Der (walk621) (walk601) := Der.unturn e1023
private theorem e1025 : Der (walk422) (walk601) := Der.trans e1017 e1024
private theorem e1026 : Der (walk467) (walk610) := Der.cross e1025
private theorem e1027 : Der (walk609) (walk610) := Der.trans e1012 e1026
private theorem e1028 : Der (walk610) (walk588) := Der.rev (walk588)
private theorem e1029 : Der (walk609) (walk588) := Der.trans e1027 e1028
private theorem e1030 : Der (walk600) (walk574) := Der.unturn e1029
private theorem e1031 : Der (walk608) (walk587) := Der.cross e1030
private theorem e1032 : Der (walk587) (walk541) := Der.rev (walk541)
private theorem e1033 : Der (walk608) (walk541) := Der.trans e1031 e1032
private theorem e1034 : Der (walk620) (walk575) := Der.turn e1033
private theorem e1035 : Der (walk630) (walk589) := Der.turn e1034
private theorem e1036 : Der (walk642) (walk602) := Der.turn e1035
private theorem e1037 : Der (walk468) (walk631) := Der.symm e1020
private theorem e1038 : Der (walk167) (walk631) := Der.trans e627 e1037
private theorem e1039 : Der (walk217) (walk643) := Der.turn e1038
private theorem e1040 : Der (walk643) (walk217) := Der.symm e1039
private theorem e1041 : Der (walk622) (walk502) := Der.val (walk502) (by decide)
private theorem e1042 : Der (walk502) (walk622) := Der.symm e1041
private theorem e1043 : Der (walk538) (walk632) := Der.cross e1042
private theorem e1044 : Der (walk572) (walk644) := Der.turn e1043
private theorem e1045 : Der (walk644) (walk572) := Der.symm e1044
private theorem e1046 : Der (walk572) (walk598) := Der.symm e1001
private theorem e1047 : Der (walk644) (walk598) := Der.trans e1045 e1046
private theorem e1048 : Der (walk598) (walk421) := Der.symm e999
private theorem e1049 : Der (walk644) (walk421) := Der.trans e1047 e1048
private theorem e1050 : Der (walk644) (walk412) := Der.trans e1049 e560
private theorem e1051 : Der (walk322) (walk415) := Der.symm e638
private theorem e1052 : Der (walk415) (walk624) := Der.cross e636
private theorem e1053 : Der (walk322) (walk624) := Der.trans e1051 e1052
private theorem e1054 : Der (walk371) (walk634) := Der.turn e1053
private theorem e1055 : Der (walk417) (walk646) := Der.turn e1054
private theorem e1056 : Der (walk646) (walk417) := Der.symm e1055
private theorem e1057 : Der (walk646) (walk90) := Der.trans e1056 e506
private theorem e1058 : Der (walk646) (walk218) := Der.trans e1057 e119
private theorem e1059 : Der (walk540) (walk635) := Der.cross e634
private theorem e1060 : Der (walk635) (walk540) := Der.symm e1059
private theorem e1061 : Der (walk635) (walk468) := Der.trans e1060 e629
private theorem e1062 : Der (walk647) (walk504) := Der.turn e1061
private theorem e1063 : Der (walk504) (walk217) := Der.val (walk217) (by decide)
private theorem e1064 : Der (walk647) (walk217) := Der.trans e1062 e1063
private theorem e1065 : Der (walk636) (walk541) := Der.val (walk541) (by decide)
private theorem e1066 : Der (walk541) (walk636) := Der.symm e1065
private theorem e1067 : Der (walk574) (walk648) := Der.cross e1066
private theorem e1068 : Der (walk648) (walk574) := Der.symm e1067
private theorem e1069 : Der (walk574) (walk600) := Der.symm e1030
private theorem e1070 : Der (walk648) (walk600) := Der.trans e1068 e1069
private theorem e1071 : Der (walk627) (walk513) := Der.val (walk513) (by decide)
private theorem e1072 : Der (walk513) (walk627) := Der.symm e1071
private theorem e1073 : Der (walk424) (walk627) := Der.trans e763 e1072
private theorem e1074 : Der (walk375) (walk617) := Der.unturn e1073
private theorem e1075 : Der (walk423) (walk626) := Der.cross e1074
private theorem e1076 : Der (walk325) (walk626) := Der.trans e749 e1075
private theorem e1077 : Der (walk376) (walk637) := Der.turn e1076
private theorem e1078 : Der (walk425) (walk649) := Der.turn e1077
private theorem e1079 : Der (walk649) (walk425) := Der.symm e1078
private theorem e1080 : Der (walk649) (walk387) := Der.trans e1079 e600
private theorem e1081 : Der (walk548) (walk638) := Der.cross e1072
private theorem e1082 : Der (walk638) (walk548) := Der.symm e1081
private theorem e1083 : Der (walk638) (walk476) := Der.trans e1082 e760
private theorem e1084 : Der (walk650) (walk514) := Der.turn e1083
private theorem e1085 : Der (walk514) (walk218) := Der.val (walk218) (by decide)
private theorem e1086 : Der (walk650) (walk218) := Der.trans e1084 e1085
private theorem e1087 : Der (walk639) (walk549) := Der.val (walk549) (by decide)
private theorem e1088 : Der (walk549) (walk639) := Der.symm e1087
private theorem e1089 : Der (walk580) (walk651) := Der.cross e1088
private theorem e1090 : Der (walk651) (walk580) := Der.symm e1089
private theorem e1091 : Der (walk580) (walk603) := Der.symm e776
private theorem e1092 : Der (walk651) (walk603) := Der.trans e1090 e1091
private theorem e1093 : Der (walk651) (walk602) := Der.trans e1092 e653

private def Entry (x : Local) (d : Dir) : Prop :=
  if h : localNext x d < 19 then Der ((path x).move d) (path ⟨localNext x d,h⟩) else True
private theorem row0 (d : Dir) : Entry 0 d := by
  fin_cases d
  · exact e16
  · exact e17
  · exact e18
  · exact e19
  · exact e20
  · exact e21
private theorem row1 (d : Dir) : Entry 1 d := by
  fin_cases d
  · exact e22
  · exact e23
  · exact e45
  · exact e36
  · exact e120
  · exact e121
private theorem row2 (d : Dir) : Entry 2 d := by
  fin_cases d
  · exact e168
  · exact e169
  · exact e170
  · exact e190
  · exact e199
  · exact e219
private theorem row3 (d : Dir) : Entry 3 d := by
  fin_cases d
  · exact e293
  · exact e317
  · exact e318
  · exact e319
  · exact e346
  · exact e361
private theorem row4 (d : Dir) : Entry 4 d := by
  fin_cases d
  · exact e404
  · exact e423
  · exact e452
  · exact e453
  · exact e454
  · exact e477
private theorem row5 (d : Dir) : Entry 5 d := by
  fin_cases d
  · exact e507
  · exact e395
  · exact e524
  · exact e560
  · exact e561
  · exact e562
private theorem row6 (d : Dir) : Entry 6 d := by
  fin_cases d
  · exact e600
  · exact e602
  · exact e603
  · exact e621
  · exact e653
  · exact e654
private theorem row7 (d : Dir) : Entry 7 d := by
  fin_cases d
  · exact True.intro
  · exact True.intro
  · exact e167
  · exact e659
  · exact e669
  · exact True.intro
private theorem row8 (d : Dir) : Entry 8 d := by
  fin_cases d
  · exact True.intro
  · exact True.intro
  · exact e686
  · exact e156
  · exact e697
  · exact e707
private theorem row9 (d : Dir) : Entry 9 d := by
  fin_cases d
  · exact True.intro
  · exact e714
  · exact e720
  · exact e736
  · exact e788
  · exact True.intro
private theorem row10 (d : Dir) : Entry 10 d := by
  fin_cases d
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact e803
  · exact e805
  · exact e817
private theorem row11 (d : Dir) : Entry 11 d := by
  fin_cases d
  · exact e821
  · exact True.intro
  · exact True.intro
  · exact e837
  · exact e846
  · exact e847
private theorem row12 (d : Dir) : Entry 12 d := by
  fin_cases d
  · exact e852
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact e880
  · exact e896
private theorem row13 (d : Dir) : Entry 13 d := by
  fin_cases d
  · exact e902
  · exact e905
  · exact True.intro
  · exact True.intro
  · exact e928
  · exact e934
private theorem row14 (d : Dir) : Entry 14 d := by
  fin_cases d
  · exact e946
  · exact e951
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact e969
private theorem row15 (d : Dir) : Entry 15 d := by
  fin_cases d
  · exact e973
  · exact e976
  · exact e985
  · exact True.intro
  · exact True.intro
  · exact e1011
private theorem row16 (d : Dir) : Entry 16 d := by
  fin_cases d
  · exact e1036
  · exact e1040
  · exact e1050
  · exact True.intro
  · exact True.intro
  · exact True.intro
private theorem row17 (d : Dir) : Entry 17 d := by
  fin_cases d
  · exact e787
  · exact e1058
  · exact e1064
  · exact e1070
  · exact True.intro
  · exact True.intro
private theorem row18 (d : Dir) : Entry 18 d := by
  fin_cases d
  · exact True.intro
  · exact e1080
  · exact e1086
  · exact e1093
  · exact True.intro
  · exact True.intro

set_option maxRecDepth 8192 in
private theorem entries (x : Local) (d : Dir) : Entry x d := by
  fin_cases x
  · exact row0 d
  · exact row1 d
  · exact row2 d
  · exact row3 d
  · exact row4 d
  · exact row5 d
  · exact row6 d
  · exact row7 d
  · exact row8 d
  · exact row9 d
  · exact row10 d
  · exact row11 d
  · exact row12 d
  · exact row13 d
  · exact row14 d
  · exact row15 d
  · exact row16 d
  · exact row17 d
  · exact row18 d

set_option maxRecDepth 8192 in
theorem local_move (x y : Local) (d : Dir) (a : localPos x + delta d = localPos y) :
    Der ((path x).move d) (path y) := by
  have e := entries x d
  simpa [Entry,local_lookup x y d a,y.isLt] using e
end TwoEdge
end

/- LatticeData -/
section
/- Finite lattice coordinates and candidate lookup witnesses. -/
namespace TwoEdge

abbrev Site := Fin 24
abbrev Overlap := Fin 14
def pos (x : Site) : Pos := (#[(-2,-1), (-2,0), (-2,1), (-2,2), (-1,-2), (-1,-1), (-1,0), (-1,1), (-1,2), (0,-3), (0,-2), (0,-1), (0,0), (0,1), (0,2), (1,-3), (1,-2), (1,-1), (1,0), (1,1), (2,-3), (2,-2), (2,-1), (2,0)] : Array (Pos))[x.val]!
def asLeft (x : Site) : Local := (#[0, 14, 13, 12, 0, 15, 4, 3, 11, 0, 16, 5, 0, 2, 10, 0, 17, 6, 1, 8, 0, 18, 9, 7] : Array (Local))[x.val]!
def asRight (x : Site) : Local := (#[14, 13, 12, 0, 15, 4, 3, 11, 0, 16, 5, 0, 2, 10, 0, 17, 6, 1, 8, 0, 18, 9, 7, 0] : Array (Local))[x.val]!
def shared (x : Overlap) : Site := (#[11, 17, 12, 6, 5, 10, 16, 22, 18, 21, 13, 7, 2, 1] : Array (Site))[x.val]!
def treeParent (x : Overlap) : Overlap := (#[0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 2, 3, 3] : Array (Overlap))[x.val]!
def treeDir (x : Overlap) : Dir := (#[0, 0, 1, 2, 3, 4, 5, 0, 1, 5, 1, 2, 2, 3] : Array (Dir))[x.val]!
def shift (v : Pos) : Pos := (v.1,v.2-1)
abbrev InLeft (x : Site) := localPos (asLeft x) = pos x
abbrev InRight (x : Site) := shift (localPos (asRight x)) = pos x
abbrev Adj (x : Site) (d : Dir) (y : Site) := pos x + delta d = pos y
def siteNext (x : Site) (d : Dir) : Nat := (#[#[5, 1, 24, 24, 24, 4], #[6, 2, 24, 24, 0, 5], #[7, 3, 24, 24, 1, 6], #[8, 24, 24, 24, 2, 7], #[10, 5, 0, 24, 24, 9], #[11, 6, 1, 0, 4, 10], #[12, 7, 2, 1, 5, 11], #[13, 8, 3, 2, 6, 12], #[14, 24, 24, 3, 7, 13], #[15, 10, 4, 24, 24, 24], #[16, 11, 5, 4, 9, 15], #[17, 12, 6, 5, 10, 16], #[18, 13, 7, 6, 11, 17], #[19, 14, 8, 7, 12, 18], #[24, 24, 24, 8, 13, 19], #[20, 16, 10, 9, 24, 24], #[21, 17, 11, 10, 15, 20], #[22, 18, 12, 11, 16, 21], #[23, 19, 13, 12, 17, 22], #[24, 24, 14, 13, 18, 23], #[24, 21, 16, 15, 24, 24], #[24, 22, 17, 16, 20, 24], #[24, 23, 18, 17, 21, 24], #[24, 24, 19, 18, 22, 24]] : Array (Array Nat)).getD x.val #[] |>.getD d.val 99
def roleDir : Fin 3 → Dir := ![1,2,0]
def anchorTable : Fin 3 → Array Site := ![#[0, 4, 9, 15, 20], #[14, 8, 3, 2, 1, 0], #[9, 4, 0, 1, 2, 3]]
def chainParent (x : Site) (r : Fin 3) : Site := (#[#[0, 0, 0], #[0, 1, 1], #[1, 2, 2], #[2, 3, 3], #[4, 0, 4], #[4, 1, 0], #[5, 2, 1], #[6, 3, 2], #[7, 8, 3], #[9, 4, 9], #[9, 5, 4], #[10, 6, 5], #[11, 7, 6], #[12, 8, 7], #[13, 14, 8], #[15, 10, 9], #[15, 11, 10], #[16, 12, 11], #[17, 13, 12], #[18, 14, 13], #[20, 16, 15], #[20, 17, 16], #[21, 18, 17], #[22, 19, 18]] : Array (Array Site)).getD x.val #[] |>.getD r.val 0
end TwoEdge
end

/- GluedFrames -/
section
/- Glue the two oriented frames by propagation from the middle vertex.
Overlap and adjacency tests below use only lattice coordinates. -/
namespace TwoEdge

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem shared_exact : ∀ x : Site, (InLeft x ∧ InRight x) ↔ ∃ i : Overlap, shared i = x := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem shared_injective : Function.Injective shared := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem site_cover : ∀ x : Site, InLeft x ∨ InRight x := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem edge_cover : ∀ x d y, Adj x d y →
    (InLeft x ∧ InLeft y) ∨ (InRight x ∧ InRight y) := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem overlap_tree : ∀ i : Overlap, i ≠ 0 → treeParent i < i ∧
    Adj (shared (treeParent i)) (treeDir i) (shared i) := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem counted_steps :
    ((Finset.univ : Finset (Site × Dir)).filter (fun p => siteNext p.1 p.2 < 24)).card = 110 := by
  decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem next_correct : ∀ x d y, siteNext x d = y.val ↔ Adj x d y := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem local_left {x y : Site} {d : Dir} (hx : InLeft x) (hy : InLeft y)
    (edge : Adj x d y) : localPos (asLeft x) + delta d = localPos (asLeft y) := by
  rw [hx,hy]; exact edge

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem local_right {x y : Site} {d : Dir} (hx : InRight x) (hy : InRight y)
    (edge : Adj x d y) : localPos (asRight x) + delta d = localPos (asRight y) := by
  change pos x + delta d = pos y at edge
  rw [← hx,← hy] at edge
  apply Prod.ext
  · have e := congrArg Prod.fst edge
    exact e
  · have e := congrArg Prod.snd edge
    change ((localPos (asRight x)).2 - 1) + (delta d).2 = (localPos (asRight y)).2 - 1 at e
    change (localPos (asRight x)).2 + (delta d).2 = (localPos (asRight y)).2
    omega

namespace Ribbon
variable {D V : Type*} (M : Ribbon D V)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def localFrame (z : D) (x : Local) := M.read z (path x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem local_transport (z : D) (h : M.GoodStar (M.tail z)) {x y : Local} {d : Dir}
    (adj : localPos x + delta d = localPos y) :
    M.step (M.localFrame z x) d = M.localFrame z y := by
  rw [localFrame, ← M.read_move]
  exact (local_move x y d adj).sound M z h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def middle (z : D) := M.step z 4
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def leftFrame (z : D) (x : Site) := M.localFrame z (asLeft x)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def rightFrame (z : D) (x : Site) := M.localFrame (M.middle z) (asRight x)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def frame (z : D) (x : Site) := if InLeft x then M.leftFrame z x else M.rightFrame z x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem shared_frames (z : D) (hO : M.GoodStar (M.tail z))
    (hE : M.GoodStar (M.tail (M.middle z))) (x : Site) (hl : InLeft x) (hr : InRight x) :
    M.leftFrame z x = M.rightFrame z x := by
  have sides (j : Overlap) := (shared_exact (shared j)).mpr ⟨j,rfl⟩
  have allFrames (n : Nat) : ∀ j : Overlap, j.val = n →
      M.leftFrame z (shared j) = M.rightFrame z (shared j) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro j hj
      by_cases root : j = 0
      · subst j
        rfl
      obtain ⟨lt,adj⟩ := overlap_tree j root
      have parent := ih (treeParent j).val (hj ▸ lt) (treeParent j) rfl
      have l := local_left (sides _).1 (sides _).1 adj
      have r := local_right (sides _).2 (sides _).2 adj
      exact (M.local_transport z hO l).symm.trans
        ((congrArg (fun v => M.step v (treeDir j)) parent).trans (M.local_transport _ hE r))
  obtain ⟨j,rfl⟩ := (shared_exact x).mp ⟨hl,hr⟩
  exact allFrames _ _ rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem frame_left (z : D) (x : Site) (h : InLeft x) : M.frame z x = M.leftFrame z x :=
  if_pos h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem frame_right (z : D) (hO : M.GoodStar (M.tail z))
    (hE : M.GoodStar (M.tail (M.middle z))) (x : Site) (h : InRight x) :
    M.frame z x = M.rightFrame z x := by
  by_cases l : InLeft x
  · exact (M.frame_left z x l).trans (M.shared_frames z hO hE x l h)
  · exact if_neg l

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem transport (z : D) (hO : M.GoodStar (M.tail z))
    (hE : M.GoodStar (M.tail (M.middle z))) {x y : Site} {d : Dir} (adj : Adj x d y) :
    M.step (M.frame z x) d = M.frame z y := by
  rcases edge_cover x d y adj with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · rw [M.frame_left z x hx,M.frame_left z y hy]
    exact M.local_transport _ hO (local_left hx hy adj)
  · rw [M.frame_right z hO hE x hx,M.frame_right z hO hE y hy]
    exact M.local_transport _ hE (local_right hx hy adj)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem frame_degree (z : D) (hO : M.GoodStar (M.tail z))
    (hE : M.GoodStar (M.tail (M.middle z))) (x : Site) :
    M.valence (M.tail (M.frame z x)) = 6 := by
  rcases site_cover x with h|h
  · rw [M.frame_left z x h]; exact M.degree_read hO _ (short_path _)
  · rw [M.frame_right z hO hE x h]; exact M.degree_read hE _ (short_path _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def opposite (d : Dir) : Dir := d + 3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem back_ray (z : D) (d : Dir) (h : M.valence (M.tail (M.flip (M.ray z d))) = 6) :
    M.ray (M.step z d) (opposite d) = M.flip (M.ray z d) := by
  change M.turn^[(opposite d).val] (M.turn^[((9-d.val)%6)] _) = _
  rw [← Function.iterate_add_apply]
  rcases (show ∀ a : Dir, (opposite a).val+(9-a.val)%6 = 0 ∨
      (opposite a).val+(9-a.val)%6 = 6 by decide) d with hz|hs
  · rw [hz]; rfl
  · rw [hs,←h]; exact M.star_period _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem opposite_ray (z : D) (d : Dir) (h : M.valence (M.tail z) = 6) :
    M.ray z (opposite d) = M.turn^[3] (M.ray z d) := by
  have hp := M.star_period z
  rw [h] at hp
  unfold ray
  rw [← Function.iterate_add_apply]
  rcases (show ∀ a : Dir, 3+a.val = (opposite a).val ∨
      3+a.val = (opposite a).val+6 by decide) d with ht|ht
  · rw [ht]
  · rw [ht,Function.iterate_add_apply,hp]

end Ribbon
end TwoEdge
end

/- GridTrace -/
section
/- The index propagation in Green–Tao Lemma 4.4, on unwrapped integer intervals. -/
namespace GreenGrid
inductive Label
  | p (i : ℤ) | q (j : ℤ) | r (k : ℤ)
deriving DecidableEq
open Label

def Patch (i j k : ℤ) : Label → Prop
  | p x => i-1 ≤ x ∧ x ≤ i+1
  | q x => j-1 ≤ x ∧ x ≤ j+1
  | r x => k-1 ≤ x ∧ x ≤ k+1

def Legal (lo hi m i j k : ℤ) : Prop :=
  i+j+k=0 ∧ lo ≤ i-1 ∧ i+1 ≤ hi ∧ -m ≤ j-1 ∧ j+1 ≤ -1 ∧ 1 ≤ k-1 ∧ k+1 ≤ m

def Transfer (lo hi m : ℤ) (on : Label → Prop) : Prop :=
  ∀ i j k, Legal lo hi m i j k → ∀ hole, Patch i j k hole →
    (∀ u, Patch i j k u → u ≠ hole → on u) → on hole

def Seed : Fin 9 → Label := ![p (-1),p 0,p 1,p 2,q (-3),q (-2),q (-1),r 1,r 2]

def Inside (lo hi m : ℤ) : Label → Prop
  | p x => lo ≤ x ∧ x ≤ hi
  | q x => -m ≤ x ∧ x ≤ -1
  | r x => 1 ≤ x ∧ x ≤ m

theorem propagate {lo hi m : ℤ} (hm : 4 ≤ m) (hlo : 2-m ≤ lo ∧ lo ≤ -1)
    (hhi : 2 ≤ hi ∧ hi ≤ m-2) (on : Label → Prop)
    (seed : ∀ n, on (Seed n)) (move : Transfer lo hi m on) :
    ∀ u, Inside lo hi m u → on u := by
  have ps (x : ℤ) (hx : -1 ≤ x ∧ x ≤ 2) : on (p x) := by
    obtain ⟨hl,hr⟩ := hx
    interval_cases x
    exacts [seed 0,seed 1,seed 2,seed 3]
  have qs (x : ℤ) (hx : -3 ≤ x ∧ x ≤ -1) : on (q x) := by
    obtain ⟨hl,hr⟩ := hx
    interval_cases x
    exacts [seed 4,seed 5,seed 6]
  have rs (x : ℤ) (hx : 1 ≤ x ∧ x ≤ 2) : on (r x) := by
    obtain ⟨hl,hr⟩ := hx
    interval_cases x
    exacts [seed 7,seed 8]
  have r3 : on (r 3) := by
    apply move 0 (-2) 2 (by unfold Legal; omega) _ (by unfold Patch; decide)
    intro u hu ne
    cases u with
    | p x => exact ps _ (by change 0-1 ≤ x ∧ x ≤ 0+1 at hu; omega)
    | q x => exact qs _ (by exact hu)
    | r x =>
      have h : x ≠ 3 := fun e => ne (congrArg r e)
      exact rs _ (by change 2-1 ≤ x ∧ x ≤ 2+1 at hu; omega)
  have bands (t : ℤ) (ht : 3 ≤ t) : t ≤ m →
      (∀ x : ℤ, -t ≤ x ∧ x ≤ -1 → on (q x)) ∧
      (∀ x : ℤ, 1 ≤ x ∧ x ≤ t → on (r x)) := by
    induction t, ht using Int.leInduction with
    | base =>
      intro _
      refine ⟨qs,fun x hx => ?_⟩
      by_cases h : x = 3
      · simpa [h] using r3
      · exact rs _ (by omega)
    | succ t ht ih =>
      intro hlim
      obtain ⟨oldQ,oldR⟩ := ih (by omega)
      have newQ : on (q (-(t+1))) := by
        apply move 1 (-t) (t-1) (by unfold Legal; omega) _ (by change _ ≤ _ ∧ _ ≤ _; omega)
        intro u hu ne
        cases u with
        | p x => exact ps _ (by change 1-1 ≤ x ∧ x ≤ 1+1 at hu; omega)
        | q x =>
          have h : x ≠ -(t+1) := fun e => ne (congrArg q e)
          exact oldQ _ (by change -t-1 ≤ x ∧ x ≤ -t+1 at hu; omega)
        | r x => exact oldR _ (by change t-1-1 ≤ x ∧ x ≤ t-1+1 at hu; omega)
      have fullQ (x : ℤ) (hx : -(t+1) ≤ x ∧ x ≤ -1) : on (q x) := by
        by_cases h : x = -(t+1)
        · simpa [h] using newQ
        · exact oldQ _ (by omega)
      refine ⟨fullQ, fun x hx => ?_⟩
      by_cases h : x = t+1
      · subst x
        apply move 0 (-t) t (by unfold Legal; omega) _ (by change _ ≤ _ ∧ _ ≤ _; omega)
        intro u hu ne
        cases u with
        | p y => exact ps _ (by change 0-1 ≤ y ∧ y ≤ 0+1 at hu; omega)
        | q y => exact fullQ _ (by change -t-1 ≤ y ∧ y ≤ -t+1 at hu; omega)
        | r y =>
          have h : y ≠ t+1 := fun e => ne (congrArg r e)
          exact oldR _ (by change t-1 ≤ y ∧ y ≤ t+1 at hu; omega)
      · exact oldR _ (by omega)
  obtain ⟨allQ,allR⟩ := bands m (by omega) le_rfl
  have extend (t : ℤ) (ht : 2 ≤ t) : t ≤ hi → ∀ x : ℤ, -1 ≤ x ∧ x ≤ t → on (p x) := by
    induction t, ht using Int.leInduction with
    | base => exact fun _ => ps
    | succ t ht ih =>
      intro hlim x hx
      by_cases h : x = t+1
      · subst x
        apply move t (-t-2) 2 (by unfold Legal; omega) _ (by change _ ≤ _ ∧ _ ≤ _; omega)
        intro u hu ne
        cases u with
        | p y =>
          have h : y ≠ t+1 := fun e => ne (congrArg p e)
          exact ih (by omega) _ (by change t-1 ≤ y ∧ y ≤ t+1 at hu; omega)
        | q y => exact allQ _ (by change -t-2-1 ≤ y ∧ y ≤ -t-2+1 at hu; omega)
        | r y => exact allR _ (by change 2-1 ≤ y ∧ y ≤ 2+1 at hu; omega)
      · exact ih (by omega) _ (by omega)
  have shrink (t : ℤ) (ht : 1 ≤ t) : lo ≤ -t → ∀ x : ℤ, -t ≤ x ∧ x ≤ 2 → on (p x) := by
    induction t, ht using Int.leInduction with
    | base => exact fun _ => ps
    | succ t ht ih =>
      intro hlim x hx
      by_cases h : x = -(t+1)
      · subst x
        apply move (-t) (-2) (t+2) (by unfold Legal; omega) _ (by change _ ≤ _ ∧ _ ≤ _; omega)
        intro u hu ne
        cases u with
        | p y =>
          have h : y ≠ -(t+1) := fun e => ne (congrArg p e)
          exact ih (by omega) _ (by change -t-1 ≤ y ∧ y ≤ -t+1 at hu; omega)
        | q y => exact allQ _ (by change -2-1 ≤ y ∧ y ≤ -2+1 at hu; omega)
        | r y => exact allR _ (by change t+2-1 ≤ y ∧ y ≤ t+2+1 at hu; omega)
      · exact ih (by omega) _ (by omega)
  intro u hu
  cases u with
  | q x => exact allQ _ hu
  | r x => exact allR _ hu
  | p x =>
    change lo ≤ x ∧ x ≤ hi at hu
    by_cases h : x ≤ 2
    · exact shrink (-lo) (by omega) (by omega) _ (by omega)
    · exact extend hi hhi.1 le_rfl _ (by omega)
end GreenGrid
end

/- Upstream -/
section
namespace OMA.P_Green69_green_69_variants_elekes_szabo_R1_H1
namespace H3ElekesSzabo
open MvPolynomial Finset
open scoped Polynomial Polynomial.Bivariate
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1fa200296a24f619d55307ab7a0fd7b06ce16405/proofs/Green69.green_69.variants.elekes_szabo.R1.H1.lean#L14 (via LTS Wiki)
private def p32 (m : Fin 2 →₀ ℕ) : ℕ := m 0 + m 1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1fa200296a24f619d55307ab7a0fd7b06ce16405/proofs/Green69.green_69.variants.elekes_szabo.R1.H1.lean#L15 (via LTS Wiki)
private theorem p80 (m : Fin 2 →₀ ℕ) :
    p32 m = m.sum (fun _ e => e) := by
  rw [Finsupp.sum_fintype _ (fun (_ : Fin 2) (e : ℕ) => e) (fun _ => rfl),
    Fin.sum_univ_two]
  rfl
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1fa200296a24f619d55307ab7a0fd7b06ce16405/proofs/Green69.green_69.variants.elekes_szabo.R1.H1.lean#L20 (via LTS Wiki)
noncomputable def p7 {R : Type*} [CommRing R] (a v : R) : R[X] :=
  Polynomial.C a + Polynomial.C v * Polynomial.X
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1fa200296a24f619d55307ab7a0fd7b06ce16405/proofs/Green69.green_69.variants.elekes_szabo.R1.H1.lean#L22 (via LTS Wiki)
private theorem p72 {R : Type*} [CommRing R] (a v : R) :
    (p7 a v).natDegree ≤ 1 := by
  unfold p7
  exact (Polynomial.natDegree_add_le_of_le (m := 0) (by simp)
    ((Polynomial.natDegree_C_mul_le v Polynomial.X).trans Polynomial.natDegree_X_le)).trans
      (by simp)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1fa200296a24f619d55307ab7a0fd7b06ce16405/proofs/Green69.green_69.variants.elekes_szabo.R1.H1.lean#L28 (via LTS Wiki)
private theorem p281 {R : Type*} [CommRing R] (a v : R) :
    (p7 a v).coeff 1 = v := by
  simp [p7]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1fa200296a24f619d55307ab7a0fd7b06ce16405/proofs/Green69.green_69.variants.elekes_szabo.R1.H1.lean#L31 (via LTS Wiki)
noncomputable def p37 {R : Type*} [CommRing R]
    (f : MvPolynomial (Fin 2) R) (a v : Fin 2 → R) : R[X] :=
  MvPolynomial.aeval (fun i => p7 (a i) (v i)) f
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1fa200296a24f619d55307ab7a0fd7b06ce16405/proofs/Green69.green_69.variants.elekes_szabo.R1.H1.lean#L34 (via LTS Wiki)
theorem p213 {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (f : MvPolynomial (Fin 2) R) (a v : Fin 2 → R) (t : S) :
    (p37 f a v).eval₂ φ t =
      MvPolynomial.eval₂ φ (fun i => φ (a i) + φ (v i) * t) f := by
  let e : MvPolynomial (Fin 2) R →ₐ[R] R[X] :=
    MvPolynomial.aeval (fun i => p7 (a i) (v i))
  have he : (Polynomial.eval₂RingHom φ t).comp e.toRingHom =
      MvPolynomial.eval₂Hom φ (fun i => φ (a i) + φ (v i) * t) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [e, Polynomial.algebraMap_eq]
    · intro i
      simp [e, p7]
  exact RingHom.congr_fun he f
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1fa200296a24f619d55307ab7a0fd7b06ce16405/proofs/Green69.green_69.variants.elekes_szabo.R1.H1.lean#L48 (via LTS Wiki)
private theorem p243 {R : Type*} [CommRing R] (a v : Fin 2 → R)
    (m : Fin 2 →₀ ℕ) :
    ((p7 (a 0) (v 0)) ^ m 0 *
      (p7 (a 1) (v 1)) ^ m 1).natDegree ≤ p32 m := by
  apply Polynomial.natDegree_mul_le_of_le
  · simpa using Polynomial.natDegree_pow_le_of_le (m 0) (p72 (a 0) (v 0))
  · simpa using Polynomial.natDegree_pow_le_of_le (m 1) (p72 (a 1) (v 1))
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1fa200296a24f619d55307ab7a0fd7b06ce16405/proofs/Green69.green_69.variants.elekes_szabo.R1.H1.lean#L55 (via LTS Wiki)
private theorem p438 {R : Type*} [CommRing R] (a v : Fin 2 → R)
    (m : Fin 2 →₀ ℕ) :
    ((p7 (a 0) (v 0)) ^ m 0 *
      (p7 (a 1) (v 1)) ^ m 1).coeff (p32 m) =
        v 0 ^ m 0 * v 1 ^ m 1 := by
  have h₀ : ((p7 (a 0) (v 0)) ^ m 0).natDegree ≤ m 0 := by
    simpa using Polynomial.natDegree_pow_le_of_le (m 0) (p72 (a 0) (v 0))
  have h₁ : ((p7 (a 1) (v 1)) ^ m 1).natDegree ≤ m 1 := by
    simpa using Polynomial.natDegree_pow_le_of_le (m 1) (p72 (a 1) (v 1))
  rw [p32, Polynomial.coeff_mul_add_eq_of_natDegree_le h₀ h₁]
  have h (i : Fin 2) : ((p7 (a i) (v i)) ^ m i).coeff (m i) = v i ^ m i := by
    simpa [p281] using
      (Polynomial.coeff_pow_of_natDegree_le (m := m i) (p72 (a i) (v i)))
  rw [h 0, h 1]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1fa200296a24f619d55307ab7a0fd7b06ce16405/proofs/Green69.green_69.variants.elekes_szabo.R1.H1.lean#L69 (via LTS Wiki)
theorem p244 {R : Type*} [CommRing R]
    (f : MvPolynomial (Fin 2) R) (a v : Fin 2 → R) :
    (p37 f a v).natDegree ≤ f.totalDegree := by
  unfold p37
  conv_lhs => rw [f.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  rw [MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
    Polynomial.algebraMap_eq]
  exact (Polynomial.natDegree_C_mul_le _ _).trans ((p243 a v m).trans
    (by rw [p80]; exact MvPolynomial.le_totalDegree hm))
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1fa200296a24f619d55307ab7a0fd7b06ce16405/proofs/Green69.green_69.variants.elekes_szabo.R1.H1.lean#L81 (via LTS Wiki)
theorem p128 {R : Type*} [CommRing R]
    (f : MvPolynomial (Fin 2) R) (a v : Fin 2 → R) :
    (p37 f a v).coeff f.totalDegree =
      ∑ m ∈ f.support.filter (fun m => p32 m = f.totalDegree),
        f.coeff m * (v 0 ^ m 0 * v 1 ^ m 1) := by
  have hsum : p37 f a v = ∑ m ∈ f.support,
      MvPolynomial.aeval (fun i => p7 (a i) (v i)) (monomial m (f.coeff m)) := by
    unfold p37
    conv_lhs => rw [f.as_sum, map_sum]
  rw [hsum, Polynomial.finsetSum_coeff, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m hm
  rw [MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
    Polynomial.algebraMap_eq, Polynomial.coeff_C_mul]
  by_cases h : p32 m = f.totalDegree
  · rw [if_pos h, ← h, p438]
  · rw [if_neg h]
    have hle : p32 m ≤ f.totalDegree := by
      rw [p80]
      exact MvPolynomial.le_totalDegree hm
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((p243 a v m).trans_lt
      (lt_of_le_of_ne hle h)), mul_zero]
end H3ElekesSzabo
namespace H3ElekesSzabo
open Finset MvPolynomial
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1fa200296a24f619d55307ab7a0fd7b06ce16405/proofs/Green69.green_69.variants.elekes_szabo.R1.H1.lean#L1097 (via LTS Wiki)
private def p61 : Fin 10 → ℕ × ℕ :=
  ![(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2),
    (3, 0), (2, 1), (1, 2), (0, 3)]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1fa200296a24f619d55307ab7a0fd7b06ce16405/proofs/Green69.green_69.variants.elekes_szabo.R1.H1.lean#L1100 (via LTS Wiki)
private noncomputable def cubicIndex (i : Fin 10) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (p61 i).1 + Finsupp.single 1 (p61 i).2
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1fa200296a24f619d55307ab7a0fd7b06ce16405/proofs/Green69.green_69.variants.elekes_szabo.R1.H1.lean#L1102 (via LTS Wiki)
private lemma p322 : Function.Injective cubicIndex := by
  have hp : ∀ i j : Fin 10, p61 i = p61 j → i = j := by decide
  intro i j e
  apply hp
  apply Prod.ext
  · simpa [cubicIndex, Finsupp.single_apply] using congrArg (fun d : Fin 2 →₀ ℕ => d 0) e
  · simpa [cubicIndex, Finsupp.single_apply] using congrArg (fun d : Fin 2 →₀ ℕ => d 1) e
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1fa200296a24f619d55307ab7a0fd7b06ce16405/proofs/Green69.green_69.variants.elekes_szabo.R1.H1.lean#L1109 (via LTS Wiki)
private lemma p321 (i : Fin 10) : (cubicIndex i).sum (fun _ e => e) ≤ 3 := by
  have hp : ∀ j : Fin 10, (p61 j).1 + (p61 j).2 ≤ 3 := by decide
  rw [Finsupp.sum_fintype _ (fun (_ : Fin 2) (e : ℕ) => e) (fun _ => rfl), Fin.sum_univ_two]
  simpa only [
    cubicIndex, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide),
    Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide), zero_add, add_zero] using hp i
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1fa200296a24f619d55307ab7a0fd7b06ce16405/proofs/Green69.green_69.variants.elekes_szabo.R1.H1.lean#L1116 (via LTS Wiki)
theorem p365 {K : Type*} [Field K] (p : Fin 9 → (Fin 2 → K)) :
    ∃ F : MvPolynomial (Fin 2) K, F ≠ 0 ∧ F.totalDegree ≤ 3 ∧ ∀ i, eval (p i) F = 0 := by
  classical
  let M : Matrix (Fin 9) (Fin 10) K := fun i j => eval (p i) (monomial (cubicIndex j) 1)
  have hker : LinearMap.ker M.mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨v, hv, hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  let F : MvPolynomial (Fin 2) K := ∑ j, monomial (cubicIndex j) (v j)
  refine ⟨F, ?_, ?_, ?_⟩
  · intro h
    apply hv₀
    funext i
    have e := congrArg (coeff (cubicIndex i)) h
    simpa [F, coeff_sum, coeff_monomial, p322.eq_iff] using e
  · apply (totalDegree_finsetSum _ _).trans
    exact Finset.sup_le fun j _ =>
      (totalDegree_monomial_le _ _).trans (p321 j)
  · intro i
    have e := congrFun (LinearMap.mem_ker.mp hv) i
    rw [Matrix.mulVecLin_apply] at e
    simpa [M, F, Matrix.mulVec, dotProduct, eval_monomial, mul_comm]
      using e
end H3ElekesSzabo
namespace H3ElekesSzabo
open MvPolynomial Finset
open scoped Polynomial
variable {K : Type*} [Field K]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1fa200296a24f619d55307ab7a0fd7b06ce16405/proofs/Green69.green_69.variants.elekes_szabo.R1.H1.lean#L1291 (via LTS Wiki)
private theorem p338 {p q : K[X]} {d : ℕ}
    (hp : p.natDegree ≤ d) (hq : q.natDegree = d) (hq₀ : q ≠ 0) (hd : 0 < d)
    (S : Finset K) (hS : d ≤ S.card)
    (hz : ∀ x ∈ S, p.eval x = 0 ∧ q.eval x = 0) :
    ∃ c : K, p = Polynomial.C c * q := by
  let c := p.coeff d / q.coeff d
  have hc : q.coeff d ≠ 0 := by
    rw [← hq, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hq₀
  have hh : (p - Polynomial.C c * q).coeff d = 0 := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, div_mul_cancel₀ _ hc, sub_self]
  have hdeg : (p - Polynomial.C c * q).natDegree ≤ d := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le hp ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans_eq hq
  have hcard : (p - Polynomial.C c * q).natDegree < S.card :=
    (Polynomial.natDegree_le_pred hdeg hh).trans_lt (by omega)
  have hz₀ := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero'
    (p - Polynomial.C c * q) S (fun x hx => by simp [(hz x hx).1, (hz x hx).2]) hcard
  exact ⟨c, sub_eq_zero.mp hz₀⟩
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1fa200296a24f619d55307ab7a0fd7b06ce16405/proofs/Green69.green_69.variants.elekes_szabo.R1.H1.lean#L1310 (via LTS Wiki)
def p4 (l : K × K) (x : K) : K := l.1 * x + l.2
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1fa200296a24f619d55307ab7a0fd7b06ce16405/proofs/Green69.green_69.variants.elekes_szabo.R1.H1.lean#L1311 (via LTS Wiki)
private noncomputable def graphLine (l : K × K) : MvPolynomial (Fin 2) K :=
  X 1 - (C l.2 + C l.1 * X 0)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1fa200296a24f619d55307ab7a0fd7b06ce16405/proofs/Green69.green_69.variants.elekes_szabo.R1.H1.lean#L1313 (via LTS Wiki)
private noncomputable def p9 (l : K × K) :
    MvPolynomial (Fin 2) K →ₐ[K] K[X] :=
  MvPolynomial.aeval ![Polynomial.X, p7 l.2 l.1]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1fa200296a24f619d55307ab7a0fd7b06ce16405/proofs/Green69.green_69.variants.elekes_szabo.R1.H1.lean#L1316 (via LTS Wiki)
private theorem p108 (l : K × K) (f : MvPolynomial (Fin 2) K) :
    p9 l f = p37 f ![0, l.2] ![1, l.1] := by
  unfold p9 p37
  congr 2
  funext i
  fin_cases i
  · simp [p7]
  · rfl
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1fa200296a24f619d55307ab7a0fd7b06ce16405/proofs/Green69.green_69.variants.elekes_szabo.R1.H1.lean#L1324 (via LTS Wiki)
private theorem p77 (l : K × K) (f : MvPolynomial (Fin 2) K) (x : K) :
    (p9 l f).eval x = MvPolynomial.eval ![x, p4 l x] f := by
  rw [p108, ← Polynomial.eval₂_id, p213, MvPolynomial.eval₂_id]
  have h : (fun i : Fin 2 => (RingHom.id K) (![0, l.2] i) +
      (RingHom.id K) (![1, l.1] i) * x) = ![x, p4 l x] := by
    funext i
    fin_cases i
    · simp
    · simp [p4, add_comm]
  rw [h]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1fa200296a24f619d55307ab7a0fd7b06ce16405/proofs/Green69.green_69.variants.elekes_szabo.R1.H1.lean#L1334 (via LTS Wiki)
private theorem p62 (l : K × K) (p : Fin 2 → K) :
    MvPolynomial.eval p (graphLine l) = p 1 - p4 l (p 0) := by
  simp [graphLine, p4, add_comm]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1fa200296a24f619d55307ab7a0fd7b06ce16405/proofs/Green69.green_69.variants.elekes_szabo.R1.H1.lean#L1337 (via LTS Wiki)
private theorem p81 (l : K × K) : (graphLine l).totalDegree = 1 := by
  have hle : (graphLine l).totalDegree ≤ 1 := by
    unfold graphLine
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have h₀ : graphLine l ≠ 0 := by
    intro h
    have e := congrArg (MvPolynomial.eval (![0, l.2 + 1] : Fin 2 → K)) h
    simp [p62, p4] at e
  have h₁ : ¬ IsUnit (graphLine l) := by
    intro hu
    exact ((hu.map (MvPolynomial.eval ![0, l.2])).ne_zero)
      (by simp [p62, p4])
  by_contra! h
  have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (show (graphLine l).totalDegree = 0 by omega)
  have hc₀ : (graphLine l).coeff 0 ≠ 0 := by
    intro e
    exact h₀ (hc.trans (by rw [e, map_zero]))
  exact h₁ (hc ▸ (isUnit_iff_ne_zero.mpr hc₀).map MvPolynomial.C)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1fa200296a24f619d55307ab7a0fd7b06ce16405/proofs/Green69.green_69.variants.elekes_szabo.R1.H1.lean#L1357 (via LTS Wiki)
private theorem p232 (l : K × K) : Irreducible (graphLine l) := by
  apply MvPolynomial.irreducible_of_totalDegree_eq_one (p81 l)
  intro c h
  apply isUnit_iff_ne_zero.mpr
  intro hc
  have hzero : graphLine l = 0 := by
    ext i
    exact zero_dvd_iff.mp (hc ▸ h i)
  simpa [hzero] using p81 l
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1fa200296a24f619d55307ab7a0fd7b06ce16405/proofs/Green69.green_69.variants.elekes_szabo.R1.H1.lean#L1366 (via LTS Wiki)
private theorem p409 (l : K × K) (f : MvPolynomial (Fin 2) K)
    (h : p9 l f = 0) : graphLine l ∣ f := by
  let a : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
    MvPolynomial.aeval ![X 0, C l.2 + C l.1 * X 0]
  let lift : K[X] →+* MvPolynomial (Fin 2) K :=
    Polynomial.eval₂RingHom MvPolynomial.C (X 0)
  have hcomp : lift.comp (p9 l).toRingHom = a.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [a, p9, lift, Polynomial.algebraMap_eq]
    · intro i
      fin_cases i <;> simp [a, lift, p9, p7]
  have ha : a f = 0 := by
    have e := RingHom.congr_fun hcomp f
    simpa [h] using e.symm
  have hdiv : graphLine l ∣ f - a f := by
    clear h ha
    induction f using MvPolynomial.induction_on with
    | C c => simp [a]
    | add p q hp hq =>
        rw [map_add, add_sub_add_comm]
        exact dvd_add hp hq
    | mul_X p i hp =>
        have hi : graphLine l ∣ X i - a (X i) := by
          fin_cases i <;> simp [graphLine, a]
        rw [map_mul, show p * X i - a p * a (X i) =
          (p - a p) * X i + a p * (X i - a (X i)) by ring]
        exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right hi _)
  simpa [ha] using hdiv
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1fa200296a24f619d55307ab7a0fd7b06ce16405/proofs/Green69.green_69.variants.elekes_szabo.R1.H1.lean#L1395 (via LTS Wiki)
private theorem p107 (l : K × K) (f : MvPolynomial (Fin 2) K) :
    (p9 l f).natDegree ≤ f.totalDegree := by
  rw [p108]
  exact p244 _ _ _
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1fa200296a24f619d55307ab7a0fd7b06ce16405/proofs/Green69.green_69.variants.elekes_szabo.R1.H1.lean#L1399 (via LTS Wiki)
private theorem p233 (l m : K × K)
    (hslope : l.1 = m.1) (f : MvPolynomial (Fin 2) K) (d : ℕ) (hd : f.totalDegree ≤ d) :
    (p9 l f).coeff d = (p9 m f).coeff d := by
  rcases hd.lt_or_eq with hlt | he
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((p107 l f).trans_lt hlt),
      Polynomial.coeff_eq_zero_of_natDegree_lt ((p107 m f).trans_lt hlt)]
  · rw [← he, p108, p108,
      p128, p128, hslope]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1fa200296a24f619d55307ab7a0fd7b06ce16405/proofs/Green69.green_69.variants.elekes_szabo.R1.H1.lean#L1407 (via LTS Wiki)
structure p59 (K : Type*) [Field K] where
  row : Fin 3 → K × K
  column : Fin 3 → K × K
  abscissa : Fin 3 → Fin 3 → K
  meet : ∀ i j, p4 (row i) (abscissa i j) = p4 (column j) (abscissa i j)
  crossSlope : ∀ i j, (row i).1 ≠ (column j).1
  distinct : Function.Injective (fun ij : Fin 3 × Fin 3 =>
    (abscissa ij.1 ij.2, p4 (row ij.1) (abscissa ij.1 ij.2)))
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1fa200296a24f619d55307ab7a0fd7b06ce16405/proofs/Green69.green_69.variants.elekes_szabo.R1.H1.lean#L1415 (via LTS Wiki)
def p59.point (G : p59 K) (i j : Fin 3) : Fin 2 → K :=
  ![G.abscissa i j, p4 (G.row i) (G.abscissa i j)]
namespace p59
variable (G : p59 K)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1fa200296a24f619d55307ab7a0fd7b06ce16405/proofs/Green69.green_69.variants.elekes_szabo.R1.H1.lean#L1419 (via LTS Wiki)
private theorem unique_abscissa (i j : Fin 3) (x : K)
    (hx : p4 (G.row i) x = p4 (G.column j) x) :
    x = G.abscissa i j := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr (G.crossSlope i j))
  have hm := G.meet i j
  dsimp only [p4] at hx hm
  linear_combination hx - hm
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1fa200296a24f619d55307ab7a0fd7b06ce16405/proofs/Green69.green_69.variants.elekes_szabo.R1.H1.lean#L1426 (via LTS Wiki)
private theorem abscissa_injective (i : Fin 3) : Function.Injective (G.abscissa i) := by
  intro j k h
  have hij : (i, j) = (i, k) := G.distinct (Prod.ext h (congrArg (p4 (G.row i)) h))
  exact congrArg Prod.snd hij
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1fa200296a24f619d55307ab7a0fd7b06ce16405/proofs/Green69.green_69.variants.elekes_szabo.R1.H1.lean#L1430 (via LTS Wiki)
private theorem row_nonzero_at_other_row {i i' : Fin 3} (hne : i ≠ i') (j : Fin 3) :
    MvPolynomial.eval (G.point i' j) (graphLine (G.row i)) ≠ 0 := by
  intro h
  have he : p4 (G.row i') (G.abscissa i' j) = p4 (G.row i) (G.abscissa i' j) :=
    sub_eq_zero.mp (by simpa [p62, point] using h)
  have hx := G.unique_abscissa i j _ (he.symm.trans (G.meet i' j))
  have hp : (i', j) = (i, j) := G.distinct
    (Prod.ext hx (he.trans (congrArg (p4 (G.row i)) hx)))
  exact hne (congrArg Prod.fst hp).symm
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1fa200296a24f619d55307ab7a0fd7b06ce16405/proofs/Green69.green_69.variants.elekes_szabo.R1.H1.lean#L1439 (via LTS Wiki)
private noncomputable def columnProduct : MvPolynomial (Fin 2) K := ∏ j, graphLine (G.column j)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1fa200296a24f619d55307ab7a0fd7b06ce16405/proofs/Green69.green_69.variants.elekes_szabo.R1.H1.lean#L1440 (via LTS Wiki)
private theorem columnProduct_degree : G.columnProduct.totalDegree ≤ 3 := by
  unfold columnProduct
  exact (MvPolynomial.totalDegree_finsetProd _ _).trans (by simp [p81])
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1fa200296a24f619d55307ab7a0fd7b06ce16405/proofs/Green69.green_69.variants.elekes_szabo.R1.H1.lean#L1443 (via LTS Wiki)
private theorem columnProduct_zero (i j : Fin 3) : MvPolynomial.eval (G.point i j) G.columnProduct = 0 := by
  unfold columnProduct
  rw [map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  simpa [p62, point] using sub_eq_zero.mpr (G.meet i j)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1fa200296a24f619d55307ab7a0fd7b06ce16405/proofs/Green69.green_69.variants.elekes_szabo.R1.H1.lean#L1448 (via LTS Wiki)
private theorem p411 (l m : K × K) :
    p9 l (graphLine m) = p7 (l.2 - m.2) (l.1 - m.1) := by
  simp [p9, graphLine, p7, Polynomial.algebraMap_eq]
  ring
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1fa200296a24f619d55307ab7a0fd7b06ce16405/proofs/Green69.green_69.variants.elekes_szabo.R1.H1.lean#L1452 (via LTS Wiki)
private theorem section_columnProduct_degree (i : Fin 3) :
    (p9 (G.row i) G.columnProduct).natDegree = 3 := by
  have hdeg (j : Fin 3) :
      (p9 (G.row i) (graphLine (G.column j))).natDegree = 1 := by
    rw [p411]
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · unfold p7
      exact (Polynomial.natDegree_add_le_of_le (m := 0) (by simp)
        ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)).trans (by simp)
    · simp [p7, sub_ne_zero.mpr (G.crossSlope i j)]
  unfold columnProduct
  rw [map_prod, Polynomial.natDegree_prod]
  · simp [hdeg]
  · intro j _ h
    have h' := hdeg j
    simp [h] at h'
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1fa200296a24f619d55307ab7a0fd7b06ce16405/proofs/Green69.green_69.variants.elekes_szabo.R1.H1.lean#L1468 (via LTS Wiki)
private theorem two_full_rows_same_scale (f : MvPolynomial (Fin 2) K) (hf : f.totalDegree ≤ 3)
    (hzero : ∀ i j, i ≠ 2 ∨ j ≠ 2 → MvPolynomial.eval (G.point i j) f = 0) :
    ∃ c : K, ∀ i : Fin 3, i ≠ 2 →
      p9 (G.row i) f = Polynomial.C c * p9 (G.row i) G.columnProduct := by
  classical
  have propRow (i : Fin 3) (hi : i ≠ 2) :
      ∃ c : K, p9 (G.row i) f =
        Polynomial.C c * p9 (G.row i) G.columnProduct := by
    let S := Finset.univ.image (G.abscissa i)
    have hcard : S.card = 3 := by simp [S, Finset.card_image_of_injective _ (G.abscissa_injective i)]
    have hn : p9 (G.row i) G.columnProduct ≠ 0 := by
      intro h
      have hd := G.section_columnProduct_degree i
      simp [h] at hd
    refine p338 ((p107 _ f).trans hf)
      (G.section_columnProduct_degree i) hn (by omega) S hcard.ge ?_
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    simp only [p77]
    exact ⟨hzero i j (Or.inl hi), G.columnProduct_zero i j⟩
  obtain ⟨c₀, hc₀⟩ := propRow 0 (by decide)
  obtain ⟨c₁, hc₁⟩ := propRow 1 (by decide)
  have he : c₀ = c₁ := by
    by_cases h : (G.row 0).1 = (G.row 1).1
    · have hf3 := p233 _ _ h f 3 hf
      have hb3 := p233 _ _ h G.columnProduct 3 G.columnProduct_degree
      have hn : (p9 (G.row 1) G.columnProduct).coeff 3 ≠ 0 := by
        have hd := G.section_columnProduct_degree 1
        have hn' : p9 (G.row 1) G.columnProduct ≠ 0 := by
          intro h
          simp [h] at hd
        simpa only [← Polynomial.coeff_natDegree, hd] using Polynomial.leadingCoeff_ne_zero.mpr hn'
      have e₀ := congrArg (fun p : K[X] => p.coeff 3) hc₀
      have e₁ := congrArg (fun p : K[X] => p.coeff 3) hc₁
      simp only [Polynomial.coeff_C_mul] at e₀ e₁
      apply mul_right_cancel₀ hn
      calc
        _ = (p9 (G.row 0) f).coeff 3 := by rw [e₀, hb3]
        _ = (p9 (G.row 1) f).coeff 3 := hf3
        _ = _ := e₁
    · let x := ((G.row 1).2 - (G.row 0).2) / ((G.row 0).1 - (G.row 1).1)
      let p : Fin 2 → K := ![x, p4 (G.row 0) x]
      have hx : p4 (G.row 0) x = p4 (G.row 1) x := by
        have hx' := div_mul_cancel₀ ((G.row 1).2 - (G.row 0).2) (sub_ne_zero.mpr h)
        dsimp only [p4]
        change x * ((G.row 0).1 - (G.row 1).1) = (G.row 1).2 - (G.row 0).2 at hx'
        linear_combination hx'
      have hn : MvPolynomial.eval p G.columnProduct ≠ 0 := by
        rw [columnProduct, map_prod]
        apply Finset.prod_ne_zero_iff.mpr
        intro j _ hj
        have hz : p4 (G.row 0) x = p4 (G.column j) x :=
          sub_eq_zero.mp (by simpa [p62, p] using hj)
        have ha := G.unique_abscissa 0 j x hz
        have hb := G.unique_abscissa 1 j x (hx.symm.trans hz)
        have he' : ((0, j) : Fin 3 × Fin 3) = (1, j) :=
          G.distinct (Prod.ext (ha.symm.trans hb)
            ((congrArg (p4 (G.row 0)) ha.symm).trans
              (hx.trans (congrArg (p4 (G.row 1)) hb))))
        exact (by decide : (0 : Fin 3) ≠ 1) (congrArg Prod.fst he')
      have e₀ : MvPolynomial.eval p f = c₀ * MvPolynomial.eval p G.columnProduct := by
        have eq := congrArg (Polynomial.eval x) hc₀
        simpa [Polynomial.eval_mul, p77, p] using eq
      have e₁ : MvPolynomial.eval p f = c₁ * MvPolynomial.eval p G.columnProduct := by
        have eq := congrArg (Polynomial.eval x) hc₁
        simpa [Polynomial.eval_mul, p77, p, ← hx] using eq
      exact mul_right_cancel₀ hn (e₀.symm.trans e₁)
  refine ⟨c₀, ?_⟩
  intro i hi
  fin_cases i
  · exact hc₀
  · exact he.symm ▸ hc₁
  · exact False.elim (hi rfl)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1fa200296a24f619d55307ab7a0fd7b06ce16405/proofs/Green69.green_69.variants.elekes_szabo.R1.H1.lean#L1541 (via LTS Wiki)
theorem ninth_of_eight (f : MvPolynomial (Fin 2) K) (hf : f.totalDegree ≤ 3)
    (hzero : ∀ i j, i ≠ 2 ∨ j ≠ 2 → MvPolynomial.eval (G.point i j) f = 0) :
    MvPolynomial.eval (G.point 2 2) f = 0 := by
  classical
  obtain ⟨c, hc⟩ := G.two_full_rows_same_scale f hf hzero
  let D := f - C c * G.columnProduct
  have hd : D.totalDegree ≤ 3 := by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le hf ?_)
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa using G.columnProduct_degree)
  have hD (i : Fin 3) (hi : i ≠ 2) : graphLine (G.row i) ∣ D := by
    apply p409
    simp [D, hc i hi, Polynomial.algebraMap_eq]
  obtain ⟨R, hR⟩ := hD 0 (by decide)
  have hndvd : ¬ graphLine (G.row 1) ∣ graphLine (G.row 0) := by
    intro h
    have hz := map_dvd (MvPolynomial.eval (G.point 1 0)) h
    have hz' : MvPolynomial.eval (G.point 1 0) (graphLine (G.row 1)) = 0 := by
      simp [p62, point]
    rw [hz', zero_dvd_iff] at hz
    exact G.row_nonzero_at_other_row (by decide : (0 : Fin 3) ≠ 1) 0 hz
  have hp : Prime (graphLine (G.row 1)) := (p232 _).prime
  obtain ⟨Q, hQ⟩ := (hp.dvd_mul.mp (hR ▸ hD 1 (by decide))).resolve_left hndvd
  have hform : D = graphLine (G.row 0) * (graphLine (G.row 1) * Q) := by rw [hR, hQ]
  have hq : Q.totalDegree ≤ 1 := by
    by_cases h : Q = 0
    · simp [h]
    · have hu (i : Fin 3) : graphLine (G.row i) ≠ 0 := (p232 _).ne_zero
      rw [hform, MvPolynomial.totalDegree_mul_of_isDomain (hu 0) (mul_ne_zero (hu 1) h),
        MvPolynomial.totalDegree_mul_of_isDomain (hu 1) h, p81, p81] at hd
      omega
  have hknown (j : Fin 3) (hj : j ≠ 2) : (p9 (G.row 2) Q).eval (G.abscissa 2 j) = 0 := by
    rw [p77]
    have he : MvPolynomial.eval (G.point 2 j) D = 0 := by
      simp [D, hzero _ _ (Or.inr hj), G.columnProduct_zero _ _]
    rw [hform, map_mul, map_mul] at he
    have hz := (mul_eq_zero.mp he).resolve_left (G.row_nonzero_at_other_row (by decide) j)
    exact (mul_eq_zero.mp hz).resolve_left (G.row_nonzero_at_other_row (by decide) j)
  have hsection : p9 (G.row 2) Q = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _
      {G.abscissa 2 0, G.abscissa 2 1}
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hknown 0 (by decide)
      · exact hknown 1 (by decide)
    · have hne := (G.abscissa_injective 2).ne (show (0 : Fin 3) ≠ 1 by decide)
      rw [Finset.card_insert_of_notMem (by simpa using hne), Finset.card_singleton]
      exact ((p107 _ _).trans hq).trans_lt (by decide)
  have hz : MvPolynomial.eval (G.point 2 2) Q = 0 := by
    have e := congrArg (Polynomial.eval (G.abscissa 2 2)) hsection
    simpa [point, p77] using e
  have hDz : MvPolynomial.eval (G.point 2 2) D = 0 := by simp [hform, hz]
  simpa [D, G.columnProduct_zero _ _] using hDz
end p59
end H3ElekesSzabo
namespace Erdos101.Hypergraph
open MvPolynomial Finset
open scoped Classical
variable {K : Type*} [Field K]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1fa200296a24f619d55307ab7a0fd7b06ce16405/proofs/Green69.green_69.variants.elekes_szabo.R1.H1.lean#L2939 (via LTS Wiki)
private abbrev Plane (K : Type*) [Field K] := MvPolynomial (Fin 2) K
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1fa200296a24f619d55307ab7a0fd7b06ce16405/proofs/Green69.green_69.variants.elekes_szabo.R1.H1.lean#L2940 (via LTS Wiki)
private noncomputable def shearHom (t : K) : Plane K →ₐ[K] Plane K :=
  aeval ![X 0, X 1 + C t * X 0]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1fa200296a24f619d55307ab7a0fd7b06ce16405/proofs/Green69.green_69.variants.elekes_szabo.R1.H1.lean#L2942 (via LTS Wiki)
noncomputable def planeShear (t : K) : Plane K ≃ₐ[K] Plane K :=
  AlgEquiv.ofAlgHom (shearHom t) (shearHom (-t))
    (by ext i; fin_cases i <;> simp [shearHom, add_assoc])
    (by ext i; fin_cases i <;> simp [shearHom, add_assoc])
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1fa200296a24f619d55307ab7a0fd7b06ce16405/proofs/Green69.green_69.variants.elekes_szabo.R1.H1.lean#L2946 (via LTS Wiki)
private theorem p254 (t : K) (p : Plane K) : planeShear t p = shearHom t p := rfl
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1fa200296a24f619d55307ab7a0fd7b06ce16405/proofs/Green69.green_69.variants.elekes_szabo.R1.H1.lean#L2947 (via LTS Wiki)
theorem p348 (t u v : K) (p : Plane K) :
    eval ![v, u] (planeShear t p) = eval ![v, u + t * v] p := by
  have h : (aeval ![v, u]).comp (shearHom t) = (aeval ![v, u + t * v] :
      Plane K →ₐ[K] K) := by
    ext i
    fin_cases i <;> simp [shearHom]
  exact DFunLike.congr_fun h p
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1fa200296a24f619d55307ab7a0fd7b06ce16405/proofs/Green69.green_69.variants.elekes_szabo.R1.H1.lean#L2954 (via LTS Wiki)
private theorem degree_two (m : Fin 2 →₀ ℕ) : m.degree = m 0 + m 1 := by
  simp [Finsupp.degree_eq_sum, Fin.sum_univ_two]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1fa200296a24f619d55307ab7a0fd7b06ce16405/proofs/Green69.green_69.variants.elekes_szabo.R1.H1.lean#L2956 (via LTS Wiki)
theorem p173 (t : K) (p : Plane K) :
    (planeShear t p).totalDegree ≤ p.totalDegree := by
  let a : Plane K := X 1 + C t * X 0
  have ha : a.totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans (by simp)))
  rw [p254]
  conv_lhs => rw [← p.support_sum_monomial_coeff, map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  change (aeval ![X 0, a] (monomial m (p.coeff m))).totalDegree ≤ _
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  change (C (p.coeff m) * (X 0 ^ m 0 * a ^ m 1)).totalDegree ≤ _
  refine (totalDegree_mul _ _).trans ?_
  simp only [totalDegree_C, zero_add]
  refine (totalDegree_mul _ _).trans ?_
  have h₁ : ((X (R := K) (0 : Fin 2)) ^ m 0).totalDegree ≤ m 0 := by simp
  have h₂ : (a ^ m 1).totalDegree ≤ m 1 :=
    (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m 1) ha)
  exact (add_le_add h₁ h₂).trans (by
    rw [← degree_two, Finsupp.degree_apply]
    exact le_totalDegree hm)
end Erdos101.Hypergraph
end OMA.P_Green69_green_69_variants_elekes_szabo_R1_H1
end

/- ChartPatch -/
section
/- A single affine cubic for every legal labeled grid with certified Chasles patches. -/
namespace GreenGrid
open Label MvPolynomial
open OMA.P_Green69_green_69_variants_elekes_szabo_R1_H1.H3ElekesSzabo
abbrev Cell := Fin 3 × Fin 3

/-- Even and odd permutations of offsets (-1,0,1) index the rows and
columns. A cell carries the unique role shared by its row and column. -/
def slot (i j k : ℤ) (c : Cell) : Label :=
  (![![p (i-1),r (k+1),q j], ![q (j+1),p i,r (k-1)], ![r k,q (j-1),p (i+1)]]
    : Fin 3 → Fin 3 → Label) c.1 c.2

theorem slot_mem (i j k : ℤ) (c : Cell) : Patch i j k (slot i j k c) := by
  obtain ⟨a,b⟩ := c
  fin_cases a <;> fin_cases b <;> simp [slot,Patch] <;> omega

theorem slot_covers {i j k : ℤ} {u : Label} (hu : Patch i j k u) :
    ∃ c : Cell, slot i j k c = u := by
  cases u with
  | p x =>
    change i-1 ≤ x ∧ x ≤ i+1 at hu
    rcases (show x=i-1 ∨ x=i ∨ x=i+1 by omega) with h|h|h
    · exact ⟨(0,0),h ▸ rfl⟩
    · exact ⟨(1,1),h ▸ rfl⟩
    · exact ⟨(2,2),h ▸ rfl⟩
  | q x =>
    change j-1 ≤ x ∧ x ≤ j+1 at hu
    rcases (show x=j-1 ∨ x=j ∨ x=j+1 by omega) with h|h|h
    · exact ⟨(2,1),h ▸ rfl⟩
    · exact ⟨(0,2),h ▸ rfl⟩
    · exact ⟨(1,0),h ▸ rfl⟩
  | r x =>
    change k-1 ≤ x ∧ x ≤ k+1 at hu
    rcases (show x=k-1 ∨ x=k ∨ x=k+1 by omega) with h|h|h
    · exact ⟨(1,2),h ▸ rfl⟩
    · exact ⟨(2,0),h ▸ rfl⟩
    · exact ⟨(0,1),h ▸ rfl⟩

def permute (G : p59 ℝ) (a b : Equiv.Perm (Fin 3)) : p59 ℝ where
  row i := G.row (a i)
  column j := G.column (b j)
  abscissa i j := G.abscissa (a i) (b j)
  meet i j := G.meet _ _
  crossSlope i j := G.crossSlope _ _
  distinct := by
    intro x y h
    have he : (a x.1,b x.2) = (a y.1,b y.2) := G.distinct h
    exact Prod.ext (a.injective (congrArg Prod.fst he)) (b.injective (congrArg Prod.snd he))

theorem any_hole (G : p59 ℝ) (f : MvPolynomial (Fin 2) ℝ) (hd : f.totalDegree ≤ 3)
    (c : Cell) (other : ∀ d : Cell, d ≠ c → eval (G.point d.1 d.2) f = 0) :
    eval (G.point c.1 c.2) f = 0 := by
  let a := Equiv.swap (2 : Fin 3) c.1
  let b := Equiv.swap (2 : Fin 3) c.2
  have ha : a 2 = c.1 := Equiv.swap_apply_left ..
  have hb : b 2 = c.2 := Equiv.swap_apply_left ..
  have t := (permute G a b).ninth_of_eight f hd (by
    intro i j hij
    apply other (a i,b j)
    intro eq
    have hi := a.injective ((congrArg Prod.fst eq).trans ha.symm)
    have hj := b.injective ((congrArg Prod.snd eq).trans hb.symm)
    exact hij.elim (· hi) (· hj))
  change eval (G.point (a 2) (b 2)) f = 0 at t
  simpa [ha,hb] using t

/-- The arrangement-to-chart obligation. Each legal patch supplies six actual
graph lines in the same global coordinates and its nine distinct intersections. -/
def Charts (lo hi m : ℤ) (point : Label → Fin 2 → ℝ) : Prop :=
  ∀ i j k, Legal lo hi m i j k → ∃ G : p59 ℝ,
    ∀ c : Cell, G.point c.1 c.2 = point (slot i j k c)

theorem from_charts {lo hi m : ℤ} (hm : 4 ≤ m) (hl : 2-m ≤ lo ∧ lo ≤ -1)
    (hh : 2 ≤ hi ∧ hi ≤ m-2) (point : Label → Fin 2 → ℝ) (charts : Charts lo hi m point) :
    ∃ f : MvPolynomial (Fin 2) ℝ, f ≠ 0 ∧ f.totalDegree ≤ 3 ∧
      ∀ u, Inside lo hi m u → eval (point u) f = 0 := by
  obtain ⟨f,hf,hd,hs⟩ := p365 (point ∘ Seed)
  refine ⟨f,hf,hd,propagate hm hl hh _ hs ?_⟩
  intro i j k legal hole mem rest
  obtain ⟨G,realize⟩ := charts i j k legal
  obtain ⟨c,hc⟩ := slot_covers mem
  rw [← hc,← realize c]
  apply any_hole G f hd c
  intro d ne
  rw [realize d]
  apply rest _ (slot_mem _ _ _ _)
  intro eh
  have eqp := (realize d).trans ((congrArg point (eh.trans hc.symm)).trans (realize c).symm)
  apply ne
  apply G.distinct
  exact Prod.ext (congrFun eqp 0) (congrFun eqp 1)
end GreenGrid
end

/- DualPatch -/
section
/- Affine representatives of the local dual-incidence hypotheses in Green–Tao
Definition 4.2. A dual vertex (a,b,c) acts on the primal plane by ax+by=c.
Distinct projective dual vertices are distinguished up to nonzero scaling. -/
namespace GreenGrid
namespace Incidence
open Label
open OMA.P_Green69_green_69_variants_elekes_szabo_R1_H1.H3ElekesSzabo

abbrev Point := Fin 2 → ℝ

structure Triple where
  i : ℤ
  j : ℤ
  k : ℤ
deriving DecidableEq

def Valid (lo hi m : ℤ) (t : Triple) : Prop :=
  t.i+t.j+t.k = 0 ∧ lo ≤ t.i ∧ t.i ≤ hi ∧ -m ≤ t.j ∧ t.j ≤ -1 ∧ 1 ≤ t.k ∧ t.k ≤ m

def labels (t : Triple) : Fin 3 → Label := ![p t.i, q t.j, r t.k]

/-- Any of the three cyclic versions of 4.2(ii), restricted to this patch. -/
def Nearby (u v : Triple) : Prop :=
  (u.i ≠ v.i ∨ u.j ≠ v.j ∨ u.k ≠ v.k) ∧
  (u.i = v.i ∨ u.j = v.j ∨ u.k = v.k) ∧
  |u.i-v.i| ≤ 2 ∧ |u.j-v.j| ≤ 2 ∧ |u.k-v.k| ≤ 2

structure Form where
  a : ℝ
  b : ℝ
  c : ℝ

def Form.contains (L : Form) (x : Point) := L.a*x 0 + L.b*x 1 = L.c

def Form.proportional (L M : Form) : Prop :=
  ∃ k : ℝ, k ≠ 0 ∧ M.a = k*L.a ∧ M.b = k*L.b ∧ M.c = k*L.c

/-- One homogeneous representative for each valid concurrent triple. The
no-extra-incidences clause of 4.2(i) is unnecessary for the local conclusion. -/
structure Grid (lo hi m : ℤ) (point : Label → Point) where
  line : Triple → Form
  nonzero : ∀ t, Valid lo hi m t → (line t).a ≠ 0 ∨ (line t).b ≠ 0 ∨ (line t).c ≠ 0
  realises : ∀ t, Valid lo hi m t → ∀ d, (line t).contains (point (labels t d))
  tripleDistinct : ∀ t, Valid lo hi m t → Function.Injective (point ∘ labels t)
  separated : ∀ t u, Valid lo hi m t → Valid lo hi m u → Nearby t u →
    ¬ (line t).proportional (line u)

def row (i j k : ℤ) : Fin 3 → Triple :=
  ![⟨i-1,j,k+1⟩,⟨i,j+1,k-1⟩,⟨i+1,j-1,k⟩]

def col (i j k : ℤ) : Fin 3 → Triple :=
  ![⟨i-1,j+1,k⟩,⟨i,j-1,k+1⟩,⟨i+1,j,k-1⟩]

def role : Fin 3 → Fin 3 → Fin 3 := ![![0,2,1], ![1,0,2], ![2,1,0]]

theorem row_slot (i j k : ℤ) (a b : Fin 3) :
    labels (row i j k a) (role a b) = slot i j k (a,b) := by
  fin_cases a <;> fin_cases b <;> rfl

theorem col_slot (i j k : ℤ) (a b : Fin 3) :
    labels (col i j k b) (role a b) = slot i j k (a,b) := by
  fin_cases a <;> fin_cases b <;> rfl

theorem row_roles : ∀ a, Function.Injective (role a) := by decide
theorem col_roles : ∀ b, Function.Injective (fun a => role a b) := by decide

theorem legal_rows {lo hi m i j k : ℤ} (h : Legal lo hi m i j k) (a : Fin 3) :
    Valid lo hi m (row i j k a) := by
  unfold Legal at h
  fin_cases a <;> simp [Valid,row] <;> omega

theorem legal_cols {lo hi m i j k : ℤ} (h : Legal lo hi m i j k) (b : Fin 3) :
    Valid lo hi m (col i j k b) := by
  unfold Legal at h
  fin_cases b <;> simp [Valid,col] <;> omega

theorem touching (i j k : ℤ) (a b : Fin 3) : Nearby (row i j k a) (col i j k b) := by
  fin_cases a <;> fin_cases b <;> simp [Nearby,row,col,abs_le] <;> omega

/-- Change chart by (x,y) ↦ (y+s*x,x). This works simultaneously for the
entire finite family, including lines vertical in the original chart. -/
def changeChart (s : ℝ) (x : Point) : Point := ![x 1+s*x 0,x 0]

theorem chart_injective (s : ℝ) : Function.Injective (changeChart s) := by
  intro x y h
  have h0 : x 0 = y 0 := congrFun h 1
  have h1 : x 1+s*x 0 = y 1+s*y 0 := congrFun h 0
  rw [h0] at h1
  funext b
  fin_cases b
  · exact h0
  · exact add_right_cancel h1

def denom (s : ℝ) (L : Form) := L.a-s*L.b

noncomputable def graph (s : ℝ) (L : Form) : ℝ × ℝ :=
  (-L.b / denom s L,L.c / denom s L)

theorem on_graph {s : ℝ} {L : Form} (h : denom s L ≠ 0) {x : Point}
    (hx : L.contains x) :
    changeChart s x 1 = p4 (graph s L) (changeChart s x 0) := by
  change x 0 = -L.b / denom s L * (x 1+s*x 0) + L.c / denom s L
  field_simp [h]
  unfold denom Form.contains at *
  linarith only [hx]

theorem proportional_of_graph_eq {s : ℝ} {L M : Form} (hL : denom s L ≠ 0)
    (hM : denom s M ≠ 0) (he : graph s L = graph s M) : L.proportional M := by
  have h₁ : -L.b / denom s L = -M.b / denom s M := congrArg Prod.fst he
  have h₂ : L.c / denom s L = M.c / denom s M := congrArg Prod.snd he
  have hb : M.b * denom s L = denom s M * L.b := by
    have eq := (div_eq_div_iff hL hM).mp h₁
    linarith
  have hc : M.c * denom s L = denom s M * L.c := by
    have eq := (div_eq_div_iff hL hM).mp h₂
    linarith
  refine ⟨denom s M / denom s L, div_ne_zero hM hL, ?_, ?_, ?_⟩
  · field_simp [hL]
    have hd : denom s M * denom s L = denom s L * denom s M := mul_comm _ _
    unfold denom at hd hb ⊢
    nlinarith only [hb, congrArg (s * ·) hb, hd]
  · field_simp [hL]; linarith only [hb]
  · field_simp [hL]; linarith only [hc]

theorem common_chart {lo hi m : ℤ} {point : Label → Point} (D : Grid lo hi m point) :
    ∃ s : ℝ, ∀ t, Valid lo hi m t → denom s (D.line t) ≠ 0 := by
  classical
  let bounds := Finset.Icc lo hi ×ˢ (Finset.Icc (-m) (-1 : ℤ) ×ˢ Finset.Icc (1 : ℤ) m)
  let forbidden := bounds.image (fun x =>
    let L := D.line ⟨x.1,x.2.1,x.2.2⟩
    L.a / L.b)
  obtain ⟨s,hs⟩ := forbidden.exists_notMem
  refine ⟨s,fun t ht hz => ?_⟩
  have h : (D.line t).a = s*(D.line t).b := sub_eq_zero.mp hz
  by_cases hb : (D.line t).b = 0
  · have ha : (D.line t).a = 0 := by simpa [hb] using h
    have incident := D.realises t ht 0
    have hc : (D.line t).c = 0 := by simpa [Form.contains,ha,hb] using (Eq.symm incident)
    exact (D.nonzero t ht).elim (· ha) (fun e => e.elim (· hb) (· hc))
  · apply hs
    apply Finset.mem_image.mpr
    refine ⟨(t.i,t.j,t.k),?_,(div_eq_iff hb).mpr h⟩
    simp only [bounds,Finset.mem_product,Finset.mem_Icc]
    unfold Valid at ht
    tauto
end Incidence
end GreenGrid
end

/- SixLines -/
section
/- Construct the nine certified Chasles intersections and recover a cubic in
the original affine coordinates. -/
namespace GreenGrid.Incidence
open MvPolynomial
open OMA.P_Green69_green_69_variants_elekes_szabo_R1_H1.H3ElekesSzabo

theorem unique_crossing {L M : ℝ × ℝ} (h : L.1 ≠ M.1) {x y : ℝ}
    (hx : p4 L x = p4 M x) (hy : p4 L y = p4 M y) : x = y := by
  have eq : (L.1-M.1)*(x-y) = 0 := by
    unfold p4 at hx hy
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr h))

/-- Two diagonal cells identified by their coordinates would give a second
intersection of the first cell's row with the second cell's column. -/
theorem distinct_cells (mark : Fin 3 → Fin 3 → Point) (rows cols : Fin 3 → ℝ × ℝ)
    (onRow : ∀ a b, mark a b 1 = p4 (rows a) (mark a b 0))
    (onCol : ∀ a b, mark a b 1 = p4 (cols b) (mark a b 0))
    (transverse : ∀ a b, (rows a).1 ≠ (cols b).1)
    (row_inj : ∀ a, Function.Injective (mark a))
    (col_inj : ∀ b, Function.Injective (fun a => mark a b)) :
    Function.Injective (fun c : Cell => mark c.1 c.2) := by
  intro ⟨a,b⟩ ⟨u,v⟩ h
  change mark a b = mark u v at h
  have atV : mark a b 1 = p4 (cols v) (mark a b 0) := by rw [h]; exact onCol u v
  have x := unique_crossing (transverse a v) ((onRow a b).symm.trans atV)
    ((onRow a v).symm.trans (onCol a v))
  have bv : b = v := row_inj a (by
    funext i
    fin_cases i
    · exact x
    · exact (onRow a b).trans ((congrArg (p4 (rows a)) x).trans (onRow a v).symm))
  have au : a = u := col_inj v (by simpa [bv] using h)
  exact Prod.ext au bv

theorem make_charts {lo hi m : ℤ} {point : Label → Point}
    (D : Grid lo hi m point) (s : ℝ)
    (usable : ∀ t, Valid lo hi m t → denom s (D.line t) ≠ 0) :
    Charts lo hi m (changeChart s ∘ point) := by
  intro i j k legal
  let mark := fun a b => changeChart s (point (slot i j k (a,b)))
  let rows := fun a => graph s (D.line (row i j k a))
  let cols := fun b => graph s (D.line (col i j k b))
  have onRow (a b : Fin 3) : mark a b 1 = p4 (rows a) (mark a b 0) := by
    apply on_graph (usable _ (legal_rows legal a))
    rw [← row_slot]
    exact D.realises _ (legal_rows legal a) _
  have onCol (a b : Fin 3) : mark a b 1 = p4 (cols b) (mark a b 0) := by
    apply on_graph (usable _ (legal_cols legal b))
    rw [← col_slot]
    exact D.realises _ (legal_cols legal b) _
  have cross (a b : Fin 3) : (rows a).1 ≠ (cols b).1 := by
    intro same
    have meet := (onRow a b).symm.trans (onCol a b)
    unfold p4 at meet
    rw [same] at meet
    exact D.separated _ _ (legal_rows legal a) (legal_cols legal b) (touching i j k a b)
      (proportional_of_graph_eq (usable _ (legal_rows legal a)) (usable _ (legal_cols legal b))
        (Prod.ext same (add_left_cancel meet)))
  have rowInj (a : Fin 3) : Function.Injective (mark a) := by
    intro b v eq
    apply row_roles a
    apply D.tripleDistinct _ (legal_rows legal a)
    apply chart_injective s
    simpa only [Function.comp_apply,row_slot] using eq
  have colInj (b : Fin 3) : Function.Injective (fun a => mark a b) := by
    intro a u eq
    apply col_roles b
    apply D.tripleDistinct _ (legal_cols legal b)
    apply chart_injective s
    simpa only [Function.comp_apply,col_slot] using eq
  let G : p59 ℝ := {
    row := rows
    column := cols
    abscissa := fun a b => mark a b 0
    meet := fun a b => (onRow a b).symm.trans (onCol a b)
    crossSlope := cross
    distinct := by
      intro c d he
      apply distinct_cells mark rows cols onRow onCol cross rowInj colInj
      funext t
      fin_cases t
      · exact congrArg Prod.fst he
      · exact (onRow c.1 c.2).trans ((congrArg Prod.snd he).trans (onRow d.1 d.2).symm) }
  refine ⟨G,fun c => ?_⟩
  funext t
  fin_cases t
  · rfl
  · exact (onRow c.1 c.2).symm

open OMA.P_Green69_green_69_variants_elekes_szabo_R1_H1.Erdos101.Hypergraph

theorem pullback (s : ℝ) (f : MvPolynomial (Fin 2) ℝ) (hf : f ≠ 0) :
    ∃ h : MvPolynomial (Fin 2) ℝ, h ≠ 0 ∧ h.totalDegree ≤ f.totalDegree ∧
      ∀ x : Point, eval x h = eval (changeChart s x) f := by
  let swap := Equiv.swap (0 : Fin 2) 1
  let g := rename (R := ℝ) swap f
  refine ⟨planeShear s g,?_,(p173 s g).trans (totalDegree_rename_le swap f),?_⟩
  · intro hz
    apply hf
    apply rename_injective swap swap.injective
    apply (planeShear s).injective
    simpa only [map_zero] using hz
  · intro x
    have hx : ![x 0,x 1] = x := by funext t; fin_cases t <;> rfl
    calc
      _ = eval ![x 0,x 1] (planeShear s g) := by rw [hx]
      _ = eval ![x 0,x 1+s*x 0] g := p348 s _ _ g
      _ = eval (![x 0,x 1+s*x 0] ∘ swap) f := eval_rename _ _ _
      _ = _ := by
        apply congrArg (fun z : Point => eval z f)
        funext t
        fin_cases t <;> simp [swap,changeChart]

/-- Lemma 4.4 for finite affine primal points from the dual-incidence
hypotheses. No preassigned Chasles grids or coordinate separation are input. -/
theorem cubic_of_grid {lo hi m : ℤ} (hm : 4 ≤ m) (hl : 2-m ≤ lo ∧ lo ≤ -1)
    (hh : 2 ≤ hi ∧ hi ≤ m-2) (point : Label → Point) (D : Grid lo hi m point) :
    ∃ f : MvPolynomial (Fin 2) ℝ, f ≠ 0 ∧ f.totalDegree ≤ 3 ∧
      ∀ u, Inside lo hi m u → eval (point u) f = 0 := by
  obtain ⟨s,hs⟩ := common_chart D
  obtain ⟨g,hg,hd,hvan⟩ := from_charts hm hl hh _ (make_charts D s hs)
  obtain ⟨f,hf,hdeg,he⟩ := pullback s g hg
  exact ⟨f,hf,hdeg.trans hd,fun u hu => (he _).trans (hvan u hu)⟩
/-- The exact affine cubic predicate used by the Green 69 parent, for any
finite set of original points covered by the grid labels. -/
theorem onCubic_of_grid {lo hi m : ℤ} (hm : 4 ≤ m) (hl : 2-m ≤ lo ∧ lo ≤ -1)
    (hh : 2 ≤ hi ∧ hi ≤ m-2) (point : Label → Point) (D : Grid lo hi m point)
    (S : Finset (ℝ × ℝ))
    (covered : ∀ x ∈ S, ∃ u, Inside lo hi m u ∧ point u = ![x.1,x.2]) :
    Green69.OnCubic S := by
  obtain ⟨f,hf,hd,hv⟩ := cubic_of_grid hm hl hh point D
  refine ⟨f,hf,hd,fun x hx => ?_⟩
  obtain ⟨u,hu,he⟩ := covered x hx
  exact he ▸ hv u hu

end GreenGrid.Incidence
end

/- ProjectiveDarts -/
section
/- Geometric meaning of the darts. Carrier equality is equality of primal
marks. A cyclic index belongs to the projected line, not to its spherical lift. -/
namespace TwoEdge
open GreenGrid.Incidence
variable {D V : Type*}

def Ribbon.oppositeGerm (M : Ribbon D V) (d : D) := M.turn^[(M.valence (M.tail d))/2] d

/-- Consecutive vertices in a finite cyclic enumeration. -/
def SuccSlot (n i j : Nat) := (j = i+1 ∧ j < n) ∨ (i+1 = n ∧ j = 0)
def Sides (n l c r : Nat) :=
  (SuccSlot n l c ∧ SuccSlot n c r) ∨ (SuccSlot n r c ∧ SuccSlot n c l)

theorem three_separate {n l c r : Nat} (hn : 3 ≤ n) (h : Sides n l c r) :
    l ≠ c ∧ c ≠ r ∧ l ≠ r := by unfold Sides SuccSlot at h; omega

/-- Incidence/cyclic-order interface of an oriented lift of a straight-line
arrangement. These are local data of that arrangement, independent of any
hexagon, orientation of the root edge, or integer indexing of a grid. -/
structure Realization (M : Ribbon D V) (A : Set Point) where
  carrier : D → Point
  form : V → Form
  marked (d : D) : carrier d ∈ A
  nonzero (d : D) : (form (M.tail d)).a ≠ 0 ∨ (form (M.tail d)).b ≠ 0 ∨ (form (M.tail d)).c ≠ 0
  incidence (d : D) : (form (M.tail d)).contains (carrier d)
  reversal (d : D) : carrier (M.flip d) = carrier d
  distinctTurns (d : D) (i j : Nat) : i < M.valence (M.tail d) → j < M.valence (M.tail d) →
    M.turn^[i] d = M.turn^[j] d → i = j
  /-- One line gives exactly two antipodal tangent rays at a vertex. -/
  sameLine (d e : D) : M.tail e = M.tail d →
    (carrier e = carrier d ↔ e = d ∨ e = M.oppositeGerm d)
  starComplete (d : D) (p : Point) : p ∈ A → (form (M.tail d)).contains p →
    ∃ i : Fin (M.valence (M.tail d)), carrier (M.turn^[i.val] d) = p
  cycleSize : Point → Nat
  atLeastThree (d : D) : 3 ≤ cycleSize (carrier d)
  slot : Point → V → Nat
  slot_congr (p : Point) (u v : V) :
    (form u).proportional (form v) → slot p u = slot p v
  /-- The two opposite rays lead to predecessor and successor, in either
  order, on the projective line's actual cycle of distinct vertices. -/
  cyclicNeighbors (d : D) : Sides (cycleSize (carrier d))
    (slot (carrier d) (M.tail (M.flip d))) (slot (carrier d) (M.tail d))
    (slot (carrier d) (M.tail (M.flip (M.oppositeGerm d))))

namespace Realization
variable {M : Ribbon D V} {A : Set Point} (G : Realization M A)

theorem germ_ray (z : D) (d : Dir) (h : M.valence (M.tail z) = 6) :
    M.oppositeGerm (M.ray z d) = M.ray z (Ribbon.opposite d) := by
  have hz : M.valence (M.tail (M.ray z d)) = 6 := (congrArg M.valence (M.tail_turns z d.val)).trans h
  unfold Ribbon.oppositeGerm
  rw [hz]
  exact (M.opposite_ray z d h).symm

theorem carrier_iff (z : D) (h : M.valence (M.tail z) = 6) (a b : Dir) :
    G.carrier (M.ray z a) = G.carrier (M.ray z b) ↔ a.val%3 = b.val%3 := by
  have inj : Function.Injective (M.ray z) := by
    intro i j he
    exact Fin.ext (G.distinctTurns z i.val j.val (by rw [h]; exact i.isLt) (by rw [h]; exact j.isLt) he)
  have tail := (M.tail_turns z a.val).trans (M.tail_turns z b.val).symm
  rw [G.sameLine (M.ray z b) (M.ray z a) tail, germ_ray z b h]
  rw [inj.eq_iff,inj.eq_iff]
  exact (show ∀ i j : Dir, (i = j ∨ i = Ribbon.opposite j) ↔ i.val%3=j.val%3 by decide) a b

theorem separate_edge (d : D) :
    ¬ (G.form (M.tail d)).proportional (G.form (M.tail (M.flip d))) := by
  intro eq
  exact (three_separate (G.atLeastThree d) (G.cyclicNeighbors d)).1
    (G.slot_congr (G.carrier d) _ _ eq).symm

theorem separate_neighbors (d : D) :
    ¬ (G.form (M.tail (M.flip (M.oppositeGerm d)))).proportional (G.form (M.tail (M.flip d))) := by
  intro eq
  exact (three_separate (G.atLeastThree d) (G.cyclicNeighbors d)).2.2
    (G.slot_congr (G.carrier d) _ _ eq).symm

end Realization
end TwoEdge
end

/- TriangleTest -/
section
namespace SphereSplit.Tangent
open ChamberSlice Set Classical
noncomputable section

/-- Independent signed wall normals constitute the coordinate map E. -/
def triangle (E : V ≃ₗ[ℝ] V) := sph (strict E.toLinearMap)
def corner (E : V ≃ₗ[ℝ] V) (i : Fin 3) := E.symm (Pi.single i 1)

theorem expansion (E : V ≃ₗ[ℝ] V) (x : V) :
    x=∑ i, E x i • corner E i := by
  apply E.injective
  ext j; simp [corner,Finset.sum_apply,Pi.single_apply]

theorem positive_triangle (E : V ≃ₗ[ℝ] V) (g : Normal) (ng : g≠0) :
    (∀ x∈triangle E,0<g x) ↔ ∀ i,0≤g (corner E i) := by
  constructor
  · intro all i
    let P : Set V := Set.pi Set.univ (fun _ => Ioi 0)
    have cl : (Pi.single i (1:ℝ) : V) ∈ closure P := by
      rw [show P=Set.pi Set.univ (fun _ : Fin 3 => Ioi (0:ℝ)) by rfl,closure_pi_set]
      intro j _; simp [closure_Ioi,Pi.single_apply]; split <;> norm_num
    let lin := g.comp E.symm.toLinearMap
    have cont := lin.continuous_of_finiteDimensional
    apply (show closure P ⊆ {y | 0≤lin y} from closure_minimal _ (isClosed_le continuous_const cont)) cl
    intro y hy
    let z := E.symm y
    have p : z∈strict E.toLinearMap := by intro j; simpa [z] using hy j (Set.mem_univ _)
    have ne : z≠0 := fun e => strict_nz E.toLinearMap (e ▸ p)
    have pos := all (unit z) (unit_mem (strict_hom E.toLinearMap) p ne)
    exact (by simpa [unit,rad_pos ne] using pos : 0<g z).le
  · intro weak x hx
    have some : ∃ i,0<g (corner E i) := by
      by_contra! none
      apply ng; apply LinearMap.ext; intro z
      have e := congrArg g (expansion E z)
      simpa [show ∀ i,g (corner E i)=0 from fun i => le_antisymm (none i) (weak i)] using e
    obtain ⟨j,plus⟩ := some
    have e := congrArg g (expansion E x)
    rw [e,map_sum]; simp only [map_smul,smul_eq_mul]
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hx.1 i).le (weak i))
      ⟨j,Finset.mem_univ _,mul_pos (hx.1 j) plus⟩

theorem uncut_triangle (E : V ≃ₗ[ℝ] V) (g : Normal) (ng : g≠0) :
    (∀ x∈triangle E,g x≠0) ↔
      (∀ i,0≤g (corner E i)) ∨ (∀ i,g (corner E i)≤0) := by
  have neg := positive_triangle E (-g) (neg_ne_zero.mpr ng)
  simp only [LinearMap.neg_apply,Left.nonneg_neg_iff,Left.neg_pos_iff] at neg
  rw [← positive_triangle E g ng,← neg]
  constructor
  · intro all
    have conn := (pieces_connected E.toLinearMap g).1
    have incl : triangle E ⊆ {x | 0<g x} ∪ {x | g x<0} := fun x hx => (lt_or_gt_of_ne (all x hx)).symm
    exact conn.subset_or_subset (isOpen_lt continuous_const g.continuous_of_finiteDimensional)
      (isOpen_lt g.continuous_of_finiteDimensional continuous_const) (Set.disjoint_left.mpr (fun {x} p n => (not_lt_of_gt (show 0<g x from p)) (show g x<0 from n))) incl
  · rintro (p|n) x hx
    · exact (p x hx).ne'
    · exact (n x hx).ne

/-- All added, oriented inequalities preserve the entire triangle. -/
theorem triangle_chamber (E : V ≃ₗ[ℝ] V) (extra : Finset Normal) (nz : ∀ g∈extra,g≠0) :
    {x∈triangle E | ∀ g∈extra,0<g x}=triangle E ↔ ∀ g∈extra,∀ i,0≤g (corner E i) := by
  constructor
  · intro eq g hg
    apply (positive_triangle E g (nz g hg)).mp
    intro x hx
    have mem : x∈{x∈triangle E | ∀ g∈extra,0<g x} := by rw [eq]; exact hx
    exact mem.2 g hg
  · intro weak; ext x; exact ⟨fun h => h.1,fun hx => ⟨hx,fun g hg => (positive_triangle E g (nz g hg)).mpr (weak g hg) x hx⟩⟩

/-- The lines through p cover the sample at p, with the common point counted once. -/
theorem two_line_bound (A : Finset Primal) (p : Primal) (hp : p∈A) (u w : V)
    (pU : dual p u=0) (pW : dual p w=0)
    (cover : ∀ q∈A, dual q u=0 ∨ dual q w=0) (k : ℕ)
    (cu : (A.filter (fun q => dual q u=0)).card≤k)
    (cw : (A.filter (fun q => dual q w=0)).card≤k) : A.card+1≤2*k := by
  classical
  let U := A.filter (fun q => dual q u=0)
  let W := A.filter (fun q => dual q w=0)
  have eq : U∪W=A := by ext q; simp [U,W]; grind
  have mem : p∈U∩W := by simp [U,W,hp,pU,pW]
  have bound := Finset.card_pos.mpr (show (U∩W).Nonempty from ⟨p,mem⟩)
  have e := Finset.card_union_add_card_inter U W
  rw [eq] at e; change U.card≤k at cu; change W.card≤k at cw; omega

end
end SphereSplit.Tangent
end

/- SmallCarrier -/
section
namespace SphereSplit.Tangent
open ChamberSlice Finset Classical
noncomputable section

theorem three_positions (A : Finset Primal) (p : Primal) (hp : p∈A)
    (T : Atlas (A.image dual) (dual p)) (k : ℕ) (large : 2*k≤A.card)
    (cap : ∀ w∈cutRays ((A.image dual).erase (dual p)) (dual p),
      (A.filter (fun q => dual q w=0)).card≤k) :
    3≤(T.chart.roots (wallList ((A.image dual).erase (dual p)))).card+1 := by
  let S := A.image dual
  let f := dual p
  let L := wallList (S.erase f)
  let C := T.chart
  let n := (C.roots L).card
  let j0 : C.Slot L := 0
  let j1 : C.Slot L := Fin.last n
  have hs := dual_simple A
  have hf : f∈S := mem_image_of_mem _ hp
  have atI (i) := (((S.erase f).equivFin).symm i).property
  have rep (w : V) : w∈cutRays (S.erase f) f ↔ ∃ i,w=C.vertex L i ∨ w= -C.vertex L i := by
    have e := C.vertex_enumeration L T.anchor rfl (dual_nz p)
      (fun i => hs.nz _ (mem_erase.mp (atI i)).2)
      (fun i => hs.sep _ hf _ (mem_erase.mp (atI i)).2 (mem_erase.mp (atI i)).1.symm) w
    rwa [marks_image,image_walls] at e
  have marked (i : C.Slot L) := (rep (C.vertex L i)).mpr ⟨i,Or.inl rfl⟩
  have onF (i : C.Slot L) : f (C.vertex L i)=0 := by
    obtain ⟨g,hg,h⟩ := mem_biUnion.mp (marked i)
    obtain ⟨ne,mem⟩ := mem_erase.mp hg
    exact ((mem_rays (dual_nz p) (hs.nz _ mem) (hs.sep _ hf _ mem ne.symm) _).mp h).2.1
  by_contra! few
  change n+1<3 at few
  have cover (q : Primal) (hq : q∈A) : dual q (C.vertex L j0)=0 ∨ dual q (C.vertex L j1)=0 := by
    by_cases eq : dual q=f
    · exact Or.inl ((DFunLike.congr_fun eq _).trans (onF j0))
    have hq' : dual q∈S := mem_image_of_mem _ hq
    have sep := hs.sep _ hf _ hq' (Ne.symm eq)
    obtain ⟨w,rw',_,pair⟩ := pair_description (dual_nz p) (dual_nz q) sep
    have inPair : w∈pairSet f (dual q) := by rw [pair]; simp
    have ray := (mem_rays (dual_nz p) (dual_nz q) sep w).mpr inPair
    obtain ⟨i,wi⟩ := (rep w).mp (mem_biUnion.mpr ⟨dual q,mem_erase.mpr ⟨eq,hq'⟩,ray⟩)
    have q0 : dual q (C.vertex L i)=0 := by
      rcases wi with rfl|rfl
      · exact inPair.2.2
      · simpa using inPair.2.2
    have either : i=j0 ∨ i=j1 := by
      have r : i.val<n+1 := i.isLt
      by_cases z : i.val=0
      · exact Or.inl (Fin.ext z)
      · exact Or.inr (Fin.ext (show i.val=n by omega))
    rcases either with rfl|rfl <;> simp_all
  have bound := two_line_bound A p hp _ _ (onF j0) (onF j1) cover k (cap _ (marked j0)) (cap _ (marked j1))
  omega

end
end SphereSplit.Tangent
end

/- StarReal -/
section
/- Cyclic enumeration of the actual lifted tangent germs. -/
namespace SphereSplit.DualReal
open ChamberSlice Tangent SignedDarts GapCycle Function Set Classical
noncomputable section
variable {S : Finset Normal} (K : SignedDarts.Field S) (A : Arrangement S)

def rank {n : ℕ} (d : Lift n) := (if d.1 then n+1 else 0)+d.2.val
theorem rank_lt {n : ℕ} (d : Lift n) : rank d<2*(n+1) := by unfold rank; split <;> omega
theorem rank_step {n : ℕ} (d : Lift n) : rank (step d)=(rank d+1)%(2*(n+1)) := by
  obtain ⟨b,i⟩ := d
  refine Fin.lastCases ?_ (fun j => ?_) i
  · cases b
    · simp [rank,step,Fin.val_last,Nat.mod_eq_of_lt (show n+1<2*(n+1) by omega)]
    · simp [rank,step,Fin.val_last,show n+1+n+1=2*(n+1) by omega]
  · cases b <;> simp [rank,step,Fin.val_succ] <;> rw [Nat.mod_eq_of_lt (by omega)] <;> omega

theorem rank_iter {n : ℕ} (d : Lift n) (i : ℕ) :
    rank (step^[i] d)=(rank d+i)%(2*(n+1)) := by
  induction i with
  | zero => simp [Nat.mod_eq_of_lt (rank_lt d)]
  | succ i ih => rw [iterate_succ_apply',rank_step,ih,Nat.mod_add_mod]; congr 1

theorem visit {n : ℕ} (d : Lift n) : Bijective (fun i : Fin (2*(n+1)) => step^[i.val] d) := by
  have inj : Injective (fun i : Fin (2*(n+1)) => step^[i.val] d) := by
    intro i j e
    have z := congrArg rank e
    change rank (step^[i.val] d)=rank (step^[j.val] d) at z
    rw [rank_iter,rank_iter] at z
    have m : i.val ≡ j.val [MOD 2*(n+1)] := Nat.ModEq.add_left_cancel' (rank d) z
    exact Fin.ext (by simpa [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using m)
  have eq : Fintype.card (Fin (2*(n+1)))=Fintype.card (Lift n) := by simp [Lift]
  exact ⟨inj,(Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq eq)).mp inj⟩

def M := ribbon K A true
theorem turns (v : vertices S) (d : (K v).dirs) (i : ℕ) :
    (M K A).turn^[i] ⟨v,d⟩=⟨v,step^[i] d⟩ := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply',iterate_succ_apply',ih]; rfl

theorem val (v : vertices S) : (M K A).valence v=2*((K v).chart.roots (Tangent.walls S v.val)).card+2 := by
  change Fintype.card (Lift _)=_; simp [Lift]; omega

theorem opp (v : vertices S) (d : (K v).dirs) : (M K A).oppositeGerm ⟨v,d⟩=⟨v,antipode d⟩ := by
  unfold TwoEdge.Ribbon.oppositeGerm
  change (M K A).turn^[((M K A).valence v)/2] _=_
  rw [turns,val,show (2*((K v).chart.roots (Tangent.walls S v.val)).card+2)/2=
    ((K v).chart.roots (Tangent.walls S v.val)).card+1 by omega,opposite_at_half]

theorem distinct_turns (d : Germ K) (i j : ℕ) (hi : i<(M K A).valence d.1) (hj : j<(M K A).valence d.1)
    (e : (M K A).turn^[i] d=(M K A).turn^[j] d) : i=j := by
  obtain ⟨v,d⟩ := d
  change i<(M K A).valence v at hi; change j<(M K A).valence v at hj
  rw [val] at hi hj; rw [turns,turns] at e
  exact congrArg Fin.val ((visit d).1 (a₁:=⟨i,by omega⟩) (a₂:=⟨j,by omega⟩) (eq_of_heq (Sigma.mk.inj e).2))

theorem vertex_unit (A : Arrangement S) (v : vertices S) : radius v.val=1 := by
  obtain ⟨f,hf,g,hg,ne,z⟩ := mem_vertices.mp v.property
  exact ((mem_rays (A.simple.nz _ hf) (A.simple.nz _ hg) (A.simple.sep _ hf _ hg ne.symm) _).mp z).1

theorem ray_data (K : SignedDarts.Field S) (A : Arrangement S) (d : Germ K) : radius (rayOf K d)=1 ∧ perpendicular d.1.val (rayOf K d)=0 := by
  obtain ⟨g,hm,h⟩ := Finset.mem_biUnion.mp (show (rayOf K d)∈cutRays (incident S d.1.val) (perpendicular d.1.val)
    from ((K d.1).bijection A.simple (vertex_unit A _)).1 (Set.mem_univ _))
  obtain ⟨hg,gv⟩ := Finset.mem_filter.mp hm
  have hv := vertex_unit A d.1
  have y := (mem_rays (normal_ne hv) (A.simple.nz _ hg) (separates hv gv) _).mp h
  exact ⟨y.1,y.2.1⟩

def carrierN (d : Germ K) : S := ⟨(germ_owner A.simple (vertex_unit A d.1) (K d.1) d.2).exists.choose,
  (germ_owner A.simple (vertex_unit A d.1) (K d.1) d.2).exists.choose_spec.1⟩
theorem carrier_spec (d : Germ K) : (carrierN K A d).val d.1.val=0 ∧ (carrierN K A d).val (rayOf K d)=0 :=
  (germ_owner A.simple (vertex_unit A d.1) (K d.1) d.2).exists.choose_spec.2
theorem carrier_eq {d : Germ K} (f : S) (fv : f.val d.1.val=0) (fr : f.val (rayOf K d)=0) :
    carrierN K A d=f := Subtype.ext ((germ_owner A.simple (vertex_unit A _) _ d.2).unique
      (germ_owner A.simple (vertex_unit A _) _ d.2).exists.choose_spec ⟨f.property,fv,fr⟩)
theorem carrier_germ {s} (H : Data S s) (d : SignedDarts.Dart S s) :
    carrierN K A (germ H K d)=owner d.side := carrier_eq K A _ (owns H K d).2.1 (owns H K d).2.2
theorem carrier_rev (d : Germ K) : carrierN K A (reverseG K A d)=carrierN K A d := by
  obtain ⟨s,H,a,rfl⟩ := exhaust K A.simple A.span A.many d
  rw [reverse_germ,carrier_germ,carrier_germ]; rfl

theorem opp_ray (d : Germ K) : rayOf K ((M K A).oppositeGerm d)= -rayOf K d := by
  obtain ⟨v,d⟩ := d; rw [opp]
  exact ((K v).chart.antipodal_ends _ d).1
theorem carrier_opp (d : Germ K) : carrierN K A ((M K A).oppositeGerm d)=carrierN K A d := by
  apply carrier_eq; obtain ⟨v,i⟩ := d; rw [opp]; exact (carrier_spec K A _).1
  rw [opp_ray,map_neg,(carrier_spec K A d).2,neg_zero]

theorem same_line (d e : Germ K) (v : e.1=d.1) :
    carrierN K A e=carrierN K A d ↔ e=d ∨ e=(M K A).oppositeGerm d := by
  constructor
  · intro f
    let u := carrierN K A d
    have h := (carrier_spec K A e).2; rw [f] at h
    obtain ⟨re,te⟩ := ray_data K A e; rw [v] at te
    obtain ⟨rd,td⟩ := ray_data K A d
    have hv := vertex_unit A d.1
    rcases pair_antipodes (normal_ne hv) (A.simple.nz _ u.property) (separates hv (carrier_spec K A d).1)
      (v:=rayOf K d) (w:=rayOf K e) ⟨rd,td,(carrier_spec K A d).2⟩ ⟨re,te,h⟩ with eq|eq
    · exact Or.inl (germ_ext K A.simple _ _ (congrArg Subtype.val v) eq)
    · apply Or.inr; apply germ_ext K A.simple
      · rcases d with ⟨w,j⟩; rw [opp]; exact congrArg Subtype.val v
      · rw [opp_ray,eq]
  · rintro (rfl|rfl); exact rfl; exact carrier_opp K A _

theorem complete (d : Germ K) (f : S) (fv : f.val d.1.val=0) :
    ∃ i : Fin ((M K A).valence d.1),carrierN K A ((M K A).turn^[i.val] d)=f := by
  obtain ⟨v,d⟩ := d
  change f.val v.val=0 at fv
  have hv := vertex_unit A v; have nf := A.simple.nz _ f.property
  obtain ⟨u,_,_,eq⟩ := pair_description (normal_ne hv) nf (separates hv fv)
  have z : u∈pairSet (perpendicular v.val) f.val := by rw [eq]; simp
  have mark : u∈cutRays (incident S v.val) (perpendicular v.val) := Finset.mem_biUnion.mpr
    ⟨f.val,Finset.mem_filter.mpr ⟨f.property,fv⟩,(mem_rays (normal_ne hv) nf (separates hv fv) _).mpr z⟩
  obtain ⟨j,_,hit⟩ := ((K v).bijection A.simple hv).2.2 mark
  obtain ⟨i,ij⟩ := (visit d).2 j
  refine ⟨⟨i.val,by change i.val<(M K A).valence v; rw [val]; have := i.isLt; omega⟩,?_⟩
  rw [turns]; apply carrier_eq K A _ fv; change f.val ((K v).ray (step^[i.val] d))=0
  change step^[i.val] d=j at ij; rw [ij,hit]; exact z.2.2

end
end SphereSplit.DualReal
end

/- GapSlots -/
section
/- Actual lifted gaps and their endpoint positions in the cyclic carrier chart. -/
namespace SphereSplit.DualReal
open ChamberSlice Tangent SignedDarts GapCycle Set Classical
noncomputable section
variable {S : Finset Normal} {f : Normal} (T : Atlas S f)
abbrev Ls := wallList (S.erase f)
abbrev W (T : Atlas S f) := Lift (T.chart.roots (Ls (S:=S) (f:=f))).card

def position (v : V) : ℕ := ∑ i : T.Slots,
  if v=T.chart.vertex Ls i ∨ v= -T.chart.vertex Ls i then i.val else 0

theorem position_neg (v : V) : position T (-v)=position T v := by
  unfold position; apply Finset.sum_congr rfl; intro i _
  simp only [neg_eq_iff_eq_neg,neg_neg,or_comm]

theorem position_vertex (i : T.Slots) : position T (T.chart.vertex Ls i)=i.val := by
  unfold position
  simp only [T.chart.vertex_orbits Ls]; simp

theorem position_start (d : W T) : position T (T.chart.startRay Ls d)=d.2.val := by
  rw [T.chart.sheet_vertex]; cases e:d.1 <;> simp [CarrierChart.chooseSheet,position_neg,position_vertex]

theorem lift_at (hs : Simple S) (hf : f∈S) {v : V} (mv : v∈vertices S) (fv : f v=0) :
    ∃ j : W T, T.chart.startRay Ls j=v := by
  have hit := (Polygon.carrier_marks hs hf v).mpr ⟨mv,fv⟩
  have nz (i) := hs.nz _ (Finset.mem_erase.mp (((S.erase f).equivFin).symm i).property).2
  have sep (i) := hs.sep _ hf _ (Finset.mem_erase.mp (((S.erase f).equivFin).symm i).property).2
    (Finset.mem_erase.mp (((S.erase f).equivFin).symm i).property).1.symm
  have mem : v∈marks (wallList (S.erase f)) f := by rw [marks_image,image_walls]; exact hit
  obtain ⟨i,h|h⟩ := (T.chart.vertex_enumeration Ls T.anchor rfl (hs.nz _ hf) nz sep v).mp mem
  · exact ⟨(false,i),h.symm⟩
  · exact ⟨(true,i),by rw [T.chart.sheet_vertex]; exact h.symm⟩

theorem gap_data (hs : Simple S) (hf : f∈S) (d : W T) :
    ∃ s : Normal → Bool, (sideEdge S s f).Nonempty ∧
      T.chart.startRay Ls d∈vertices S ∧ T.chart.endRay Ls d∈vertices S ∧
      T.chart.startRay Ls d∈closure (sideEdge S s f) ∧ T.chart.endRay Ls d∈closure (sideEdge S s f) := by
  classical
  let L := wallList (S.erase f)
  let C := T.chart
  have nz (i) := hs.nz _ (Finset.mem_erase.mp (((S.erase f).equivFin).symm i).property).2
  have sep (i) := hs.sep _ hf _ (Finset.mem_erase.mp (((S.erase f).equivFin).symm i).property).2
    (Finset.mem_erase.mp (((S.erase f).equivFin).symm i).property).1.symm
  let _ : Nonempty (Fin (S.erase f).card) := ⟨T.anchor⟩
  have mark (j : W T) : C.startRay L j∈vertices S := by
    have m : C.startRay L j∈marks L f := by
      rw [C.vertex_enumeration L T.anchor rfl (hs.nz _ hf) nz sep,C.sheet_vertex]
      cases e:j.1 <;> exact ⟨j.2,by simp [CarrierChart.chooseSheet]⟩
    rw [marks_image,image_walls] at m
    exact ((Polygon.carrier_marks hs hf _).mp m).1
  let c := if d.1 then oppositeWord (C.label L d.2) else C.label L d.2
  let s : Normal → Bool := fun g => if h:g∈S.erase f then c ((S.erase f).equivFin ⟨g,h⟩) else true
  have extWord : (fun i => s (L i))=c := by funext i; unfold s; rw [dif_pos (show L i∈S.erase f from (((S.erase f).equivFin).symm i).property)]; simp [L,wallList]
  have eq : sideEdge S s f=arc L f c := (physical_edge ..).trans (congrArg (arc L f) extWord)
  have ed := C.endpoints_in_closure L T.anchor rfl (hs.nz _ hf) nz sep d.2
  have pp : (arc L f (C.label L d.2)).Nonempty := by
    rw [C.whole_gap L T.anchor rfl (hs.nz _ hf) nz sep]
    exact ⟨_,C.sample L d.2,C.sampled L d.2,rfl⟩
  refine ⟨s,?_,mark d,(C.incident L d) ▸ mark (step d),?_,?_⟩
  · rw [eq]; cases e:d.1
    · simpa [c,e] using pp
    · obtain ⟨x,hx⟩ := pp; exact ⟨-x,by simpa [c,e] using (arc_neg L f _ x).mpr hx⟩
  · rw [eq]; cases e:d.1
    · simpa [c,e,CarrierChart.startRay,CarrierChart.chooseSheet] using ed.1
    · simp only [c,e,if_true,Star.neg_arc_closure,CarrierChart.startRay,CarrierChart.chooseSheet,neg_neg]; exact ed.1
  · rw [eq]; cases e:d.1
    · simpa [c,e,CarrierChart.endRay,CarrierChart.chooseSheet] using ed.2
    · simp only [c,e,if_true,Star.neg_arc_closure,CarrierChart.endRay,CarrierChart.chooseSheet,neg_neg]; exact ed.2

theorem next_slot {n : ℕ} (j : Lift n) : TwoEdge.SuccSlot (n+1) j.2.val (step j).2.val := by
  rw [slot_next]; unfold TwoEdge.SuccSlot
  by_cases h:j.2.val+1<n+1
  · exact Or.inl ⟨Nat.mod_eq_of_lt h,Nat.mod_lt _ (by omega)⟩
  · have eq : j.2.val+1=n+1 := by omega
    simp [eq]

theorem neighbors_different {n : ℕ} (many : 3≤n+1) (j : Lift n) : (back j).2.val≠(step j).2.val := by
  have l := next_slot (back j); rw [(inverse j).2] at l
  have r := next_slot j
  unfold TwoEdge.SuccSlot at l r
  rcases l with h|h <;> rcases r with k|k <;> omega

end
end SphereSplit.DualReal
end

/- StraightContinuation -/
section
/- Straight continuation reaches the two immediate projective neighbors on its owner. -/
namespace SphereSplit.DualReal
open ChamberSlice Tangent SignedDarts GapCycle Set Classical
noncomputable section
variable {S : Finset Normal} (K : SignedDarts.Field S) (A : Arrangement S)
variable {f : Normal} (T : Atlas S f)

theorem realize_gap (hf : f∈S) (q : W T) (many : 3≤(T.chart.roots (wallList (S.erase f))).card+1) :
    ∃ d : Germ K, (carrierN K A d).val=f ∧ d.1.val=T.chart.startRay (wallList (S.erase f)) q ∧
      (reverseG K A d).1.val=T.chart.startRay (wallList (S.erase f)) (step q) := by
  obtain ⟨s,hit,vm,wm,vc,wc⟩ := gap_data T A.simple hf q
  let H : Data S s := ⟨A.simple,A.span,A.many,by obtain ⟨x,hx⟩ := hit; exact both_sides (A.simple.nz _ hf) s hx⟩
  let v : C S s := ⟨_,Finset.mem_filter.mpr ⟨vm,(Polygon.side_in_rim H.realized hf vc).1⟩⟩
  let w : C S s := ⟨_,Finset.mem_filter.mpr ⟨wm,(Polygon.side_in_rim H.realized hf wc).1⟩⟩
  let a : SignedDarts.Dart S s := ⟨⟨f,Finset.mem_filter.mpr ⟨hf,hit⟩⟩,v,vc⟩
  have ne : w≠v := fun e => (T.chart.proper_ends (wallList (S.erase f)) (Finset.card_pos.mp (by omega)) q).1 (congrArg Subtype.val e)
  have flip_eq : (flip H a).tail=w := (other_end H a).unique (other_end H a).exists.choose_spec ⟨wc,ne⟩
  refine ⟨germ H K a,by rw [carrier_germ]; rfl,rfl,?_⟩
  rw [reverse_germ,T.chart.incident]
  exact congrArg Subtype.val flip_eq

theorem projective_neighbors (d : Germ K) (owner_eq : (carrierN K A d).val=f)
    (many : 3≤(T.chart.roots (wallList (S.erase f))).card+1) :
    TwoEdge.Sides ((T.chart.roots (wallList (S.erase f))).card+1)
      (position T (reverseG K A d).1.val) (position T d.1.val)
      (position T (reverseG K A ((M K A).oppositeGerm d)).1.val) := by
  have hf := owner_eq ▸ (carrierN K A d).property
  have fv : f d.1.val=0 := owner_eq ▸ (carrier_spec K A d).1
  obtain ⟨j,center⟩ := lift_at T A.simple hf d.1.property fv
  obtain ⟨r,cr,vr,hr⟩ := realize_gap K A T hf j many
  obtain ⟨l',cl',vl',hl'⟩ := realize_gap K A T hf (back j) many
  let l := reverseG K A l'
  have cl : (carrierN K A l).val=f := (congrArg Subtype.val (carrier_rev K A l')).trans cl'
  have vl : l.1=d.1 := Subtype.ext (by simpa only [(inverse j).2,center] using hl')
  have vr' : r.1=d.1 := Subtype.ext (vr.trans center)
  have left := (same_line K A d l vl).mp (Subtype.ext (cl.trans owner_eq.symm))
  have right := (same_line K A d r vr').mp (Subtype.ext (cr.trans owner_eq.symm))
  have ll : position T (reverseG K A l).1.val=(back j).2.val := by
    change position T (reverseG K A (reverseG K A l')).1.val=_
    rw [reverse_twice,vl',position_start]
  have rr : position T (reverseG K A r).1.val=(step j).2.val := by rw [hr,position_start]
  have cc : position T d.1.val=j.2.val := by rw [← center,position_start]
  have diff : l≠r := by intro eq; rw [eq,rr] at ll; exact neighbors_different many j ll.symm
  have bracket : TwoEdge.SuccSlot ((T.chart.roots (wallList (S.erase f))).card+1) (position T (reverseG K A l).1.val) (position T d.1.val) ∧
      TwoEdge.SuccSlot ((T.chart.roots (wallList (S.erase f))).card+1) (position T d.1.val) (position T (reverseG K A r).1.val) := by
    rw [ll,cc,rr]; exact ⟨by simpa only [(inverse j).2] using next_slot (back j),next_slot j⟩
  rcases left with h|h <;> rcases right with e|e
  · exact False.elim (diff (h.trans e.symm))
  · exact Or.inl (by simpa only [h,e] using bracket)
  · exact Or.inr (by simpa only [h,e] using bracket)
  · exact False.elim (diff (h.trans e.symm))

end
end SphereSplit.DualReal
end

/- DualRealization -/
section
/- The original TwoEdge.Realization for finite sets of affine primal marks. -/
namespace SphereSplit.DualReal
open ChamberSlice Tangent SignedDarts GreenGrid.Incidence Set Classical
noncomputable section
abbrev planes (P : Finset Primal) := P.image dual
variable (P : Finset Primal) (K : SignedDarts.Field (planes P)) (A : Arrangement (planes P))

def primalOf (f : planes P) : P :=
  ⟨(Finset.mem_image.mp f.property).choose,(Finset.mem_image.mp f.property).choose_spec.1⟩
theorem primalOf_spec (f : planes P) : dual (primalOf P f).val=f.val :=
  (Finset.mem_image.mp f.property).choose_spec.2
theorem primalOf_inj : Function.Injective (primalOf P) := fun a b e => Subtype.ext
  ((primalOf_spec P a).symm.trans ((congrArg (fun z : P => dual z.val) e).trans (primalOf_spec P b)))

def readMark (d : Germ K) : P := primalOf P (carrierN K A d)
def formAt (v : V) : Form := ⟨v 0,v 1,v 2⟩
theorem contains_iff (p : Primal) (v : V) : (formAt v).contains p ↔ dual p v=0 := by
  simp only [Form.contains,formAt,dual_apply]; constructor <;> intro h <;> linarith [h]

theorem proportional_unit {u v : V} (hu : radius u=1) (hv : radius v=1)
    (eq : (formAt u).proportional (formAt v)) : v=u ∨ v= -u := by
  obtain ⟨c,_,a,b,d⟩ := eq
  have scale : v=c • u := by funext i; fin_cases i <;> assumption
  have norm := congrArg radius scale
  rw [rad_smul,hu,hv,mul_one] at norm
  rcases le_or_gt 0 c with pos|neg
  · rw [abs_of_nonneg pos] at norm; simpa [← norm] using Or.inl (b:=v= -u) scale
  · rw [abs_of_neg neg] at norm; have one : c= -1 := by linarith
    exact Or.inr (by simpa [one] using scale)

variable (T : ∀ p : P,Atlas (planes P) (dual p.val))
def sizeAt (p : Primal) := if h:p∈P then ((T ⟨p,h⟩).chart.roots (wallList ((planes P).erase (dual p)))).card+1 else 0
def slotAt (p : Primal) (v : V) := if h:p∈P then position (T ⟨p,h⟩) v else 0

def realization (three : ∀ p : P,3≤((T p).chart.roots (wallList ((planes P).erase (dual p.val)))).card+1) :
    TwoEdge.Realization (M K A) (↑P : Set Primal) where
  carrier d := (readMark P K A d).val
  form v := formAt v.val
  marked d := (readMark P K A d).property
  nonzero d := by
    by_contra! hz
    have zero : d.1.val=0 := by funext i; fin_cases i <;> first | exact hz.1 | exact hz.2.1 | exact hz.2.2
    have h := vertex_unit A d.1; simp [zero,radius] at h
  incidence d := (contains_iff ..).mpr (by rw [show dual (readMark P K A d).val=_ from primalOf_spec P _]; exact (carrier_spec K A d).1)
  reversal d := congrArg (fun f => (primalOf P f).val) (carrier_rev K A d)
  distinctTurns := distinct_turns K A
  sameLine d e v := by
    change (primalOf P (carrierN K A e)).val=(primalOf P (carrierN K A d)).val ↔ _
    rw [← Subtype.ext_iff,(primalOf_inj P).eq_iff]; exact same_line K A d e v
  starComplete d p hp hit := by
    let f : planes P := ⟨dual p,Finset.mem_image_of_mem _ hp⟩
    obtain ⟨i,hi⟩ := complete K A d f ((contains_iff ..).mp hit)
    refine ⟨i,dual_kernel_injective (congrArg LinearMap.ker ?_)⟩
    exact (primalOf_spec P _).trans (congrArg Subtype.val hi)
  cycleSize := sizeAt P T
  atLeastThree d := by
    let p := readMark P K A d
    change 3 ≤ sizeAt P T p.val; simp [sizeAt,p.property,three p]
  slot p v := slotAt P T p v.val
  slot_congr p u v h := by
    rcases proportional_unit (vertex_unit A u) (vertex_unit A v) h with e|e
    · rw [e]
    · simp [slotAt,e,position_neg]
  cyclicNeighbors d := by
    let p := readMark P K A d
    have h := projective_neighbors K A (T p) d (primalOf_spec P _).symm (three p)
    change TwoEdge.Sides (sizeAt P T p.val) (slotAt P T p.val (reverseG K A d).1.val) (slotAt P T p.val d.1.val) (slotAt P T p.val (reverseG K A ((M K A).oppositeGerm d)).1.val)
    simpa only [sizeAt,slotAt,dif_pos p.property] using h

end
end SphereSplit.DualReal
end

/- OriginalPoints -/
section
/- Instantiate the grid interface from the planar point-set hypothesis of Green 69. -/
namespace SphereSplit.DualReal
open ChamberSlice Tangent SignedDarts Finset Classical Set
noncomputable section

def coords (p : ℝ × ℝ) : Primal := ![p.1,p.2]
theorem coords_inj : Function.Injective coords := fun p q h => Prod.ext (congrFun h 0) (congrFun h 1)
def marksOf (X : Finset (ℝ × ℝ)) := X.image coords
theorem count_marks (X : Finset (ℝ × ℝ)) : (marksOf X).card=X.card := card_image_of_injective _ coords_inj
theorem dual_inj : Function.Injective dual := fun _ _ h => dual_kernel_injective (congrArg LinearMap.ker h)

theorem fiber_collinear (X : Finset (ℝ × ℝ)) {v : V} (nz : v≠0) :
    Collinear ℝ (↑(X.filter (fun p => dual (coords p) v=0)) : Set (ℝ × ℝ)) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  have eq {p : ℝ × ℝ} (hp : p∈X.filter (fun q => dual (coords q) v=0)) :
      p.1*v 0+p.2*v 1=v 2 := sub_eq_zero.mp ((dual_apply _ _).symm.trans (mem_filter.mp hp).2)
  by_cases b : v 1=0
  · by_cases a : v 0=0
    · refine ⟨0,0,fun p hp => False.elim (nz ?_)⟩
      have c := eq hp; simp [a,b] at c
      funext i; fin_cases i <;> first | assumption | exact c.symm
    · refine ⟨(v 2/v 0,0),(0,1),fun p hp => ⟨p.2,?_⟩⟩
      have h := eq hp; rw [b,mul_zero,add_zero] at h
      apply Prod.ext
      · change p.1=p.2*0+v 2/v 0; rw [mul_zero,zero_add]; exact (eq_div_iff a).mpr h
      · change p.2=p.2*1+0; ring
  · refine ⟨(0,v 2/v 1),(1,-v 0/v 1),fun p hp => ⟨p.1,?_⟩⟩
    apply Prod.ext
    · change p.1=p.1*1+0; ring
    · change p.2=p.1*(-v 0/v 1)+v 2/v 1
      have h := eq hp; field_simp [b]; linarith [h]

theorem fiber_cap {X : Finset (ℝ × ℝ)} {k : ℕ} (cap : Green69.AtMostOnLine k X)
    {v : V} (nz : v≠0) : ((marksOf X).filter (fun q => dual q v=0)).card≤k := by
  classical
  have h := cap (X.filter (fun p => dual (coords p) v=0)) (filter_subset _ _) (fiber_collinear X nz)
  unfold marksOf; rw [filter_image,card_image_of_injective _ coords_inj]; exact h

theorem arrangementFrom {X : Finset (ℝ × ℝ)} {k : ℕ} (hk : 3≤k) (large : 2*k≤X.card)
    (cap : Green69.AtMostOnLine k X) : Arrangement (planes (marksOf X)) := by
  refine ⟨dual_simple _,?_,?_⟩
  · intro v all; by_contra z
    have h := fiber_cap cap z
    have full : (marksOf X).filter (fun q => dual q v=0)=marksOf X :=
      filter_eq_self.mpr (fun q hq => all _ (mem_image_of_mem _ hq))
    rw [full,count_marks] at h; omega
  · rw [planes,card_image_of_injective _ dual_inj,count_marks]; omega

theorem atlas_family (P : Finset Primal) (A : Arrangement (planes P)) :
    Nonempty (∀ p : P,Atlas (planes P) (dual p.val)) :=
  ⟨fun p => (Atlas.exists_atlas A.simple (mem_image_of_mem _ p.property) A.many).some⟩

theorem actual_three {X : Finset (ℝ × ℝ)} {k : ℕ} (large : 2*k≤X.card) (cap : Green69.AtMostOnLine k X)
    (p : marksOf X) (T : Atlas (planes (marksOf X)) (dual p.val)) :
    3≤(T.chart.roots (wallList ((planes (marksOf X)).erase (dual p.val)))).card+1 := by
  apply three_positions _ p.val p.property T k (by rwa [count_marks])
  intro w hw
  obtain ⟨g,hg,h⟩ := mem_biUnion.mp hw
  have hs := dual_simple (marksOf X)
  have hp := Finset.mem_image_of_mem dual p.property
  obtain ⟨ne,gm⟩ := mem_erase.mp hg
  have hv := ((mem_rays (dual_nz _) (hs.nz _ gm) (hs.sep _ hp _ gm ne.symm) w).mp h).1
  exact fiber_cap cap (by intro e; simp [e,radius] at hv)

/-- The geometric data are constructed solely from the original planar hypotheses. -/
def from_original {X : Finset (ℝ × ℝ)} {k : ℕ} (hk : 3≤k) (large : 2*k≤X.card)
    (cap : Green69.AtMostOnLine k X) :
    let A := arrangementFrom hk large cap
    let K := (field_exists A.simple).some
    TwoEdge.Realization (M K A) (↑(marksOf X) : Set Primal) := by
  let A := arrangementFrom hk large cap
  let T := (atlas_family (marksOf X) A).some
  exact realization _ _ A T (fun p => actual_three large cap p (T p))

end
end SphereSplit.DualReal
end

/- EulerInsert -/
section
namespace SphereSplit
open ChamberSlice Finset Classical
noncomputable section

def carriers {n : ℕ} (L : Fin n → Normal) := univ.image L

theorem carriers_cons {n : ℕ} (L : Fin n → Normal) (g : Normal) :
    carriers (Fin.cons g L) = insert g (carriers L) := by
  ext f; simp only [carriers,mem_image,mem_univ,true_and,mem_insert]
  constructor
  · rintro ⟨i,hi⟩
    exact Fin.cases (fun h => Or.inl h.symm) (fun j h => Or.inr ⟨j,h⟩) i hi
  · rintro (rfl|⟨i,rfl⟩)
    · exact ⟨0,rfl⟩
    · exact ⟨i.succ,rfl⟩

def Euler {n : ℕ} (L : Fin n → Normal) : Prop :=
  (vertices (carriers L)).card + (faces L).card = edgeCount (carriers L) + 2

theorem insertion_counts {n : ℕ} (L : Fin (n+1) → Normal) (g : Normal)
    (simple : Simple (insert g (carriers L))) (fresh : g∉carriers L)
    (many : 2≤(carriers L).card) :
    let S := carriers L
    let T := carriers (Fin.cons g L)
    let a := (newVertices S g).card
    let q := (cutRays S g).card
    (vertices T).card = (vertices S).card + a ∧
      edgeCount T = edgeCount S + a + q ∧
      (faces (Fin.cons g L)).card = (faces L).card + q := by
  dsimp only
  rw [carriers_cons]
  have hi (i) : L i∈carriers L := mem_image_of_mem L (mem_univ i)
  have h (i) : L i∈insert g (carriers L) := mem_insert_of_mem (hi i)
  refine ⟨vertex_increment _ _ fresh,edge_increment simple fresh many,?_⟩
  rw [actual_face_increment n L g (simple.nz _ (mem_insert_self ..))
    (fun i => simple.nz _ (h i)) (fun i => simple.sep _ (mem_insert_self ..) _ (h i)
      (fun eq => fresh (eq.symm ▸ hi i))),marks_image]
  rfl

theorem euler_insert {n : ℕ} (L : Fin (n+1) → Normal) (g : Normal)
    (simple : Simple (insert g (carriers L))) (fresh : g∉carriers L)
    (many : 2≤(carriers L).card) (old : Euler L) : Euler (Fin.cons g L) := by
  obtain ⟨v,e,f⟩ := insertion_counts L g simple fresh many
  unfold Euler at *
  omega

/-- A genuinely new ray lies in the component labelled by its unique old sign word. -/
theorem fresh_gap {S : Finset Normal} {g f : Normal} (simple : Simple (insert g S))
    (hg : g∉S) (hf : f∈S) (many : 2≤S.card) {x : V} (hx : x∈gains S g f) :
    let L := wallList (S.erase f)
    ∃! s, x ∈ arc L f s := by
  dsimp only
  have pos : 0<(S.erase f).card := by rw [card_erase_of_mem hf]; omega
  let _ : Nonempty (Fin (S.erase f).card) := ⟨⟨0,pos⟩⟩
  obtain ⟨hit,absent⟩ := (gain_iff simple hg hf x).mp hx
  have up {k : Normal} (hk : k∈S) : k∈insert g S := mem_insert_of_mem hk
  have pair {j k : Normal} (hj : j∈insert g S) (hk : k∈insert g S) (ne : j≠k) :=
    mem_rays (simple.nz _ hj) (simple.nz _ hk) (simple.sep _ hj _ hk ne) x
  obtain ⟨rx,fx,_⟩ := (pair (up hf) (mem_insert_self ..) (fun eq => hg (eq ▸ hf))).mp hit
  have reg : x∈punctured (wallList (S.erase f)) f := by
    refine ⟨rx,fx,fun i z => absent ?_⟩
    let k := wallList (S.erase f) i
    have hk : k∈S.erase f := (((S.erase f).equivFin).symm i).property
    obtain ⟨ne,mem⟩ := mem_erase.mp hk
    exact mem_vertices.mpr ⟨f,hf,k,mem,ne,(pair (up hf) (up mem) ne.symm).mpr ⟨rx,fx,z⟩⟩
  exact ⟨_,(arc_iff ..).mpr ⟨reg,rfl⟩,fun _ h => ((arc_iff ..).mp h).2.symm⟩

end
end SphereSplit
end

/- TripleBase -/
section
namespace SphereSplit
open ChamberSlice Finset Classical
noncomputable section

theorem card_rays {f g : Normal} (nf : f≠0) (ng : g≠0) (sep : f.ker≠g.ker) :
    (rays f g).card=2 := by
  obtain ⟨u,_,ne,h⟩ := pair_description nf ng sep
  have eq : rays f g={u,-u} := by ext x; rw [mem_rays nf ng sep,h]; simp
  simp [eq,ne]

def pairList (f h : Normal) : Fin 2 → Normal := Fin.cons f (fun _ : Fin 1 => h)
def tripleList (g f h : Normal) : Fin 3 → Normal := Fin.cons g (pairList f h)

theorem carriers_pair (f h : Normal) : carriers (pairList f h) = {f,h} := by
  rw [pairList,carriers_cons]; simp [carriers]

theorem independent_base (g f h : Normal)
    (basis : Function.Bijective (fun x : V => fun i => tripleList g f h i x)) :
    let L := tripleList g f h
    (vertices (carriers L)).card = 6 ∧ edgeCount (carriers L) = 12 ∧ (faces L).card = 8 ∧ (carriers L).card=3 := by
  let L := tripleList g f h
  have hit (s : Fin 3 → ℝ) := basis.surjective s
  have nz (i : Fin 3) : L i≠0 := by
    obtain ⟨x,hx⟩ := hit (fun _ => 1)
    have z := congrFun hx i
    change L i x=1 at z
    intro eq; simp [eq] at z
  have sep (i j : Fin 3) (ne : i≠j) : (L i).ker ≠ (L j).ker := by
    obtain ⟨x,hx⟩ := hit (fun t => if t=j then 1 else 0)
    have a := congrFun hx i
    have b := congrFun hx j
    have ax : x∈(L i).ker := by simpa [LinearMap.mem_ker,ne,L] using a
    have bx : L j x=1 := by simpa [L] using b
    intro eq
    rw [eq] at ax
    exact zero_ne_one (ax.symm.trans bx)
  have distinct (i j : Fin 3) (ne : i≠j) : L i≠L j := fun eq => sep i j ne (congrArg LinearMap.ker eq)
  have gf : g≠f := distinct 0 1 (by decide)
  have gh : g≠h := distinct 0 2 (by decide)
  have fh : f≠h := distinct 1 2 (by decide)
  let S : Finset Normal := {f,h}
  have hg : g∉S := by simp [S,gf,gh]
  have size : S.card=2 := by simp [S,fh]
  have oldeq := carriers_pair f h
  have allEq : carriers L = insert g S := by change carriers (Fin.cons g (pairList f h)) = _; rw [carriers_cons,oldeq]
  have simple : Simple (insert g S) := by
    rw [← allEq]
    constructor
    · rintro _ hw; obtain ⟨i,_,rfl⟩ := mem_image.mp hw; exact nz i
    · rintro _ hw _ hv ne
      obtain ⟨i,_,rfl⟩ := mem_image.mp hw
      obtain ⟨j,_,rfl⟩ := mem_image.mp hv
      exact sep i j (fun eq => ne (congrArg L eq))
  have simpleOld : Simple S := ⟨fun _ m => simple.nz _ (mem_insert_of_mem m),
    fun _ m _ k => simple.sep _ (mem_insert_of_mem m) _ (mem_insert_of_mem k)⟩
  have xy := card_rays (nz 1) (nz 2) (sep 1 2 (by decide))
  have gx := card_rays (nz 0) (nz 1) (sep 0 1 (by decide))
  have gy := card_rays (nz 0) (nz 2) (sep 0 2 (by decide))
  change (rays f h).card=2 at xy
  change (rays g f).card=2 at gx
  change (rays g h).card=2 at gy
  have erF : S.erase f={h} := by simp [S,fh]
  have erH : S.erase h={f} := by change (insert f {h} : Finset Normal).erase h = _; rw [erase_insert_of_ne fh]; simp
  have oldV : vertices S = rays f h := by
    change S.biUnion _ = _
    conv_lhs => arg 1; unfold S
    simp [erF,erH,cutRays,rays_comm h f]
  have oldE : edgeCount S=4 := by
    have ff : f∈S := by simp [S]
    have hh : h∈S := by simp [S]
    have a := gaps_card simpleOld ff size.ge
    have b := gaps_card simpleOld hh size.ge
    simp only [erF,erH,cutRays,singleton_biUnion] at a b
    rw [rays_comm h f] at b
    simp [edgeCount,S,fh,a,b,xy]
  have noTriple (x : V) (rx : radius x=1) (z : g x=0) (y : f x=0) (w : h x=0) : False := by
    have eq : x=0 := by
      apply basis.injective
      funext i; fin_cases i
      · change g x=g 0; simpa using z
      · change f x=f 0; simpa using y
      · change h x=h 0; simpa using w
    subst x; simp [radius] at rx
  have m01 := mem_rays (nz 0) (nz 1) (sep 0 1 (by decide))
  have m02 := mem_rays (nz 0) (nz 2) (sep 0 2 (by decide))
  have m12 := mem_rays (nz 1) (nz 2) (sep 1 2 (by decide))
  have cut : cutRays S g = rays g f ∪ rays g h := by simp [S,cutRays]
  have dis : Disjoint (rays g f) (rays g h) := by
    apply disjoint_left.mpr; intro x a b
    obtain ⟨r,z,y⟩ := (m01 x).mp a
    exact noTriple x r z y ((m02 x).mp b).2.2
  have q : (cutRays S g).card=4 := by rw [cut,card_union_of_disjoint dis,gx,gy]
  have free : Disjoint (cutRays S g) (vertices S) := by
    apply disjoint_left.mpr; intro x a b
    rw [oldV] at b
    obtain ⟨r,y,w⟩ := (m12 x).mp b
    rw [cut,mem_union] at a
    rcases a with a|a
    · exact noTriple x r ((m01 x).mp a).2.1 y w
    · exact noTriple x r ((m02 x).mp a).2.1 y w
  have a : (newVertices S g).card=4 := by rw [newVertices,Finset.sdiff_eq_self_iff_disjoint.mpr free,q]
  have facesAll : faces L = univ := by
    apply eq_univ_of_forall; intro s
    rw [raw_face]
    obtain ⟨x,hx⟩ := hit (fun i => if s i then 1 else -1)
    refine ⟨x,fun i => ?_⟩
    have e := congrFun hx i
    change L i x = _ at e
    rw [e]; cases s i <;> norm_num
  change (vertices (carriers L)).card=6 ∧ edgeCount (carriers L)=12 ∧ (faces L).card=8 ∧ (carriers L).card=3
  rw [allEq,vertex_increment S g hg,edge_increment simple hg size.ge,oldV,oldE,xy,q,a,facesAll,card_insert_of_notMem hg,size]
  simp

end
end SphereSplit
end

/- SphereEuler -/
section
namespace SphereSplit
open ChamberSlice Finset Classical
noncomputable section

/-- A finite sequence of fresh, distinct great circles following an independent triple. -/
inductive FromTriple : {n : ℕ} → (Fin (n+1) → Normal) → Prop where
  | base (g f h : Normal)
      (basis : Function.Bijective (fun x : V => fun i => tripleList g f h i x)) :
      FromTriple (n:=2) (tripleList g f h)
  | insert {n : ℕ} {L : Fin (n+1) → Normal} (old : FromTriple L) (g : Normal)
      (simple : Simple (insert g (carriers L))) (fresh : g∉carriers L) :
      FromTriple (n:=n+1) (Fin.cons g L)

theorem spherical_euler {n : ℕ} {L : Fin (n+1) → Normal} (seq : FromTriple L) :
    Euler L ∧ 3≤(carriers L).card := by
  induction seq with
  | base g f h basis =>
    obtain ⟨v,e,faces,sz⟩ := independent_base g f h basis
    exact ⟨by unfold Euler; omega,sz.ge⟩
  | insert old g simple fresh ih =>
    obtain ⟨e,sz⟩ := ih
    refine ⟨euler_insert _ g simple fresh (by omega) e,?_⟩
    rw [carriers_cons,card_insert_of_notMem fresh]; omega

/-- A sign word on a carrier corresponds bijectively to an actual nonempty
connected component of the carrier minus all other circles. -/
theorem component_bijection {I : Type*} [Fintype I] [Nonempty I] (L : I → Normal) (f : Normal) :
    Set.BijOn (arc L f) (↑(crossed L f) : Set (I → Bool))
      ((fun x => connectedComponentIn (punctured L f) x) '' punctured L f) := by
  have mem (s : I → Bool) : s∈crossed L f ↔ (arc L f s).Nonempty := by
    simp [crossed,arc]
  constructor
  · intro s hs
    obtain ⟨x,hx⟩ := (mem s).mp hs
    obtain ⟨reg,eq⟩ := (arc_iff ..).mp hx
    exact ⟨x,reg,(component L f reg).trans (congrArg (arc L f) eq)⟩
  constructor
  · intro a ha b _ eq
    obtain ⟨x,hx⟩ := (mem a).mp ha
    exact ((arc_iff ..).mp hx).2.symm.trans ((arc_iff ..).mp (eq ▸ hx)).2
  · rintro _ ⟨x,reg,rfl⟩
    exact ⟨word L x,(mem _).mpr ⟨x,(arc_iff ..).mpr ⟨reg,rfl⟩⟩,(component L f reg).symm⟩

end
end SphereSplit
end

/- EssentialEuler -/
section
/- Euler's equation and incidence totals for an arbitrary essential simple arrangement. -/
namespace SphereSplit.Capture
open ChamberSlice SignedDarts Tangent Finset Classical Function
noncomputable section
variable {S : Finset Normal} (A : Arrangement S)

theorem seed (A : Arrangement S) : ∃ g ∈ S, ∃ f ∈ S, ∃ h ∈ S,
    Bijective (fun x : V => fun i => tripleList g f h i x) := by
  obtain ⟨f,hf,h,hh,ne⟩ := Finset.one_lt_card.mp A.many
  have sep := A.simple.sep _ hf _ hh ne
  obtain ⟨v,hv,_,describe⟩ := pair_description (A.simple.nz _ hf) (A.simple.nz _ hh) sep
  have vv : v ∈ pairSet f h := by rw [describe]; simp
  obtain ⟨g,hg,away⟩ : ∃ g∈S, g v ≠ 0 := by
    by_contra! all
    have eq := A.span v all
    simp [eq,radius] at hv
  let E : V →ₗ[ℝ] V := LinearMap.pi (tripleList g f h)
  have inj : Injective E := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    change E x=0 at hx
    have a : g x=0 := congrFun hx 0
    have b : f x=0 := congrFun hx 1
    have c : h x=0 := congrFun hx 2
    by_contra nx
    have e : unit x ∈ pairSet f h := ⟨normalized_radius nx,by simp [unit,b],by simp [unit,c]⟩
    rw [describe] at e
    have gz : g (unit x)=0 := by simp [unit,a]
    rcases e with pos|neg
    · exact away (pos ▸ gz)
    · have eq : unit x= -v := neg
      simpa [eq,away] using gz
  exact ⟨g,hg,f,hf,h,hh,inj,(LinearMap.injective_iff_surjective.mp inj)⟩

theorem extend_list (A : Arrangement S) {n} (L : Fin (n+1) → Normal) (seq : FromTriple L) (sub : carriers L ⊆ S)
    (U : Finset Normal) (inside : U ⊆ S) :
    ∃ m, ∃ T : Fin (m+1) → Normal, FromTriple T ∧ carriers T= U ∪ carriers L := by
  induction U using Finset.induction_on with
  | empty => exact ⟨n,L,seq,by simp⟩
  | @insert g U fresh ih =>
    obtain ⟨m,T,ht,eq⟩ := ih (fun _ ha => inside (mem_insert_of_mem ha))
    have hg := inside (mem_insert_self g U)
    by_cases old : g∈carriers T
    · exact ⟨m,T,ht,by rw [insert_union,← eq,insert_eq_of_mem old]⟩
    · have inc : insert g (carriers T) ⊆ S := by
        rw [eq]; exact insert_subset hg (Finset.union_subset (fun _ ha => inside (mem_insert_of_mem ha)) sub)
      have simple : Simple (insert g (carriers T)) := ⟨fun _ h => A.simple.nz _ (inc h),
        fun _ h _ k => A.simple.sep _ (inc h) _ (inc k)⟩
      exact ⟨m+1, Fin.cons g T, .insert ht g simple old,by rw [carriers_cons,eq,insert_union]⟩

theorem euler_list (A : Arrangement S) : ∃ n, ∃ L : Fin (n+1) → Normal, carriers L=S ∧
    (vertices S).card + (faces L).card = edgeCount S + 2 := by
  obtain ⟨g,hg,f,hf,h,hh,basis⟩ := seed A
  have sub : carriers (tripleList g f h) ⊆ S := by
    rw [tripleList,carriers_cons,carriers_pair]
    exact insert_subset hg (insert_subset hf (singleton_subset_iff.mpr hh))
  obtain ⟨n,L,seq,eq⟩ := extend_list A _ (.base g f h basis) sub S (Subset.rfl)
  rw [union_eq_left.mpr sub] at eq
  refine ⟨n,L,eq,?_⟩
  simpa [Euler,eq] using (spherical_euler seq).1

abbrev richness (v : vertices S) := (incident S v.val).card

theorem at_least_two (A : Arrangement S) (v : vertices S) : 2 ≤ richness v := by
  obtain ⟨f,hf,g,hg,ne,h⟩ := mem_vertices.mp v.property
  have z := (mem_rays (A.simple.nz _ hf) (A.simple.nz _ hg) (A.simple.sep _ hf _ hg ne.symm) _).mp h
  exact Finset.one_lt_card.mpr ⟨g,mem_filter.mpr ⟨hg,z.2.2⟩,f,mem_filter.mpr ⟨hf,z.2.1⟩,ne⟩

theorem edges_eq_sum (A : Arrangement S) : edgeCount S = ∑ v : vertices S, richness v := by
  have cuts (f : Normal) (hf : f ∈ S) :
      (gaps S f).card = ((vertices S).filter (fun v => f v=0)).card := by
    rw [gaps_card A.simple hf A.many]
    congr 1
    ext v; rw [Polygon.carrier_marks A.simple hf,mem_filter]
  rw [edgeCount,Finset.sum_congr rfl cuts]
  simp only [richness,incident,card_filter]
  rw [Finset.sum_comm]
  exact (Finset.sum_coe_sort _ _).symm

theorem germs_eq (A : Arrangement S) (K : SignedDarts.Field S) : Fintype.card (Germ K)=2*edgeCount S := by
  rw [Fintype.card_sigma,edges_eq_sum A,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  exact ((K v).count_and_opposite A.simple (DualReal.vertex_unit A v) (false,0)).1

end
end SphereSplit.Capture
end

/- OrientedChambers -/
section
/- Orient each chamber circuit to agree with the single positive ribbon. -/
namespace SphereSplit.Capture
open ChamberSlice Tangent SignedDarts SphereSplit.Polygon Function Classical Set
noncomputable section
variable {S : Finset Normal} {s t : Normal → Bool}

theorem rev_advance {n : ℕ} (i : Fin n) : advance (advance i).rev=i.rev := by
  apply Fin.ext
  by_cases h : i.val+1<n
  · simp [advance,h,Fin.val_rev,show n-(i.val+1+1)+1<n by omega]
    omega
  · have last : i.val+1=n := by omega
    simp [advance,h,Fin.val_rev,show ¬ n-(0+1)+1<n by omega]; omega

def backwards (B : Circuit S s) : Circuit S s where
  n := B.n
  len := B.len
  order := Fin.revPerm.trans B.order
  adj i := by
    have e : advance (advance i).rev=i.rev := rev_advance i
    change (graph S s).Adj (B.order i.rev) (B.order (advance i).rev)
    simpa only [e] using (B.adj (advance i).rev).symm

theorem backwards_dart (H : Data S s) (B : Circuit S s) (p : Position B) :
    ∃ q : Position (backwards B), embed (backwards B) q = flip H (embed B p) := by
  let q := forward B p
  have a : (backwards B).order q.i.rev=.inr q.v := by change B.order q.i.rev.rev=_; simpa using q.hv
  have e : advance q.i.rev=(advance p.i).rev := rev_advance (advance p.i)
  have b : (backwards B).order (advance q.i.rev)=.inl p.f := by
    change B.order (advance q.i.rev).rev=_; rw [e,Fin.rev_rev]; exact p.hf
  let r : Position (backwards B) := ⟨q.i.rev,q.v,p.f,a,b⟩
  refine ⟨r,((flip_iff H (embed B p) (embed (backwards B) r)).mpr ⟨rfl,?_⟩).symm⟩
  change q.v ≠ p.v
  intro eq
  exact no_return B.len p.i (B.order.injective (q.hv.trans ((congrArg Sum.inr eq).trans p.hv.symm)))

theorem orient (H : Data S s) {y : V} (hy : y ∈ Face S s) :
    ∃ (B : Circuit S s) (p : Position B), hand H y (embed B p)=true := by
  obtain ⟨_,_,B,⟨p⟩⟩ := inputs_exist H
  by_cases pos : hand H y (embed B p)=true
  · exact ⟨B,p,pos⟩
  obtain ⟨q,eq⟩ := backwards_dart H B p
  refine ⟨backwards B,q,?_⟩
  rw [eq]
  let d := embed B p
  change ¬decide (0<volume (flip H d).tail.val (sample d.side) y)=true at pos
  change decide (0<volume (flip H (flip H d)).tail.val (sample d.side) y)=true
  rw [(involutions H d).1,decide_eq_true_eq]
  have := crossing_sign H d hy
  rcases mul_neg_iff.mp this with z|z
  · exact z.1
  · exact False.elim (pos (decide_eq_true z.2))

theorem at_least_three (H : Data S s) (d : Dart S s) : 3 ≤ (sides S s).card := by
  let a := (turn H d).side
  let b := (turn H (flip H d)).side
  have af : a ≠ d.side := (other_side H d).exists.choose_spec.2
  have bf : b ≠ d.side := (other_side H (flip H d)).exists.choose_spec.2
  have ab : a ≠ b := by
    intro eq
    have av := (edge_weak (turn H d).onSide).1
    have bv : b.val (flip H d).tail.val=0 := (edge_weak (turn H (flip H d)).onSide).1
    rw [← eq] at bv
    have sep := H.simple.sep _ (owner d.side).property _ (owner a).property
      (fun e => af (Subtype.ext e.symm))
    rcases pair_antipodes (H.simple.nz _ (owner d.side).property) (H.simple.nz _ (owner a).property) sep
      (v:=d.tail.val) (w:=(flip H d).tail.val)
      ⟨radial H _,(edge_weak d.onSide).1,av⟩ ⟨radial H _,(edge_weak (flip H d).onSide).1,bv⟩ with z|z
    · exact (other_end H d).exists.choose_spec.2 (Subtype.ext z)
    · exact excludes_antipode H.span H.realized (Finset.mem_filter.mp d.tail.property).2
        (z ▸ (Finset.mem_filter.mp (flip H d).tail.property).2)
  have sub : ({a.val,b.val,d.side.val} : Finset Normal) ⊆ sides S s := by
    exact Finset.insert_subset a.property (Finset.insert_subset b.property (Finset.singleton_subset_iff.mpr d.side.property))
  have av : a.val ≠ d.side.val := fun e => af (Subtype.ext e)
  have bv : b.val ≠ d.side.val := fun e => bf (Subtype.ext e)
  have abv : a.val ≠ b.val := fun e => ab (Subtype.ext e)
  simpa [av,bv,abv] using Finset.card_le_card sub

theorem off_wall (K : SignedDarts.Field S) (H : Data S s) (G : Data S t) (a : Dart S s) (b : Dart S t)
    (eq : germ H K a=germ G K b) {f} (hf : f∈S) (ne : f≠a.side.val) : s f=t f := by
  obtain ⟨_,wall,arc⟩ := same_origin K H G a b eq
  have m : sample a.side∈arcOf b := arc ▸ sampled a.side
  have h := (sampled a.side).1.2 f (Finset.mem_erase.mpr ⟨ne,hf⟩)
  have h' := m.1.2 f (Finset.mem_erase.mpr ⟨wall ▸ ne,hf⟩)
  cases x:s f <;> cases y:t f <;> simp [signedForm,x,y] at h h' ⊢ <;> linarith

theorem different_step (B : Circuit S s) (H : Data S s) (p : Position B) :
    (embed B (forward B p)).side.val ≠ (embed B p).side.val := by
  rw [← traverse B H]
  exact fun e => (other_side H (flip H (embed B p))).exists.choose_spec.2 (Subtype.ext e)

end
end SphereSplit.Capture
end

/- FacePacking -/
section
/- Pack one positively oriented dart for each side of each realized spherical chamber. -/
namespace SphereSplit.Capture
open ChamberSlice SignedDarts Tangent SphereSplit.Polygon Function Classical Finset Set
noncomputable section

structure Filled (S : Finset Normal) where
  sign : Normal → Bool
  H : Data S sign
  point : V
  inside : point ∈ Face S sign
  circuit : Circuit S sign
  base : Position circuit
  positive : hand H point (embed circuit base)=true

variable {S : Finset Normal} (A : Arrangement S) {n : ℕ}
    (L : Fin (n+1) → Normal) (eq : carriers L=S)

def witness (u : faces L) : V := (Finset.mem_filter.mp u.property).2.choose
theorem witness_spec (u : faces L) : witness L u ∈ sph (strict (signed L u.val)) :=
  (Finset.mem_filter.mp u.property).2.choose_spec
def signs (u : faces L) (f : Normal) := decide (0<f (witness L u))
theorem read_sign (u : faces L) (i) : signs L u (L i)=u.val i := by
  have h := (strict_iff L u.val _).mp (witness_spec L u).1 i
  cases z : u.val i <;> simp [z] at h <;> simp [signs,h,not_lt_of_gt]

theorem witness_inside (eq : carriers L=S) (u : faces L) : witness L u∈Face S (signs L u) := by
  refine ⟨(witness_spec L u).2,?_⟩
  intro f hf
  rw [← eq] at hf
  obtain ⟨i,_,rfl⟩ := mem_image.mp hf
  rw [read_sign]
  exact (witness_spec L u).1 i

def filled (u : faces L) : Filled S :=
  let h := witness_inside L eq u
  let H : Data S (signs L u) := ⟨A.simple,A.span,A.many,_,h⟩
  let o := orient H h
  ⟨_,H,_,h,o.choose,o.choose_spec.choose,o.choose_spec.choose_spec⟩

namespace Filled
variable (C : Filled S) (K : SignedDarts.Field S)
def pos (f : F S C.sign) := (Equiv.ofBijective _ (one_per_side C.circuit)).symm f
theorem side_pos (f : F S C.sign) : (embed C.circuit (C.pos f)).side=f :=
  (Equiv.ofBijective _ (one_per_side C.circuit)).apply_symm_apply f
def atSide (f : F S C.sign) := germ C.H K (embed C.circuit (C.pos f))
theorem inject : Injective (C.atSide K) :=
  (germ_injective C.H K).comp ((embed_injective C.circuit).comp (Equiv.ofBijective _ (one_per_side C.circuit)).symm.injective)
theorem pos_hand (C : Filled S) (K : SignedDarts.Field S) (q : Position C.circuit) : hand C.H C.point (embed C.circuit q)=true :=
  (uniform_hand C.H K C.circuit q C.base C.inside).trans C.positive
theorem advance_eq (q : Position C.circuit) :
    faceMap K A true (germ C.H K (embed C.circuit q)) =
    germ C.H K (embed C.circuit (forward C.circuit q)) := by
  have h := ribbon_orbit K A C.H C.circuit q C.inside 1
  dsimp only at h
  rw [C.pos_hand K q] at h
  exact h
theorem perimeter (f : F S C.sign) :
    (DualReal.M K A).perimeter (C.atSide K f)=(sides S C.sign).card := by
  simpa only [DualReal.M,atSide,C.pos_hand K] using perimeter_eq K A C.H C.circuit (C.pos f) C.inside

theorem agree (A : Arrangement S) (C : Filled S) (K : SignedDarts.Field S) (C' : Filled S) (a : F S C.sign) (b : F S C'.sign)
    (h : C.atSide K a=C'.atSide K b) : ∀ f∈S,C.sign f=C'.sign f := by
  let p := C.pos a
  let q := C'.pos b
  have h' := congrArg (faceMap K A true) h
  change faceMap K A true (germ C.H K (embed C.circuit p))=
    faceMap K A true (germ C'.H K (embed C'.circuit q)) at h'
  rw [C.advance_eq A K,C'.advance_eq A K] at h'
  intro f hf
  by_cases same : f=(embed C.circuit p).side.val
  · exact off_wall K C.H C'.H _ _ h' hf (same ▸ (different_step C.circuit C.H p).symm)
  · exact off_wall K C.H C'.H _ _ h hf same

end Filled
variable (K : SignedDarts.Field S)
def chamberFlag (w : (u : faces L) × F S (filled A L eq u).sign) : Germ K :=
  (filled A L eq w.1).atSide K w.2

theorem flag_injective : Injective (chamberFlag A L eq K) := by
  rintro ⟨u,a⟩ ⟨v,b⟩ same
  have h := Filled.agree A (filled A L eq u) K (filled A L eq v) a b same
  have uv : u=v := by
    apply Subtype.ext; funext i
    have hi : L i∈S := eq ▸ mem_image_of_mem L (mem_univ i)
    exact (read_sign L u i).symm.trans ((h _ hi).trans (read_sign L v i))
  subst v
  exact congrArg (Sigma.mk u) ((filled A L eq u).inject K same)

end
end SphereSplit.Capture
end

/- DartDefect -/
section
/- Bound bad directed spherical germs from Euler and disjoint oriented chamber flags. -/
namespace SphereSplit.Capture
open ChamberSlice SphereSplit.Polygon DualReal SignedDarts Tangent Classical Finset Function
noncomputable section
variable {S : Finset Normal} (K : SignedDarts.Field S) (A : Arrangement S)
def ordV (S : Finset Normal) := (univ.filter (fun v : vertices S => richness v=2)).card
def excessV (S : Finset Normal) := ∑ v : vertices S, (richness v-3)
def badPer := univ.filter (fun d : Germ K => (M K A).perimeter d≠3)
def badVal := univ.filter (fun d : Germ K => (M K A).valence d.1≠6)
def badD := univ.filter (fun d : Germ K => ¬ (M K A).Good d)

theorem vertex_balance (A : Arrangement S) :
    edgeCount S + ordV S = 3*(vertices S).card + excessV S := by
  have point (v : vertices S) : richness v+(if richness v=2 then 1 else 0)=3+(richness v-3) := by
    have := at_least_two A v
    split <;> omega
  have h := sum_congr (s₁:=univ) rfl (fun v _ => point v)
  simp only [sum_add_distrib,← card_filter,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,Nat.cast_id] at h
  simpa only [edges_eq_sum A,ordV,excessV,Nat.mul_comm] using h

theorem face_budget : (badPer K A).card + 4*excessV S + 24 ≤ 4*ordV S := by
  classical
  obtain ⟨n,L,eq,eu⟩ := euler_list A
  let C := filled A L eq
  let fs (u : faces L) := (sides S (C u).sign).card
  let tri := (univ : Finset (faces L)).filter (fun u => fs u=3)
  have mass := Fintype.card_le_of_injective _ (flag_injective A L eq K)
  change Fintype.card ((u : faces L) × F S (C u).sign) ≤ _ at mass
  simp only [Fintype.card_sigma,Fintype.card_coe] at mass
  change ∑ u,fs u ≤ ∑ v : vertices S,Fintype.card (K v).dirs at mass
  rw [← Fintype.card_sigma] at mass
  let flags := tri.sigma (fun u => (univ : Finset (F S (C u).sign)))
  let good := univ.filter (fun d : Germ K => (M K A).perimeter d=3)
  have sub : flags.image (chamberFlag A L eq K) ⊆ good := by
    rintro d hd
    obtain ⟨⟨u,f⟩,hf,rfl⟩ := mem_image.mp hd
    exact mem_filter.mpr ⟨mem_univ _,((C u).perimeter A K f).trans
      (mem_filter.mp (mem_sigma.mp hf).1).2⟩
  have mul : 3*tri.card ≤ good.card := by
    have h := card_le_card sub
    rw [card_image_of_injective _ (flag_injective A L eq K)] at h
    change (tri.sigma _).card≤_ at h
    rw [card_sigma] at h
    simp only [card_univ,Fintype.card_coe] at h
    change ∑ u ∈ tri,fs u ≤ _ at h
    rw [sum_congr rfl (fun u hu => (mem_filter.mp hu).2 : ∀ u∈tri,fs u=3)] at h
    simpa [Nat.mul_comm] using h
  have tally : 12*(faces L).card ≤ 3*(∑ u, fs u)+3*tri.card := by
    have h := sum_le_sum (s:=univ) fun u _ =>
      show 12 ≤ 3*fs u + 3*(if fs u=3 then 1 else 0) by
        have lower : 3 ≤ fs u := at_least_three (C u).H (embed (C u).circuit (C u).base)
        split <;> omega
    simp only [sum_add_distrib,← mul_sum,← card_filter,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,Nat.cast_id] at h
    simpa only [tri,Nat.mul_comm] using h
  have splitMass : good.card+(badPer K A).card=Fintype.card (Germ K) := by
    exact (card_filter_add_card_filter_not (s:=univ) (fun d : Germ K => (M K A).perimeter d=3)).trans card_univ
  rw [germs_eq A K] at splitMass mass
  have vb := vertex_balance A
  omega

theorem tail_budget : (badVal K A).card ≤ 4*ordV S+8*excessV S := by
  classical
  let U := (univ : Finset (vertices S)).filter (fun v => richness v≠3)
  have sub : badVal K A ⊆ U.sigma (fun v => (univ : Finset (K v).dirs)) := by
    intro d hd
    have z := (mem_filter.mp hd).2
    rw [show (M K A).valence d.1=2*richness d.1 from valence_eq K A true d] at z
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun e => z (by rw [e])⟩,mem_univ _⟩
  have h := card_le_card sub
  rw [card_sigma] at h
  simp only [card_univ] at h
  have degree (v : vertices S) : Fintype.card (K v).dirs=2*richness v :=
    ((K v).count_and_opposite A.simple (vertex_unit A v) (false,0)).1
  simp_rw [degree] at h
  change _ ≤ ∑ v ∈ univ.filter _,2*richness v at h
  rw [sum_filter] at h
  have h' := sum_le_sum (s:=(univ : Finset (vertices S))) fun v _ =>
    show (if richness v≠3 then 2*richness v else 0) ≤ 4*(if richness v=2 then 1 else 0)+8*(richness v-3) by
      have := at_least_two A v
      split <;> split <;> omega
  simp only [sum_add_distrib,← mul_sum,← card_filter] at h'
  exact h.trans h'

theorem dart_budget : (badD K A).card ≤ 32*ordV S := by
  classical
  let U := badVal K A ∪ badPer K A
  have sub : badD K A ⊆ U ∪ U.image (M K A).flip := by
    intro d hd
    by_contra outside
    have avoid (z : Germ K) (hz : z∉U) : (M K A).valence z.1=6 ∧ (M K A).perimeter z=3 := by
      simpa [U,badVal,badPer] using hz
    have a := avoid d (fun m => outside (mem_union_left _ m))
    have b := avoid ((M K A).flip d) (fun m => outside (mem_union_right _
      (mem_image.mpr ⟨_,m,(M K A).flip_flip _⟩)))
    exact (mem_filter.mp hd).2 ⟨a.1,b.1,a.2,b.2⟩
  have h := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))
  have hu : U.card ≤ (badVal K A).card+(badPer K A).card := card_union_le ..
  have hf := face_budget K A
  have hv := tail_budget K A
  omega

end
end SphereSplit.Capture
end

/- CoverInterface -/
section
/- Conditional finite-cover transfer for the registered Green 69 R4.H3. -/

open scoped Classical Affine
namespace Green69Cover

abbrev Point := ℝ × ℝ

noncomputable def ordinary (A : Finset Point) :=
  (((A ×ˢ A).filter fun p => p.1 ≠ p.2).image
    fun p => line[ℝ, p.1, p.2]).filter fun L => (A.filter fun x => x ∈ L).card = 2

/-- Affine-chart formulation of the missing cover premise. -/
def CheapCover : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∀ A : Finset Point, A.Nonempty →
    ((ordinary A).card : ℝ) ≤ K * A.card →
    ∃ C : Finset (Finset Point), (C.card : ℝ) ≤ 500*K ∧
      (∀ S ∈ C, S ⊆ A ∧ Green69.OnCubic S) ∧ A ⊆ C.biUnion id

theorem capture (A : Finset Point) (hA : A.Nonempty) (C : Finset (Finset Point))
    (B : ℝ) (hB : 0 < B) (hc : (C.card : ℝ) ≤ B)
    (pieces : ∀ S ∈ C, S ⊆ A ∧ Green69.OnCubic S) (cover : A ⊆ C.biUnion id) :
    ∃ S ⊆ A, (1/B) * A.card ≤ S.card ∧ Green69.OnCubic S := by
  classical
  obtain ⟨a,ha⟩ := hA
  obtain ⟨U,hU,_⟩ := Finset.mem_biUnion.mp (cover ha)
  obtain ⟨S,hS,hmax⟩ := C.exists_max_image Finset.card ⟨U,hU⟩
  have h := (Finset.card_le_card cover).trans
    (Finset.card_biUnion_le_card_mul C id S.card hmax)
  have hr : (A.card : ℝ) ≤ (C.card : ℝ) * S.card := by exact_mod_cast h
  refine ⟨S,(pieces S hS).1,?_,(pieces S hS).2⟩
  rw [one_div, inv_mul_eq_div]
  have hh := hr.trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg S.card))
  exact (div_le_iff₀ hB).2 (by simpa [mul_comm] using hh)

theorem h3_of_cover (gt : CheapCover) : OMA.R_Green69_green_69_R4.H3 := by
  intro k hk K hK
  have hp : 0 < 500*(K+1) := by positivity
  refine ⟨1/(500*(K+1)),by positivity,1,?_⟩
  intro A hn _
  dsimp only
  intro hlines
  have ha : A.Nonempty := Finset.card_pos.mp (by omega)
  change ((ordinary A).card : ℝ) ≤ K * A.card at hlines
  obtain ⟨C,hc,hs,h⟩ := gt (K+1) (by linarith) A ha
    (hlines.trans (mul_le_mul_of_nonneg_right (by linarith : K ≤ K+1) (Nat.cast_nonneg A.card)))
  exact capture A ha C _ hp hc hs h

end Green69Cover
end

/- OriginalOrdinary -/
section
/- Count the two spherical lifts above an ordinary line of the input point set. -/
namespace SphereSplit.Capture
open ChamberSlice SignedDarts Tangent DualReal Finset Classical
open scoped Affine
noncomputable section
abbrev Pt := ℝ × ℝ
abbrev normals (X : Finset Pt) := planes (marksOf X)
abbrev formOf (p : Pt) := dual (coords p)
def fiberPts (X : Finset Pt) (v : V) := X.filter (fun p => formOf p v=0)

theorem incident_size (X : Finset Pt) (v : V) :
    (incident (normals X) v).card=(fiberPts X v).card := by
  simp only [incident,normals,planes,marksOf,filter_image,
    card_image_of_injective _ dual_inj,card_image_of_injective _ coords_inj,fiberPts,formOf]

theorem valence_cap {X : Finset Pt} {k : ℕ} (cap : Green69.AtMostOnLine k X)
    (A : Arrangement (normals X)) (v : vertices (normals X)) :
    (incident (normals X) v.val).card ≤ k := by
  rw [incident_size]
  have nz : v.val ≠ 0 := by intro h; have r := vertex_unit A v; simp [h,radius] at r
  exact cap _ (Finset.filter_subset _ _) (fiber_collinear X nz)

theorem line_zero {p q x : Pt} {v : V} (a : formOf p v=0) (b : formOf q v=0)
    (h : x∈line[ℝ,p,q]) : formOf x v=0 := by
  obtain ⟨r,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
  change p.1*v 0+p.2*v 1-v 2=0 at a
  change q.1*v 0+q.2*v 1-v 2=0 at b
  change ((AffineMap.lineMap p q r).1)*v 0+((AffineMap.lineMap p q r).2)*v 1-v 2=0
  simp only [AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,smul_eq_mul]
  linear_combination (1-r)*a + r*b

theorem two_lifts (X : Finset Pt) (A : Arrangement (normals X)) :
    ((vertices (normals X)).filter (fun v => (incident (normals X) v).card=2)).card ≤
      2*(Green69Cover.ordinary X).card := by
  classical
  let O := Green69Cover.ordinary X
  have reps (L : O) : ∃ p∈X, ∃ q∈X, p≠q ∧ L.val=line[ℝ,p,q] := by
    obtain ⟨w,hw,e⟩ := mem_image.mp (mem_filter.mp L.property).1
    obtain ⟨m,ne⟩ := mem_filter.mp hw
    exact ⟨_,(mem_product.mp m).1,_,(mem_product.mp m).2,ne,e.symm⟩
  choose p hp q hq diff desc using reps
  let R (L : O) := rays (formOf (p L)) (formOf (q L))
  have inS {z : Pt} (h : z∈X) : formOf z∈normals X :=
    mem_image_of_mem _ (mem_image_of_mem _ h)
  have sep (L : O) := A.simple.sep _ (inS (hp L)) _ (inS (hq L))
    (fun e => diff L (coords_inj (dual_inj e)))
  have two (L : O) : (R L).card=2 :=
    two_per_wall (dual_nz _) (dual_nz _) (sep L)
  have cover : (vertices (normals X)).filter (fun v => (incident (normals X) v).card=2)
      ⊆ (univ : Finset O).biUnion R := by
    intro v hv
    obtain ⟨vm,num⟩ := mem_filter.mp hv
    rw [incident_size] at num
    obtain ⟨a,b,ne,eq⟩ := card_eq_two.mp num
    have aF : a∈fiberPts X v := eq ▸ mem_insert_self a {b}
    have bF : b∈fiberPts X v := eq ▸ mem_insert_of_mem (mem_singleton_self b)
    obtain ⟨aX,az⟩ := mem_filter.mp aF
    obtain ⟨bX,bz⟩ := mem_filter.mp bF
    let l := line[ℝ,a,b]
    have mem : l ∈ O := by
      refine mem_filter.mpr ⟨mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨aX,bX⟩,ne⟩,rfl⟩,?_⟩
      have sub : X.filter (fun x => x ∈ l) ⊆ fiberPts X v := fun x hx =>
        mem_filter.mpr ⟨(mem_filter.mp hx).1,line_zero az bz (mem_filter.mp hx).2⟩
      have rev : fiberPts X v ⊆ X.filter (fun x => x ∈ l) := by
        rw [eq]; exact insert_subset (mem_filter.mpr ⟨aX,left_mem_affineSpan_pair ..⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨bX,right_mem_affineSpan_pair ..⟩))
      rw [Finset.Subset.antisymm sub rev,num]
    let L : O := ⟨l,mem⟩
    have pm : p L ∈ l := by change p L ∈ L.val; rw [desc L]; exact left_mem_affineSpan_pair .. 
    have qm : q L ∈ l := by change q L ∈ L.val; rw [desc L]; exact right_mem_affineSpan_pair .. 
    exact mem_biUnion.mpr ⟨L,mem_univ _,(mem_rays (dual_nz _) (dual_nz _) (sep L) _).mpr
      ⟨vertex_unit A ⟨v,vm⟩,line_zero az bz pm,line_zero az bz qm⟩⟩
  refine (card_le_card cover).trans ((card_biUnion_le).trans ?_)
  simp [two,O,Nat.mul_comm]

end
end SphereSplit.Capture
end

/- NeighborhoodBudget -/
section
/- Count failures of the two endpoint-star conditions directly on lifted darts. -/
namespace SphereSplit.Capture
open ChamberSlice DualReal SignedDarts Tangent Classical Finset
noncomputable section
variable {S : Finset Normal} (K : SignedDarts.Field S) (A : Arrangement S)

def starts (U : Finset (Germ K)) := U.image (fun d => d.1)
def starDarts (U : Finset (vertices S)) := U.sigma (fun v => (univ : Finset (K v).dirs))
def first := starts K (badD K A)
def risk := first K A ∪ starts K ((starDarts K (first K A)).image (reverseG K A))
def broken := univ.filter (fun d : Germ K => ¬ (M K A).ReallyGood d)

theorem over_mem (V : Finset (vertices S)) (d : Germ K) : d∈starDarts K V ↔ d.1∈V := by
  obtain ⟨v,i⟩ := d; simp [starDarts]

theorem reaches {v w : vertices S} {n : ℕ} (path : (M K A).Reach v n w) (one : n≤1)
    (hw : w∈first K A) : v∈risk K A := by
  cases path with
  | here => exact mem_union_left _ hw
  | @cross j d path =>
    have z : j=0 := by omega
    subst j
    have tail : (M K A).tail d=v := by cases path; rfl
    have ho : reverseG K A d ∈ starDarts K (first K A) := (over_mem K _ _).mpr hw
    have hi : d ∈ (starDarts K (first K A)).image (reverseG K A) :=
      mem_image.mpr ⟨_,ho,reverse_twice K A d⟩
    exact mem_union_right _ (mem_image.mpr ⟨d,hi,tail⟩)

theorem safe_star (v : vertices S) (h : v∉risk K A) : (M K A).GoodStar v := by
  intro d n n1 path
  by_contra bad
  have base : d.1∈first K A := mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,bad⟩ : d∈badD K A)
  exact h (reaches K A path n1 base)

theorem over_bound (K : SignedDarts.Field S) (A : Arrangement S) (U : Finset (vertices S)) (k : ℕ) (cap : ∀ v : vertices S,richness v≤k) :
    (starDarts K U).card ≤ (2*k)*U.card := by
  rw [starDarts,card_sigma]
  simp only [card_univ]
  calc
    _ ≤ ∑ _v∈U, 2*k := sum_le_sum fun v _ =>
      (((K v).count_and_opposite A.simple (vertex_unit A v) (false,0)).1).trans_le
        (Nat.mul_le_mul_left 2 (cap v))
    _ = _ := by simp [Nat.mul_comm]

def factor (k : ℕ) := 2*(2*k)*(1+2*k)*64

theorem local_budget (k : ℕ) (cap : ∀ v : vertices S,richness v ≤ k) :
    (broken K A).card ≤ 2*(2*k)*(1+2*k)*32*(ordV S) := by
  let R := starDarts K (risk K A)
  have sub : broken K A ⊆ R ∪ R.image (reverseG K A) := by
    intro d hd
    by_contra miss
    have now : d.1∉risk K A := fun m => miss (mem_union_left _ ((over_mem K _ d).mpr m))
    have later : (reverseG K A d).1∉risk K A := fun m => miss (mem_union_right _
      (mem_image.mpr ⟨_,(over_mem K _ _).mpr m,reverse_twice K A d⟩))
    exact (mem_filter.mp hd).2 ⟨safe_star K A _ now,safe_star K A _ later⟩
  have riskSize : (risk K A).card ≤ (1+2*k)*(first K A).card := by
    have im : (starts K ((starDarts K (first K A)).image (reverseG K A))).card ≤ (starDarts K (first K A)).card :=
      card_image_le.trans card_image_le
    have h := (card_union_le (first K A) _).trans (Nat.add_le_add_left (im.trans (over_bound K A _ k cap)) _)
    simpa only [risk,Nat.add_mul,Nat.one_mul] using h
  calc
    _ ≤ R.card + R.card := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))
    _ = 2*R.card := (two_mul _).symm
    _ ≤ 2*((2*k)*((1+2*k)*(32*ordV S))) := by
      apply Nat.mul_le_mul_left
      apply (over_bound K A _ k cap).trans
      apply Nat.mul_le_mul_left
      apply riskSize.trans
      exact Nat.mul_le_mul_left _ ((card_image_le : (first K A).card≤_).trans (dart_budget K A))
    _ = _ := by ring

theorem original_budget {X : Finset Pt} {k : ℕ} (cap : Green69.AtMostOnLine k X)
    (A : Arrangement (normals X)) (K : SignedDarts.Field (normals X)) :
    (broken K A).card ≤ factor k * (Green69Cover.ordinary X).card := by
  have eq : ordV (normals X) =
      ((vertices (normals X)).filter (fun v => (incident (normals X) v).card=2)).card := by
    simp only [ordV,richness,card_filter]; exact sum_coe_sort _ (fun v => if (incident (normals X) v).card=2 then (1:ℕ) else 0)
  have h := local_budget K A k (valence_cap cap A)
  rw [eq] at h
  exact h.trans ((Nat.mul_le_mul_left _ (two_lifts X A)).trans_eq (by unfold factor; ring))

end
end SphereSplit.Capture
end

/- StraightRun -/
section
/- The grid's straight face-independent walk keeps a consistent direction around its carrier. -/
namespace SphereSplit.DualReal
open ChamberSlice Tangent SignedDarts GapCycle Function Set Classical
noncomputable section
variable {S : Finset Normal} (K : SignedDarts.Field S) (A : Arrangement S)

def straight (d : Germ K) := (M K A).oppositeGerm ((M K A).flip d)
theorem six_turns {d : Germ K} (six : (M K A).valence ((M K A).tail ((M K A).flip d))=6) :
    straight K A d=(M K A).turn^[3] ((M K A).flip d) := by
  simp [straight,TwoEdge.Ribbon.oppositeGerm,six]

theorem straight_owner (d : Germ K) : carrierN K A (straight K A d)=carrierN K A d :=
  (carrier_opp K A _).trans (carrier_rev K A d)
theorem straight_tail (d : Germ K) : (straight K A d).1=(reverseG K A d).1 := by
  change ((M K A).oppositeGerm (reverseG K A d)).1=_
  generalize reverseG K A d=z; obtain ⟨v,j⟩ := z; rw [opp]

theorem no_bounce {n i j : ℕ} (hn : 3≤n) (p : TwoEdge.SuccSlot n i j) : ¬TwoEdge.SuccSlot n j i := by
  intro q; unfold TwoEdge.SuccSlot at p q; rcases p with h|h <;> rcases q with k|k <;> omega

variable {f : Normal} (T : Atlas S f)
abbrev size := (T.chart.roots (wallList (S.erase f))).card+1
def forwardEdge (d : Germ K) := TwoEdge.SuccSlot (size T) (position T d.1.val) (position T (reverseG K A d).1.val)
def backwardEdge (d : Germ K) := TwoEdge.SuccSlot (size T) (position T (reverseG K A d).1.val) (position T d.1.val)

theorem next_choice (d : Germ K) (owner_eq : (carrierN K A d).val=f) (many : 3 ≤ size T) :
    (forwardEdge K A T d ∧ forwardEdge K A T (straight K A d)) ∨
    (backwardEdge K A T d ∧ backwardEdge K A T (straight K A d)) := by
  have h := projective_neighbors K A T (reverseG K A d) ((congrArg Subtype.val (carrier_rev K A d)).trans owner_eq) many
  rw [reverse_twice] at h
  unfold forwardEdge backwardEdge; rw [straight_tail]
  rcases h with a|a
  · exact Or.inl a
  · exact Or.inr ⟨a.2,a.1⟩

theorem straight_run (d : Germ K) (owner_eq : (carrierN K A d).val=f) (many : 3 ≤ size T) :
    (∀ k : ℕ,(carrierN K A ((straight K A)^[k] d)).val=f) ∧
    ((∀ k : ℕ,forwardEdge K A T ((straight K A)^[k] d)) ∨
     (∀ k : ℕ,backwardEdge K A T ((straight K A)^[k] d))) := by
  have own (k : ℕ) : (carrierN K A ((straight K A)^[k] d)).val=f := by
    induction k with
    | zero => exact owner_eq
    | succ k ih => rw [iterate_succ_apply',straight_owner]; exact ih
  refine ⟨own,?_⟩
  obtain h|h := next_choice K A T d owner_eq many
  · left; intro k; induction k with
    | zero => exact h.1
    | succ k ih =>
      rw [iterate_succ_apply']; obtain a|b := next_choice K A T _ (own k) many
      · exact a.2
      · exact False.elim (no_bounce many ih b.1)
  · right; intro k; induction k with
    | zero => exact h.1
    | succ k ih =>
      rw [iterate_succ_apply']; obtain a|b := next_choice K A T _ (own k) many
      · exact False.elim (no_bounce many a.1 ih)
      · exact b.2

end
end SphereSplit.DualReal
end

/- CarrierSweep -/
section
/- Traverse a single projective lap and hit the dual of every original mark. -/
namespace SphereSplit.Capture
open ChamberSlice SignedDarts Tangent DualReal GapCycle Function Finset Classical
noncomputable section
variable {S : Finset Normal} (K : SignedDarts.Field S) (A : Arrangement S)
    {f : Normal} (T : Atlas S f)

theorem pass_zero (A : Arrangement S) {f : Normal} (T : Atlas S f) {u v : vertices S} (hf : f∈S) (fu : f u.val=0) (fv : f v.val=0)
    (slot : position T u.val=position T v.val) (g : Normal) (z : g u.val=0) : g v.val=0 := by
  obtain ⟨i,ui⟩ := lift_at T A.simple hf u.property fu
  obtain ⟨j,vj⟩ := lift_at T A.simple hf v.property fv
  rw [← ui,← vj,position_start,position_start] at slot
  have ij : i.2=j.2 := Fin.ext slot
  rw [← ui,T.chart.sheet_vertex] at z
  rw [← vj,T.chart.sheet_vertex,← ij]
  cases hi:i.1 <;> cases hj:j.1 <;> simpa [CarrierChart.chooseSheet,hi,hj] using z

structure Sweep (f : S) (m : ℕ) where
  dart : ℕ → Germ K
  next : ∀ i,dart (i+1)=straight K A (dart i)
  owner : ∀ i,carrierN K A (dart i)=f
  separate : Set.InjOn dart (↑(range m) : Set ℕ)
  hits : ∀ g∈S, ∃ i < m,g (dart i).1.val=0

theorem sweep_exists (hf : f∈S) (many : 3 ≤ size T) :
    Nonempty (Sweep K A ⟨f,hf⟩ (size T)) := by
  let z : W T := (false,0)
  obtain ⟨d,own,tail,head⟩ := realize_gap K A T hf z many
  let seq (i : ℕ) := (straight K A)^[i] d
  have next (i : ℕ) : seq (i+1)=straight K A (seq i) := iterate_succ_apply' ..
  have owned (i : ℕ) : carrierN K A (seq i)=⟨f,hf⟩ := Subtype.ext ((straight_run K A T d own many).1 i)
  have beginAt : position T (seq 0).1.val=0 := by
    change position T d.1.val=0
    rw [tail,position_start]; rfl
  have startF : forwardEdge K A T d := by
    unfold forwardEdge; rw [head,tail,position_start,position_start]; exact next_slot z
  have forwardAll (i : ℕ) : forwardEdge K A T (seq i) := by
    rcases (straight_run K A T d own many).2 with a|b
    · exact a i
    · exact False.elim (no_bounce many startF (b 0))
  have pos (i : ℕ) (under : i < size T) : position T (seq i).1.val=i := by
    induction i with
    | zero => exact beginAt
    | succ i ih =>
      have h := forwardAll i
      unfold forwardEdge at h
      rw [ih (by omega)] at h
      rw [next,straight_tail]
      rcases h with ⟨h,_⟩|⟨h,_⟩
      · exact h
      · omega
  refine ⟨⟨seq,next,owned,?_,?_⟩⟩
  · intro i hi j hj e
    exact (pos i (mem_range.mp hi)).symm.trans
      ((congrArg (fun d : Germ K => position T d.1.val) e).trans (pos j (mem_range.mp hj)))
  · intro g hg
    have onF (i : ℕ) : f (seq i).1.val=0 := by
      have h := (carrier_spec K A (seq i)).1
      rwa [owned] at h
    by_cases gf : g=f
    · exact ⟨0,by omega,gf ▸ onF 0⟩
    have sep := A.simple.sep _ hf _ hg (Ne.symm gf)
    obtain ⟨v,hv,_,e⟩ := pair_description (A.simple.nz _ hf) (A.simple.nz _ hg) sep
    have both : v∈pairSet f g := by rw [e]; simp
    have vm : v∈vertices S := mem_vertices.mpr ⟨f,hf,g,hg,gf,(mem_rays (A.simple.nz _ hf)
      (A.simple.nz _ hg) sep _).mpr both⟩
    obtain ⟨l,found⟩ := lift_at T A.simple hf vm both.2.1
    have lt : l.2.val < size T := l.2.isLt
    refine ⟨l.2.val,lt,pass_zero A T (u:=⟨v,vm⟩) hf both.2.1 (onF _) ?_ g both.2.2⟩
    change position T v=_
    rw [← found,position_start,pos _ lt]

end
end SphereSplit.Capture
end

/- Frontier -/
section
namespace Green69Frontier
universe u v
structure Window (Point : Type u) where
  pn1 : Point
  p0 : Point
  p1 : Point
  p2 : Point
  qm1 : Point
  qm : Point
  qnew : Point
  rm2 : Point
  rm1 : Point
  rm : Point
  rnew : Point

def Window.qInputs {Point : Type u} (w : Window Point) : List Point :=
  [w.p0, w.p1, w.p2, w.qm1, w.qm, w.rm2, w.rm1, w.rm]

def Window.rInputs {Point : Type u} (w : Window Point) : List Point :=
  [w.pn1, w.p0, w.p1, w.qm1, w.qm, w.qnew, w.rm1, w.rm]

structure Prefix {Point : Type u} {Cubic : Type v} (on : Cubic → Point → Prop) (F : Cubic)
    (p : Int → Point) (q r : Nat → Point) (m : Nat) : Prop where
  pn1 : on F (p (-1))
  p0 : on F (p 0)
  p1 : on F (p 1)
  p2 : on F (p 2)
  qOn : ∀ k : Nat, 1 ≤ k → k ≤ m → on F (q k)
  rOn : ∀ k : Nat, 1 ≤ k → k ≤ m → on F (r k)

structure Seam {Point : Type u} (p : Int → Point) (q r : Nat → Point)
    (m : Nat) (w : Window Point) : Prop where
  pn1 : w.pn1 = p (-1)
  p0 : w.p0 = p 0
  p1 : w.p1 = p 1
  p2 : w.p2 = p 2
  qm1 : w.qm1 = q (m - 1)
  qm : w.qm = q m
  qnew : w.qnew = q (m + 1)
  rm2 : w.rm2 = r (m - 2)
  rm1 : w.rm1 = r (m - 1)
  rm : w.rm = r m
  rnew : w.rnew = r (m + 1)

theorem advance {Point : Type u} {Cubic : Type v}
    {on : Cubic → Point → Prop} {F : Cubic}
    {Hexagon : List Point → Point → Prop}
    (complete : ∀ (S : List Point) (t : Point), Hexagon S t →
      ∀ C : Cubic, (∀ a : Point, a ∈ S → on C a) → on C t)
    {p : Int → Point} {q r : Nat → Point} {m : Nat}
    (hm : 6 ≤ m) (old : Prefix on F p q r m)
    (w : Window Point) (seam : Seam p q r m w)
    (hexQ : Hexagon w.qInputs w.qnew) (hexR : Hexagon w.rInputs w.rnew) :
    Prefix on F p q r (m + 1) := by
  have hpn1 : on F w.pn1 := by rw [seam.pn1]; exact old.pn1
  have hp0 : on F w.p0 := by rw [seam.p0]; exact old.p0
  have hp1 : on F w.p1 := by rw [seam.p1]; exact old.p1
  have hp2 : on F w.p2 := by rw [seam.p2]; exact old.p2
  have hqm1 : on F w.qm1 := by rw [seam.qm1]; exact old.qOn (m - 1) (by omega) (by omega)
  have hqm : on F w.qm := by rw [seam.qm]; exact old.qOn m (by omega) (by omega)
  have hrm2 : on F w.rm2 := by rw [seam.rm2]; exact old.rOn (m - 2) (by omega) (by omega)
  have hrm1 : on F w.rm1 := by rw [seam.rm1]; exact old.rOn (m - 1) (by omega) (by omega)
  have hrm : on F w.rm := by rw [seam.rm]; exact old.rOn m (by omega) (by omega)
  have hqnew : on F w.qnew := by
    apply complete w.qInputs w.qnew hexQ F
    intro a ha
    simp only [Window.qInputs, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with h | h | h | h | h | h | h | h
    · rw [h]; exact hp0
    · rw [h]; exact hp1
    · rw [h]; exact hp2
    · rw [h]; exact hqm1
    · rw [h]; exact hqm
    · rw [h]; exact hrm2
    · rw [h]; exact hrm1
    · rw [h]; exact hrm
  have hrnew : on F w.rnew := by
    apply complete w.rInputs w.rnew hexR F
    intro a ha
    simp only [Window.rInputs, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with h | h | h | h | h | h | h | h
    · rw [h]; exact hpn1
    · rw [h]; exact hp0
    · rw [h]; exact hp1
    · rw [h]; exact hqm1
    · rw [h]; exact hqm
    · rw [h]; exact hqnew
    · rw [h]; exact hrm1
    · rw [h]; exact hrm
  refine ⟨old.pn1, old.p0, old.p1, old.p2, ?_, ?_⟩
  · intro k hk hupper
    by_cases hkm : k ≤ m
    · exact old.qOn k hk hkm
    · have hEq : k = m + 1 := by omega
      rw [hEq, ← seam.qnew]
      exact hqnew
  · intro k hk hupper
    by_cases hkm : k ≤ m
    · exact old.rOn k hk hkm
    · have hEq : k = m + 1 := by omega
      rw [hEq, ← seam.rnew]
      exact hrnew

theorem through {Point : Type u} {Cubic : Type v}
    {on : Cubic → Point → Prop} {F : Cubic}
    {Hexagon : List Point → Point → Prop}
    (complete : ∀ (S : List Point) (t : Point), Hexagon S t →
      ∀ C : Cubic, (∀ a : Point, a ∈ S → on C a) → on C t)
    {p : Int → Point} {q r : Nat → Point} (N : Nat)
    (base : Prefix on F p q r 6)
    (steps : ∀ m : Nat, 6 ≤ m → m < 6 + N →
      ∃ w : Window Point, Seam p q r m w ∧ Hexagon w.qInputs w.qnew ∧ Hexagon w.rInputs w.rnew) :
    Prefix on F p q r (6 + N) := by
  have aux : ∀ t : Nat, t ≤ N → Prefix on F p q r (6 + t) := by
    intro t
    induction t with
    | zero =>
        intro _
        simpa using base
    | succ t ih =>
        intro ht
        have hmin : 6 ≤ 6 + t := by omega
        have htop : 6 + t < 6 + N := by omega
        obtain ⟨w, hs, hq, hr⟩ := steps (6 + t) hmin htop
        have prev := ih (show t ≤ N by omega)
        have nextStep := advance complete hmin prev w hs hq hr
        change Prefix on F p q r ((6 + t) + 1)
        exact nextStep
  exact aux N (Nat.le_refl N)

end Green69Frontier
end

/- GridSites -/
section
/- Exact integer ranges, shared labels, chains and nearby relations for m=6. -/
namespace TwoEdge
open GreenGrid GreenGrid.Incidence Label

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def triple (s : Site) : Triple := ⟨(pos s).1,-(pos s).1-(pos s).2-4,(pos s).2+4⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def nameAt (s : Site) (r : Fin 3) := labels (triple s) r
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def role : Label → Fin 3
  | p _ => 0
  | q _ => 1
  | r _ => 2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def anchor : Label → Site
  | p i => (anchorTable 0).getD (i+2).toNat 0
  | q j => (anchorTable 1).getD (j+6).toNat 0
  | r k => (anchorTable 2).getD (k-1).toNat 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
local instance (t : Triple) : Decidable (Valid (-2) 2 6 t) := by unfold Valid; infer_instance
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
local instance (t u : Triple) : Decidable (Nearby t u) := by unfold Nearby; infer_instance
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
local instance (l : Label) : Decidable (Inside (-2) 2 6 l) := by cases l <;> simp [Inside] <;> infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem valid_site : ∀ s, Valid (-2) 2 6 (triple s) := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem site_injective : Function.Injective triple := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem all_sites (t : Triple) (h : Valid (-2) 2 6 t) : ∃ s, triple s = t := by
  obtain ⟨i,j,k⟩ := t
  change i + j + k = 0 ∧ (-2 : ℤ) ≤ i ∧ i ≤ 2 ∧ (-6 : ℤ) ≤ j ∧ j ≤ (-1 : ℤ) ∧ 1 ≤ k ∧ k ≤ 6 at h
  obtain ⟨hs,il,ih,jl,jh,kl,kh⟩ := h
  have he : j = -i-k := by omega
  subst j
  interval_cases i <;> interval_cases k <;> first | decide | omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem central_triples :
    triple 12 = ⟨0,-4,4⟩ ∧ triple 11 = ⟨0,-3,3⟩ ∧ triple 10 = ⟨0,-2,2⟩ := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row_sizes : ∀ row : Fin 5,
    ((Finset.univ : Finset Site).filter (fun s => (triple s).i = (row.val : ℤ) - 2)).card =
      (![4,5,6,5,4] : Fin 5 → Nat) row := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem tag_correct : ∀ s a, role (nameAt s a) = a := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem inside_site : ∀ s a, Inside (-2) 2 6 (nameAt s a) := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem parent_ok : ∀ (s : Site) (r : Fin 3),
    s = anchor (nameAt s r) ∨
      let t := chainParent s r
      t < s ∧ nameAt t r = nameAt s r ∧
        ∃ d : Dir, Adj t d s ∧ d.val % 3 = (roleDir r).val % 3 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def namesOn (domain : Finset Site) : Finset Label :=
  (domain ×ˢ (Finset.univ : Finset (Fin 3))).image (fun v => nameAt v.1 v.2)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def sharedNames := namesOn (Finset.univ.filter InLeft) ∩ namesOn (Finset.univ.filter InRight)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem shared_names : sharedNames =
    {p (-2),p (-1),p 0,p 1,p 2,q (-5),q (-4),q (-3),q (-2),r 2,r 3,r 4,r 5} := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem shared_names_count : sharedNames.card = 13 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem shared_site_count :
    ((Finset.univ : Finset Site).filter (fun x => InLeft x ∧ InRight x)).card = 14 := by decide

/- Every common label occurs at a site that belongs to both patches. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem common_occurrence (l : Label) (h : l ∈ sharedNames) :
    ∃ (x : Site) (a : Fin 3), InLeft x ∧ InRight x ∧ nameAt x a = l := by
  have cover : namesOn (Finset.univ.filter (fun x => InLeft x ∧ InRight x)) = sharedNames := by decide
  rw [← cover] at h
  obtain ⟨⟨x,a⟩,ha,rfl⟩ := Finset.mem_image.mp h
  have both := (Finset.mem_filter.mp (Finset.mem_product.mp ha).1).2
  exact ⟨x,a,both.1,both.2,rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def twoNext (x : Site) (d : Dir) :=
  if h : siteNext x d < 24 then siteNext ⟨siteNext x d,h⟩ d else 24

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem near_lookup : ∀ x y, Nearby (triple x) (triple y) →
    ∃ d : Dir, siteNext x d = y.val ∨ twoNext x d = y.val := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem near_walk {x y : Site} (h : Nearby (triple x) (triple y)) :
    ∃ d : Dir, Adj x d y ∨ ∃ w : Site, Adj x d w ∧ Adj w d y := by
  have next : ∀ (u : Site) d (v : Site), siteNext u d = v.val → Adj u d v := by decide
  obtain ⟨d,h₁|h₂⟩ := near_lookup x y h
  · exact ⟨d,Or.inl (next _ _ _ h₁)⟩
  · unfold twoNext at h₂
    split at h₂
    next yes =>
      exact ⟨d,Or.inr ⟨⟨_,yes⟩,next _ _ _ rfl,next _ _ _ h₂⟩⟩
    next => have := y.isLt; omega

/- Choose the unique site for a valid triple. Use site zero on other triples. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
noncomputable def atTriple (t : Triple) : Site :=
  if h : ∃ s, triple s = t then h.choose else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem atTriple_spec (t : Triple) (ht : Valid (-2) 2 6 t) : triple (atTriple t) = t := by
  have h := all_sites t ht
  simpa [atTriple,h] using h.choose_spec

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem atTriple_site (s : Site) : atTriple (triple s) = s :=
  site_injective (atTriple_spec _ (valid_site s))

end TwoEdge
end

/- TwoEdgeGrid -/
section
/- Construction of GreenGrid.Incidence.Grid at m=6 from the two good stars.
The labels are chosen from a physical ray at one site on each straight chain. -/
namespace TwoEdge
open GreenGrid GreenGrid.Incidence
variable {D V : Type*} {M : Ribbon D V} {A : Set Point}

structure Window (M : Ribbon D V) where
  root : D
  firstStar : M.GoodStar (M.tail root)
  secondStar : M.GoodStar (M.tail (M.middle root))

namespace Window
variable (W : Window M)
abbrev frame (x : Site) := M.frame W.root x
theorem six (x : Site) : M.valence (M.tail (W.frame x)) = 6 :=
  M.frame_degree W.root W.firstStar W.secondStar x
theorem step_eq {x y : Site} {d : Dir} (a : Adj x d y) :
    M.step (W.frame x) d = W.frame y := M.transport _ W.firstStar W.secondStar a
theorem across {x y : Site} {d : Dir} (a : Adj x d y) :
    M.tail (M.flip (M.ray (W.frame x) d)) = M.tail (W.frame y) :=
  (M.tail_step _ _).symm.trans (congrArg M.tail (W.step_eq a))
theorem back {x y : Site} {d : Dir} (a : Adj x d y) :
    M.ray (W.frame y) (Ribbon.opposite d) = M.flip (M.ray (W.frame x) d) := by
  have degree : M.valence (M.tail (M.flip (M.ray (W.frame x) d))) = 6 := by
    rw [W.across a]; exact W.six y
  rw [← W.step_eq a]; exact M.back_ray _ _ degree
end Window

namespace Realization
variable (G : Realization M A) (W : Window M)

def vertex (s : Site) := G.form (M.tail (W.frame s))
def rayMark (s : Site) (d : Dir) := G.carrier (M.ray (W.frame s) d)
def labelMark (l : Label) := G.rayMark W (anchor l) (roleDir (role l))

theorem edge_mark {x y : Site} {d : Dir} (h : Adj x d y) :
    G.rayMark W x d = G.rayMark W y d := by
  calc
    _ = G.carrier (M.flip (M.ray (W.frame x) d)) := (G.reversal _).symm
    _ = G.carrier (M.ray (W.frame y) (Ribbon.opposite d)) := congrArg G.carrier (W.back h).symm
    _ = _ := (G.carrier_iff _ (W.six y) _ _).mpr
      ((show ∀ k : Dir, (Ribbon.opposite k).val%3 = k.val%3 by decide) d)

theorem named (x : Site) (r : Fin 3) :
    G.labelMark W (nameAt x r) = G.rayMark W x (roleDir r) := by
  have run (n : Nat) : ∀ y : Site, y.val = n →
      G.labelMark W (nameAt y r) = G.rayMark W y (roleDir r) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro y hy
      rcases parent_ok y r with hy₀ | ⟨hlt,hn,d,adj,hd⟩
      · unfold labelMark
        rw [← hy₀,tag_correct]
      · calc
          _ = G.labelMark W (nameAt (chainParent y r) r) := congrArg (G.labelMark W) hn.symm
          _ = G.rayMark W (chainParent y r) (roleDir r) := ih _ (hy ▸ hlt) _ rfl
          _ = G.rayMark W (chainParent y r) d := (G.carrier_iff _ (W.six _) _ _).mpr hd.symm
          _ = G.rayMark W y d := G.edge_mark W adj
          _ = _ := (G.carrier_iff _ (W.six y) _ _).mpr hd
  exact run _ x rfl

/-- A label shared by two pieces denotes the same physical mark, even when
the two occurrences being compared are at different sites. -/
theorem shared_carrier {x y : Site} {a b : Fin 3} (hx : InLeft x) (hy : InRight y)
    (same : nameAt x a = nameAt y b) :
    G.carrier (M.ray (M.leftFrame W.root x) (roleDir a)) =
      G.carrier (M.ray (M.rightFrame W.root y) (roleDir b)) := by
  rw [← M.frame_left W.root x hx,← M.frame_right W.root W.firstStar W.secondStar y hy]
  exact (G.named W x a).symm.trans ((congrArg (G.labelMark W) same).trans (G.named W y b))

/-- Each of the thirteen shared labels has a common site where the actual
left and right rays both carry its globally chosen primal mark. -/
theorem common_label (l : Label) (h : l ∈ sharedNames) :
    ∃ (x : Site) (a : Fin 3), InLeft x ∧ InRight x ∧ nameAt x a = l ∧
      G.carrier (M.ray (M.leftFrame W.root x) (roleDir a)) = G.labelMark W l ∧
      G.carrier (M.ray (M.rightFrame W.root x) (roleDir a)) = G.labelMark W l := by
  obtain ⟨x,a,hl,hr,rfl⟩ := common_occurrence l h
  refine ⟨x,a,hl,hr,rfl,?_,?_⟩
  · rw [← M.frame_left W.root x hl]
    exact (G.named W x a).symm
  · rw [← M.frame_right W.root W.firstStar W.secondStar x hr]
    exact (G.named W x a).symm

theorem site_incidence (x : Site) (a : Fin 3) :
    (G.vertex W x).contains (G.labelMark W (nameAt x a)) := by
  rw [G.named W]
  have h := G.incidence (M.ray (W.frame x) (roleDir a))
  simpa only [vertex, rayMark, Ribbon.ray, M.tail_turns] using h

theorem three_lines (x : Site) : Function.Injective (fun a => G.labelMark W (nameAt x a)) := by
  intro a b eq
  change G.labelMark W (nameAt x a) = G.labelMark W (nameAt x b) at eq
  rw [G.named W x a,G.named W x b] at eq
  have h := (G.carrier_iff _ (W.six x) _ _).mp eq
  exact (show ∀ s t : Fin 3, (roleDir s).val%3 = (roleDir t).val%3 → s=t by decide) a b h

/-- All selected dual lines incident to this vertex are accounted for. -/
theorem exhausts (x : Site) (p : Point) (hp : p ∈ A) (hit : (G.vertex W x).contains p) :
    ∃ a : Fin 3, G.labelMark W (nameAt x a) = p := by
  obtain ⟨⟨i,hi⟩,hp'⟩ := G.starComplete (W.frame x) p hp hit
  have ilt : i < 6 := by simpa only [W.six] using hi
  let d : Dir := ⟨i,ilt⟩
  obtain ⟨a,ha⟩ := (show ∀ s : Dir, ∃ a : Fin 3, (roleDir a).val%3 = s.val%3 by decide) d
  exact ⟨a,(G.named W x a).trans (((G.carrier_iff _ (W.six x) _ _).mpr ha).trans hp')⟩

theorem near_separated {x y : Site} (h : Nearby (triple x) (triple y)) :
    ¬ (G.vertex W x).proportional (G.vertex W y) := by
  obtain ⟨d,adj|⟨w,a,b⟩⟩ := near_walk h
  · intro hp
    apply G.separate_edge (M.ray (W.frame x) d)
    rw [W.across adj]
    change (G.form (M.tail (M.turn^[d.val] (W.frame x)))).proportional _
    rw [M.tail_turns]; exact hp
  · have op : M.oppositeGerm (M.ray (W.frame w) d) = M.flip (M.ray (W.frame x) d) :=
      (germ_ray _ d (W.six w)).trans (W.back a)
    intro hp
    apply G.separate_neighbors (M.ray (W.frame w) d)
    rw [op,M.flip_flip,W.across b]
    change (G.form (M.tail (M.turn^[d.val] (W.frame x)))).proportional _
    rw [M.tail_turns]; exact hp

noncomputable def grid : Grid (-2) 2 6 (G.labelMark W) where
  line t := G.vertex W (atTriple t)
  nonzero t _ := G.nonzero (W.frame (atTriple t))
  realises t ht a := by
    have hit := G.site_incidence W (atTriple t) a
    simpa only [nameAt,atTriple_spec t ht] using hit
  tripleDistinct t ht := by
    simpa only [Function.comp_def,nameAt,atTriple_spec t ht] using G.three_lines W (atTriple t)
  separated t u ht hu h := G.near_separated W (by
    rwa [atTriple_spec t ht,atTriple_spec u hu])

theorem window_cubic :
    ∃ f : MvPolynomial (Fin 2) ℝ, f ≠ 0 ∧ f.totalDegree ≤ 3 ∧
      ∀ s : Site, ∀ p ∈ A, (G.vertex W s).contains p → MvPolynomial.eval p f = 0 := by
  obtain ⟨f,hf,hd,on⟩ := cubic_of_grid (lo := -2) (hi := 2) (m := 6)
    (by decide) (by decide) (by decide) _ (G.grid W)
  refine ⟨f,hf,hd,?_⟩
  intro s p hp hit
  obtain ⟨a,ha⟩ := G.exhausts W s p hp hit
  exact ha ▸ on _ (inside_site s a)

end Realization

namespace Ribbon
variable (M : Ribbon D V)
def based (d : D) := M.turn^[2] d

theorem first_dart (d : D) (h : M.Good d) : M.ray (M.based d) 4 = d := by
  change M.turn^[4] (M.turn^[2] d) = d
  rw [← Function.iterate_add_apply]
  have hs := M.star_period d
  rwa [h.start] at hs

theorem second_dart (d : D) (h : M.Good d) :
    M.ray (M.middle (M.based d)) 4 = M.turn^[3] (M.flip d) := by
  change M.turn^[4] (M.turn^[5] (M.flip (M.ray (M.based d) 4))) = _
  rw [M.first_dart d h, ← Function.iterate_add_apply]
  have hs := M.star_period (M.flip d)
  rw [h.finish] at hs
  change M.turn^[3+6] _ = _
  rw [Function.iterate_add_apply,hs]

/-- The middle chart is inherited by transporting across the first edge. -/
def pairWindow (d e : D) (hd : M.ReallyGood d) (he : M.ReallyGood e)
    (straight : e = M.turn^[3] (M.flip d)) : Window M where
  root := M.based d
  firstStar := by rw [based,M.tail_turns]; exact hd.1
  secondStar := by
    have eq := (M.second_dart d (hd.1 d 0 (by decide) .here)).trans straight.symm
    rw [← M.tail_turns (M.middle (M.based d)) 4]
    exact (congrArg M.tail eq).symm ▸ he.1

/-- The first edge alone supplies the two good stars, one at each endpoint. -/
def edgeWindow (d : D) (hd : M.ReallyGood d) : Window M where
  root := M.based d
  firstStar := by rw [based,M.tail_turns]; exact hd.1
  secondStar := by
    change M.GoodStar (M.tail (M.step (M.based d) 4))
    rw [M.tail_step, M.first_dart d (hd.1 d 0 (by decide) .here)]
    exact hd.2

end Ribbon

/-- All fields of the m=6 grid, including an exact description of the
members of the original set incident to each of its 24 vertices. -/
theorem Realization.full_grid (G : Realization M A) (W : Window M) :
    ∃ (point : Label → Point) (grid : Grid (-2) 2 6 point),
      (∀ l, Inside (-2) 2 6 l → point l ∈ A) ∧
      ∀ t, Valid (-2) 2 6 t → ∀ p ∈ A, (grid.line t).contains p ↔
        ∃ a, point (labels t a) = p := by
  refine ⟨G.labelMark W, G.grid W, (fun _ _ => G.marked _), ?_⟩
  intro t ht p hp
  constructor
  · intro hit
    have all := G.exhausts W (atTriple t) p hp hit
    simpa only [nameAt, atTriple_spec t ht] using all
  · rintro ⟨a, rfl⟩
    exact (G.grid W).realises t ht a

/-- The full grid from the pair of consecutive really good edges. -/
theorem two_edge_grid (G : Realization M A) (d e : D)
    (hd : M.ReallyGood d) (he : M.ReallyGood e) (straight : e = M.turn^[3] (M.flip d)) :
    ∃ (point : Label → Point) (grid : Grid (-2) 2 6 point),
      (∀ l, Inside (-2) 2 6 l → point l ∈ A) ∧
      ∀ t, Valid (-2) 2 6 t → ∀ p ∈ A, (grid.line t).contains p ↔
        ∃ a, point (labels t a) = p :=
  G.full_grid (M.pairWindow d e hd he straight)

/-- A single really good edge already has the two endpoint stars needed
to orient and glue these same patches. -/
theorem grid_of_first_edge (G : Realization M A) (d : D) (hd : M.ReallyGood d) :
    ∃ (point : Label → Point) (grid : Grid (-2) 2 6 point),
      (∀ l, Inside (-2) 2 6 l → point l ∈ A) ∧
      ∀ t, Valid (-2) 2 6 t → ∀ p ∈ A, (grid.line t).contains p ↔
        ∃ a, point (labels t a) = p :=
  G.full_grid (M.edgeWindow d hd)

/-- One cubic for all original marks whose dual lines meet the closed
two-edge segment: its start, its joint, or its finish. An open arrangement
edge has no crossing with any other arrangement line by definition. -/
theorem edge_and_successor (G : Realization M A) (d e : D)
    (hd : M.ReallyGood d) (straight : e = M.turn^[3] (M.flip d)) :
    ∃ f : MvPolynomial (Fin 2) ℝ, f ≠ 0 ∧ f.totalDegree ≤ 3 ∧
      ∀ p ∈ A, ((G.form (M.tail d)).contains p ∨ (G.form (M.tail e)).contains p ∨
        (G.form (M.tail (M.flip e))).contains p) → MvPolynomial.eval p f = 0 := by
  let W := M.edgeWindow d hd
  have good := hd.1 d 0 (by decide) .here
  have oe : M.ray (W.frame 12) 4 = d := M.first_dart d good
  have ef : M.ray (W.frame 11) 4 = e := (M.second_dart d good).trans straight.symm
  have start : M.tail (W.frame 12) = M.tail d :=
    (M.tail_turns _ 4).symm.trans (congrArg M.tail oe)
  have joint : M.tail (W.frame 11) = M.tail e :=
    (M.tail_turns _ 4).symm.trans (congrArg M.tail ef)
  have endpt : M.tail (W.frame 10) = M.tail (M.flip e) :=
    (W.across (show Adj 11 4 10 by decide)).symm.trans (congrArg (M.tail ∘ M.flip) ef)
  obtain ⟨f,hf,deg,h⟩ := G.window_cubic W
  refine ⟨f,hf,deg,?_⟩
  intro p hp hit
  rcases hit with h₀|h₁|h₂
  · exact h 12 p hp (by simpa only [Realization.vertex,start] using h₀)
  · exact h 11 p hp (by simpa only [Realization.vertex,joint] using h₁)
  · exact h 10 p hp (by simpa only [Realization.vertex,endpt] using h₂)

/-- The stated two-edge consequence in terms of the actual primal marks. -/
theorem two_consecutive_edges (G : Realization M A) (d e : D)
    (hd : M.ReallyGood d) (_he : M.ReallyGood e) (straight : e = M.turn^[3] (M.flip d)) :
    ∃ f : MvPolynomial (Fin 2) ℝ, f ≠ 0 ∧ f.totalDegree ≤ 3 ∧
      ∀ p ∈ A, ((G.form (M.tail d)).contains p ∨ (G.form (M.tail e)).contains p ∨
        (G.form (M.tail (M.flip e))).contains p) → MvPolynomial.eval p f = 0 :=
  edge_and_successor G d e hd straight

end TwoEdge
end

/- Third -/
section
/- Directed overlap for the third edge. -/
namespace Third
open TwoEdge GreenGrid GreenGrid.Incidence Green69Frontier
variable {D V : Type*} {M : Ribbon D V} {A : Set Point}
variable (G : Realization M A) (d e : D) (hd : M.ReallyGood d) (he : M.ReallyGood e)
variable (forward : e = M.turn^[3] (M.flip d))
abbrev O := M.edgeWindow d hd
abbrev E := M.edgeWindow e he

theorem oriented (forward : e = M.turn^[3] (M.flip d)) : M.middle (O d hd).root = (E e he).root := by
  change M.turn^[5] (M.flip (M.ray (M.based d) 4)) = M.turn^[2] e
  rw [M.first_dart d (hd.1 d 0 (by decide) .here),forward,← Function.iterate_add_apply]

theorem match_at (forward : e = M.turn^[3] (M.flip d)) (x y : Site) (a : Fin 3) (hr : InRight x) (hl : InLeft y)
    (index : asRight x = asLeft y) :
    G.labelMark (O d hd) (nameAt x a) = G.labelMark (E e he) (nameAt y a) := by
  rw [G.named,G.named]
  unfold Realization.rayMark Window.frame
  rw [M.frame_right _ (O d hd).firstStar (O d hd).secondStar x hr,M.frame_left _ y hl]
  unfold Ribbon.rightFrame Ribbon.leftFrame
  rw [oriented d e hd he forward,index]

def oldLabel (t : Fin 9) : Label :=
  ![.p 1,.p 0,.p (-1),.p (-2),.q (-2),.q (-1),.r 3,.r 2,.r 1] t
def newLabel (t : Fin 9) : Label :=
  ![.p 1,.p 0,.p (-1),.p (-2),.q (-3),.q (-2),.r 4,.r 3,.r 2] t

theorem witnesses : ∀ t : Fin 9, ∃ x y : Site, ∃ a : Fin 3,
    InRight x ∧ InLeft y ∧ asRight x = asLeft y ∧
    nameAt x a = oldLabel t ∧ nameAt y a = newLabel t := by
  intro t
  fin_cases t
  · exact ⟨15,16,0,by decide⟩
  · exact ⟨9,10,0,by decide⟩
  · exact ⟨4,5,0,by decide⟩
  · exact ⟨0,1,0,by decide⟩
  · exact ⟨1,2,1,by decide⟩
  · exact ⟨0,1,1,by decide⟩
  · exact ⟨0,1,2,by decide⟩
  · exact ⟨4,5,2,by decide⟩
  · exact ⟨9,10,2,by decide⟩

theorem nine (forward : e = M.turn^[3] (M.flip d)) (t : Fin 9) :
    G.labelMark (O d hd) (oldLabel t) = G.labelMark (E e he) (newLabel t) := by
  obtain ⟨x,y,a,hr,hl,hi,hx,hy⟩ := witnesses t
  rw [← hx,← hy]; exact match_at G d e hd he forward x y a hr hl hi

def windowOf (pt : Label → Point) : Green69Frontier.Window Point :=
  ⟨pt (.p 1),pt (.p 0),pt (.p (-1)),pt (.p (-2)),pt (.q (-3)),pt (.q (-2)),
   pt (.q (-1)),pt (.r 4),pt (.r 3),pt (.r 2),pt (.r 1)⟩

def pAt (pt : Label → Point) (i : ℤ) := pt (.p (-i))
def qAt (old new : Label → Point) (i : Nat) :=
  if i ≤ 6 then old (.q ((i:ℤ)-7)) else new (.q ((i:ℤ)-8))
def rAt (old new : Label → Point) (i : Nat) :=
  if i ≤ 6 then old (.r (7-(i:ℤ))) else new (.r (8-(i:ℤ)))

theorem seam (forward : e = M.turn^[3] (M.flip d)) :
    let old := G.labelMark (O d hd)
    let new := G.labelMark (E e he)
    Seam (pAt old) (qAt old new) (rAt old new) 6 (windowOf new) := by
  constructor
  · exact (nine G d e hd he forward 0).symm
  · exact (nine G d e hd he forward 1).symm
  · exact (nine G d e hd he forward 2).symm
  · exact (nine G d e hd he forward 3).symm
  · exact (nine G d e hd he forward 4).symm
  · exact (nine G d e hd he forward 5).symm
  · rfl
  · exact (nine G d e hd he forward 6).symm
  · exact (nine G d e hd he forward 7).symm
  · exact (nine G d e hd he forward 8).symm
  · rfl

end Third
end

/- ThirdHex -/
section
/- Two Chasles patches with one fixed polynomial. -/
namespace Third
open TwoEdge GreenGrid GreenGrid.Incidence Green69Frontier MvPolynomial
open OMA.P_Green69_green_69_variants_elekes_szabo_R1_H1.H3ElekesSzabo
abbrev Poly := MvPolynomial (Fin 2) ℝ
abbrev Cubic := {f : Poly // f.totalDegree ≤ 3}
def On (F : Cubic) (p : Point) := eval p F.val = 0

def Hex (S : List Point) (t : Point) := ∃ (s : ℝ) (H : p59 ℝ) (c : Cell),
  H.point c.1 c.2 = changeChart s t ∧
  ∀ d : Cell, d ≠ c → ∃ p ∈ S, H.point d.1 d.2 = changeChart s p

theorem complete (S : List Point) (t : Point) (h : Hex S t) (F : Cubic)
    (old : ∀ p ∈ S, On F p) : On F t := by
  by_cases zero : F.val = 0
  · simp [On,zero]
  obtain ⟨s,H,c,out,rest⟩ := h
  obtain ⟨f,hf,df,ef⟩ := pullback 0 F.val zero
  obtain ⟨g,hg,dg,eg⟩ := pullback (-s) f hf
  obtain ⟨k,_,dk,ek⟩ := pullback 0 g hg
  have inv (p : Point) : changeChart 0 (changeChart (-s) (changeChart 0 (changeChart s p))) = p := by
    funext i
    fin_cases i <;> simp [changeChart]
  have eq (p : Point) : eval (changeChart s p) k = eval p F.val := by rw [ek,eg,ef,inv]
  change eval t F.val = 0
  rw [← eq,out.symm]
  apply any_hole H k (dk.trans (dg.trans (df.trans F.property))) c
  intro b hb
  obtain ⟨p,hp,hb'⟩ := rest b hb
  rw [hb',eq]; exact old p hp

def lsQ : List Label := [.p 0,.p (-1),.p (-2),.q (-3),.q (-2),.r 4,.r 3,.r 2]
def lsR : List Label := [.p 1,.p 0,.p (-1),.q (-3),.q (-2),.q (-1),.r 3,.r 2]

theorem hexes {pt : Label → Point} (g : Grid (-2) 2 6 pt) :
    Hex (windowOf pt).qInputs (windowOf pt).qnew ∧ Hex (windowOf pt).rInputs (windowOf pt).rnew := by
  obtain ⟨s,ok⟩ := common_chart g
  have charts := make_charts g s ok
  constructor
  · obtain ⟨H,h⟩ := charts (-1) (-2) 3 (by unfold Legal; decide)
    refine ⟨s,H,(1,0),h _,?_⟩
    intro d ne
    have mem := (show ∀ d : Cell, d ≠ (1,0) → slot (-1) (-2) 3 d ∈ lsQ by decide) d ne
    exact ⟨_,List.mem_map_of_mem (f := pt) mem,h d⟩
  · obtain ⟨H,h⟩ := charts 0 (-2) 2 (by unfold Legal; decide)
    refine ⟨s,H,(1,2),h _,?_⟩
    intro d ne
    have mem := (show ∀ d : Cell, d ≠ (1,2) → slot 0 (-2) 2 d ∈ lsR by decide) d ne
    exact ⟨_,List.mem_map_of_mem (f := pt) mem,h d⟩

theorem third_frontier {D V : Type*} {M : Ribbon D V} {A : Set Point}
    (G : Realization M A) (d e : D) (hd : M.ReallyGood d) (he : M.ReallyGood e)
    (forward : e = M.turn^[3] (M.flip d)) (F : Cubic) :
    let old := G.labelMark (O d hd)
    let new := G.labelMark (E e he)
    Prefix On F (pAt old) (qAt old new) (rAt old new) 6 →
    Prefix On F (pAt old) (qAt old new) (rAt old new) 7 := by
  intro old new h
  obtain ⟨hq,hr⟩ := hexes (G.grid (E e he))
  exact advance complete (by decide) h _ (seam G d e hd he forward) hq hr

end Third
end

/- ThirdRun -/
section
/- The old grid supplies the initial prefix in the chosen index orientation. -/
namespace Third
open TwoEdge GreenGrid GreenGrid.Incidence Green69Frontier
variable {D V : Type*} {M : Ribbon D V} {A : Set Point}

theorem base_prefix (old new : Label → Point) (F : Cubic)
    (h : ∀ l, Inside (-2) 2 6 l → On F (old l)) :
    Prefix On F (pAt old) (qAt old new) (rAt old new) 6 := by
  constructor
  · exact h _ (by unfold Inside; decide)
  · exact h _ (by unfold Inside; decide)
  · exact h _ (by unfold Inside; decide)
  · exact h _ (by unfold Inside; decide)
  · intro k hk hi
    rw [qAt,if_pos hi]
    apply h
    change (-6:ℤ) ≤ (k:ℤ)-7 ∧ (k:ℤ)-7 ≤ -1
    omega
  · intro k hk hi
    rw [rAt,if_pos hi]
    apply h
    change (1:ℤ) ≤ 7-(k:ℤ) ∧ 7-(k:ℤ) ≤ 6
    omega

theorem directed_third (e f : D) (he : M.ReallyGood e) (straight : f = M.turn^[3] (M.flip e)) :
    M.ray ((E e he).frame 11) 4 = f :=
  (M.second_dart e (he.1 e 0 (by decide) .here)).trans straight.symm

theorem extend_given_cubic (G : Realization M A) (d e : D)
    (hd : M.ReallyGood d) (he : M.ReallyGood e) (straight : e = M.turn^[3] (M.flip d))
    (F : Cubic) (h : ∀ l, Inside (-2) 2 6 l → On F (G.labelMark (O d hd) l)) :
    let old := G.labelMark (O d hd)
    let new := G.labelMark (E e he)
    Prefix On F (pAt old) (qAt old new) (rAt old new) 7 :=
  third_frontier G d e hd he straight F (base_prefix _ _ F h)

end Third
end

/- ArcRun -/
section
/- Fixed-polynomial frontier transport along a finite directed arrangement run. -/
namespace ArcRun
open TwoEdge GreenGrid GreenGrid.Incidence Green69Frontier Third
variable {D V : Type*} {M : Ribbon D V} {A : Set Point} {N : Nat}

/-- N transitions among N+1 directed roots. Only roots in the finite run require goodness. -/
structure Arc (M : Ribbon D V) (N : Nat) where
  dart : Fin (N+1) → D
  good : ∀ i, M.ReallyGood (dart i)
  straight (n : Nat) (h : n < N) :
    dart ⟨n+1,by omega⟩ = M.turn^[3] (M.flip (dart ⟨n,by omega⟩))

variable (G : Realization M A) (B : Arc M N)
def idx (n : Nat) : Fin (N+1) := ⟨min n N, Nat.lt_succ_of_le (min_le_right ..)⟩
def pt (n : Nat) := G.labelMark (M.edgeWindow (B.dart (idx n)) (B.good _))

theorem link (n : Nat) (h : n<N) (t : Fin 9) :
    pt G B n (oldLabel t) = pt G B (n+1) (newLabel t) := by
  apply nine
  simpa [idx,Nat.min_eq_left (show n+1 ≤ N by omega), Nat.min_eq_left h.le] using B.straight n h

variable (points : Nat → Label → Point)

def p (i : ℤ) := pAt (points 0) i
def q (k : Nat) := if k < 6 then points 0 (.q ((k:ℤ)-7)) else points (k-6) (.q (-1))
def r (k : Nat) := if k < 6 then points 0 (.r (7-(k:ℤ))) else points (k-6) (.r 1)

theorem freshQ (n : Nat) : points n (.q (-1)) = q points (n+6) := by simp [q]
theorem freshR (n : Nat) : points n (.r 1) = r points (n+6) := by simp [r]

def Linked (N : Nat) := ∀ n, n<N → ∀ t : Fin 9, points n (oldLabel t) = points (n+1) (newLabel t)

structure Carriers (n : Nat) : Prop where
  pn1 : points n (.p 1) = p points (-1)
  p0 : points n (.p 0) = p points 0
  p1 : points n (.p (-1)) = p points 1
  p2 : points n (.p (-2)) = p points 2
  q5 : points n (.q (-2)) = q points (n+5)
  q6 : points n (.q (-1)) = q points (n+6)
  r4 : points n (.r 3) = r points (n+4)
  r5 : points n (.r 2) = r points (n+5)
  r6 : points n (.r 1) = r points (n+6)

theorem coherent (hlink : Linked points N) (n : Nat) (bound : n≤N) : Carriers points n := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    have prev := ih (show n≤N by omega)
    have step := hlink n (show n<N by omega)
    constructor
    · exact (step 0).symm.trans prev.pn1
    · exact (step 1).symm.trans prev.p0
    · exact (step 2).symm.trans prev.p1
    · exact (step 3).symm.trans prev.p2
    · exact (step 5).symm.trans prev.q6
    · exact freshQ points (n+1)
    · exact (step 7).symm.trans prev.r5
    · exact (step 8).symm.trans prev.r6
    · exact freshR points (n+1)

theorem arc_seam (hlink : Linked points N) (n : Nat) (h : n<N) :
    Seam (p points) (q points) (r points) (n+6) (windowOf (points (n+1))) := by
  have prev := coherent points hlink n h.le
  have step := hlink n h
  constructor
  · exact (step 0).symm.trans prev.pn1
  · exact (step 1).symm.trans prev.p0
  · exact (step 2).symm.trans prev.p1
  · exact (step 3).symm.trans prev.p2
  · exact (step 4).symm.trans prev.q5
  · exact (step 5).symm.trans prev.q6
  · exact freshQ points (n+1)
  · exact (step 6).symm.trans prev.r4
  · exact (step 7).symm.trans prev.r5
  · exact (step 8).symm.trans prev.r6
  · exact freshR points (n+1)

theorem base (F : Cubic) (old : ∀ l, Inside (-2) 2 6 l → On F (pt G B 0 l)) :
    Prefix On F (p (pt G B)) (q (pt G B)) (r (pt G B)) 6 := by
  constructor
  · exact old _ (by unfold Inside; decide)
  · exact old _ (by unfold Inside; decide)
  · exact old _ (by unfold Inside; decide)
  · exact old _ (by unfold Inside; decide)
  · intro k hk hi
    by_cases low : k<6
    · rw [q,if_pos low]
      exact old (.q ((k:ℤ)-7)) (by change (-6:ℤ) ≤ (k:ℤ)-7 ∧ (k:ℤ)-7 ≤ -1; omega)
    · have eq : k=6 := by omega
      subst k
      exact old (.q (-1)) (by unfold Inside; decide)
  · intro k hk hi
    by_cases low : k<6
    · rw [r,if_pos low]
      exact old (.r (7-(k:ℤ))) (by change (1:ℤ) ≤ 7-(k:ℤ) ∧ 7-(k:ℤ) ≤ 6; omega)
    · have eq : k=6 := by omega
      subst k
      exact old (.r 1) (by unfold Inside; decide)

theorem through_arc (F : Cubic) (old : ∀ l, Inside (-2) 2 6 l → On F (pt G B 0 l)) :
    Prefix On F (p (pt G B)) (q (pt G B)) (r (pt G B)) (6+N) := by
  apply through complete N (base G B F old)
  intro m hm htop
  let n := m-6
  have hn : n<N := by dsimp [n]; omega
  have eq : m=n+6 := by dsimp [n]; omega
  rw [eq]
  exact ⟨_,arc_seam (pt G B) (link G B) n hn,hexes (G.grid (M.edgeWindow (B.dart (idx (n+1))) (B.good _)))⟩

end ArcRun
end

/- ArcCoverage -/
section
/- Transport every existing carrier and cover every vertex along the run. -/
namespace ArcRun
open TwoEdge GreenGrid GreenGrid.Incidence Green69Frontier Third
variable {D V : Type*} {M : Ribbon D V} {A : Set Point} {N : Nat}
variable (G : Realization M A) (B : Arc M N)

def previous : Label → Label
  | .p i => .p i
  | .q j => .q (j+1)
  | .r k => .r (k-1)

theorem overlap_witness {l : Label} (inside : Inside (-2) 2 6 l)
    (hq : l ≠ .q (-1)) (hr : l ≠ .r 1) :
    ∃ x y : Site, ∃ a : Fin 3, InRight x ∧ InLeft y ∧ asRight x = asLeft y ∧
      nameAt x a = previous l ∧ nameAt y a = l := by
  cases l with
  | p z =>
    obtain ⟨lo,hi⟩ := inside
    change (-2:ℤ) ≤ z at lo
    change z ≤ (2:ℤ) at hi
    interval_cases z
    · exact ⟨0,1,0,by decide⟩
    · exact ⟨4,5,0,by decide⟩
    · exact ⟨9,10,0,by decide⟩
    · exact ⟨15,16,0,by decide⟩
    · exact ⟨20,21,0,by decide⟩
  | q z =>
    obtain ⟨lo,hi⟩ := inside
    change (-6:ℤ) ≤ z at lo
    change z ≤ (-1:ℤ) at hi
    interval_cases z
    · exact ⟨13,14,1,by decide⟩
    · exact ⟨7,8,1,by decide⟩
    · exact ⟨2,3,1,by decide⟩
    · exact ⟨1,2,1,by decide⟩
    · exact ⟨0,1,1,by decide⟩
    · exact False.elim (hq rfl)
  | r z =>
    obtain ⟨lo,hi⟩ := inside
    change (1:ℤ) ≤ z at lo
    change z ≤ (6:ℤ) at hi
    interval_cases z
    · exact False.elim (hr rfl)
    · exact ⟨9,10,2,by decide⟩
    · exact ⟨4,5,2,by decide⟩
    · exact ⟨0,1,2,by decide⟩
    · exact ⟨1,2,2,by decide⟩
    · exact ⟨2,3,2,by decide⟩

theorem overlap (n : Nat) (hn : n<N) {l : Label} (hi : Inside (-2) 2 6 l)
    (hq : l ≠ .q (-1)) (hr : l ≠ .r 1) :
    pt G B n (previous l) = pt G B (n+1) l := by
  obtain ⟨x,y,a,hx,hy,coord,h₁,h₂⟩ := overlap_witness hi hq hr
  have turn : B.dart (idx (n+1)) = M.turn^[3] (M.flip (B.dart (idx n))) := by
    simpa [idx,Nat.min_eq_left (show n+1 ≤ N by omega),Nat.min_eq_left hn.le] using B.straight n hn
  rw [← h₁,← h₂]
  exact match_at G _ _ (B.good _) (B.good _) turn x y a hx hy coord

theorem previous_inside {l : Label} (hi : Inside (-2) 2 6 l)
    (hq : l ≠ .q (-1)) (hr : l ≠ .r 1) : Inside (-2) 2 6 (previous l) := by
  cases l with
  | p i => exact hi
  | q j =>
    have ne : j ≠ -1 := fun e => hq (congrArg Label.q e)
    change -6 ≤ j ∧ j ≤ -1 at hi
    change -6 ≤ j+1 ∧ j+1 ≤ -1
    omega
  | r k =>
    have ne : k ≠ 1 := fun e => hr (congrArg Label.r e)
    change 1 ≤ k ∧ k ≤ 6 at hi
    change 1 ≤ k-1 ∧ k-1 ≤ 6
    omega

theorem all_windows (F : Cubic) (old : ∀ l, Inside (-2) 2 6 l → On F (pt G B 0 l))
    (n : Nat) (hn : n≤N) : ∀ l, Inside (-2) 2 6 l → On F (pt G B n l) := by
  have pref := through_arc G B F old
  induction n with
  | zero => exact old
  | succ n ih =>
    intro l hl
    by_cases hq : l = .q (-1)
    · subst l; rw [freshQ (pt G B)]; exact pref.qOn _ (by omega) (by omega)
    by_cases hr : l = .r 1
    · subst l; rw [freshR (pt G B)]; exact pref.rOn _ (by omega) (by omega)
    rw [← overlap G B n (by omega) hl hq hr]
    exact ih (by omega) _ (previous_inside hl hq hr)

theorem incident_marks (F : Cubic) (old : ∀ l, Inside (-2) 2 6 l → On F (pt G B 0 l))
    (n : Nat) (hn : n≤N) (x : Site) (v : Point) (hv : v ∈ A)
    (hit : (G.vertex (M.edgeWindow (B.dart (idx n)) (B.good _)) x).contains v) : On F v := by
  obtain ⟨a,rfl⟩ := G.exhausts _ x v hv hit
  exact all_windows G B F old n hn _ (inside_site x a)

end ArcRun
end

/- ArcEndpoints -/
section
/- Segment coverage with endpoints stated in terms of the input darts. -/
namespace ArcRun
open TwoEdge GreenGrid GreenGrid.Incidence Green69Frontier Third
variable {D V : Type*} {M : Ribbon D V} {A : Set Point} {N : Nat}

theorem ends (G : Realization M A) (B : Arc M N) (F : Cubic)
    (old : ∀ l, Inside (-2) 2 6 l → On F (pt G B 0 l)) (i : Fin (N+1))
    (v : Point) (hv : v∈A)
    (hit : (G.form (M.tail (B.dart i))).contains v ∨
      (G.form (M.tail (M.flip (B.dart i)))).contains v) : On F v := by
  have bound : i.val ≤ N := by omega
  have index : idx i.val = i := Fin.ext (min_eq_left bound)
  let W := M.edgeWindow (B.dart i) (B.good i)
  have good := (B.good i).1 (B.dart i) 0 (by decide) .here
  have ray : M.ray (W.frame 12) 4 = B.dart i := M.first_dart _ good
  have start : M.tail (W.frame 12) = M.tail (B.dart i) :=
    (M.tail_turns _ 4).symm.trans (congrArg M.tail ray)
  have finish : M.tail (W.frame 11) = M.tail (M.flip (B.dart i)) :=
    (W.across (show Adj 12 4 11 by decide)).symm.trans (congrArg (M.tail ∘ M.flip) ray)
  have run := incident_marks G B F old i.val bound
  rw [index] at run
  rcases hit with h|h
  · exact run 12 v hv (by change (G.form (M.tail (W.frame 12))).contains v; rwa [start])
  · exact run 11 v hv (by change (G.form (M.tail (W.frame 11))).contains v; rwa [finish])

theorem arc_cubic (G : Realization M A) (B : Arc M N) :
    ∃ F : Cubic, F.val ≠ 0 ∧ ∀ i : Fin (N+1), ∀ v ∈ A,
      ((G.form (M.tail (B.dart i))).contains v ∨
       (G.form (M.tail (M.flip (B.dart i)))).contains v) → On F v := by
  obtain ⟨f,hf,hdeg,hold⟩ := cubic_of_grid (lo := -2) (hi := 2) (m := 6)
    (by decide) (by decide) (by decide) _ (G.grid (M.edgeWindow (B.dart (idx 0)) (B.good _)))
  exact ⟨⟨f,hdeg⟩,hf,ends G B ⟨f,hdeg⟩ hold⟩

end ArcRun
end

/- CarrierCycle -/
section
/- An oriented lift of one indexed projective carrier and the singleton polynomial. -/
namespace CarrierCover
open TwoEdge Third GreenGrid.Incidence MvPolynomial
variable {D V : Type*} {M : Ribbon D V} {A : Set Point} {m : Nat} [NeZero m]

/-- The enumeration records only edge and projection data. A lift may switch
sheets after one turn around the projective carrier. -/
structure Cycle (G : Realization M A) (m : Nat) [NeZero m] where
  dart : Nat → D
  same_carrier (n : Nat) : G.carrier (dart n) = G.carrier (dart 0)
  next (n : Nat) : dart (n+1) = M.oppositeGerm (M.flip (dart n))
  projection (n : Nat) : (G.form (M.tail (dart n))).proportional
    (G.form (M.tail (dart ((n : ZMod m).val))))
  good_period (n : Nat) : M.ReallyGood (dart n) ↔ M.ReallyGood (dart ((n : ZMod m).val))
  slot (i : ZMod m) : G.slot (G.carrier (dart 0)) (M.tail (dart i.val)) = i.val
  size_eq : G.cycleSize (G.carrier (dart 0)) = m

namespace Cycle
variable {G : Realization M A} (C : Cycle G m)
def Hit (i : ZMod m) (p : Point) := (G.form (M.tail (C.dart i.val))).contains p

theorem lift_hit (n : Nat) (p : Point) (h : C.Hit n p) :
    (G.form (M.tail (C.dart n))).contains p := by
  obtain ⟨k,hk,ha,hb,hc⟩ := C.projection n
  unfold Hit Form.contains at h
  rw [ha,hb,hc] at h
  unfold Form.contains
  apply mul_left_cancel₀ hk
  linear_combination h

theorem finish (n : Nat) : M.tail (C.dart (n+1)) = M.tail (M.flip (C.dart n)) := by
  rw [C.next]; exact M.tail_turns _ _

theorem straight (n : Nat) (h : M.ReallyGood (C.dart n)) :
    C.dart (n+1) = M.turn^[3] (M.flip (C.dart n)) := by
  rw [C.next,Ribbon.oppositeGerm,(h.1 _ 0 (by decide) .here).finish]

noncomputable def separators : Finset (ZMod m) := by
  classical exact Finset.univ.filter (fun i => ¬ M.ReallyGood (C.dart i.val))

theorem separator_iff (i : ZMod m) : i ∈ C.separators ↔ ¬ M.ReallyGood (C.dart i.val) := by
  classical simp [separators]

noncomputable def cuts : Finset (ZMod m) := if C.separators = ∅ then {0} else C.separators

theorem nonempty : C.cuts.Nonempty := by
  unfold cuts; split
  · exact Finset.singleton_nonempty _
  · exact Finset.nonempty_iff_ne_empty.mpr ‹_›

theorem count : C.cuts.card = max 1 C.separators.card := by
  unfold cuts; split
  · simp_all
  · exact (max_eq_right (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ‹_›))).symm

theorem lift_good (n : Nat) (h : (n : ZMod m) ∉ C.cuts) : M.ReallyGood (C.dart n) := by
  apply (C.good_period n).mpr
  by_contra bad
  have mem := (C.separator_iff _).mpr bad
  unfold cuts at h
  split at h <;> simp_all

end Cycle
variable {G : Realization M A}
noncomputable def linear (L : Form) : Poly :=
  C L.a * X 0 + C L.b * X 1 + C (-L.c)

theorem linear_degree (L : Form) : (linear L).totalDegree ≤ 3 := by
  apply (totalDegree_add _ _).trans
  apply max_le
  · apply (totalDegree_add _ _).trans
    apply max_le <;> apply (totalDegree_mul _ _).trans <;> simp [totalDegree_C,totalDegree_X]
  · simp [totalDegree_C]

theorem singleton (d : D) :
    ∃ F : Cubic, F.val ≠ 0 ∧ ∀ p : Point, (G.form (M.tail d)).contains p → On F p := by
  let L := G.form (M.tail d)
  refine ⟨⟨linear L,linear_degree L⟩,?_,?_⟩
  · change linear L ≠ 0
    intro hz
    have ev (p : Point) := congrArg (eval p) hz
    have h0 := ev ![0,0]
    have hx := ev ![1,0]
    have hy := ev ![0,1]
    simp [linear] at h0 hx hy
    rcases G.nonzero d with h|h|h
    · exact h (show L.a=0 by linarith)
    · exact h (show L.b=0 by linarith)
    · exact h h0
  · intro p hp
    change eval p (linear L) = 0
    change L.a*p 0 + L.b*p 1 = L.c at hp
    simp [linear,hp]

end CarrierCover
end

/- LinearRunCover -/
section
/- Cover one finite traversal by at most one more cubic than there are separating darts. -/
namespace LinearRunCover
open TwoEdge Third GreenGrid.Incidence ArcRun Finset Classical
noncomputable section
variable {D V : Type*} {M : Ribbon D V} {A : Set Point} (G : Realization M A)
def cuts (d : ℕ → D) (m : ℕ) := (range m).filter (fun i => ¬ M.ReallyGood (d i))
def coversAt (d : D) (F : Cubic) :=
  ∀ p∈A, (G.form (M.tail d)).contains p → On F p

theorem cleanInterval (d : ℕ → D) (next : ∀ i, d (i+1)=M.oppositeGerm (M.flip (d i)))
    (j : ℕ) (good : ∀ i < j,M.ReallyGood (d i)) :
    ∃ F : Cubic,F.val≠0 ∧ ∀ i≤j,coversAt G (d i) F := by
  cases j with
  | zero =>
    obtain ⟨F,nz,on⟩ := CarrierCover.singleton (G:=G) (d 0)
    exact ⟨F,nz,fun i hi p _ hit => on p (by simpa [Nat.eq_zero_of_le_zero hi] using hit)⟩
  | succ j =>
    let B : Arc M j := {
      dart := fun i => d i.val
      good := fun i => good _ i.isLt
      straight := fun i hi => by
        change d (i+1)=_
        rw [next,Ribbon.oppositeGerm,((good i (by omega)).1 _ 0 (by decide) .here).finish]
        }
    obtain ⟨F,nz,on⟩ := arc_cubic G B
    refine ⟨F,nz,?_⟩
    intro i hi p hp hit
    by_cases lt : i < j+1
    · exact on ⟨i,lt⟩ p hp (Or.inl hit)
    · have ei : i=j+1 := by omega
      subst i
      rw [next,Ribbon.oppositeGerm,M.tail_turns] at hit
      exact on ⟨j,by omega⟩ p hp (Or.inr hit)

theorem cover (m : ℕ) (d : ℕ → D) (next : ∀ i,d (i+1)=M.oppositeGerm (M.flip (d i))) :
    ∃ C : Finset Cubic, C.card ≤ (cuts (M:=M) d m).card+1 ∧ (∀ F∈C,F.val≠0) ∧
      ∀ i < m,∃ F∈C,coversAt G (d i) F := by
  classical
  induction m using Nat.strong_induction_on generalizing d with
  | h m ih =>
    let B := cuts (M:=M) d m
    by_cases non : B.Nonempty
    · let j := B.min' non
      have jb : j∈B := min'_mem _ non
      have jm : j < m := mem_range.mp (mem_filter.mp jb).1
      have ok (i : ℕ) (lt : i < j) : M.ReallyGood (d i) := by
        by_contra bad
        have mem : i∈B := mem_filter.mpr ⟨mem_range.mpr (by omega),bad⟩
        exact lt.not_ge (min'_le _ _ mem)
      obtain ⟨F,nz,on⟩ := cleanInterval G d next j ok
      let tail (i : ℕ) := d (j+1+i)
      let len := m-(j+1)
      have shorter : len < m := by dsimp [len]; omega
      obtain ⟨C,bound,all,hit⟩ := ih len shorter tail (fun i => next (j+1+i))
      have shifted : ((cuts (M:=M) tail len).image (fun i => j+1+i)) ⊆ B.erase j := by
        intro u hu
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
        obtain ⟨il,bad⟩ := mem_filter.mp hi
        have im := mem_range.mp il
        exact mem_erase.mpr ⟨by omega,mem_filter.mpr ⟨mem_range.mpr (by dsimp [len] at im; omega),bad⟩⟩
      have sz := card_le_card shifted
      rw [card_image_of_injective _ (fun _ _ => Nat.add_left_cancel),card_erase_of_mem jb] at sz
      have pos := card_pos.mpr non
      refine ⟨insert F C,?_,?_,?_⟩
      · have hc := card_insert_le F C
        change _ ≤ B.card+1
        omega
      · intro P hP; rcases mem_insert.mp hP with rfl|hP; exact nz; exact all _ hP
      · intro i small
        by_cases first : i≤j
        · exact ⟨F,mem_insert_self ..,on i first⟩
        · obtain ⟨P,hP,done⟩ := hit (i-(j+1)) (by dsimp [len]; omega)
          exact ⟨P,mem_insert_of_mem hP,by simpa only [tail,show j+1+(i-(j+1))=i by omega] using done⟩
    · have ok (i : ℕ) (lt : i < m) : M.ReallyGood (d i) := by
        by_contra bad
        exact non ⟨i,mem_filter.mpr ⟨mem_range.mpr lt,bad⟩⟩
      obtain ⟨F,nz,on⟩ := cleanInterval G d next m ok
      exact ⟨{F},by simp,by simpa using nz,fun i hi => ⟨F,mem_singleton_self _,on i hi.le⟩⟩

end
end LinearRunCover
end

/- FewOrdinaryCapture -/
section
/- Cubic capture under the original Green 69 R4.H3 hypotheses.
The threshold is 2k and the reciprocal density is 1 + factor(k) · ⌈K⌉. -/
namespace SphereSplit.Capture
open ChamberSlice SignedDarts DualReal Third GreenGrid.Incidence Finset Classical
noncomputable section

theorem original_cover {X : Finset Pt} {k : ℕ} (hk : 3≤k) (large : 2*k≤X.card)
    (cap : Green69.AtMostOnLine k X) (B : ℕ) (few : (Green69Cover.ordinary X).card ≤ B*X.card) :
    ∃ C : Finset Cubic, C.card ≤ factor k*B+1 ∧ (∀ F∈C,F.val≠0) ∧
      ∀ p∈X, ∃ F∈C, On F (coords p) := by
  classical
  let S := normals X
  let A : Arrangement S := arrangementFrom hk large cap
  let K := (field_exists A.simple).some
  let G := from_original hk large cap
  have sz : S.card=X.card := by
    change ((marksOf X).image dual).card=X.card
    rw [card_image_of_injective _ dual_inj,count_marks]
  have non : S.Nonempty := card_pos.mp (by omega)
  have total : (broken K A).card ≤ S.card*(factor k*B) := calc
    _ ≤ factor k*(Green69Cover.ordinary X).card := original_budget cap A K
    _ ≤ factor k*(B*X.card) := Nat.mul_le_mul_left _ few
    _ = _ := by rw [sz]; ring
  obtain ⟨f,hf,small⟩ := exists_card_fiber_le_of_card_le_mul (f:=fun d => (carrierN K A d).val) non total
  obtain ⟨p,pP,fp⟩ := mem_image.mp hf
  let T := ((atlas_family (marksOf X) A).some ⟨p,pP⟩)
  obtain ⟨sweep⟩ := sweep_exists K A T (mem_image_of_mem dual pP) (actual_three large cap ⟨p,pP⟩ T)
  let m := size T
  let cuts := LinearRunCover.cuts (M:=M K A) sweep.dart m
  have cutBound : cuts.card≤factor k*B := by
    have sub : cuts.image sweep.dart ⊆ (broken K A).filter (fun d => (carrierN K A d).val=f) := by
      intro d hd
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩,
        (congrArg Subtype.val (sweep.owner i)).trans fp⟩
    have inj : Set.InjOn sweep.dart (↑cuts : Set ℕ) := sweep.separate.mono (filter_subset _ _)
    exact (card_image_of_injOn inj) ▸ (card_le_card sub).trans small
  obtain ⟨C,bound,nz,cover⟩ := LinearRunCover.cover G m sweep.dart sweep.next
  refine ⟨C,bound.trans (Nat.add_le_add_right cutBound 1),nz,?_⟩
  intro x hx
  have xp := mem_image_of_mem coords hx
  obtain ⟨i,im,hit⟩ := sweep.hits (dual (coords x)) (mem_image_of_mem dual xp)
  obtain ⟨F,hF,on⟩ := cover i im
  exact ⟨F,hF,on (coords x) xp ((contains_iff ..).mpr hit)⟩

theorem capture_fraction {X : Finset Pt} {k : ℕ} (hk : 3≤k) (large : 2*k≤X.card)
    (cap : Green69.AtMostOnLine k X) (B : ℕ) (few : (Green69Cover.ordinary X).card ≤ B*X.card) :
    ∃ Y ⊆ X, (1/((factor k*B+1:ℕ):ℝ))*(X.card:ℝ) ≤ Y.card ∧ Green69.OnCubic Y := by
  classical
  obtain ⟨C,bound,nz,hit⟩ := original_cover hk large cap B few
  let part (F : Cubic) := X.filter (fun p => On F (coords p))
  let pieces := C.image part
  apply Green69Cover.capture X (card_pos.mp (by omega)) pieces _ (by positivity)
  · exact_mod_cast (card_image_le.trans bound : pieces.card ≤ factor k*B+1)
  · intro Y hY
    obtain ⟨F,hF,rfl⟩ := mem_image.mp hY
    exact ⟨filter_subset _ _,F.val,nz F hF,F.property,fun x hx => (mem_filter.mp hx).2⟩
  · intro x hx
    obtain ⟨F,hF,hxF⟩ := hit x hx
    exact mem_biUnion.mpr ⟨part F,mem_image_of_mem _ hF,mem_filter.mpr ⟨hx,hxF⟩⟩

/-- The registered few-ordinary-lines branch, with no auxiliary geometric or counting premises. -/
theorem green69_R4_H3 : OMA.R_Green69_green_69_R4.H3 := by
  intro k hk K _hK
  let B := ⌈K⌉₊
  refine ⟨1/((factor k*B+1:ℕ):ℝ),by positivity,2*k,?_⟩
  intro X large cap
  dsimp only
  intro few
  change ((Green69Cover.ordinary X).card:ℝ) ≤ K*X.card at few
  apply capture_fraction hk large cap B
  exact_mod_cast few.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil K) (Nat.cast_nonneg X.card))

end
end SphereSplit.Capture
end

/- Green69FewOrdinary -/
section
/- Proof of hypothesis H3 of the Green 69 R4 reduction. -/
theorem OMA.solution : OMA.R_Green69_green_69_R4.H3 :=
  SphereSplit.Capture.green69_R4_H3
end
