import OMAStatements.S_mo_495605
import Mathlib


/- Source module DiskNorm -/
section
namespace OMA.S_mo_495605

def diskNormSq (z : ℝ × ℝ) : ℝ := z.1 ^ 2 + z.2 ^ 2
abbrev DiskMinus (w : ℝ × ℝ) := {z : ℝ × ℝ // diskNormSq z ≤ 1 ∧ z ≠ w}
abbrev UpperHalfPlane := {z : ℝ × ℝ // 0 ≤ z.2}

end OMA.S_mo_495605
end

/- Source module DiskChart -/
section
namespace OMA.S_mo_495605

private def north : ℝ × ℝ := (0,1)
private def turn (w z : ℝ × ℝ) : ℝ × ℝ := (w.2*z.1-w.1*z.2,w.1*z.1+w.2*z.2)
private def unturn (w z : ℝ × ℝ) : ℝ × ℝ := (w.2*z.1+w.1*z.2,-w.1*z.1+w.2*z.2)

private theorem turn_norm {w : ℝ × ℝ} (hw : diskNormSq w = 1) (z : ℝ × ℝ) :
    diskNormSq (turn w z) = diskNormSq z := by
  calc
    _ = diskNormSq w * diskNormSq z := by dsimp [diskNormSq,turn]; ring
    _ = _ := by rw [hw,one_mul]

private theorem unturn_norm {w : ℝ × ℝ} (hw : diskNormSq w = 1) (z : ℝ × ℝ) :
    diskNormSq (unturn w z) = diskNormSq z := by
  calc
    _ = diskNormSq w * diskNormSq z := by dsimp [diskNormSq,unturn]; ring
    _ = _ := by rw [hw,one_mul]

private theorem unturn_turn {w : ℝ × ℝ} (hw : diskNormSq w = 1) (z : ℝ × ℝ) :
    unturn w (turn w z) = z := by
  apply Prod.ext <;> dsimp [turn,unturn] <;> dsimp [diskNormSq] at hw
  · linear_combination z.1 * hw
  · linear_combination z.2 * hw

private theorem turn_unturn {w : ℝ × ℝ} (hw : diskNormSq w = 1) (z : ℝ × ℝ) :
    turn w (unturn w z) = z := by
  apply Prod.ext <;> dsimp [turn,unturn] <;> dsimp [diskNormSq] at hw
  · linear_combination z.1 * hw
  · linear_combination z.2 * hw

private theorem unturn_north (w : ℝ × ℝ) : unturn w north = w := by ext <;> simp [north,unturn]
private theorem turn_ne {w z : ℝ × ℝ} (hw : diskNormSq w = 1) (hz : z ≠ w) : turn w z ≠ north :=
  fun he => hz (by simpa only [unturn_turn hw,unturn_north] using congrArg (unturn w) he)

private def diskDen (z : ℝ × ℝ) : ℝ := z.1^2+(1-z.2)^2
private def upperDen (z : ℝ × ℝ) : ℝ := z.1^2+(1+z.2)^2
private noncomputable def toUpper (z : ℝ × ℝ) : ℝ × ℝ :=
  (2*z.1/diskDen z,(1-diskNormSq z)/diskDen z)
private noncomputable def fromUpper (z : ℝ × ℝ) : ℝ × ℝ :=
  (2*z.1/upperDen z,1-2*(1+z.2)/upperDen z)

private theorem diskDen_pos {z : ℝ × ℝ} (hz : z ≠ north) : 0 < diskDen z := by
  dsimp [diskDen]
  by_contra! h
  apply hz
  apply Prod.ext <;> dsimp [north] <;> nlinarith [sq_nonneg z.1,sq_nonneg (1-z.2)]

private theorem upperDen_pos {z : ℝ × ℝ} (hz : 0 ≤ z.2) : 0 < upperDen z := by
  dsimp [upperDen]; positivity

private theorem denom_to {z : ℝ × ℝ} (hn : diskDen z ≠ 0) :
    upperDen (toUpper z) = 4/diskDen z := by
  dsimp only [upperDen,toUpper,diskNormSq,diskDen] at *
  field_simp; ring

private theorem denom_from {z : ℝ × ℝ} (hn : upperDen z ≠ 0) :
    diskDen (fromUpper z) = 4/upperDen z := by
  dsimp only [upperDen,fromUpper,diskDen] at *
  field_simp; ring

private theorem from_norm {z : ℝ × ℝ} (hn : upperDen z ≠ 0) :
    1-diskNormSq (fromUpper z) = 4*z.2/upperDen z := by
  dsimp only [diskNormSq,fromUpper,upperDen] at *
  field_simp; ring

private theorem from_to {z : ℝ × ℝ} (hn : diskDen z ≠ 0) : fromUpper (toUpper z) = z := by
  apply Prod.ext
  · change 2*(2*z.1/diskDen z)/upperDen (toUpper z) = z.1
    rw [denom_to hn]; field_simp; ring
  · change 1-2*(1+(1-diskNormSq z)/diskDen z)/upperDen (toUpper z) = z.2
    rw [denom_to hn]; field_simp; dsimp [diskNormSq,diskDen]; ring

private theorem to_from {z : ℝ × ℝ} (hn : upperDen z ≠ 0) : toUpper (fromUpper z) = z := by
  apply Prod.ext
  · change 2*(2*z.1/upperDen z)/diskDen (fromUpper z) = z.1
    rw [denom_from hn]; field_simp; ring
  · change (1-diskNormSq (fromUpper z))/diskDen (fromUpper z) = z.2
    rw [from_norm hn,denom_from hn]; field_simp

private noncomputable def diskTo (w : ℝ × ℝ) (hw : diskNormSq w = 1) (z : DiskMinus w) : UpperHalfPlane :=
  ⟨toUpper (turn w z.val),div_nonneg (sub_nonneg.mpr ((turn_norm hw z.val).trans_le z.property.1))
    (diskDen_pos (turn_ne hw z.property.2)).le⟩

private noncomputable def diskFrom (w : ℝ × ℝ) (hw : diskNormSq w = 1) (z : UpperHalfPlane) : DiskMinus w := by
  let v := fromUpper z.val
  have hn := upperDen_pos z.property
  have hnorm : diskNormSq v ≤ 1 := by
    have h := from_norm hn.ne'
    have h' : 0 ≤ 4*z.val.2/upperDen z.val := by positivity [z.property]
    dsimp [v]; linarith
  have hnorth : v ≠ north := by
    intro he
    have h := congrArg Prod.snd he
    change 1-2*(1+z.val.2)/upperDen z.val = 1 at h
    have : 0 < 2*(1+z.val.2)/upperDen z.val := by positivity [z.property]
    linarith
  refine ⟨unturn w v,(unturn_norm hw v).trans_le hnorm,?_⟩
  intro he
  apply hnorth
  calc
    v = turn w (unturn w v) := (turn_unturn hw _).symm
    _ = turn w (unturn w north) := by rw [he,unturn_north]
    _ = north := turn_unturn hw _

noncomputable def diskChart (w : ℝ × ℝ) (hw : diskNormSq w = 1) : DiskMinus w ≃ₜ UpperHalfPlane where
  toFun := diskTo w hw
  invFun := diskFrom w hw
  left_inv z := by
    apply Subtype.ext
    change unturn w (fromUpper (toUpper (turn w z.val))) = z.val
    rw [from_to (diskDen_pos (turn_ne hw z.property.2)).ne',unturn_turn hw]
  right_inv z := by
    apply Subtype.ext
    change toUpper (turn w (unturn w (fromUpper z.val))) = z.val
    rw [turn_unturn hw,to_from (upperDen_pos z.property).ne']
  continuous_toFun := by
    apply Continuous.subtype_mk
    change Continuous (fun z : DiskMinus w => toUpper (turn w z.val))
    have hn (z : DiskMinus w) : diskDen (turn w z.val) ≠ 0 := (diskDen_pos (turn_ne hw z.property.2)).ne'
    have d : Continuous (fun z : DiskMinus w => diskDen (turn w z.val)) := by unfold diskDen turn; fun_prop
    have x : Continuous (fun z : DiskMinus w => 2*(turn w z.val).1) := by unfold turn; fun_prop
    have y : Continuous (fun z : DiskMinus w => 1-diskNormSq (turn w z.val)) := by unfold diskNormSq turn; fun_prop
    exact (x.div d hn).prodMk (y.div d hn)
  continuous_invFun := by
    apply Continuous.subtype_mk
    change Continuous (fun z : UpperHalfPlane => unturn w (fromUpper z.val))
    have hn (z : UpperHalfPlane) : upperDen z.val ≠ 0 := (upperDen_pos z.property).ne'
    have d : Continuous (fun z : UpperHalfPlane => upperDen z.val) := by unfold upperDen; fun_prop
    have x : Continuous (fun z : UpperHalfPlane => 2*z.val.1) := by fun_prop
    have y : Continuous (fun z : UpperHalfPlane => 2*(1+z.val.2)) := by fun_prop
    have back : Continuous (fun z : UpperHalfPlane => fromUpper z.val) :=
      (x.div d hn).prodMk (continuous_const.sub (y.div d hn))
    have rotation : Continuous (unturn w) := by unfold unturn; fun_prop
    exact rotation.comp back

theorem diskChart_height_zero_iff (w : ℝ × ℝ) (hw : diskNormSq w = 1) (z : DiskMinus w) :
    (diskChart w hw z).val.2 = 0 ↔ diskNormSq z.val = 1 := by
  change (1-diskNormSq (turn w z.val))/diskDen (turn w z.val) = 0 ↔ _
  rw [turn_norm hw]
  constructor
  · intro h
    have e := (div_eq_zero_iff.mp h).resolve_right (diskDen_pos (turn_ne hw z.property.2)).ne'
    linarith
  · intro h; rw [h,sub_self,zero_div]

theorem diskChart_height_pos_iff (w : ℝ × ℝ) (hw : diskNormSq w = 1) (z : DiskMinus w) :
    0 < (diskChart w hw z).val.2 ↔ diskNormSq z.val < 1 := by
  change 0 < (1-diskNormSq (turn w z.val))/diskDen (turn w z.val) ↔ _
  rw [turn_norm hw,div_pos_iff_of_pos_right (diskDen_pos (turn_ne hw z.property.2)),sub_pos]

theorem diskChart_axis_onto (w : ℝ × ℝ) (hw : diskNormSq w = 1) (x : ℝ) :
    ∃ z : DiskMinus w, diskNormSq z.val = 1 ∧ (diskChart w hw z).val = (x,0) := by
  let y : UpperHalfPlane := ⟨(x,0),le_rfl⟩
  obtain ⟨z,hz⟩ := (diskChart w hw).surjective y
  refine ⟨z,(diskChart_height_zero_iff w hw z).mp ?_,?_⟩ <;> rw [hz]

end OMA.S_mo_495605
end

/- Source module ChartImage -/
section
open Set Topology
namespace OMA.S_mo_495605

def chartImage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (e : A ≃ₜ B) (K : Set X) : Set Y :=
  Subtype.val '' (e '' (Subtype.val ⁻¹' K))

theorem chartImage_sub {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (e : A ≃ₜ B) (K : Set X) : chartImage e K ⊆ B :=
  fun _ ⟨z,_,h⟩ => h ▸ z.property

theorem mem_chartImage_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (e : A ≃ₜ B) (K : Set X) (x : A) :
    (e x).val ∈ chartImage e K ↔ x.val ∈ K := by
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,h⟩
    exact e.injective (Subtype.ext h) ▸ hz
  · intro h
    exact ⟨e x,⟨x,h,rfl⟩,rfl⟩

theorem chartImage_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (e : A ≃ₜ B) {K : Set X} {L : Set Y} (sub : L ⊆ B)
    (eqn : ∀ x : A, x.val ∈ K ↔ (e x).val ∈ L) : chartImage e K=L := by
  ext y
  by_cases hy : y ∈ B
  · let z : B := ⟨y,hy⟩
    obtain ⟨x,hx⟩ := e.surjective z
    have hv := congrArg Subtype.val hx
    change (e x).val=y at hv
    rw [←hv,mem_chartImage_iff,eqn]
  · exact iff_of_false (fun h => hy (chartImage_sub e K h)) (fun h => hy (sub h))

theorem chartImage_preconnected_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (e : A ≃ₜ B) {K : Set X} (sub : K⊆A) :
    IsPreconnected (chartImage e K) ↔ IsPreconnected K := by
  rw [chartImage,IsInducing.subtypeVal.isPreconnected_image,e.isInducing.isPreconnected_image,
    ← IsInducing.subtypeVal.isPreconnected_image (s := (Subtype.val ⁻¹' K : Set A)),
    Subtype.image_preimage_coe,inter_eq_right.mpr sub]

theorem chartImage_compact_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (e : A ≃ₜ B) {K : Set X} (sub : K⊆A) :
    IsCompact (chartImage e K) ↔ IsCompact K := by
  rw [chartImage,← IsEmbedding.subtypeVal.isCompact_iff,← e.isEmbedding.isCompact_iff,
    IsEmbedding.subtypeVal.isCompact_iff (s := (Subtype.val ⁻¹' K : Set A)),
    Subtype.image_preimage_coe,inter_eq_right.mpr sub]

theorem mem_closure_chartImage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (e : A ≃ₜ B) {K : Set X} (cl : IsClosed K) (x : A) :
    (e x).val ∈ closure (chartImage e K) ↔ x.val ∈ K := by
  have c : IsClosed (e '' (Subtype.val ⁻¹' K : Set A)) := e.isClosedMap _ (cl.preimage continuous_subtype_val)
  have eqn := (IsInducing.subtypeVal.closure_eq_preimage_closure_image (e '' (Subtype.val ⁻¹' K : Set A))).symm.trans c.closure_eq
  change e x ∈ (Subtype.val ⁻¹' closure (chartImage e K) : Set B) ↔ _
  rw [show (Subtype.val ⁻¹' closure (chartImage e K) : Set B) = e '' (Subtype.val ⁻¹' K : Set A) from eqn,
    e.injective.mem_set_image]
  rfl

end OMA.S_mo_495605
end

/- Source module PlanarCrossing -/
section
open Set Topology
namespace OMA.S_mo_495605

abbrev PlanarMiranda := ∀ f g : C(unitInterval × unitInterval,ℝ),
    (∀ y : unitInterval, f (0,y) ≤ 0) → (∀ y : unitInterval, 0 ≤ f (1,y)) →
    (∀ x : unitInterval, g (x,0) ≤ 0) → (∀ x : unitInterval, 0 ≤ g (x,1)) →
    ∃ z, f z=0 ∧ g z=0

private theorem join_in_open {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    {K U : Set X} (hK : IsPreconnected K) (hU : IsOpen U) (sub : K ⊆ U) {x y : X}
    (hx : x ∈ K) (hy : y ∈ K) : JoinedIn U x y := by
  have h := hK.subset_connectedComponentIn hx sub
  exact ((hU.connectedComponentIn.isConnected_iff_isPathConnected.mp
    (isConnected_connectedComponentIn_iff.mpr (sub hx))).joinedIn _ (h hx) _ (h hy)).mono
      (connectedComponentIn_subset _ _)

theorem planar_path_cross (miranda : PlanarMiranda) {l r b t : ℝ × ℝ} (h : Path l r) (v : Path b t)
    (hx : ∀ z : unitInterval, l.1 ≤ (v z).1 ∧ (v z).1 ≤ r.1)
    (hy : ∀ z : unitInterval, b.2 ≤ (h z).2 ∧ (h z).2 ≤ t.2) :
    ∃ s u : unitInterval, h s=v u := by
  let f : C(unitInterval × unitInterval,ℝ) :=
    ⟨fun z => (h z.1).1-(v z.2).1, (h.continuous.fst.comp continuous_fst).sub
      (v.continuous.fst.comp continuous_snd)⟩
  let g : C(unitInterval × unitInterval,ℝ) :=
    ⟨fun z => (v z.2).2-(h z.1).2, (v.continuous.snd.comp continuous_snd).sub
      (h.continuous.snd.comp continuous_fst)⟩
  obtain ⟨z,hf,hg⟩ := miranda f g
    (fun y => by simpa [f] using sub_nonpos.mpr (hx y).1)
    (fun y => by simpa [f] using sub_nonneg.mpr (hx y).2)
    (fun x => by simpa [g] using sub_nonpos.mpr (hy x).1)
    (fun x => by simpa [g] using sub_nonneg.mpr (hy x).2)
  exact ⟨z.1,z.2,Prod.ext (sub_eq_zero.mp hf) (sub_eq_zero.mp hg).symm⟩

theorem planar_orthogonal_cross (miranda : PlanarMiranda) {A B : Set (ℝ × ℝ)} (ha : IsPreconnected A)
    (hb : IsPreconnected B) (hc : IsClosed B) {l r b t : ℝ × ℝ}
    (hl : l ∈ A) (hr : r ∈ A) (hbot : b ∈ B) (htop : t ∈ B)
    (hx : ∀ z ∈ B, l.1 < z.1 ∧ z.1 < r.1)
    (hy : ∀ z ∈ A, b.2 < z.2 ∧ z.2 < t.2) : (A ∩ B).Nonempty := by
  by_contra no
  let U := Bᶜ ∩ (Prod.snd ⁻¹' Ioo b.2 t.2)
  have hU : IsOpen U := hc.isOpen_compl.inter (isOpen_Ioo.preimage continuous_snd)
  obtain ⟨h,hh⟩ := join_in_open ha hU (fun z hz => ⟨fun h => no ⟨z,hz,h⟩,hy z hz⟩) hl hr
  let V := (range h)ᶜ ∩ (Prod.fst ⁻¹' Ioo l.1 r.1)
  have hV : IsOpen V := (isCompact_range h.continuous).isClosed.isOpen_compl.inter
    (isOpen_Ioo.preimage continuous_fst)
  obtain ⟨v,hv⟩ := join_in_open hb hV (fun z hz => ⟨fun ⟨s,he⟩ => (hh s).1 (he ▸ hz),hx z hz⟩)
    hbot htop
  obtain ⟨s,u,eq⟩ := planar_path_cross miranda h v (fun z => ⟨(hv z).2.1.le,(hv z).2.2.le⟩)
    (fun z => ⟨(hh z).2.1.le,(hh z).2.2.le⟩)
  exact (hv u).1 ⟨s,eq⟩

end OMA.S_mo_495605
end

/- Source module DiskSeparationCore -/
section
open Set Topology
namespace OMA.S_mo_495605

theorem disk_separation_at_boundary_gap_of_upper (separate : ∀ {K : Set (ℝ × ℝ)}, IsCompact K → IsPreconnected K →
      (∀ z ∈ K, 0≤z.2) → (¬IsPreconnected {s : ℝ | (s,0) ∈ K}) →
      ∀ w : ℝ × ℝ, 0<w.2 → ¬IsPreconnected ({z : ℝ × ℝ | 0<z.2} \ (K ∪ {w}))) {K : Set (ℝ × ℝ)}
    (hk : IsCompact K) (hc : IsPreconnected K) (sub : ∀ z ∈ K, diskNormSq z ≤ 1)
    (bad : ¬IsPreconnected (K ∩ {z | diskNormSq z=1}))
    (w : ℝ × ℝ) (hw : diskNormSq w=1) (nw : w ∉ K) :
    ¬ IsPreconnected ({z | diskNormSq z<1} \ (K ∪ {0})) := by
  let D : Set (ℝ × ℝ) := {z | diskNormSq z≤1 ∧ z≠w}
  let H : Set (ℝ × ℝ) := {z | 0≤z.2}
  let e : D ≃ₜ H := diskChart w hw
  let A := chartImage e K
  have hKD : K ⊆ D := fun x hx => ⟨sub x hx,fun eq => nw (eq ▸ hx)⟩
  have kap : IsCompact A := (chartImage_compact_iff e hKD).mpr hk
  have conn : IsPreconnected A := (chartImage_preconnected_iff e hKD).mpr hc
  have upper : ∀ z ∈ A, 0≤z.2 := fun _ hz => chartImage_sub e K hz
  have zero (x : D) : (e x).val.2=0 ↔ diskNormSq x.val=1 := diskChart_height_zero_iff w hw x
  have pos (x : D) : 0<(e x).val.2 ↔ diskNormSq x.val<1 := diskChart_height_pos_iff w hw x
  have caps : chartImage e (K ∩ {z | diskNormSq z=1}) = A ∩ {z | z.2=0} := by
    apply chartImage_eq e (fun _ h => chartImage_sub e K h.1)
    intro x
    change (x.val ∈ K ∧ diskNormSq x.val=1) ↔ ((e x).val∈A ∧ (e x).val.2=0)
    rw [zero,show ((e x).val∈A) ↔ x.val∈K from mem_chartImage_iff e K x]
  have bd : ¬IsPreconnected {s : ℝ | (s,0) ∈ A} := by
    intro h
    have pc := h.image (fun s : ℝ => (s,(0:ℝ))) (continuous_id.prodMk continuous_const).continuousOn
    have eqn : (fun s : ℝ => (s,0)) '' {s | (s,0) ∈ A} = A ∩ {z | z.2=0} := by
      ext z
      constructor
      · rintro ⟨s,hs,rfl⟩
        exact ⟨hs,rfl⟩
      · rintro ⟨hz,h0⟩
        have h : (z.1,0)=z := Prod.ext rfl h0.symm
        exact ⟨z.1,h ▸ hz,h⟩
    rw [eqn,←caps] at pc
    exact bad ((chartImage_preconnected_iff e (inter_subset_left.trans hKD)).mp pc)
  have n0 : diskNormSq (0 : ℝ × ℝ)=0 := by norm_num [diskNormSq]
  have originNe : (0 : ℝ × ℝ) ≠ w := by
    intro he
    rw [←he,n0] at hw
    norm_num at hw
  let o : D := ⟨0,show diskNormSq (0:ℝ × ℝ) ≤ 1 ∧ (0:ℝ × ℝ) ≠ w from ⟨by rw [n0]; norm_num,originNe⟩⟩
  have opos : 0<(e o).val.2 := (pos o).mpr (by change diskNormSq 0<1; rw [n0]; norm_num)
  have oe (x : D) : (e x).val=(e o).val ↔ x.val=0 :=
    ⟨fun h => congrArg Subtype.val (e.injective (Subtype.ext h)),
      fun h => congrArg (fun z : D => (e z).val) (Subtype.ext h : x=o)⟩
  let V := {z | diskNormSq z<1} \ (K ∪ {0})
  have subV : V⊆D := fun z hz => ⟨hz.1.le,fun eq => by have := hz.1; change diskNormSq z<1 at this; rw [eq,hw] at this; exact this.false⟩
  have eqV : chartImage e V = {z | 0<z.2} \ (A ∪ {(e o).val}) := by
    apply chartImage_eq e (fun z h => show 0 ≤ z.2 from (show 0 < z.2 from h.1).le)
    intro x
    change (diskNormSq x.val<1 ∧ ¬(x.val∈K ∨ x.val=0)) ↔
      (0<(e x).val.2 ∧ ¬((e x).val∈A ∨ (e x).val=(e o).val))
    rw [pos,oe,show ((e x).val∈A) ↔ x.val∈K from mem_chartImage_iff e K x]
  intro h
  exact separate kap conn upper bd _ opos
    (eqV ▸ (chartImage_preconnected_iff e subV).mpr h)

end OMA.S_mo_495605
end

/- Source module HalfPlaneCrossing -/
section
open Set Topology
namespace OMA.S_mo_495605

theorem upper_halfplane_contact_crossing (miranda : PlanarMiranda) {K B : Set (ℝ × ℝ)} (hK : IsPreconnected K)
    (hB : IsCompact B) (cB : IsPreconnected B)
    (upperK : ∀ z ∈ K, 0 ≤ z.2) (upperB : ∀ z ∈ B, 0 ≤ z.2)
    {u q v : ℝ} (uq : u<q) (qv : q<v)
    (hu : (u,0) ∈ K) (hv : (v,0) ∈ K) (hq : (q,0) ∈ B)
    {t : ℝ × ℝ} (ht : t ∈ B) (above : ∀ z ∈ K, z.2<t.2) :
    (K ∩ B).Nonempty := by
  classical
  obtain ⟨l,_,hlo⟩ := hB.exists_isMinOn ⟨_,hq⟩ (f := Prod.fst) continuous_fst.continuousOn
  obtain ⟨r,_,hhi⟩ := hB.exists_isMaxOn ⟨_,hq⟩ (f := Prod.fst) continuous_fst.continuousOn
  let L := min l.1 u-1
  let R := max r.1 v+1
  have hlB (x : ℝ × ℝ) (hx : x ∈ B) : L < x.1 :=
    (sub_lt_self _ (by norm_num : (0:ℝ)<1)).trans_le ((min_le_left _ _).trans (hlo hx))
  have hrB (x : ℝ × ℝ) (hx : x ∈ B) : x.1 < R :=
    ((hhi hx).trans (le_max_left _ _)).trans_lt (lt_add_one _)
  let foot (w : ℝ) : Set (ℝ × ℝ) := {w} ×ˢ Icc (-1) 0
  let aL : Set (ℝ × ℝ) := Iic u ×ˢ {-1}
  let aR : Set (ℝ × ℝ) := Ici v ×ˢ {-1}
  let d : Set (ℝ × ℝ) := {q} ×ˢ Icc (-2) 0
  let A := (((K ∪ foot u) ∪ aL) ∪ foot v) ∪ aR
  have footcon (w) : IsPreconnected (foot w) := isPreconnected_singleton.prod isPreconnected_Icc
  have con1 : IsPreconnected (K ∪ foot u) := hK.union (u,0) hu ⟨rfl,by norm_num,le_rfl⟩ (footcon u)
  have con2 : IsPreconnected ((K ∪ foot u) ∪ aL) := con1.union (u,-1)
    (Or.inr ⟨rfl,le_rfl,by norm_num⟩) ⟨show u≤u from le_rfl,rfl⟩ (isPreconnected_Iic.prod isPreconnected_singleton)
  have con3 : IsPreconnected (((K ∪ foot u) ∪ aL) ∪ foot v) := con2.union (v,0)
    (Or.inl (Or.inl hv)) ⟨rfl,by norm_num,le_rfl⟩ (footcon v)
  have hA : IsPreconnected A := con3.union (v,-1) (Or.inr ⟨rfl,le_rfl,by norm_num⟩)
    ⟨show v≤v from le_rfl,rfl⟩ (isPreconnected_Ici.prod isPreconnected_singleton)
  have hBd : IsPreconnected (B ∪ d) := cB.union (q,0) hq ⟨rfl,by norm_num,le_rfl⟩
    (isPreconnected_singleton.prod isPreconnected_Icc)
  have clBd : IsClosed (B ∪ d) := hB.isClosed.union (isClosed_singleton.prod isClosed_Icc)
  have inL : (L,-1) ∈ A := Or.inl (Or.inl (Or.inr ⟨(sub_le_self _ (by norm_num : (0:ℝ)≤1)).trans (min_le_right _ _),rfl⟩))
  have inR : (R,-1) ∈ A := Or.inr ⟨(le_max_right r.1 v).trans (lt_add_one _).le,rfl⟩
  have top : 0<t.2 := above _ hu
  have hxb (z : ℝ × ℝ) (hz : z ∈ B ∪ d) : L < z.1 ∧ z.1 < R := by
    rcases hz with h|h
    · exact ⟨hlB z h,hrB z h⟩
    · have e : z.1=q := h.1
      rw [e]; exact ⟨hlB _ hq,hrB _ hq⟩
  have hya (z : ℝ × ℝ) (hz : z ∈ A) : -2 < z.2 ∧ z.2 < t.2 := by
    rcases hz with (((h|h)|h)|h)|h
    · exact ⟨by linarith [upperK z h],above z h⟩
    · exact ⟨by linarith [h.2.1],h.2.2.trans_lt top⟩
    · have e : z.2= -1 := h.2
      rw [e]; constructor <;> linarith
    · exact ⟨by linarith [h.2.1],h.2.2.trans_lt top⟩
    · have e : z.2= -1 := h.2
      rw [e]; constructor <;> linarith
  obtain ⟨z,hzA,hzB⟩ := planar_orthogonal_cross miranda hA hBd clBd inL inR
    (show (q,-2) ∈ B ∪ d from Or.inr ⟨rfl,le_rfl,by norm_num⟩) (Or.inl ht) hxb hya
  by_contra no
  have fB {w : ℝ} (wc : (w,0) ∈ K) (hf : z ∈ foot w) (zb : z ∈ B) : False := by
    have ez : z = (w,0) := Prod.ext hf.1 (le_antisymm hf.2.2 (upperB z zb))
    exact no ⟨z,ez ▸ wc,zb⟩
  rcases hzB with h|h
  · rcases hzA with (((k|k)|k)|k)|k
    · exact no ⟨z,k,h⟩
    · exact fB hu k h
    · have e : z.2= -1 := k.2
      linarith [upperB z h]
    · exact fB hv k h
    · have e : z.2= -1 := k.2
      linarith [upperB z h]
  · have ex : z.1=q := h.1
    rcases hzA with (((k|k)|k)|k)|k
    · have ez : z=(q,0) := Prod.ext ex (le_antisymm h.2.2 (upperK z k))
      exact no ⟨z,k,ez ▸ hq⟩
    · have e : z.1=u := k.1
      linarith
    · have e : z.1≤u := k.1
      linarith
    · have e : z.1=v := k.1
      linarith
    · have e : v≤z.1 := k.1
      linarith

end OMA.S_mo_495605
end

/- Source module HalfPlaneSeparation -/
section
open Set Topology Metric
namespace OMA.S_mo_495605

theorem upper_halfplane_separation (miranda : PlanarMiranda) {K : Set (ℝ × ℝ)}
    (hk : IsCompact K) (hc : IsPreconnected K) (upper : ∀ z ∈ K, 0≤z.2)
    (contacts : ¬IsPreconnected {s : ℝ | (s,0) ∈ K}) (w : ℝ × ℝ) (hw : 0<w.2) :
    ¬IsPreconnected ({z : ℝ × ℝ | 0<z.2} \ (K ∪ {w})) := by
  classical
  rw [isPreconnected_iff_ordConnected,ordConnected_iff] at contacts
  push Not at contacts
  obtain ⟨u,hu,v,hv,_,hgap⟩ := contacts
  obtain ⟨q,hiq,hq⟩ := Set.not_subset.mp hgap
  have uq : u<q := lt_of_le_of_ne hiq.1 (fun h => hq (h ▸ hu))
  have qv : q<v := lt_of_le_of_ne hiq.2 (fun h => hq (h.symm ▸ hv))
  have notin : (q,0) ∈ Kᶜ := hq
  obtain ⟨ε,he,hball⟩ := Metric.isOpen_iff.mp hk.isClosed.isOpen_compl (q,0) notin
  let d := min (ε/2) (w.2/2)
  have hd : 0<d := lt_min (by positivity) (by positivity)
  have de : d<ε := (min_le_left _ _).trans_lt (half_lt_self he)
  have dw : d<w.2 := (min_le_right _ _).trans_lt (half_lt_self hw)
  let V : Set (ℝ × ℝ) := {q} ×ˢ Icc 0 d
  have vK {z : ℝ × ℝ} (hz : z ∈ V) : z ∉ K := by
    apply hball
    change max (dist z.1 q) (dist z.2 0) < ε
    have ex : z.1=q := hz.1
    rw [ex,dist_self,Real.dist_eq,sub_zero,abs_of_nonneg hz.2.1]
    exact max_lt he (hz.2.2.trans_lt de)
  obtain ⟨t,_,hmax⟩ := hk.exists_isMaxOn ⟨_,hu⟩ (f := Prod.snd) continuous_snd.continuousOn
  let H := max t.2 w.2 + 1
  have hdH : w.2<H := (le_max_right _ _).trans_lt (lt_add_one _)
  have high (z : ℝ × ℝ) (hz : z ∈ K) : z.2<H := ((hmax hz).trans (le_max_left _ _)).trans_lt (lt_add_one _)
  let U := {z : ℝ × ℝ | 0<z.2} \ (K ∪ {w})
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_snd).sdiff (hk.isClosed.union isClosed_singleton)
  have lo : (q,d) ∈ U := ⟨hd,fun h => h.elim (vK (show (q,d) ∈ V from ⟨rfl,hd.le,le_rfl⟩))
    (fun h => dw.ne (congrArg Prod.snd h))⟩
  have hi : (q,H) ∈ U := ⟨hw.trans hdH,fun h => h.elim (fun k => (high (q,H) k).false)
    (fun h => hdH.ne' (congrArg Prod.snd h))⟩
  intro hpre
  obtain ⟨p,hp⟩ := (hU.isConnected_iff_isPathConnected.mp ⟨⟨_,lo⟩,hpre⟩).joinedIn _ lo _ hi
  let B := V ∪ range p
  have cB : IsCompact B := (isCompact_singleton.prod isCompact_Icc).union (isCompact_range p.continuous)
  have hB : IsPreconnected B := (isPreconnected_singleton.prod isPreconnected_Icc).union (q,d)
    ⟨rfl,hd.le,le_rfl⟩ ⟨0,p.source⟩ (isPreconnected_range p.continuous)
  have ub (z : ℝ × ℝ) (hz : z ∈ B) : 0≤z.2 := by
    rcases hz with h|⟨s,rfl⟩
    · exact h.2.1
    · exact (hp s).1.le
  obtain ⟨z,hz,hzb⟩ := upper_halfplane_contact_crossing miranda hc cB hB upper ub uq qv hu hv
    (show (q,0) ∈ B from Or.inl ⟨rfl,le_rfl,hd.le⟩)
    (show (q,H) ∈ B from Or.inr ⟨1,p.target⟩) high
  rcases hzb with h|⟨s,rfl⟩
  · exact vK h hz
  · exact (hp s).2 (Or.inl hz)

end OMA.S_mo_495605
end

/- Source module DiskSeparation -/
section
open Set Topology
namespace OMA.S_mo_495605

theorem disk_separation_at_boundary_gap (miranda : PlanarMiranda) {K : Set (ℝ × ℝ)}
    (hk : IsCompact K) (hc : IsPreconnected K) (sub : ∀ z ∈ K, diskNormSq z ≤ 1)
    (bad : ¬IsPreconnected (K ∩ {z | diskNormSq z=1}))
    (w : ℝ × ℝ) (hw : diskNormSq w=1) (nw : w ∉ K) :
    ¬ IsPreconnected ({z | diskNormSq z<1} \ (K ∪ {0})) :=
  disk_separation_at_boundary_gap_of_upper (fun {_} => upper_halfplane_separation miranda) hk hc sub bad w hw nw

end OMA.S_mo_495605
end

/- Source module SquareInversion -/
section
open Set
namespace OMA.S_mo_495605

private noncomputable def circularNorm (d : ℝ × ℝ) : ℝ := Real.sqrt (diskNormSq d)

private theorem sq_nonneg_disk (d : ℝ × ℝ) : 0 ≤ diskNormSq d := by
  unfold diskNormSq; positivity

private theorem circular_pos {d : ℝ × ℝ} (h : d ≠ 0) : 0 < circularNorm d := by
  apply Real.sqrt_pos.mpr
  by_contra! z
  have z1 := sq_nonneg d.1
  have z2 := sq_nonneg d.2
  dsimp [diskNormSq] at z
  apply h
  exact Prod.ext (by change d.1=0; nlinarith) (by change d.2=0; nlinarith)

private noncomputable def invertSquare (r : ℝ) (d : ℝ × ℝ) : ℝ × ℝ :=
  (r / (‖d‖ * circularNorm d)) • d

private theorem invertSquare_norm {r : ℝ} (hr : 0<r) {d : ℝ × ℝ} (hd : d≠0) :
    ‖invertSquare r d‖ = r / circularNorm d := by
  have a := norm_pos_iff.mpr hd
  have b := circular_pos hd
  rw [invertSquare,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  field_simp

private theorem invertSquare_sq {r : ℝ} (hr : 0<r) {d : ℝ × ℝ} (hd : d≠0) :
    diskNormSq (invertSquare r d) = (r/‖d‖)^2 := by
  have a := norm_pos_iff.mpr hd
  have b := circular_pos hd
  have eqn : (circularNorm d)^2 = diskNormSq d := Real.sq_sqrt (sq_nonneg_disk d)
  dsimp [diskNormSq] at eqn
  change (r/(‖d‖*circularNorm d)*d.1)^2+(r/(‖d‖*circularNorm d)*d.2)^2 = _
  field_simp
  nlinarith [congrArg (fun t : ℝ => r^2*t) eqn]

private theorem invertSquare_circular {r : ℝ} (hr : 0<r) {d : ℝ × ℝ} (hd : d≠0) :
    circularNorm (invertSquare r d)=r/‖d‖ := by
  unfold circularNorm
  rw [invertSquare_sq hr hd,Real.sqrt_sq (by positivity)]

private theorem invertSquare_ne {r : ℝ} (hr : 0<r) {d : ℝ × ℝ} (hd : d≠0) :
    invertSquare r d ≠ 0 := by
  have b := circular_pos hd
  apply norm_pos_iff.mp
  rw [invertSquare_norm hr hd]
  positivity

private theorem invertSquare_twice {r : ℝ} (hr : 0<r) {d : ℝ × ℝ} (hd : d≠0) :
    invertSquare r (invertSquare r d) = d := by
  have a := norm_pos_iff.mpr hd
  have b := circular_pos hd
  rw [invertSquare, invertSquare_norm hr hd,invertSquare_circular hr hd,invertSquare,smul_smul]
  have eqn : r/(r/circularNorm d*(r/‖d‖))*(r/(‖d‖*circularNorm d))=1 := by field_simp
  rw [eqn,one_smul]

private theorem invertSquare_continuousAt {r : ℝ} {d : ℝ × ℝ} (hd : d≠0) :
    ContinuousAt (invertSquare r) d := by
  have ce : Continuous circularNorm := by unfold circularNorm diskNormSq; fun_prop
  unfold invertSquare
  exact (continuousAt_const.div (continuous_norm.continuousAt.mul ce.continuousAt)
    (mul_ne_zero (norm_ne_zero_iff.mpr hd) (circular_pos hd).ne')).smul continuousAt_id

noncomputable def squareExteriorDisk (c : ℝ × ℝ) {r : ℝ} (hr : 0<r) :
    ↥((Metric.ball c r)ᶜ : Set (ℝ × ℝ)) ≃ₜ
      {w : ℝ × ℝ // diskNormSq w ≤ 1 ∧ w ≠ 0} := by
  let E := ↥((Metric.ball c r)ᶜ : Set (ℝ × ℝ))
  let D := {w : ℝ × ℝ // diskNormSq w ≤ 1 ∧ w≠0}
  have far (x : E) : r ≤ ‖x.val-c‖ := by
    rw [← dist_eq_norm]
    exact le_of_not_gt x.property
  have ne (x : E) : x.val-c≠0 := norm_pos_iff.mp (hr.trans_le (far x))
  let F (x : E) : D := ⟨invertSquare r (x.val-c),by
    have hb : 0 ≤ r/‖x.val-c‖ := div_nonneg hr.le (norm_nonneg _)
    have ht : r/‖x.val-c‖ ≤ 1 := (div_le_one (hr.trans_le (far x))).mpr (far x)
    exact ⟨by rw [invertSquare_sq hr (ne x)]; nlinarith [mul_nonneg hb (sub_nonneg.mpr ht)],
      invertSquare_ne hr (ne x)⟩⟩
  let G (y : D) : E := ⟨invertSquare r y.val+c,by
    change ¬ dist (invertSquare r y.val+c) c < r
    rw [dist_eq_norm,add_sub_cancel_right,invertSquare_norm hr y.property.2,not_lt]
    have hp := circular_pos y.property.2
    have bound : circularNorm y.val ≤ 1 := by
      have sq : (circularNorm y.val)^2 = diskNormSq y.val := Real.sq_sqrt (sq_nonneg_disk _)
      nlinarith [y.property.1]
    apply (le_div_iff₀ hp).mpr
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr bound)]⟩
  refine ⟨⟨F,G,?_,?_⟩,?_,?_⟩
  · intro x
    apply Subtype.ext
    change invertSquare r (invertSquare r (x.val-c))+c=x.val
    rw [invertSquare_twice hr (ne x),sub_add_cancel]
  · intro y
    apply Subtype.ext
    change invertSquare r (invertSquare r y.val+c-c)=y.val
    rw [add_sub_cancel_right,invertSquare_twice hr y.property.2]
  · apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.mpr
    intro x
    exact ContinuousAt.comp (f:=fun y:E => y.val-c) (x:=x) (invertSquare_continuousAt (r:=r) (ne x))
      (continuous_subtype_val.sub continuous_const).continuousAt
  · apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.mpr
    intro y
    exact ((invertSquare_continuousAt y.property.2).comp continuous_subtype_val.continuousAt).add continuousAt_const

theorem squareExteriorDisk_boundary_iff (c : ℝ × ℝ) {r : ℝ} (hr : 0<r)
    (x : ↥((Metric.ball c r)ᶜ : Set (ℝ × ℝ))) :
    diskNormSq ((squareExteriorDisk c hr x):ℝ × ℝ)=1 ↔ dist (x:ℝ × ℝ) c=r := by
  have hx : r ≤ ‖x.val-c‖ := by rw [←dist_eq_norm]; exact le_of_not_gt x.property
  have hp := hr.trans_le hx
  change diskNormSq (invertSquare r (x.val-c))=1 ↔ _
  rw [invertSquare_sq hr (norm_pos_iff.mp hp),dist_eq_norm]
  constructor
  · intro h
    have v : 0 < r / ‖x.val-c‖ := div_pos hr hp
    have eqn : r/‖x.val-c‖=1 := by nlinarith
    exact ((div_eq_one_iff_eq hp.ne').mp eqn).symm
  · intro h
    rw [h,div_self hr.ne']; norm_num

end OMA.S_mo_495605
end

/- Source module ShortSquareCore -/
section
open Set Topology Metric
namespace OMA.S_mo_495605

theorem short_square_separation_of_disk
    (disk_sep : ∀ {K : Set (ℝ × ℝ)}, IsCompact K → IsPreconnected K →
      (∀ z ∈ K, diskNormSq z ≤ 1) → ¬IsPreconnected (K ∩ {z | diskNormSq z=1}) →
      ∀ w : ℝ × ℝ, diskNormSq w=1 → w ∉ K →
        ¬ IsPreconnected ({z | diskNormSq z<1} \ (K ∪ {0}))) {M : Set (ℝ × ℝ)}
    {c : ℝ × ℝ} {r : ℝ} (hr : 0<r) (cl : IsClosed M) (conn : IsPreconnected M)
    (out : M ⊆ (ball c r)ᶜ) (bad : ¬IsPreconnected (M ∩ closedBall c r)) :
    ¬IsPreconnected (M ∪ closedBall c r)ᶜ := by
  classical
  let E := ((ball c r)ᶜ : Set (ℝ × ℝ))
  let D : Set (ℝ × ℝ) := {z | diskNormSq z≤1 ∧ z≠0}
  let e : E ≃ₜ D := squareExteriorDisk c hr
  let K := closure (chartImage e M)
  have memK (x : E) : (e x).val ∈ K ↔ x.val∈M := mem_closure_chartImage e cl x
  have disk : K⊆{z | diskNormSq z≤1} := by
    apply closure_minimal (fun _ h => (chartImage_sub e M h).1)
    exact isClosed_le (show Continuous diskNormSq by unfold diskNormSq; fun_prop) continuous_const
  have komp : IsCompact K := by
    apply (show IsCompact (Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1) from
      isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_closure
    intro z hz
    have h : z.1^2 + z.2^2 ≤ 1 := disk hz
    exact ⟨abs_le.mp ((sq_le_one_iff_abs_le_one _).mp (by nlinarith [sq_nonneg z.2])),
      abs_le.mp ((sq_le_one_iff_abs_le_one _).mp (by nlinarith [sq_nonneg z.1]))⟩
  have kcon : IsPreconnected K := ((chartImage_preconnected_iff e out).mpr conn).closure
  have bnd (x : E) : diskNormSq (e x).val=1 ↔ dist x.val c=r := squareExteriorDisk_boundary_iff c hr x
  have radial (x : E) : r≤dist x.val c := not_lt.mp x.property
  have bdsub : K ∩ {z | diskNormSq z=1} ⊆ D := by
    intro z h
    refine ⟨disk h.1,fun hz => ?_⟩
    have eqn : diskNormSq z=1 := h.2
    rw [hz] at eqn
    norm_num [diskNormSq] at eqn
  have bd := chartImage_eq e (K := M ∩ closedBall c r) bdsub (by
    intro x
    change (x.val∈M ∧ dist x.val c≤r) ↔ ((e x).val∈K ∧ diskNormSq (e x).val=1)
    rw [memK,bnd]
    exact and_congr_right fun _ => ⟨fun h => le_antisymm h (radial x), Eq.le⟩)
  have nocap : ¬ IsPreconnected (K ∩ {z | diskNormSq z=1}) := by
    rw [←bd,chartImage_preconnected_iff e (inter_subset_left.trans out)]
    exact bad
  have rank2 : 1<Module.rank ℝ (ℝ × ℝ) := by
    simpa only [rank_prod,Module.rank_self,Cardinal.lift_one,one_add_one_eq_two] using Cardinal.one_lt_two
  have gap : ∃ w ∈ sphere c r, w∉M := by
    by_contra! no
    apply bad
    rw [show M ∩ closedBall c r=sphere c r by
      ext x
      change (x∈M ∧ dist x c≤r) ↔ dist x c=r
      exact ⟨fun h => le_antisymm h.2 (not_lt.mp (out h.1)), fun h => ⟨no _ h,h.le⟩⟩]
    exact (isConnected_sphere rank2 c hr.le).isPreconnected
  obtain ⟨z,hz,nz⟩ := gap
  have zeq : dist z c=r := hz
  let x : E := ⟨z,not_lt.mpr zeq.ge⟩
  have ksep := disk_sep komp kcon (fun _ h => disk h) nocap
    (e x).val ((bnd x).mpr zeq) (fun h => nz ((memK x).mp h))
  let V := (M ∪ closedBall c r)ᶜ
  have Vsub : V ⊆ E := fun z hz he => hz (Or.inr (ball_subset_closedBall he))
  have imageV : chartImage e V = {z | diskNormSq z<1} \ (K ∪ {0}) := by
    apply chartImage_eq e (fun _ h => ⟨h.1.le,fun eq => h.2 (Or.inr eq)⟩)
    intro z
    have vz := (e z).property
    have neq : diskNormSq (e z).val ≠ 1 ↔ dist z.val c≠r := not_congr (bnd z)
    change ¬(z.val∈M ∨ dist z.val c≤r) ↔ (diskNormSq (e z).val<1 ∧ ¬((e z).val∈K ∨ (e z).val=0))
    rw [memK]
    constructor
    · intro h
      have d := not_le.mp (fun a => h (Or.inr a))
      exact ⟨lt_of_le_of_ne vz.1 (neq.mpr d.ne'),fun u => u.elim (fun a => h (Or.inl a)) vz.2⟩
    · rintro ⟨h,nb⟩ (a|a)
      · exact nb (Or.inl a)
      · exact (neq.mp h.ne) (le_antisymm a (radial z))
  intro h
  exact ksep (imageV ▸ (chartImage_preconnected_iff e Vsub).mpr h)

end OMA.S_mo_495605
end

/- Source module ShortSquareSeparation -/
section
open Set Metric
namespace OMA.S_mo_495605

theorem short_square_separation_of_miranda (miranda : PlanarMiranda) {M : Set (ℝ × ℝ)}
    {c : ℝ × ℝ} {r : ℝ} (hr : 0<r) (cl : IsClosed M) (conn : IsPreconnected M)
    (out : M ⊆ (ball c r)ᶜ) (bad : ¬IsPreconnected (M ∩ closedBall c r)) :
    ¬IsPreconnected (M ∪ closedBall c r)ᶜ :=
  short_square_separation_of_disk (fun {_} => disk_separation_at_boundary_gap miranda) hr cl conn out bad

end OMA.S_mo_495605
end

/- Source module ShortClosedExteriorCore -/
section
open Set Metric

namespace OMA.S_mo_495605

theorem isPreconnected_strict_exterior_of_closed_exterior
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : E} {r : ℝ} (hr : 0 < r) {K : Set E} (hK : IsClosed K) (hne : K.Nonempty)
    (hw : IsPreconnected (K ∪ ball c r)ᶜ) : IsPreconnected (K ∪ closedBall c r)ᶜ := by
  let W := (K ∪ ball c r)ᶜ
  let V := (K ∪ closedBall c r)ᶜ
  let I := Ioo (0 : ℝ) 1
  let δ (x : E) := infDist x K / (‖x - c‖ + 1)
  let push (z : ℝ × E) := z.2 + (z.1 * δ z.2) • (z.2 - c)
  have hdpos (x : E) : 0 < ‖x - c‖ + 1 := by positivity
  have hd : Continuous δ := (continuous_infDist_pt K).div
    ((continuous_id.sub continuous_const).norm.add continuous_const) (fun x => (hdpos x).ne')
  have hc : Continuous push :=
    continuous_snd.add ((continuous_fst.mul (hd.comp continuous_snd)).smul
      (continuous_snd.sub continuous_const))
  let Q := push '' (I ×ˢ W)
  have hQc : IsPreconnected Q :=
    (isPreconnected_Ioo.prod hw).image _ hc.continuousOn
  have hQV : Q ⊆ V := by
    rintro _ ⟨⟨t,x⟩, ⟨ht, hx⟩, rfl⟩
    have hxK : x ∉ K := fun h => hx (Or.inl h)
    have hxnorm : r ≤ ‖x-c‖ := by
      rw [← dist_eq_norm]
      exact not_lt.mp (fun h => hx (Or.inr h))
    have hdist := (hK.notMem_iff_infDist_pos hne).mp hxK
    have hδ : 0 < δ x := div_pos hdist (hdpos x)
    have ht0 : 0 < t * δ x := mul_pos ht.1 hδ
    have hlim : δ x * (‖x-c‖+1) = infDist x K := div_mul_cancel₀ _ (hdpos x).ne'
    have hshort : t * δ x * ‖x-c‖ < infDist x K := by
      calc t * δ x * ‖x-c‖ ≤ δ x * ‖x-c‖ :=
              mul_le_mul_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_right ht.2.le hδ.le)
                (norm_nonneg _)
           _ < δ x * (‖x-c‖+1) := mul_lt_mul_of_pos_left (lt_add_one _) hδ
           _ = _ := hlim
    have hmove : dist x (push (t,x)) < infDist x K := by
      rw [dist_comm, dist_eq_norm]
      simp only [push, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
      exact hshort
    have hdiff : push (t,x) - c = (1 + t*δ x) • (x-c) := by
      simp only [push, add_smul, one_smul]
      abel
    have hrad : r < dist (push (t,x)) c := by
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
      exact hxnorm.trans_lt (lt_mul_of_one_lt_left (hr.trans_le hxnorm) (by linarith))
    exact fun hz => hz.elim (notMem_of_dist_lt_infDist hmove) (not_le.mpr hrad)
  have hWV : W ⊆ closure Q := by
    intro x hx
    have hz : (0,x) ∈ closure (I ×ˢ W) := by
      rw [closure_prod_eq, show I = Ioo 0 1 from rfl, closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]
      exact ⟨⟨le_rfl, zero_le_one⟩, subset_closure hx⟩
    simpa [push] using (mem_closure_image hc.continuousAt hz)
  exact hQc.subset_closure hQV (fun _ hx => hWV (fun hz =>
    hx (hz.elim Or.inl (fun h => Or.inr (ball_subset_closedBall h)))))

theorem short_closed_exterior_separation_of_miranda (miranda : PlanarMiranda) {M : Set (ℝ × ℝ)}
    {c : ℝ × ℝ} {r : ℝ} (hr : 0 < r) (hM : IsClosed M) (hMc : IsPreconnected M)
    (hout : M ⊆ (ball c r)ᶜ) (hcontact : ¬ IsPreconnected (M ∩ closedBall c r)) :
    ¬ IsPreconnected ((Subtype.val : ↥((ball c r)ᶜ : Set (ℝ × ℝ)) → ℝ × ℝ) ⁻¹' Mᶜ) := by
  have hne : M.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, empty_inter] at hcontact
    exact hcontact isPreconnected_empty
  intro hsub
  have heq : (Subtype.val : ↥((ball c r)ᶜ : Set (ℝ × ℝ)) → ℝ × ℝ) ''
      (Subtype.val ⁻¹' Mᶜ) = (M ∪ ball c r)ᶜ := by
    ext x
    constructor
    · rintro ⟨⟨x,hx⟩, hxM, rfl⟩
      exact fun h => h.elim hxM hx
    · intro hx
      exact ⟨⟨x, fun h => hx (Or.inr h)⟩, fun h => hx (Or.inl h), rfl⟩
  have hw := hsub.image _ continuous_subtype_val.continuousOn
  rw [heq] at hw
  exact short_square_separation_of_miranda miranda hr hM hMc hout hcontact
    (isPreconnected_strict_exterior_of_closed_exterior hr hM hne hw)

end OMA.S_mo_495605
end

/- Source module RootSigns -/
section
namespace OMA.S_mo_495605

private theorem end_sign (h : unitInterval → ℝ) (hc : Continuous h) (nz : ∀ t, h t ≠ 0) :
    0<h 0 ↔ 0<h 1 := by
  have one (x y : unitInterval) (hx : 0<h x) : 0<h y := by
    by_contra! hy
    obtain ⟨t,ht⟩ := intermediate_value_univ y x hc (show (0:ℝ) ∈ Set.Icc (h y) (h x) from ⟨hy,hx.le⟩)
    exact nz t ht
  exact ⟨one 0 1,one 1 0⟩

private theorem positive_sum_iff {a b : ℝ} (h : a≠0) (sign : 0≤a*b) :
    0<a ↔ 0<a+b := by
  rcases lt_or_gt_of_ne h with hn|hp
  · have hb : b≤0 := by
      by_contra! hb
      exact (not_lt_of_ge sign) (mul_neg_of_neg_of_pos hn hb)
    constructor <;> intro hh <;> linarith
  · have hb : 0≤b := by
      by_contra! hb
      exact (not_lt_of_ge sign) (mul_neg_of_pos_of_neg hp hb)
    constructor <;> intro hh <;> linarith

theorem square_root_face_signs (a b : unitInterval × unitInterval → ℝ)
    (ca : Continuous a) (cb : Continuous b) (nz : ∀ x, a x=0 → b x=0 → False)
    (l : ∀ y : unitInterval, a (0,y)^2-b (0,y)^2 ≤ 0)
    (r : ∀ y : unitInterval, 0 ≤ a (1,y)^2-b (1,y)^2)
    (d : ∀ x : unitInterval, a (x,0)*b (x,0) ≤ 0)
    (u : ∀ x : unitInterval, 0 ≤ a (x,1)*b (x,1)) : False := by
  have rn (y : unitInterval) : a (1,y) ≠ 0 := by
    intro h
    apply nz (1,y) h
    nlinarith [r y]
  have ln (y : unitInterval) : b (0,y) ≠ 0 := by
    intro h
    apply nz (0,y) _ h
    nlinarith [l y]
  have dn (x : unitInterval) : a (x,0)-b (x,0) ≠ 0 := by
    intro h
    have he : a (x,0)=b (x,0) := sub_eq_zero.mp h
    have hh := d x
    rw [he] at hh
    exact nz (x,0) (by nlinarith) (by nlinarith)
  have un (x : unitInterval) : a (x,1)+b (x,1) ≠ 0 := by
    intro h
    have he : a (x,1)= -b (x,1) := by linarith
    have hh := u x
    rw [he] at hh
    exact nz (x,1) (by nlinarith) (by nlinarith)
  have er := end_sign (fun y => a (1,y)) (ca.comp (continuous_const.prodMk continuous_id)) rn
  have el := end_sign (fun y => b (0,y)) (cb.comp (continuous_const.prodMk continuous_id)) ln
  have ed := end_sign (fun x => a (x,0)-b (x,0))
    ((ca.sub cb).comp (continuous_id.prodMk continuous_const)) dn
  have eu := end_sign (fun x => a (x,1)+b (x,1))
    ((ca.add cb).comp (continuous_id.prodMk continuous_const)) un
  have tr := positive_sum_iff (rn 1) (u 1)
  have tl : 0<b (0,1) ↔ 0<a (0,1)+b (0,1) := by
    simpa [add_comm] using positive_sum_iff (ln 1) (show 0≤b (0,1)*a (0,1) by simpa [mul_comm] using u 0)
  have br : 0<a (1,0) ↔ 0<a (1,0)-b (1,0) :=
    positive_sum_iff (rn 0) (by simpa using (neg_nonneg.mpr (d 1)))
  have bl : ¬0<b (0,0) ↔ 0<a (0,0)-b (0,0) := by
    have hh := positive_sum_iff (neg_ne_zero.mpr (ln 0)) (b:=a (0,0))
      (show 0≤(-b (0,0))*a (0,0) by simpa [mul_comm] using (neg_nonneg.mpr (d 0)))
    have hb := ln 0
    rw [sub_eq_add_neg,add_comm]
    have sign : (¬0<b (0,0)) ↔ 0 < -b (0,0) :=
      ⟨fun h => neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) hb),
       fun h => not_lt_of_ge (neg_pos.mp h).le⟩
    exact sign.trans hh
  try dsimp only at er el ed eu
  tauto

end OMA.S_mo_495605
end

/- Source module SquareRootLift -/
section
open Set
namespace OMA.S_mo_495605

theorem square_continuous_sqrt (u : unitInterval × unitInterval → ℂ) (hu : Continuous u)
    (h : ∀ x, u x ≠ 0) : ∃ w : unitInterval × unitInterval → ℂ, Continuous w ∧ ∀ x, w x ^ 2 = u x := by
  let : LocallyPathConnectedSpace unitInterval := (convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
  let : ContractibleSpace unitInterval := (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,le_rfl,zero_le_one⟩
  have sc : IsSimplyConnected (univ : Set (unitInterval × unitInterval)) :=
    (Homeomorph.Set.univ (unitInterval × unitInterval)).toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨w,hw,hs⟩ := Complex.exists_continuousOn_pow_eq sc isOpen_univ hu.continuousOn
    (by rintro ⟨x,_,hx⟩; exact h x hx) (by decide : (2:ℕ) ≠ 0)
  exact ⟨w,continuousOn_univ.mp hw,hs⟩

end OMA.S_mo_495605
end

/- Source module RootMiranda -/
section
namespace OMA.S_mo_495605

theorem mathlib_square_miranda (f g : C(unitInterval × unitInterval,ℝ))
    (l : ∀ y : unitInterval, f (0,y) ≤ 0) (r : ∀ y : unitInterval, 0 ≤ f (1,y))
    (d : ∀ x : unitInterval, g (x,0) ≤ 0) (u : ∀ x : unitInterval, 0 ≤ g (x,1)) :
    ∃ z, f z=0 ∧ g z=0 := by
  by_contra no
  let F (z : unitInterval × unitInterval) : ℂ := (f z:ℂ)+(g z:ℂ)*Complex.I
  have cF : Continuous F := (Complex.continuous_ofReal.comp f.continuous).add
    ((Complex.continuous_ofReal.comp g.continuous).mul continuous_const)
  have fne (z) : F z ≠ 0 := by
    intro h
    exact no ⟨z,by simpa [F] using congrArg Complex.re h,by simpa [F] using congrArg Complex.im h⟩
  obtain ⟨w,cw,sq⟩ := square_continuous_sqrt F cF fne
  let a (z : unitInterval × unitInterval) := (w z).re
  let b (z : unitInterval × unitInterval) := (w z).im
  have re (z) : a z^2-b z^2=f z := by
    simpa only [F,a,b,pow_two,Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,zero_mul,zero_sub,sub_zero,add_zero,neg_zero] using
      congrArg Complex.re (sq z)
  have im (z) : a z*b z+b z*a z=g z := by
    simpa only [F,a,b,pow_two,Complex.mul_im,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_one,mul_zero,add_zero,zero_add] using congrArg Complex.im (sq z)
  apply square_root_face_signs a b (Complex.continuous_re.comp cw) (Complex.continuous_im.comp cw)
  · intro z ha hb
    exact no ⟨z,by rw [← re,ha,hb]; norm_num,by rw [← im,ha,hb]; norm_num⟩
  · intro y; rw [re]; exact l y
  · intro y; rw [re]; exact r y
  · intro x; nlinarith [im (x,0),d x]
  · intro x; nlinarith [im (x,1),u x]

end OMA.S_mo_495605
end

/- Source module ShortClosedExterior -/
section
open Set Metric
namespace OMA.S_mo_495605

theorem closedBall_separation_of_disconnected_contacts {M : Set (ℝ × ℝ)}
    {c : ℝ × ℝ} {r : ℝ} (hr : 0<r) (cl : IsClosed M) (conn : IsPreconnected M)
    (out : M ⊆ (ball c r)ᶜ) (bad : ¬IsPreconnected (M ∩ closedBall c r)) :
    ¬IsPreconnected (M ∪ closedBall c r)ᶜ :=
  short_square_separation_of_miranda mathlib_square_miranda hr cl conn out bad

theorem closed_exterior_separation_of_disconnected_contacts {M : Set (ℝ × ℝ)}
    {c : ℝ × ℝ} {r : ℝ} (hr : 0<r) (cl : IsClosed M) (conn : IsPreconnected M)
    (out : M ⊆ (ball c r)ᶜ) (bad : ¬IsPreconnected (M ∩ closedBall c r)) :
    ¬ IsPreconnected ((Subtype.val : ↥((ball c r)ᶜ : Set (ℝ × ℝ)) → ℝ × ℝ) ⁻¹' Mᶜ) :=
  short_closed_exterior_separation_of_miranda mathlib_square_miranda hr cl conn out bad

end OMA.S_mo_495605
end

/- Source module ExteriorTopology -/
section
open Set Metric Topology

namespace OMA.S_mo_495605

theorem closedExterior_path_topology (c : ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    PathConnectedSpace ↥((ball c r)ᶜ : Set (ℝ × ℝ)) ∧
    LocallyPathConnectedSpace ↥((ball c r)ᶜ : Set (ℝ × ℝ)) := by
  let U := ({c}ᶜ : Set (ℝ × ℝ))
  let X := ((ball c r)ᶜ : Set (ℝ × ℝ))
  have hnorm (x : U) : 0 < ‖x.val - c‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr x.property)
  let fac (x : U) := max 1 (r / ‖x.val - c‖)
  have hfac : Continuous fac :=
    continuous_const.max (continuous_const.div
      ((continuous_subtype_val.sub continuous_const).norm) (fun x => (hnorm x).ne'))
  let π : U → X := fun x => ⟨c + fac x • (x.val - c), by
    change ¬ dist (c + fac x • (x.val-c)) c < r
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ fac x from zero_le_one.trans (le_max_left _ _)), not_lt]
    exact (div_le_iff₀ (hnorm x)).mp (le_max_right _ _)⟩
  have hπ : Continuous π :=
    (continuous_const.add (hfac.smul (continuous_subtype_val.sub continuous_const))).subtype_mk _
  let inc : X → U := fun x => ⟨x.val, fun hx => x.property
    ((show x.val = c from hx).symm ▸ mem_ball_self hr)⟩
  have hinc : Continuous inc := continuous_subtype_val.subtype_mk _
  have hfix : Function.LeftInverse π inc := by
    intro x
    have hx : r ≤ ‖x.val-c‖ := by simpa only [X, mem_compl_iff, mem_ball, dist_eq_norm, not_lt]
      using x.property
    have hle : r / ‖(inc x).val-c‖ ≤ 1 := (div_le_one (hnorm (inc x))).mpr hx
    apply Subtype.ext
    change c + max 1 (r / ‖(inc x).val - c‖) • (x.val - c) = x.val
    rw [max_eq_left hle, one_smul, add_sub_cancel]
  have hq : IsQuotientMap π := IsQuotientMap.of_inverse hinc hπ hfix
  let : LocallyPathConnectedSpace U := isClosed_singleton.isOpen_compl.locallyPathConnectedSpace
  have hrank : 1 < Module.rank ℝ (ℝ × ℝ) := by
    simpa only [rank_prod, Module.rank_self, Cardinal.lift_one, one_add_one_eq_two] using Cardinal.one_lt_two
  let : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_compl_singleton_of_one_lt_rank hrank c)
  exact ⟨hq.surjective.pathConnectedSpace hπ, hq.locallyPathConnectedSpace⟩

theorem closedExterior_topology (c : ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    ConnectedSpace ↥((ball c r)ᶜ : Set (ℝ × ℝ)) ∧
    LocallyConnectedSpace ↥((ball c r)ᶜ : Set (ℝ × ℝ)) := by
  obtain ⟨hp, hl⟩ := closedExterior_path_topology c hr
  exact ⟨inferInstance, inferInstance⟩

end OMA.S_mo_495605
end

/- Source module CommonPairOrder -/
section
open Set

namespace OMA.S_mo_495605

variable {X : Type*} [TopologicalSpace X]

def SeparatesPair (S : Set X) (x y : X) : Prop :=
  x ∉ S ∧ y ∉ S ∧ y ∉ connectedComponentIn Sᶜ x

private theorem opposite_components {S : Set X} {x y : X} (h : SeparatesPair S x y) :
    Disjoint (connectedComponentIn Sᶜ x) (connectedComponentIn Sᶜ y) := by
  refine disjoint_left.mpr fun z hzx hzy => h.2.2 ?_
  rw [(connectedComponentIn_eq hzx).trans (connectedComponentIn_eq hzy).symm]
  exact mem_connectedComponentIn h.2.1

theorem SeparatesPair.symm {S : Set X} {x y : X} (h : SeparatesPair S x y) :
    SeparatesPair S y x :=
  ⟨h.2.1, h.1, disjoint_left.mp (opposite_components h) (mem_connectedComponentIn h.1)⟩

private theorem separates_members_of_sides {S A B : Set X} {x y : X}
    (h : SeparatesPair S x y) (hA : A ⊆ connectedComponentIn Sᶜ x)
    (hB : B ⊆ connectedComponentIn Sᶜ y) :
    ∀ a ∈ A, ∀ b ∈ B, SeparatesPair S a b := by
  intro a ha b hb
  refine ⟨connectedComponentIn_subset _ _ (hA ha), connectedComponentIn_subset _ _ (hB hb), ?_⟩
  rw [← connectedComponentIn_eq (hA ha)]
  exact fun hbx => disjoint_left.mp (opposite_components h) hbx (hB hb)

variable [PreconnectedSpace X] [LocallyConnectedSpace X]

private theorem closure_component_meets_obstacle {S : Set X} (hclosed : IsClosed S)
    (hne : S.Nonempty) {x : X} (hx : x ∉ S) :
    (closure (connectedComponentIn Sᶜ x) ∩ S).Nonempty := by
  let U := connectedComponentIn Sᶜ x
  have hxU : x ∈ U := mem_connectedComponentIn hx
  by_contra h
  have hU : closure U ⊆ Sᶜ := fun z hz hS => h ⟨z, hz, hS⟩
  have hcl : closure U ⊆ U :=
    isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn (subset_closure hxU) hU
  have hall : U = univ :=
    IsClopen.eq_univ ⟨isClosed_of_closure_subset hcl, hclosed.isOpen_compl.connectedComponentIn⟩
      ⟨x, hxU⟩
  obtain ⟨s, hs⟩ := hne
  have hsU : s ∈ U := hall.symm ▸ mem_univ s
  exact connectedComponentIn_subset Sᶜ x hsU hs

private theorem obstacle_in_side {A B : Set X} {x : X} (hA : IsClosed A)
    (hAc : IsConnected A) (hxA : x ∉ A) (hAB : Disjoint A B)
    (havoid : Disjoint (connectedComponentIn Aᶜ x) B) :
    A ⊆ connectedComponentIn Bᶜ x := by
  let U := connectedComponentIn Aᶜ x
  obtain ⟨z, hzU, hzA⟩ := closure_component_meets_obstacle hA hAc.nonempty hxA
  have haug : IsPreconnected (insert z U) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
      (insert_subset hzU subset_closure)
  have hav : insert z U ⊆ Bᶜ :=
    insert_subset (disjoint_left.mp hAB hzA) (fun _ hu => disjoint_left.mp havoid hu)
  have hzB : z ∈ connectedComponentIn Bᶜ x :=
    haug.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn hxA))
      hav (mem_insert _ _)
  rw [connectedComponentIn_eq hzB]
  exact hAc.2.subset_connectedComponentIn hzA (fun _ hz => disjoint_left.mp hAB hz)

private theorem other_side_of_nested {A B : Set X} {x y : X}
    (hB : IsClosed B) (hBc : IsConnected B) (hd : Disjoint A B)
    (h : SeparatesPair B x y) (hsub : A ⊆ connectedComponentIn Bᶜ x) :
    B ⊆ connectedComponentIn Aᶜ y :=
  obstacle_in_side hB hBc h.2.1 hd.symm ((opposite_components h).symm.mono_right hsub)

theorem common_separators_comparable {A B : Set X} {x y : X}
    (hA : IsClosed A) (hB : IsClosed B) (hcA : IsConnected A) (hcB : IsConnected B)
    (hd : Disjoint A B) (hsA : SeparatesPair A x y) (hsB : SeparatesPair B x y) :
    (A ⊆ connectedComponentIn Bᶜ x ∧ B ⊆ connectedComponentIn Aᶜ y) ∨
      (B ⊆ connectedComponentIn Aᶜ x ∧ A ⊆ connectedComponentIn Bᶜ y) := by
  by_cases h : Disjoint (connectedComponentIn Aᶜ x) B
  · have hsub := obstacle_in_side hA hcA hsA.1 hd h
    exact Or.inl ⟨hsub, other_side_of_nested hB hcB hd hsB hsub⟩
  · obtain ⟨b, hbu, hb⟩ := Set.not_disjoint_iff.mp h
    have hsub : B ⊆ connectedComponentIn Aᶜ x := by
      rw [connectedComponentIn_eq hbu]
      exact hcB.2.subset_connectedComponentIn hb fun _ hz => disjoint_left.mp hd.symm hz
    exact Or.inr ⟨hsub, other_side_of_nested hA hcA hd.symm hsA hsub⟩

theorem middle_of_common_separators {A B C : Set X} {x y : X}
    (hA : IsClosed A) (hB : IsClosed B) (hC : IsClosed C)
    (hcA : IsConnected A) (hcB : IsConnected B) (hcC : IsConnected C)
    (hdAB : Disjoint A B) (hdAC : Disjoint A C) (hdBC : Disjoint B C)
    (hsA : SeparatesPair A x y) (hsB : SeparatesPair B x y) (hsC : SeparatesPair C x y) :
    (∀ b ∈ B, ∀ c ∈ C, SeparatesPair A b c) ∨
      (∀ a ∈ A, ∀ c ∈ C, SeparatesPair B a c) ∨
        (∀ a ∈ A, ∀ b ∈ B, SeparatesPair C a b) := by
  have hab := common_separators_comparable hA hB hcA hcB hdAB hsA hsB
  have hac := common_separators_comparable hA hC hcA hcC hdAC hsA hsC
  have hbc := common_separators_comparable hB hC hcB hcC hdBC hsB hsC
  rcases hab with ab | ba
  · rcases hac with ac | ca
    · rcases hbc with bc | cb
      · exact Or.inr (Or.inl (separates_members_of_sides hsB ab.1 bc.2))
      · exact Or.inr (Or.inr (separates_members_of_sides hsC ac.1 cb.2))
    · exact Or.inl (separates_members_of_sides hsA.symm ab.2 ca.1)
  · rcases hac with ac | ca
    · exact Or.inl (separates_members_of_sides hsA ba.1 ac.2)
    · rcases hbc with bc | cb
      · exact Or.inr (Or.inr (separates_members_of_sides hsC.symm ca.2 bc.1))
      · exact Or.inr (Or.inl (separates_members_of_sides hsB.symm ba.2 cb.1))

end OMA.S_mo_495605
end

/- Source module RelativeSeparation -/
section
open Set

namespace OMA.S_mo_495605

theorem separatesPair_of_subcontinua {X : Type*} [TopologicalSpace X]
    {E K A B : Set X} {p q : X} {u v : E}
    (hA : IsPreconnected A) (hB : IsPreconnected B)
    (hAE : A ⊆ E) (hBE : B ⊆ E) (hAK : Disjoint A K) (hBK : Disjoint B K)
    (hp : p ∈ A) (hq : q ∈ B) (hu : (u : X) ∈ A) (hv : (v : X) ∈ B)
    (hsep : SeparatesPair (Subtype.val ⁻¹' K) u v) :
    q ∉ connectedComponentIn (E \ K) p := by
  intro hpq
  let D := connectedComponentIn (E \ K) p
  have hAout : A ⊆ E \ K := fun _ hz => ⟨hAE hz, disjoint_left.mp hAK hz⟩
  have hBout : B ⊆ E \ K := fun _ hz => ⟨hBE hz, disjoint_left.mp hBK hz⟩
  have huD : (u : X) ∈ D := hA.subset_connectedComponentIn hp hAout hu
  have hvD : (v : X) ∈ D := by
    dsimp only [D]
    rw [connectedComponentIn_eq hpq]
    exact hB.subset_connectedComponentIn hq hBout hv
  have hDout : D ⊆ E \ K := connectedComponentIn_subset _ _
  let D' : Set E := Subtype.val ⁻¹' D
  have hD' : IsPreconnected D' := by
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    rw [show Subtype.val '' D' = E ∩ D from Subtype.image_preimage_coe E D,
      inter_eq_right.mpr (fun _ hz => (hDout hz).1)]
    exact isPreconnected_connectedComponentIn
  have hD'out : D' ⊆ (Subtype.val ⁻¹' K)ᶜ := fun _ hz => (hDout hz).2
  exact hsep.2.2 (hD'.subset_connectedComponentIn huD hD'out hvD)

end OMA.S_mo_495605
end

/- Source module DenseSeparatorPairs -/
section
open Set TopologicalSpace

namespace OMA.S_mo_495605

theorem exists_dense_pair_separated {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    {d : ℕ → X} (hd : DenseRange d) {M : Set X}
    (hclosed : IsClosed M) (hsep : ¬ IsPreconnected Mᶜ) :
    ∃ t : ℕ × ℕ, d t.1 ∉ M ∧ d t.2 ∉ M ∧ d t.2 ∉ connectedComponentIn Mᶜ (d t.1) := by
  classical
  obtain ⟨x, hx⟩ : Mᶜ.Nonempty := by
    by_contra! h
    exact hsep (h ▸ isPreconnected_empty)
  have hno : ¬ Mᶜ ⊆ connectedComponentIn Mᶜ x := by
    intro h
    exact hsep ((Subset.antisymm h (connectedComponentIn_subset _ _)) ▸ isPreconnected_connectedComponentIn)
  obtain ⟨y, hy, hxy⟩ := not_subset.mp hno
  obtain ⟨n, hn⟩ := hd.exists_mem_open hclosed.isOpen_compl.connectedComponentIn
    ⟨x, mem_connectedComponentIn hx⟩
  obtain ⟨m, hm⟩ := hd.exists_mem_open hclosed.isOpen_compl.connectedComponentIn
    ⟨y, mem_connectedComponentIn hy⟩
  refine ⟨(n,m), connectedComponentIn_subset _ _ hn, connectedComponentIn_subset _ _ hm, ?_⟩
  intro h
  rw [← connectedComponentIn_eq hn] at h
  have heq : connectedComponentIn Mᶜ x = connectedComponentIn Mᶜ y :=
    (connectedComponentIn_eq h).trans (connectedComponentIn_eq hm).symm
  exact hxy (heq ▸ mem_connectedComponentIn hy)

theorem three_separators_with_common_pair {X ι : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    [Uncountable ι] {d : ℕ → X} (hd : DenseRange d) (F : ι → Set X)
    (hclosed : ∀ i, IsClosed (F i)) (hsep : ∀ i, ¬ IsPreconnected (F i)ᶜ) :
    ∃ (t : ℕ × ℕ) (i j k : ι), i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      ∀ l ∈ ({i,j,k} : Set ι), d t.1 ∉ F l ∧ d t.2 ∉ F l ∧
        d t.2 ∉ connectedComponentIn (F l)ᶜ (d t.1) := by
  classical
  choose f hf using fun i => exists_dense_pair_separated hd (hclosed i) (hsep i)
  obtain ⟨t, ht⟩ : ∃ t : ℕ × ℕ, (f ⁻¹' {t}).Infinite := by
    by_contra! h
    exact not_countable (α := ι) (Set.Countable.of_preimage_singleton (fun t => (h t).countable))
  obtain ⟨i, hi⟩ := ht.nonempty
  obtain ⟨j, hj, hji⟩ := ht.exists_notMem_finset {i}
  obtain ⟨k, hk, hki⟩ := ht.exists_notMem_finset {i,j}
  simp only [Finset.mem_singleton, Finset.mem_insert, not_or] at hji hki
  refine ⟨t, i, j, k, Ne.symm hji, Ne.symm hki.1, Ne.symm hki.2, ?_⟩
  intro l hl
  have he : f l = t := by
    rcases hl with rfl | rfl | h
    · exact hi
    · exact hj
    · rcases h with rfl
      exact hk
  simpa only [he] using hf l

end OMA.S_mo_495605
end

/- Source module SeparatorOrder -/
section
open Set TopologicalSpace

namespace OMA.S_mo_495605

theorem three_ordered_separators {X ι : Type*} [TopologicalSpace X] [ConnectedSpace X]
    [LocallyConnectedSpace X] [SeparableSpace X] [Uncountable ι] (F : ι → Set X)
    (hclosed : ∀ i, IsClosed (F i)) (hc : ∀ i, IsConnected (F i))
    (hd : Pairwise fun i j => Disjoint (F i) (F j))
    (hsep : ∀ i, ¬ IsPreconnected (F i)ᶜ) :
    ∃ i j k : ι, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      ∀ a ∈ F j, ∀ b ∈ F k, SeparatesPair (F i) a b := by
  obtain ⟨t, i, j, k, hij, hik, hjk, h⟩ :=
    three_separators_with_common_pair (denseRange_denseSeq X) F hclosed hsep
  have ha : SeparatesPair (F i) (denseSeq X t.1) (denseSeq X t.2) := h i (by simp)
  have hb : SeparatesPair (F j) (denseSeq X t.1) (denseSeq X t.2) := h j (by simp)
  have hcc : SeparatesPair (F k) (denseSeq X t.1) (denseSeq X t.2) := h k (by simp)
  rcases middle_of_common_separators (hclosed i) (hclosed j) (hclosed k)
      (hc i) (hc j) (hc k) (hd hij) (hd hik) (hd hjk) ha hb hcc with h | h | h
  · exact ⟨i,j,k,hij,hik,hjk,h⟩
  · exact ⟨j,i,k,hij.symm,hjk,hik,h⟩
  · exact ⟨k,i,j,hik.symm,hjk.symm,hij,h⟩

end OMA.S_mo_495605
end

/- Source module ContactBridge -/
section
open Set Topology

namespace OMA.S_mo_495605

theorem compact_bridge_of_closed_cover {X : Type*} [TopologicalSpace X] [T2Space X]
    {L B D₀ D₁ : Set X} (hL : IsPreconnected L) (hB : IsCompact B)
    (h₀ : IsClosed D₀) (h₁ : IsClosed D₁) (hd : Disjoint D₀ D₁)
    (hcover : L ⊆ B ∪ (D₀ ∪ D₁)) (hp : (L ∩ D₀).Nonempty) (hq : (L ∩ D₁).Nonempty) :
    ∃ a ∈ D₀, ∃ b ∈ D₁, a ∈ B ∧ b ∈ connectedComponentIn B a := by
  classical
  let : CompactSpace B := isCompact_iff_compactSpace.mp hB
  let π : B → ConnectedComponents B := ConnectedComponents.mk
  let A (D : Set X) := π '' (Subtype.val ⁻¹' D : Set B)
  have hclosed {D : Set X} (h : IsClosed D) : IsClosed (A D) :=
    ((h.preimage continuous_subtype_val).isCompact.image ConnectedComponents.continuous_coe).isClosed
  by_contra hn
  have hdis : Disjoint (A D₀) (A D₁) := by
    apply disjoint_left.mpr
    rintro _ ⟨a, ha, rfl⟩ ⟨b,hb,he⟩
    apply hn
    refine ⟨a,ha,b,hb,a.property,?_⟩
    rw [connectedComponentIn_eq_image a.property]
    exact ⟨b,ConnectedComponents.coe_eq_coe'.mp he,rfl⟩
  obtain ⟨V,hVc,hAV,hVB⟩ := exists_clopen_of_closed_subset_open (hclosed h₀)
    (hclosed h₁).isOpen_compl (fun _ h => disjoint_left.mp hdis h)
  let U := π ⁻¹' V
  have hUc : IsClopen U := hVc.preimage ConnectedComponents.continuous_coe
  let B₀ : Set X := Subtype.val '' U
  let B₁ : Set X := Subtype.val '' Uᶜ
  have hc₀ : IsClosed B₀ := (hUc.1.isCompact.image continuous_subtype_val).isClosed
  have hc₁ : IsClosed B₁ := (hUc.compl.1.isCompact.image continuous_subtype_val).isClosed
  have hBV₀ {x : B} (h : x.val ∈ D₀) : x ∈ U := hAV ⟨x,h,rfl⟩
  have hBV₁ {x : B} (h : x.val ∈ D₁) : x ∉ U := fun hv => (hVB hv) ⟨x,h,rfl⟩
  have hsplit : Disjoint (B₀ ∪ D₀) (B₁ ∪ D₁) := by
    apply disjoint_left.mpr
    rintro x (⟨z,hz,rfl⟩ | hx) (⟨w,hw,hwz⟩ | hx')
    · exact hw ((Subtype.ext hwz : w = z).symm ▸ hz)
    · exact hBV₁ hx' hz
    · exact hw (hBV₀ (hwz.symm ▸ hx))
    · exact disjoint_left.mp hd hx hx'
  have hcover' : L ⊆ (B₀ ∪ D₀) ∪ (B₁ ∪ D₁) := by
    intro x hx
    rcases hcover hx with hb | h | h
    · let b : B := ⟨x,hb⟩
      by_cases h : b ∈ U
      · exact Or.inl (Or.inl ⟨b,h,rfl⟩)
      · exact Or.inr (Or.inl ⟨b,h,rfl⟩)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)
  obtain ⟨p,hpL,hp₀⟩ := hp
  obtain ⟨q,hqL,hq₁⟩ := hq
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hL _ _ (hc₀.union h₀)
      (hc₁.union h₁) hcover' (by rw [hsplit.inter_eq,inter_empty]) with h | h
  · exact disjoint_left.mp hsplit (h hqL) (Or.inr hq₁)
  · exact disjoint_left.mp hsplit (Or.inr hp₀) (h hpL)

end OMA.S_mo_495605
end

/- Source module CrookedInverseLimits -/
section
namespace OMA.S_mo_495605.CrookedLimits
open Set Topology

abbrev Interval := Icc (0 : ℝ) 1

def EpsilonCrooked (g : Interval → Interval) (ε : ℝ) : Prop :=
  ∀ s t, s ≤ t → ∃ u v, s ≤ u ∧ u ≤ v ∧ v ≤ t ∧
    dist (g u) (g t) < ε ∧ dist (g v) (g s) < ε

theorem crooked_crossing {g : Interval → Interval} {ε : ℝ} (hg : EpsilonCrooked g ε)
    {A B : Set Interval} (hA : OrdConnected A) (hB : OrdConnected B)
    (hAB : (A ∩ B).Nonempty) {s t : Interval} (hs : s ∈ A) (ht : t ∈ B) :
    (∃ u ∈ A, dist (g u) (g t) < ε) ∨ ∃ v ∈ B, dist (g v) (g s) < ε := by
  obtain ⟨w,hwA,hwB⟩ := hAB
  have ordered {R S : Set Interval} (hR : OrdConnected R) (hS : OrdConnected S)
      (hwR : w ∈ R) (hwS : w ∈ S) {a b : Interval} (ha : a ∈ R) (hb : b ∈ S) (hab : a ≤ b) :
      (∃ u ∈ R, dist (g u) (g b) < ε) ∨ ∃ v ∈ S, dist (g v) (g a) < ε := by
    obtain ⟨u,v,hau,huv,hvb,hu,hv⟩ := hg a b hab
    rcases le_total u w with huw | hwu
    · exact Or.inl ⟨u,hR.out ha hwR ⟨hau,huw⟩,hu⟩
    · exact Or.inr ⟨v,hS.out hwS hb ⟨hwu.trans huv,hvb⟩,hv⟩
  rcases le_total s t with hst | hts
  · exact ordered hA hB hwA hwB hs ht hst
  · exact (ordered hB hA hwB hwA ht hs hts).symm

theorem eventually_outside_projection {X : Type} [TopologicalSpace X] (p : ℕ → C(X,Interval))
    (hsep : ∀ x y, (∀ n, p n x = p n y) → x = y)
    (hdesc : ∀ n m, n ≤ m → ∀ x y, p m x = p m y → p n x = p n y)
    {K : Set X} (hK : IsCompact K) {x : X} (hx : x ∉ K) :
    ∃ n, ∀ m ≥ n, p m x ∉ p m '' K := by
  let fiber (n : ℕ) : Set X := {y | p n y = p n x}
  have hclosed (n : ℕ) : IsClosed (fiber n) := isClosed_eq (p n).continuous continuous_const
  have hanti {n m : ℕ} (h : n ≤ m) : fiber m ⊆ fiber n := fun y hy => hdesc n m h y x hy
  have hdis : K ∩ ⋂ n, fiber n = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    exact hx ((hsep y x (mem_iInter.mp hy.2)) ▸ hy.1)
  obtain ⟨n,hn⟩ := hK.elim_directed_family_closed fiber hclosed hdis
    (fun i j => ⟨max i j,hanti (le_max_left i j),hanti (le_max_right i j)⟩)
  refine ⟨n,fun m hnm hmx => ?_⟩
  obtain ⟨y,hy,hyx⟩ := hmx
  have : y ∈ K ∩ fiber n := ⟨hy,hdesc n m hnm y x hyx⟩
  rw [hn] at this
  exact this

theorem hereditary_indecomposability_of_crooked_coordinates
    {X : Type} [TopologicalSpace X] (p : ℕ → C(X,Interval))
    (hsep : ∀ x y, (∀ n, p n x = p n y) → x = y)
    (hdesc : ∀ n m, n ≤ m → ∀ x y, p m x = p m y → p n x = p n y)
    (hcrook : ∀ n (ε : ℝ), 0 < ε → ∃ (m : ℕ) (g : Interval → Interval),
      EpsilonCrooked g ε ∧ ∀ z, g (p m z) = p n z) :
    ∀ A B : Set X, IsCompact A → IsCompact B → IsConnected A → IsConnected B →
      (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A := by
  intro A B hKA hKB hA hB hAB
  by_contra! hbad
  obtain ⟨x,hxA,hxB⟩ := Set.not_subset.mp hbad.1
  obtain ⟨y,hyB,hyA⟩ := Set.not_subset.mp hbad.2
  obtain ⟨i,hi⟩ := eventually_outside_projection p hsep hdesc hKB hxB
  obtain ⟨j,hj⟩ := eventually_outside_projection p hsep hdesc hKA hyA
  let n := max i j
  obtain ⟨ε,hε,hx⟩ := Metric.mem_nhds_iff.mp
    ((hKB.image (p n).continuous).isClosed.isOpen_compl.mem_nhds (hi n (le_max_left _ _)))
  obtain ⟨δ,hδ,hy⟩ := Metric.mem_nhds_iff.mp
    ((hKA.image (p n).continuous).isClosed.isOpen_compl.mem_nhds (hj n (le_max_right _ _)))
  obtain ⟨m,g,hg,hbond⟩ := hcrook n (min ε δ) (lt_min hε hδ)
  have hAm := (hA.image _ (p m).continuous.continuousOn).isPreconnected.ordConnected
  have hBm := (hB.image _ (p m).continuous.continuousOn).isPreconnected.ordConnected
  obtain ⟨w,hwA,hwB⟩ := hAB
  have hover : ((p m '' A) ∩ (p m '' B)).Nonempty := ⟨p m w,⟨w,hwA,rfl⟩,⟨w,hwB,rfl⟩⟩
  rcases crooked_crossing hg hAm hBm hover ⟨x,hxA,rfl⟩ ⟨y,hyB,rfl⟩ with h | h
  · obtain ⟨_,⟨a,ha,rfl⟩,hd⟩ := h
    rw [hbond a,hbond y] at hd
    exact (hy (Metric.mem_ball.mpr (hd.trans_le (min_le_right _ _)))) ⟨a,ha,rfl⟩
  · obtain ⟨_,⟨b,hb,rfl⟩,hd⟩ := h
    rw [hbond b,hbond x] at hd
    exact (hx (Metric.mem_ball.mpr (hd.trans_le (min_le_left _ _)))) ⟨b,hb,rfl⟩

def inverseLimitSet (f : ℕ → C(Interval,Interval)) : Set (ℕ → Interval) :=
  {x | ∀ n, f n (x (n + 1)) = x n}

abbrev InverseLimit (f : ℕ → C(Interval,Interval)) := inverseLimitSet f

def bondBlock (f : ℕ → C(Interval,Interval)) (n : ℕ) : ℕ → C(Interval,Interval)
  | 0 => ContinuousMap.id _
  | k + 1 => (bondBlock f n k).comp (f (n+k))

theorem bondBlock_coord (f : ℕ → C(Interval,Interval)) (x : InverseLimit f) (n k : ℕ) :
    bondBlock f n k (x.val (n+k)) = x.val n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change bondBlock f n k (f (n+k) (x.val ((n+k)+1))) = x.val n
    rw [x.property (n+k),ih]

theorem inverseLimitSet_closed (f : ℕ → C(Interval,Interval)) : IsClosed (inverseLimitSet f) := by
  change IsClosed {x : ℕ → Interval | ∀ n, f n (x (n+1)) = x n}
  simp only [ofPred_forall]
  exact isClosed_iInter fun n => isClosed_eq ((f n).continuous.comp (continuous_apply _))
    (continuous_apply n)

theorem inverseLimit_compact (f : ℕ → C(Interval,Interval)) : CompactSpace (InverseLimit f) :=
  isCompact_iff_compactSpace.mp (inverseLimitSet_closed f).isCompact

theorem coordinate_surjective (f : ℕ → C(Interval,Interval)) (hs : ∀ n, Function.Surjective (f n))
    (n : ℕ) : Function.Surjective (fun x : InverseLimit f => x.val n) := by
  classical
  induction n generalizing f with
  | zero =>
    intro t
    let x : ℕ → Interval := Nat.rec t (fun k z => Classical.choose (hs k z))
    have hx : x ∈ inverseLimitSet f := fun k => Classical.choose_spec (hs k (x k))
    exact ⟨⟨x,hx⟩,rfl⟩
  | succ n ih =>
    intro t
    obtain ⟨x,hx⟩ := ih (fun k => f (k+1)) (fun k => hs (k+1)) t
    let y : ℕ → Interval := fun k => k.casesOn (f 0 (x.val 0)) (fun j => x.val j)
    have hy : y ∈ inverseLimitSet f := by
      intro k
      cases k with
      | zero => rfl
      | succ j => exact x.property j
    exact ⟨⟨y,hy⟩,hx⟩

theorem inverseLimit_nontrivial (f : ℕ → C(Interval,Interval)) (hs : ∀ n, Function.Surjective (f n)) :
    Nontrivial (InverseLimit f) := (coordinate_surjective f hs 0).nontrivial

theorem inverseLimit_connected (f : ℕ → C(Interval,Interval))
    (hs : ∀ n, Function.Surjective (f n)) : ConnectedSpace (InverseLimit f) := by
  have : CompactSpace (InverseLimit f) := inverseLimit_compact f
  have : Nontrivial (InverseLimit f) := inverseLimit_nontrivial f hs
  let p (n : ℕ) : C(InverseLimit f,Interval) :=
    ⟨fun x => x.val n,(continuous_apply n).comp continuous_subtype_val⟩
  apply connectedSpace_iff_univ.mpr
  refine ⟨univ_nonempty,isPreconnected_closed_iff.mpr ?_⟩
  intro A B hA hB hcover hAn hBn
  rw [univ_inter] at hAn hBn ⊢
  by_contra hdis
  let F (n : ℕ) : Set (InverseLimit f × InverseLimit f) :=
    {z | p n z.1 = p n z.2}
  have hclosed (n : ℕ) : IsClosed (F n) :=
    isClosed_eq ((p n).continuous.comp continuous_fst) ((p n).continuous.comp continuous_snd)
  have hanti {n m : ℕ} (hnm : n ≤ m) : F m ⊆ F n := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hnm
    intro z hz
    exact (bondBlock_coord f z.1 n k).symm.trans
      ((congrArg (bondBlock f n k) hz).trans (bondBlock_coord f z.2 n k))
  have hempty : (A ×ˢ B) ∩ ⋂ n, F n = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    have he : z.1 = z.2 := Subtype.ext (funext (mem_iInter.mp hz.2))
    exact hdis ⟨z.2,he ▸ hz.1.1,hz.1.2⟩
  obtain ⟨n,hn⟩ := (hA.isCompact.prod hB.isCompact).elim_directed_family_closed F
    hclosed hempty (fun i j => ⟨max i j,hanti (le_max_left i j),hanti (le_max_right i j)⟩)
  have hcov : (univ : Set Interval) ⊆ (p n '' A) ∪ (p n '' B) := by
    intro t _
    obtain ⟨x,rfl⟩ := coordinate_surjective f hs n t
    rcases hcover (mem_univ x) with h | h
    · exact Or.inl ⟨x,h,rfl⟩
    · exact Or.inr ⟨x,h,rfl⟩
  have meet := isPreconnected_closed_iff.mp (isPreconnected_univ (α := Interval)) (p n '' A) (p n '' B)
    (hA.isCompact.image (p n).continuous).isClosed (hB.isCompact.image (p n).continuous).isClosed
    hcov (univ_inter _ ▸ hAn.image _) (univ_inter _ ▸ hBn.image _)
  obtain ⟨t,_,⟨x,hx,hxt⟩,⟨y,hy,hyt⟩⟩ := meet
  have hm : (x,y) ∈ (A ×ˢ B) ∩ F n := ⟨⟨hx,hy⟩,hxt.trans hyt.symm⟩
  rw [hn] at hm
  exact hm

theorem inverseLimit_hereditarily_indecomposable (f : ℕ → C(Interval,Interval))
    (hcrooked : ∀ n (ε : ℝ), 0 < ε → ∃ k, EpsilonCrooked (bondBlock f n k) ε) :
    ∀ A B : Set (InverseLimit f), IsCompact A → IsCompact B → IsConnected A → IsConnected B →
      (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A := by
  let p (n : ℕ) : C(InverseLimit f,Interval) :=
    ⟨fun x => x.val n,(continuous_apply n).comp continuous_subtype_val⟩
  apply hereditary_indecomposability_of_crooked_coordinates p
  · exact fun x y h => Subtype.ext (funext h)
  · intro n m h x y hxy
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    exact (bondBlock_coord f x n k).symm.trans
      ((congrArg (bondBlock f n k) hxy).trans (bondBlock_coord f y n k))
  · intro n ε hε
    obtain ⟨k,hk⟩ := hcrooked n ε hε
    exact ⟨n+k,bondBlock f n k,hk,fun z => bondBlock_coord f z n k⟩

end OMA.S_mo_495605.CrookedLimits
end

/- Source module WalkInterpolation -/
section
namespace OMA.S_mo_495605.CrookedLimits
open Set Topology

def walkLine (h : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => h 0
  | k+1 => fun t => walkLine h k t + (h (k+1) - h k) * min 1 (max 0 (t - k))

private theorem walkLine_succ_apply (h : ℕ → ℝ) (k : ℕ) (t : ℝ) : walkLine h (k+1) t =
    walkLine h k t + (h (k+1) - h k) * min 1 (max 0 (t-k)) := rfl

private theorem walkLine_continuous (h : ℕ → ℝ) (M : ℕ) : Continuous (walkLine h M) := by
  induction M with
  | zero => exact continuous_const
  | succ k ih =>
    exact ih.add (continuous_const.mul (continuous_const.min
      (continuous_const.max (continuous_id.sub continuous_const))))

private theorem walkLine_finished (h : ℕ → ℝ) {M : ℕ} {t : ℝ} (ht : (M : ℝ) ≤ t) :
    walkLine h M t = h M := by
  induction M with
  | zero => rfl
  | succ k ih =>
    have hk : (k : ℝ) + 1 ≤ t := by simpa using ht
    have hk' : 1 ≤ t - k := by linarith
    rw [walkLine_succ_apply,ih (by linarith),max_eq_right (by linarith),min_eq_left hk']
    ring

private theorem walkLine_on_edge (h : ℕ → ℝ) {k M : ℕ} (hk : k < M) {t : ℝ}
    (hl : (k : ℝ) ≤ t) (hr : t ≤ k + 1) :
    walkLine h M t = h k + (h (k+1) - h k) * (t-k) := by
  induction M with
  | zero => omega
  | succ m ih =>
    rw [walkLine_succ_apply]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hkm | rfl
    · have hm : t ≤ (m : ℝ) := hr.trans (by exact_mod_cast hkm)
      rw [max_eq_left (sub_nonpos.mpr hm),min_eq_right zero_le_one, mul_zero, add_zero, ih hkm]
    · rw [walkLine_finished h hl, max_eq_right (sub_nonneg.mpr hl),
        min_eq_right (by linarith)]

private theorem walkLine_edge_error (h : ℕ → ℝ) (M : ℕ)
    (hstep : ∀ i < M, |h (i+1) - h i| ≤ 1) {k : ℕ} (hk : k ≤ M) {t : ℝ}
    (hl : (k : ℝ) ≤ t) (hr : t ≤ k + 1) :
    |walkLine h M t - h k| ≤ 1 := by
  rcases lt_or_eq_of_le hk with hk | rfl
  · rw [walkLine_on_edge h hk hl hr,add_sub_cancel_left,abs_mul,abs_of_nonneg (sub_nonneg.mpr hl)]
    exact mul_le_one₀ (hstep k hk) (sub_nonneg.mpr hl) (by linarith)
  · rw [walkLine_finished h hl,sub_self,abs_zero]
    norm_num

private theorem walkLine_bounded (h : ℕ → ℝ) (M : ℕ) (N : ℝ)
    (hb : ∀ i ≤ M, h i ∈ Icc 0 N) {t : ℝ} (ht : t ∈ Icc 0 (M : ℝ)) :
    walkLine h M t ∈ Icc 0 N := by
  let k := ⌊t⌋₊
  have hkM : k ≤ M := Nat.floor_le_of_le ht.2
  have hl : (k : ℝ) ≤ t := Nat.floor_le ht.1
  have hr : t ≤ k + 1 := (Nat.lt_floor_add_one t).le
  rcases lt_or_eq_of_le hkM with hk | hkm
  · rw [walkLine_on_edge h hk hl hr]
    have ha := hb k hk.le
    have hb' := hb (k+1) hk
    constructor
    · nlinarith [mul_nonneg (show 0 ≤ t-k by linarith) hb'.1,
        mul_nonneg (show 0 ≤ 1-(t-k) by linarith) ha.1]
    · nlinarith [mul_nonneg (show 0 ≤ t-k by linarith) (sub_nonneg.mpr hb'.2),
        mul_nonneg (show 0 ≤ 1-(t-k) by linarith) (sub_nonneg.mpr ha.2)]
  · rw [hkm] at hl
    rw [walkLine_finished h hl]
    exact hb M le_rfl

theorem walkLine_reverses (h : ℕ → ℝ) (M : ℕ) (C : ℝ)
    (hstep : ∀ i < M, |h (i+1) - h i| ≤ 1)
    (hrev : ∀ i j, i ≤ j → j ≤ M → ∃ u v, i ≤ u ∧ u ≤ v ∧ v ≤ j ∧
      |h u - h j| ≤ C ∧ |h v - h i| ≤ C)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ M) :
    ∃ a b : ℝ, s ≤ a ∧ a ≤ b ∧ b ≤ t ∧
      |walkLine h M a - walkLine h M t| ≤ C + 2 ∧
      |walkLine h M b - walkLine h M s| ≤ C + 2 := by
  let i := ⌊s⌋₊
  let j := ⌊t⌋₊
  have hij : i ≤ j := Nat.floor_mono hst
  have hjM : j ≤ M := Nat.floor_le_of_le ht
  have his : (i : ℝ) ≤ s := Nat.floor_le hs
  have hsi : s ≤ i+1 := (Nat.lt_floor_add_one s).le
  have hjt : (j : ℝ) ≤ t := Nat.floor_le (hs.trans hst)
  have htj : t ≤ j+1 := (Nat.lt_floor_add_one t).le
  obtain ⟨u,v,hiu,huv,hvj,hu,hv⟩ := hrev i j hij hjM
  have hiu' : (i : ℝ) ≤ u := by exact_mod_cast hiu
  have huv' : (u : ℝ) ≤ v := by exact_mod_cast huv
  have hvj' : (v : ℝ) ≤ j := by exact_mod_cast hvj
  have hau := walkLine_edge_error h M hstep (huv.trans (hvj.trans hjM))
    (le_max_right s (u:ℝ)) (max_le (by linarith) (by linarith))
  have hbv := walkLine_edge_error h M hstep (hvj.trans hjM)
    (le_max_right s (v:ℝ)) (max_le (by linarith) (by linarith))
  have htj' := walkLine_edge_error h M hstep hjM hjt htj
  have hsi' := walkLine_edge_error h M hstep (hij.trans hjM) his hsi
  refine ⟨max s u,max s v,le_max_left _ _,max_le_max_left _ huv',max_le hst (hvj'.trans hjt),?_,?_⟩
  · rw [abs_le] at hau hu htj' ⊢
    constructor <;> linarith [hau.1,hau.2,hu.1,hu.2,htj'.1,htj'.2]
  · rw [abs_le] at hbv hv hsi' ⊢
    constructor <;> linarith [hbv.1,hbv.2,hv.1,hv.2,hsi'.1,hsi'.2]

theorem exists_crooked_surjection_of_walk_with_formula (h : ℕ → ℝ) (M : ℕ) (N C : ℝ)
    (hM : 0 < M) (hN : 0 < N) (hzero : h 0 = 0) (hend : h M = N)
    (hb : ∀ i ≤ M, h i ∈ Icc 0 N)
    (hstep : ∀ i < M, |h (i+1) - h i| ≤ 1)
    (hrev : ∀ i j, i ≤ j → j ≤ M → ∃ u v, i ≤ u ∧ u ≤ v ∧ v ≤ j ∧
      |h u - h j| ≤ C ∧ |h v - h i| ≤ C) :
    ∃ f : C(Interval,Interval), (∀ x, (f x).val = walkLine h M ((M : ℝ) * x.val) / N) ∧
      f ⟨0,by norm_num,zero_le_one⟩ = ⟨0,by norm_num,zero_le_one⟩ ∧
      f ⟨1,zero_le_one,by norm_num⟩ = ⟨1,zero_le_one,by norm_num⟩ ∧ Function.Surjective f ∧
      ∀ ε : ℝ, C + 2 < N * ε → EpsilonCrooked f ε := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hnorm (x : Interval) : (M : ℝ) * x.val ∈ Icc 0 (M : ℝ) :=
    ⟨mul_nonneg hM'.le x.property.1,by simpa using mul_le_mul_of_nonneg_left x.property.2 hM'.le⟩
  let f : C(Interval,Interval) :=
    { toFun := fun x =>
        ⟨walkLine h M ((M : ℝ) * x.val) / N,
          div_nonneg (walkLine_bounded h M N hb (hnorm x)).1 hN.le,
          (div_le_iff₀ hN).mpr (by simpa using (walkLine_bounded h M N hb (hnorm x)).2)⟩
      continuous_toFun := (((walkLine_continuous h M).comp
        (continuous_const.mul continuous_subtype_val)).div_const _).subtype_mk _ }
  let z : Interval := ⟨0,by norm_num,zero_le_one⟩
  let o : Interval := ⟨1,zero_le_one,by norm_num⟩
  have fz : f z = z := by
    apply Subtype.ext
    change walkLine h M ((M : ℝ) * 0) / N = 0
    rw [mul_zero, walkLine_on_edge h (k:=0) hM (by simp) (by simp), hzero]
    simp
  have fo : f o = o := by
    apply Subtype.ext
    change walkLine h M ((M : ℝ) * 1) / N = 1
    rw [mul_one,walkLine_finished h le_rfl,hend,div_self hN.ne']
  refine ⟨f,fun _ => rfl,fz,fo,?_,?_⟩
  · intro x
    have hr : IsPreconnected (range f) := by
      simpa using isPreconnected_univ.image f f.continuous.continuousOn
    have hz : z ∈ range f := ⟨z,fz⟩
    have ho : o ∈ range f := ⟨o,fo⟩
    exact hr.ordConnected.out hz ho (show x ∈ Icc z o from x.property)
  · intro ε hε s t hst
    let L : ℝ := M
    have hL : 0 < L := hM'
    have st : L * s.val ≤ L * t.val := mul_le_mul_of_nonneg_left hst hL.le
    obtain ⟨a,b,hsa,hab,hbt,ha,hb'⟩ :=
      walkLine_reverses h M C hstep hrev (hnorm s).1 st (hnorm t).2
    have hsa' : s.val ≤ a / L := (le_div_iff₀ hL).mpr (by simpa [mul_comm] using hsa)
    have hbt' : b / L ≤ t.val := (div_le_iff₀ hL).mpr (by simpa [mul_comm] using hbt)
    have hab' : a / L ≤ b / L := div_le_div_of_nonneg_right hab hL.le
    let u : Interval := ⟨a/L,s.property.1.trans hsa',(hab'.trans hbt').trans t.property.2⟩
    let v : Interval := ⟨b/L,(s.property.1.trans hsa').trans hab',hbt'.trans t.property.2⟩
    have hu : L * u.val = a := by change L * (a/L) = a; field_simp
    have hv : L * v.val = b := by change L * (b/L) = b; field_simp
    refine ⟨u,v,hsa',hab',hbt',?_,?_⟩
    · change |walkLine h M (L * u.val) / N - walkLine h M (L * t.val) / N| < ε
      rw [hu, ← sub_div,abs_div,abs_of_pos hN,div_lt_iff₀ hN]
      exact ha.trans_lt (by simpa [mul_comm] using hε)
    · change |walkLine h M (L * v.val) / N - walkLine h M (L * s.val) / N| < ε
      rw [hv, ← sub_div,abs_div,abs_of_pos hN,div_lt_iff₀ hN]
      exact hb'.trans_lt (by simpa [mul_comm] using hε)

theorem exists_crooked_surjection_of_walk (h : ℕ → ℝ) (M : ℕ) (N C : ℝ)
    (hM : 0 < M) (hN : 0 < N) (hzero : h 0 = 0) (hend : h M = N)
    (hb : ∀ i ≤ M, h i ∈ Icc 0 N)
    (hstep : ∀ i < M, |h (i+1) - h i| ≤ 1)
    (hrev : ∀ i j, i ≤ j → j ≤ M → ∃ u v, i ≤ u ∧ u ≤ v ∧ v ≤ j ∧
      |h u - h j| ≤ C ∧ |h v - h i| ≤ C) :
    ∃ f : C(Interval,Interval), Function.Surjective f ∧
      ∀ ε : ℝ, C + 2 < N * ε → EpsilonCrooked f ε := by
  obtain ⟨f,_,_,_,hs,hc⟩ := exists_crooked_surjection_of_walk_with_formula h M N C
    hM hN hzero hend hb hstep hrev
  exact ⟨f,hs,hc⟩

end OMA.S_mo_495605.CrookedLimits
end

/- Source module RoundedMesh -/
section
open Set
namespace OMA.S_mo_495605.CrookedLimits.PointedDiscretization

noncomputable def grid (m i : ℕ) (hm : 0 < m) : Interval :=
  ⟨(min i m : ℕ) / (m : ℝ), by positivity,
    (div_le_one (by exact_mod_cast hm)).mpr (by exact_mod_cast Nat.min_le_right i m)⟩

theorem grid_value {m i : ℕ} (hm : 0 < m) (hi : i ≤ m) :
    (grid m i hm).val = (i:ℝ)/m := by simp [grid, Nat.min_eq_left hi]

theorem grid_mul {m i : ℕ} (hm : 0 < m) (hi : i ≤ m) :
    (m:ℝ)*(grid m i hm).val = i := by
  rw [grid_value hm hi]; field_simp

def UniformSample (f : C(Interval,Interval)) (n m : ℕ) (s : ℕ → ℤ) : Prop :=
  ∀ (x : Interval) (i : ℕ), i ≤ m → |(m:ℝ)*x.val-i| ≤ 1 →
    |(n:ℝ)*(f x).val - (s i:ℝ)| < 5/8

theorem exists_uniform_sample (f : C(Interval,Interval)) (n : ℕ) :
    ∃ m : ℕ, 0 < m ∧ ∃ s : ℕ → ℤ, UniformSample f n m s := by
  let F (x : Interval) : ℝ := (n:ℝ)*(f x).val
  have hF : Continuous F := continuous_const.mul (continuous_subtype_val.comp f.continuous)
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hF) (1/8) (by norm_num)
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hδ
  let m := k+1
  have hm : 0 < m := Nat.succ_pos _
  have hM : (0:ℝ) < m := by exact_mod_cast hm
  have fine : 1/(m:ℝ)<δ := by simpa [m] using hk
  let s (i : ℕ) : ℤ := round (F (grid m i hm))
  refine ⟨m,hm,s,?_⟩
  intro x i hi hclose
  have dt : dist x (grid m i hm) ≤ 1/(m:ℝ) := by
    change |x.val-(grid m i hm).val| ≤ _
    rw [grid_value hm hi]
    have eqn : x.val - i/(m:ℝ) = ((m:ℝ)*x.val-i)/m := by field_simp
    rw [eqn,abs_div,abs_of_pos hM]
    exact div_le_div_of_nonneg_right hclose hM.le
  have osc : |F x-F (grid m i hm)| < 1/8 := hmod (dt.trans_lt fine)
  calc
    |F x-(s i:ℝ)| ≤ |F x-F (grid m i hm)|+|F (grid m i hm)-(s i:ℝ)| := abs_sub_le _ _ _
    _ < 5/8 := by linarith [abs_sub_round (F (grid m i hm))]

end OMA.S_mo_495605.CrookedLimits.PointedDiscretization
end

/- Source module RoundedWord -/
section
open Set
namespace OMA.S_mo_495605.CrookedLimits.PointedDiscretization

noncomputable def floorIndex (m : ℕ) (x : Interval) : ℕ := ⌊(m:ℝ)*x.val⌋₊

theorem floorIndex_le (m : ℕ) (x : Interval) : floorIndex m x ≤ m :=
  Nat.floor_le_of_le (by simpa using mul_le_mul_of_nonneg_left x.property.2 (Nat.cast_nonneg m : (0:ℝ) ≤ m))

theorem floorIndex_mono (m : ℕ) : Monotone (floorIndex m) :=
  fun _ _ h => Nat.floor_mono (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg m))

theorem floorIndex_grid {m i : ℕ} (hm : 0 < m) (hi : i ≤ m) :
    floorIndex m (grid m i hm) = i := by simp [floorIndex,grid_mul hm hi]

theorem floorIndex_cell (m : ℕ) (x : Interval) :
    (floorIndex m x : ℝ) ≤ (m:ℝ)*x.val ∧ (m:ℝ)*x.val < (floorIndex m x : ℝ)+1 :=
  ⟨Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) x.property.1),Nat.lt_floor_add_one _⟩

theorem UniformSample.vertex {f : C(Interval,Interval)} {n m : ℕ} {s : ℕ → ℤ}
    (sample : UniformSample f n m s) (hm : 0 < m) {i : ℕ} (hi : i ≤ m) :
    |(n:ℝ)*(f (grid m i hm)).val-(s i:ℝ)| < 5/8 :=
  sample _ i hi (by simp [grid_mul hm hi])

theorem UniformSample.atFloor {f : C(Interval,Interval)} {n m : ℕ} {s : ℕ → ℤ}
    (sample : UniformSample f n m s) (x : Interval) :
    |(n:ℝ)*(f x).val-(s (floorIndex m x):ℝ)| < 5/8 := by
  obtain ⟨h,h'⟩ := floorIndex_cell m x
  exact sample x _ (floorIndex_le m x) (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem UniformSample.bounds {f : C(Interval,Interval)} {n m : ℕ} {s : ℕ → ℤ}
    (sample : UniformSample f n m s) (hm : 0 < m) {i : ℕ} (hi : i ≤ m) :
    0 ≤ s i ∧ s i ≤ n := by
  obtain ⟨h,h'⟩ := abs_lt.mp (sample.vertex hm hi)
  have b := (f (grid m i hm)).property
  have lo := mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) b.1
  have up := mul_le_mul_of_nonneg_left b.2 (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have low : (-1:ℤ) < s i := by exact_mod_cast (show (-1:ℝ)<(s i:ℝ) by linarith)
  have high : s i < (n:ℤ)+1 := by exact_mod_cast (show (s i:ℝ)<(n:ℝ)+1 by linarith)
  omega

private theorem integer_near {a b : ℤ} {x y : ℝ} (hx : |x-a| < 5/8)
    (hy : |y-b| < 5/8) (hxy : |x-y| < 1/3) : |a-b| ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hx
  obtain ⟨h₃,h₄⟩ := abs_lt.mp hy
  obtain ⟨h₅,h₆⟩ := abs_lt.mp hxy
  have lo : b-2 < a := by exact_mod_cast (show (b:ℝ)-2 < a by linarith)
  have hi : a < b+2 := by exact_mod_cast (show (a:ℝ) < b+2 by linarith)
  exact abs_le.mpr ⟨by omega,by omega⟩

theorem UniformSample.step {f : C(Interval,Interval)} {n m : ℕ} {s : ℕ → ℤ}
    (sample : UniformSample f n m s) (hm : 0 < m) {i : ℕ} (hi : i < m) :
    |s (i+1)-s i| ≤ 1 := by
  exact integer_near (sample (grid m i hm) (i+1) hi (by
    rw [grid_mul hm hi.le]; push_cast; simp)) (sample.vertex hm hi.le) (by norm_num)

theorem UniformSample.start {f : C(Interval,Interval)} {n m : ℕ} {s : ℕ → ℤ}
    (sample : UniformSample f n m s) (h0 : f 0=0) : s 0=0 := by
  have h := sample 0 0 (Nat.zero_le _) (by norm_num)
  rw [h0] at h
  norm_num at h
  have b : |s 0| < (1:ℤ) := by exact_mod_cast (show |(s 0 : ℝ)| < 1 by linarith)
  obtain ⟨hl,hu⟩ := abs_lt.mp b
  omega

theorem UniformSample.onto {f : C(Interval,Interval)} {n m : ℕ} {s : ℕ → ℤ}
    (sample : UniformSample f n m s) (hn : 0 < n) (onto : Function.Surjective f)
    (j : ℤ) (hj : 0 ≤ j) (hj' : j ≤ n) : ∃ i ≤ m, s i = j := by
  have hN : (0:ℝ)<n := Nat.cast_pos.mpr hn
  let y : Interval := ⟨(j:ℝ)/n,div_nonneg (by exact_mod_cast hj) hN.le,
    (div_le_one hN).mpr (by exact_mod_cast hj')⟩
  obtain ⟨x,hx⟩ := onto y
  have hs := sample.atFloor x
  rw [hx] at hs
  have hy : (n:ℝ)*y.val = j := by dsimp [y]; field_simp
  rw [hy] at hs
  have q : |j-s (floorIndex m x)| < (1:ℤ) := by
    exact_mod_cast (show |(j:ℝ)-(s (floorIndex m x):ℝ)|<1 by linarith)
  obtain ⟨ql,qr⟩ := abs_lt.mp q
  exact ⟨floorIndex m x,floorIndex_le m x,by omega⟩

theorem UniformSample.crooked {f : C(Interval,Interval)} {n m : ℕ} {s : ℕ → ℤ}
    (sample : UniformSample f n m s) (hm : 0 < m) (hn : 0 < n)
    (crooked : EpsilonCrooked f (1/(4*(n:ℝ)))) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) :
    ∃ u v, i ≤ u ∧ u ≤ v ∧ v ≤ j ∧ |s u-s j| ≤ 1 ∧ |s v-s i| ≤ 1 := by
  have hi := hij.trans hj
  have le : grid m i hm ≤ grid m j hm := by
    change (grid m i hm).val ≤ (grid m j hm).val
    rw [grid_value hm hi,grid_value hm hj]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hij) (Nat.cast_nonneg _)
  obtain ⟨a,b,ha,hab,hb,hd₁,hd₂⟩ := crooked _ _ le
  have scaled (x y : Interval) (h : dist (f x) (f y) < 1/(4*(n:ℝ))) :
      |(n:ℝ)*(f x).val-(n:ℝ)*(f y).val| < 1/3 := by
    change |(f x).val-(f y).val| < _ at h
    have hh := (lt_div_iff₀ (show (0:ℝ)<4*n by positivity)).mp h
    rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg n)]
    nlinarith
  refine ⟨floorIndex m a,floorIndex m b,?_,floorIndex_mono m hab,?_,
    integer_near (sample.atFloor a) (sample.vertex hm hj) (scaled _ _ hd₁),
    integer_near (sample.atFloor b) (sample.vertex hm hi) (scaled _ _ hd₂)⟩
  · simpa only [floorIndex_grid hm hi] using floorIndex_mono m ha
  · simpa only [floorIndex_grid hm hj] using floorIndex_mono m hb

end OMA.S_mo_495605.CrookedLimits.PointedDiscretization
end

/- Source module PointedRound -/
section
open Set
namespace OMA.S_mo_495605.CrookedLimits.PointedDiscretization

private theorem affine_between (a b t : ℝ) (hl : 0 ≤ t) (hr : t ≤ 1) :
    (a ≤ a+(b-a)*t ∧ a+(b-a)*t ≤ b) ∨ (b ≤ a+(b-a)*t ∧ a+(b-a)*t ≤ a) := by
  rcases le_total a b with h|h
  · left; constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr h) hl,
      mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hr)]
  · right; constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr h) hl,
      mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hr)]

theorem UniformSample.interpolation {f : C(Interval,Interval)} {n m : ℕ} {s : ℕ → ℤ}
    (sample : UniformSample f n m s) (hn : 0 < n) (x : Interval) :
    |walkLine (fun i => (s i:ℝ)) m ((m:ℝ)*x.val)/n - (f x).val| < 5/(8*(n:ℝ)) := by
  let k := floorIndex m x
  have hk : k ≤ m := floorIndex_le m x
  obtain ⟨hl,hr⟩ := floorIndex_cell m x
  change (k:ℝ) ≤ (m:ℝ)*x.val at hl
  change (m:ℝ)*x.val < (k:ℝ)+1 at hr
  have hraw : |(n:ℝ)*(f x).val - walkLine (fun i => (s i:ℝ)) m ((m:ℝ)*x.val)| < 5/8 := by
    have hleft := sample.atFloor x
    change |(n:ℝ)*(f x).val-(s k:ℝ)|<5/8 at hleft
    rcases lt_or_eq_of_le hk with h|he
    · have hright := sample x (k+1) h (by push_cast; exact abs_le.mpr ⟨by linarith,by linarith⟩)
      rw [walkLine_on_edge _ h hl hr.le]
      obtain ⟨l,l'⟩ := abs_lt.mp hleft
      obtain ⟨r,r'⟩ := abs_lt.mp hright
      rcases affine_between (s k) (s (k+1)) ((m:ℝ)*x.val-k) (by linarith) (by linarith) with ab|ba <;>
        exact abs_lt.mpr ⟨by linarith,by linarith⟩
    · rw [walkLine_finished _ (he ▸ hl),← he]; exact hleft
  have hN : (0:ℝ)<n := Nat.cast_pos.mpr hn
  rw [abs_sub_comm] at hraw
  let A := walkLine (fun i => (s i:ℝ)) m ((m:ℝ)*x.val)
  change |A-(n:ℝ)*(f x).val| < 5/8 at hraw
  have eqn : A/(n:ℝ)-(f x).val = (A-(n:ℝ)*(f x).val)/n := by field_simp
  change |A/(n:ℝ)-(f x).val| < 5/(8*(n:ℝ))
  rw [eqn,abs_div,abs_of_pos hN,← div_div]
  exact (div_lt_div_iff_of_pos_right hN).mpr hraw

theorem pointed_simplicial_approximation (f : C(Interval,Interval)) (n : ℕ)
    (hn : 0 < n) (f0 : f 0=0) (fs : Function.Surjective f)
    (fc : EpsilonCrooked f (1/(4*(n:ℝ)))) :
    ∃ (m : ℕ) (s : ℕ → ℤ), 0 < m ∧ s 0 = 0 ∧
      (∀ i ≤ m, 0 ≤ s i ∧ s i ≤ n) ∧
      (∀ i < m, |s (i+1)-s i| ≤ 1) ∧
      (∀ j : ℤ, 0 ≤ j → j ≤ n → ∃ i ≤ m, s i=j) ∧
      (∀ i j, i ≤ j → j ≤ m → ∃ u v, i ≤ u ∧ u ≤ v ∧ v ≤ j ∧
        |s u-s j| ≤ 1 ∧ |s v-s i| ≤ 1) ∧
      ∀ x : Interval, |walkLine (fun i => (s i:ℝ)) m ((m:ℝ)*x.val)/n-(f x).val| < 5/(8*(n:ℝ)) := by
  obtain ⟨m,hm,s,sample⟩ := exists_uniform_sample f n
  exact ⟨m,s,hm,sample.start f0,fun _ hi => sample.bounds hm hi,fun _ hi => sample.step hm hi,
    sample.onto hn fs,fun _ _ hi hj => sample.crooked hm hn fc hi hj,sample.interpolation hn⟩

end OMA.S_mo_495605.CrookedLimits.PointedDiscretization
end

/- Source module NormalizedWord -/
section
open Set
namespace OMA.S_mo_495605.CrookedLimits.PointedDiscretization

theorem walkLine_congr {m : ℕ} {a b : ℕ → ℝ} (he : ∀ i ≤ m, a i=b i) :
    walkLine a m = walkLine b m := by
  induction m with
  | zero => funext t; exact he 0 le_rfl
  | succ m ih =>
    funext t
    rw [walkLine_succ_apply,walkLine_succ_apply,he (m+1) le_rfl,he m (by omega),
      ih (fun i hi => he i (by omega))]

theorem raw_vertex (a : ℕ → ℝ) (m i : ℕ) (hi : i ≤ m) :
    walkLine a m (i:ℝ) = a i := by
  rcases lt_or_eq_of_le hi with h|rfl
  · rw [walkLine_on_edge a h le_rfl (by linarith),sub_self,mul_zero,add_zero]
  · exact walkLine_finished _ le_rfl

theorem raw_bounded (a : ℕ → ℝ) (m : ℕ) (b : ℝ) (bound : ∀ i ≤ m, a i ∈ Icc 0 b)
    {x : ℝ} (hx : x ∈ Icc 0 (m:ℝ)) : walkLine a m x ∈ Icc 0 b :=
  walkLine_bounded a m b bound hx

theorem raw_continuous (a : ℕ → ℝ) (m : ℕ) : Continuous (walkLine a m) :=
  walkLine_continuous _ _

noncomputable def normalizedWord (m b : ℕ) (hb : 0 < b) (a : ℕ → ℝ)
    (bounded : ∀ i ≤ m, a i ∈ Icc 0 (b:ℝ)) : C(Interval,Interval) := by
  let R (x : Interval) := walkLine a m ((m:ℝ)*x.val)
  have range (x : Interval) : R x ∈ Icc 0 (b:ℝ) :=
    raw_bounded a m b bounded ⟨mul_nonneg (Nat.cast_nonneg _) x.2.1,
      by simpa using mul_le_mul_of_nonneg_left x.2.2 (Nat.cast_nonneg m : 0 ≤ (m:ℝ))⟩
  exact ⟨fun x => ⟨R x / b,div_nonneg (range x).1 (Nat.cast_nonneg _),
    (div_le_one (Nat.cast_pos.mpr hb : (0:ℝ)<b)).mpr (range x).2⟩,
    ((raw_continuous a m).comp (continuous_const.mul continuous_subtype_val) |>.div_const _).subtype_mk _⟩

theorem normalizedWord_vertex (m b : ℕ) (hm : 0 < m) (hb : 0 < b) (a : ℕ → ℝ)
    (bounded : ∀ i ≤ m, a i ∈ Icc 0 (b:ℝ)) {i : ℕ} (hi : i ≤ m) :
    ((normalizedWord m b hb a bounded) (grid m i hm)).val = a i / b := by
  change walkLine a m ((m:ℝ)*(grid m i hm).val)/b = _
  rw [grid_mul hm hi,raw_vertex _ _ _ hi]

theorem raw_cell (a : ℕ → ℝ) {i m : ℕ} (hi : i < m) {t : ℝ} (hl : (i:ℝ) ≤ t) (hr : t ≤ i+1) :
    walkLine a m t = a i + (a (i+1)-a i)*(t-i) := walkLine_on_edge a hi hl hr

end OMA.S_mo_495605.CrookedLimits.PointedDiscretization
end

/- Source module CrookedWalk -/
section
namespace OMA.S_mo_495605.CrookedLimits

def UpCut (w : ℕ → ℤ) (i j : ℕ) : Prop :=
  ∃ u v, i ≤ u ∧ u ≤ v ∧ v ≤ j ∧ w j ≤ w u + 1 ∧ w v ≤ w i + 1

def CutsOn (w : ℕ → ℤ) (a b : ℕ) : Prop :=
  ∀ i j, a ≤ i → i ≤ j → j ≤ b → UpCut w i j

theorem extend_cut {w : ℕ → ℤ} {i j a b : ℕ} (ha : i ≤ a) (hb : b ≤ j)
    (hlo : w a ≤ w i) (hhi : w j ≤ w b) (h : UpCut w a b) : UpCut w i j := by
  obtain ⟨u,v,hu,huv,hv,hh,hl⟩ := h
  exact ⟨u,v,by omega,huv,by omega,by omega,by omega⟩

theorem shift_cuts {w g : ℕ → ℤ} (k N : ℕ) (c : ℤ)
    (hmap : ∀ j ≤ N, w (k+j) = c + g j) (h : CutsOn g 0 N) :
    CutsOn w k (k+N) := by
  rintro i j hki hij hj
  obtain ⟨u,v,hu,huv,hv,hhi,hlo⟩ := h (i-k) (j-k) (by omega) (by omega) (by omega)
  have hi' : w i = c + g (i-k) := by simpa only [Nat.add_sub_of_le hki] using hmap (i-k) (by omega)
  have hj' : w j = c + g (j-k) := by simpa only [Nat.add_sub_of_le (by omega : k ≤ j)] using hmap (j-k) (by omega)
  refine ⟨k+u,k+v,by omega,by omega,by omega,?_,?_⟩
  · rw [hj',hmap u (by omega)]; omega
  · rw [hi',hmap v (by omega)]; omega

theorem three_segments {w : ℕ → ℤ} {a b c : ℕ}
    (h1 : CutsOn w 0 a) (h2 : CutsOn w a b) (h3 : CutsOn w b c)
    (h12 : ∀ i j, i ≤ a → a ≤ j → j ≤ b → UpCut w i j)
    (h23 : ∀ i j, a ≤ i → i ≤ b → b ≤ j → j ≤ c → UpCut w i j)
    (h13 : ∀ i j, i ≤ a → b ≤ j → j ≤ c → UpCut w i j) :
    CutsOn w 0 c := by
  intro i j _ hij hc
  by_cases hja : j ≤ a
  · exact h1 i j (by omega) hij hja
  by_cases hia : i ≤ a
  · by_cases hjb : j ≤ b
    · exact h12 i j hia (by omega) hjb
    · exact h13 i j hia (by omega) hc
  by_cases hjb : j ≤ b
  · exact h2 i j (by omega) hij hjb
  by_cases hib : i ≤ b
  · exact h23 i j (by omega) hib (by omega) hc
  exact h3 i j (by omega) hij hc

structure BendWalk (N : ℕ) where
  length : ℕ
  height : ℕ → ℤ
  start : height 0 = 0
  finish : height length = (N : ℤ)
  bounds : ∀ i ≤ length, 0 ≤ height i ∧ height i ≤ (N : ℤ)
  step : ∀ i < length, |height (i+1) - height i| ≤ 1
  up : CutsOn height 0 length
  down : CutsOn (fun i => -height i) 0 length

def baseWalk (n : ℕ) (hn : n ≤ 1) : BendWalk n := by
  let w (i : ℕ) : ℤ := if i = 0 then 0 else n
  have hb (i : ℕ) : 0 ≤ w i ∧ w i ≤ (n : ℤ) := by dsimp [w]; split <;> omega
  refine ⟨1,w,by simp [w],by simp [w],fun i _ => hb i,?_,?_,?_⟩
  · intro i _; rw [abs_le]; have := hb i; have := hb (i+1); omega
  · intro i j _ hij _; exact ⟨i,i,le_rfl,le_rfl,hij,by have := hb i; have := hb j; omega,by omega⟩
  · intro i j _ hij _; exact ⟨i,i,le_rfl,le_rfl,hij,by have := hb i; have := hb j; dsimp; omega,by dsimp; omega⟩

def bendStep {n : ℕ} (A : BendWalk (n+1)) (B : BendWalk n) : BendWalk (n+2) := by
  let a := A.length
  let b := a+B.length
  let c := b+A.length
  let m : ℤ := (n : ℤ)+1
  let w (i : ℕ) : ℤ :=
    if i ≤ a then A.height i else if i ≤ b then m - B.height (i-a) else 1 + A.height (i-b)
  have hab : a ≤ b := by dsimp [b]; omega
  have hbc : b ≤ c := by dsimp [c]; omega
  have w1 (i : ℕ) (hi : i ≤ a) : w i = A.height i := by simp [w,hi]
  have wa : w a = m := by rw [w1 a le_rfl,A.finish]; simp [m]
  have w2 (i : ℕ) (hi : i ≤ B.length) : w (a+i) = m - B.height i := by
    rcases Nat.eq_zero_or_pos i with rfl | hip
    · simpa [B.start] using wa
    · simp [w,show ¬ a+i ≤ a by omega, show a+i ≤ b by dsimp [b]; omega]
  have wb : w b = 1 := by rw [show b = a+B.length from rfl,w2 _ le_rfl,B.finish]; dsimp [m]; omega
  have w3 (i : ℕ) (hi : i ≤ A.length) : w (b+i) = 1+A.height i := by
    rcases Nat.eq_zero_or_pos i with rfl | hip
    · simpa [A.start] using wb
    · simp [w,show ¬ b+i ≤ a by omega,show ¬ b+i ≤ b by omega]
  have hmid (i : ℕ) (hi : a ≤ i) (hj : i ≤ b) : 1 ≤ w i ∧ w i ≤ m := by
    have he : a+(i-a) = i := by omega
    have hle : i-a ≤ B.length := by dsimp [b] at hj; omega
    have := B.bounds _ hle
    rw [← he,w2 _ hle]; dsimp [m]; omega
  have hleft (i : ℕ) (hi : i ≤ a) : 0 ≤ w i ∧ w i ≤ m := by
    rw [w1 _ hi]; simpa [m] using A.bounds i hi
  have hright (i : ℕ) (hi : b ≤ i) (hj : i ≤ c) : 1 ≤ w i ∧ w i ≤ m+1 := by
    have he : b+(i-b) = i := by omega
    have hle : i-b ≤ A.length := by dsimp [c] at hj; omega
    have := A.bounds _ hle
    rw [← he,w3 _ hle]; dsimp [m]; omega
  have uw1 : CutsOn w 0 a := by simpa only [Nat.zero_add] using shift_cuts 0 a 0 (by simpa only [Nat.zero_add,zero_add] using w1) A.up
  have uw2 : CutsOn w a b := shift_cuts a B.length m (fun i hi => by simpa only [sub_eq_add_neg] using w2 i hi) B.down
  have uw3 : CutsOn w b c := shift_cuts b A.length 1 w3 A.up
  let v (i : ℕ) := -w i
  have vw1 : CutsOn v 0 a := by simpa only [Nat.zero_add] using shift_cuts 0 a 0 (fun i hi => by simp [v,w1 i hi]) A.down
  have vw2 : CutsOn v a b := shift_cuts a B.length (-m)
    (fun i hi => by dsimp [v]; rw [w2 i hi]; omega) B.up
  have vw3 : CutsOn v b c := shift_cuts b A.length (-1)
    (fun i hi => by dsimp [v]; rw [w3 i hi]; omega) A.down
  have hup : CutsOn w 0 c := by
    apply three_segments uw1 uw2 uw3
    · intro i j hi hj hk
      exact extend_cut le_rfl hj le_rfl (by rw [wa]; exact (hmid j hj hk).2) (uw1 i a (by omega) hi le_rfl)
    · intro i j hi hbi hj hc
      exact extend_cut hbi le_rfl (by rw [wb]; exact (hmid i hi hbi).1) le_rfl (uw3 b j le_rfl hj hc)
    · intro i j hi hj hc
      refine ⟨a,b,hi,hab,hj,?_,?_⟩
      · rw [wa]; exact (hright j hj hc).2
      · rw [wb]; have := (hleft i hi).1; omega
  have hdown : CutsOn v 0 c := by
    apply three_segments vw1 vw2 vw3
    · intro i j hi hj hk
      apply extend_cut hi le_rfl _ le_rfl (vw2 a j le_rfl hj hk)
      dsimp [v]; rw [wa]; have := (hleft i hi).2; omega
    · intro i j hi hbi hj hc
      apply extend_cut le_rfl hj le_rfl _ (vw2 i b hi hbi le_rfl)
      dsimp [v]; rw [wb]; have := (hright j hj hc).1; omega
    · intro i j hi hj hc
      apply extend_cut hi hj _ _ (vw2 a b le_rfl hab le_rfl)
      · dsimp [v]; rw [wa]; have := (hleft i hi).2; omega
      · dsimp [v]; rw [wb]; have := (hright j hj hc).1; omega
  refine ⟨c,w,by rw [w1 0 (by omega),A.start],?_,?_,?_,hup,hdown⟩
  · rw [show c = b+A.length from rfl,w3 _ le_rfl,A.finish]; omega
  · intro i hi; by_cases ha : i ≤ a
    · have := hleft i ha; dsimp [m] at this; omega
    by_cases hb : i ≤ b
    · have := hmid i (by omega) hb; dsimp [m] at this; omega
    · have := hright i (by omega) hi; dsimp [m] at this; omega
  · intro i hi; by_cases ha : i < a
    · rw [w1 (i+1) (by omega),w1 i ha.le]; exact A.step i ha
    by_cases hb : i < b
    · have hlen : i-a < B.length := by dsimp [b] at hb; omega
      have he : w i = m - B.height (i-a) := by simpa only [Nat.add_sub_of_le (by omega : a ≤ i)] using w2 (i-a) hlen.le
      have he' : w (i+1) = m - B.height ((i-a)+1) := by rw [← w2 ((i-a)+1) (by omega)]; congr 1; omega
      rw [he,he',abs_le]; have ht := abs_le.mp (B.step (i-a) hlen); omega
    · have hlen : i-b < A.length := by dsimp [c] at hi; omega
      have he : w i = 1 + A.height (i-b) := by simpa only [Nat.add_sub_of_le (by omega : b ≤ i)] using w3 (i-b) hlen.le
      have he' : w (i+1) = 1 + A.height ((i-b)+1) := by rw [← w3 ((i-b)+1) (by omega)]; congr 1; omega
      rw [he,he',abs_le]; have ht := abs_le.mp (A.step (i-b) hlen); omega

def bendWalk : (n : ℕ) → BendWalk n
  | 0 => baseWalk 0 (by omega)
  | 1 => baseWalk 1 (by omega)
  | n+2 => bendStep (bendWalk (n+1)) (bendWalk n)

end OMA.S_mo_495605.CrookedLimits
end

/- Source module Reflection -/
section
namespace OMA.S_mo_495605.CrookedLimits

def ReversalSymmetric {n : ℕ} (W : BendWalk n) : Prop :=
  ∀ i ≤ W.length, W.height (W.length-i) = (n : ℤ) - W.height i

private theorem bendStartLeg {n : ℕ} (A : BendWalk (n+1)) (B : BendWalk n)
    (i : ℕ) (h : i ≤ A.length) : (bendStep A B).height i = A.height i := by
  change (if i ≤ A.length then A.height i else _) = A.height i
  rw [if_pos h]

private theorem bendMiddleLeg {n : ℕ} (A : BendWalk (n+1)) (B : BendWalk n)
    (i : ℕ) (h : i ≤ B.length) :
    (bendStep A B).height (A.length + i) = n + 1 - B.height i := by
  cases i with
  | zero => simp [bendStartLeg, A.finish,B.start]
  | succ k =>
    change (if _ then _ else if _ then _ else _) = _
    rw [if_neg (by omega),if_pos (by omega)]
    simp only [Nat.add_sub_cancel_left]

private theorem bendLastLeg {n : ℕ} (A : BendWalk (n+1)) (B : BendWalk n)
    (i : ℕ) (h : i ≤ A.length) :
    (bendStep A B).height (A.length+B.length+i) = 1 + A.height i := by
  cases i with
  | zero =>
    change (bendStep A B).height (A.length+B.length) = 1+A.height 0
    rw [bendMiddleLeg A B B.length le_rfl,B.finish,A.start]
    omega
  | succ k =>
    change (if _ then _ else if _ then _ else _) = _
    rw [if_neg (by omega),if_neg (by omega)]
    simp only [Nat.add_sub_cancel_left]

private theorem bendStep_symmetric {n : ℕ} (A : BendWalk (n+1)) (B : BendWalk n)
    (hA : ReversalSymmetric A) (hB : ReversalSymmetric B) :
    ReversalSymmetric (bendStep A B) := by
  intro i hi
  change i ≤ A.length + B.length + A.length at hi
  change (bendStep A B).height (A.length+B.length+A.length-i) = _
  by_cases hleft : i ≤ A.length
  · rw [show A.length+B.length+A.length-i = A.length+B.length+(A.length-i) by omega,
      bendLastLeg A B _ (by omega),bendStartLeg A B _ hleft,hA i hleft]
    omega
  by_cases hmiddle : i ≤ A.length+B.length
  · let j := i-A.length
    have hj : j ≤ B.length := by dsimp [j]; omega
    have hi' : i = A.length+j := by dsimp [j]; omega
    rw [show A.length+B.length+A.length-i = A.length+(B.length-j) by omega,
      bendMiddleLeg A B _ (by omega),hB j hj]
    rw [hi',bendMiddleLeg A B j hj]
    omega
  · let j := i-(A.length+B.length)
    have hj : j ≤ A.length := by dsimp [j]; omega
    have hi' : i = A.length+B.length+j := by dsimp [j]; omega
    rw [show A.length+B.length+A.length-i = A.length-j by omega,
      bendStartLeg A B _ (by omega),hA j hj]
    rw [hi',bendLastLeg A B j hj]
    omega

private theorem baseWalk_symmetric (n : ℕ) (hn : n ≤ 1) : ReversalSymmetric (baseWalk n hn) := by
  intro i hi
  change i ≤ 1 at hi
  interval_cases i <;> simp [baseWalk]

theorem bendWalk_symmetric : ∀ n, ReversalSymmetric (bendWalk n)
  | 0 => baseWalk_symmetric 0 (by omega)
  | 1 => baseWalk_symmetric 1 (by omega)
  | n+2 => bendStep_symmetric _ _ (bendWalk_symmetric (n+1)) (bendWalk_symmetric n)

private theorem completed_value (h : ℕ → ℝ) {m : ℕ} {t : ℝ} (ht : (m : ℝ) ≤ t) :
    walkLine h m t = h m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hm : (m : ℝ) + 1 ≤ t := by simpa using ht
    change walkLine h m t + (h (m+1)-h m)*min 1 (max 0 (t-m)) = _
    rw [ih (by linarith),max_eq_right (by linarith),min_eq_left (by linarith)]
    ring

private theorem cell_value (h : ℕ → ℝ) {k m : ℕ} (hk : k < m) {t : ℝ}
    (hl : (k : ℝ) ≤ t) (hr : t ≤ k+1) :
    walkLine h m t = h k + (h (k+1) - h k) * (t-k) := by
  induction m with
  | zero => omega
  | succ m ih =>
    change walkLine h m t + (h (m+1)-h m)*min 1 (max 0 (t-m)) = _
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hkm | rfl
    · have hm : t ≤ (m : ℝ) := hr.trans (by exact_mod_cast hkm)
      rw [max_eq_left (sub_nonpos.mpr hm), min_eq_right zero_le_one,mul_zero,add_zero,ih hkm]
    · rw [completed_value h hl,max_eq_right (sub_nonneg.mpr hl),min_eq_right (by linarith)]

theorem walkLine_reflection (h : ℕ → ℝ) (m : ℕ) (H : ℝ)
    (hs : ∀ i ≤ m, h (m-i) = H - h i) {t : ℝ} (ht0 : 0 ≤ t) (htM : t ≤ m) :
    walkLine h m (m-t) = H - walkLine h m t := by
  rcases eq_or_lt_of_le htM with rfl | ht
  · simp only [sub_self]
    have hz : walkLine h m 0 = h 0 := by
      cases m with
      | zero => rfl
      | succ k => rw [cell_value h (Nat.zero_lt_succ k) (by simp) (by simp)]; simp
    rw [hz,completed_value h le_rfl]
    have := hs 0 (Nat.zero_le _)
    simp only [Nat.sub_zero] at this
    linarith
  · let k := ⌊t⌋₊
    have hk : k < m := (Nat.floor_lt ht0).mpr ht
    have hl : (k : ℝ) ≤ t := Nat.floor_le ht0
    have hr : t ≤ (k : ℝ)+1 := (Nat.lt_floor_add_one t).le
    let j := m-(k+1)
    have hkm : k+1 ≤ m := hk
    have hj : j < m := by dsimp [j]; omega
    have jc : (j : ℝ) = (m : ℝ) - ((k : ℝ)+1) := by
      dsimp [j]; rw [Nat.cast_sub hkm,Nat.cast_add,Nat.cast_one]
    have sj : h j = H - h (k+1) := hs (k+1) hkm
    have sj1 : h (j+1) = H - h k := by
      rw [show j+1=m-k by dsimp [j];omega]
      exact hs k hk.le
    rw [cell_value h (k:=j) hj (by linarith) (by linarith), cell_value h hk hl hr,sj,sj1,jc]
    ring

theorem bendWalk_interpolant_reflection (n : ℕ) {t : ℝ}
    (ht0 : 0 ≤ t) (htL : t ≤ (bendWalk n).length) :
    walkLine (fun i => ((bendWalk n).height i : ℝ)) (bendWalk n).length
      ((bendWalk n).length-t) = n -
        walkLine (fun i => ((bendWalk n).height i : ℝ)) (bendWalk n).length t := by
  apply walkLine_reflection _ _ _ _ ht0 htL
  intro i hi
  exact_mod_cast bendWalk_symmetric n i hi

end OMA.S_mo_495605.CrookedLimits
end

/- Source module StandardBend -/
section
namespace OMA.S_mo_495605.CrookedLimits.StandardFactor

def vertex : BendWalk 0 := by
  refine ⟨0,fun _ => 0,rfl,rfl,by simp,by simp,?_,?_⟩ <;>
    intro i j hi hij hj <;> exact ⟨i,i,le_rfl,le_rfl,hij,by simp,by simp⟩

def standard : (n : ℕ) → BendWalk n
  | 0 => vertex
  | 1 => baseWalk 1 (by decide)
  | n+2 => bendStep (standard (n+1)) (standard n)

theorem symmetric : ∀ n, ReversalSymmetric (standard n)
  | 0 => by intro i hi; change (0:ℤ) = 0-0; decide
  | 1 => baseWalk_symmetric 1 (by decide)
  | n+2 => bendStep_symmetric _ _ (symmetric (n+1)) (symmetric n)

theorem left_leg {n i : ℕ} (hi : i ≤ (standard (n+1)).length) :
    (standard (n+2)).height i = (standard (n+1)).height i := bendStartLeg _ _ i hi

theorem middle_leg {n i : ℕ} (hi : i ≤ (standard n).length) :
    (standard (n+2)).height ((standard (n+1)).length+i) =
      (n:ℤ)+1 - (standard n).height i := bendMiddleLeg _ _ i hi

theorem right_leg {n i : ℕ} (hi : i ≤ (standard (n+1)).length) :
    (standard (n+2)).height ((standard (n+1)).length+(standard n).length+i) =
      1 + (standard (n+1)).height i := bendLastLeg _ _ i hi

theorem below_last (n i : ℕ) (hi : i < (standard (n+1)).length) :
    (standard (n+1)).height i < ((n+1 : ℕ) : ℤ) := by
  induction n generalizing i with
  | zero =>
    change i < 1 at hi
    have : i = 0 := by omega
    subst i; decide
  | succ n ih =>
    let A := standard (n+1)
    let B := standard n
    change i < A.length + B.length + A.length at hi
    change (if i ≤ A.length then A.height i else if i ≤ A.length+B.length
      then (n : ℤ)+1-B.height (i-A.length) else 1+A.height (i-(A.length+B.length))) < _
    by_cases hA : i ≤ A.length
    · rw [if_pos hA]
      have hb := (A.bounds i hA).2; omega
    · rw [if_neg hA]
      by_cases hB : i ≤ A.length+B.length
      · rw [if_pos hB]
        have hb := (B.bounds (i-A.length) (by omega)).1; omega
      · rw [if_neg hB]
        have hloc := ih (i-(A.length+B.length)) (by change _ < A.length; omega)
        change A.height _ < _ at hloc; omega

theorem only_last {n i : ℕ} (hi : i ≤ (standard n).length) (hv : (standard n).height i = n) :
    i = (standard n).length := by
  cases n with
  | zero => change i ≤ 0 at hi; change i = 0; omega
  | succ n =>
    by_contra h
    exact (ne_of_lt (below_last n i (by omega))) hv

theorem only_first {n i : ℕ} (hi : i ≤ (standard n).length) (hv : (standard n).height i = 0) :
    i = 0 := by
  have h := symmetric n i hi
  rw [hv,sub_zero] at h
  have := only_last (Nat.sub_le _ _) h
  omega

structure Factors (n : ℕ) (f : ℕ → ℤ) (a b : ℕ) where
  atTime : ℕ → ℕ
  bounded : ∀ i, a ≤ i → i ≤ b → atTime i ≤ (standard n).length
  correct : ∀ i, a ≤ i → i ≤ b → (standard n).height (atTime i) = f i
  step : ∀ i, a ≤ i → i < b → atTime i ≤ atTime (i+1)+1 ∧ atTime (i+1) ≤ atTime i+1

theorem Factors.at_min {n a b i : ℕ} {f : ℕ → ℤ} (p : Factors n f a b)
    (ha : a ≤ i) (hb : i ≤ b) (v : f i = 0) : p.atTime i = 0 :=
  only_first (p.bounded i ha hb) ((p.correct i ha hb).trans v)

theorem Factors.at_max {n a b i : ℕ} {f : ℕ → ℤ} (p : Factors n f a b)
    (ha : a ≤ i) (hb : i ≤ b) (v : f i = n) : p.atTime i = (standard n).length :=
  only_last (p.bounded i ha hb) ((p.correct i ha hb).trans v)

def Factors.join {n a k b : ℕ} {f : ℕ → ℤ} (p : Factors n f a k) (q : Factors n f k b)
    (same : p.atTime k = q.atTime k) : Factors n f a b := by
  let h (i : ℕ) := if i ≤ k then p.atTime i else q.atTime i
  have hl (i : ℕ) (h' : i ≤ k) : h i = p.atTime i := if_pos h'
  have hr (i : ℕ) (h' : k ≤ i) : h i = q.atTime i := by
    rcases eq_or_lt_of_le h' with rfl | hi
    · exact (hl _ le_rfl).trans same
    · exact if_neg (by omega)
  refine ⟨h,?_,?_,?_⟩
  · intro i hi hj
    by_cases h' : i ≤ k
    · rw [hl i h']; exact p.bounded i hi h'
    · rw [hr i (by omega)]; exact q.bounded i (by omega) hj
  · intro i hi hj
    by_cases h' : i ≤ k
    · rw [hl i h']; exact p.correct i hi h'
    · rw [hr i (by omega)]; exact q.correct i (by omega) hj
  · intro i hi hj
    by_cases h' : i < k
    · rw [hl i h'.le,hl (i+1) (by omega)]; exact p.step i hi h'
    · rw [hr i (by omega),hr (i+1) (by omega)]; exact q.step i (by omega) hj

def Factors.left {n a b : ℕ} {f : ℕ → ℤ} (p : Factors (n+1) f a b) : Factors (n+2) f a b := by
  refine ⟨p.atTime,?_,?_,p.step⟩
  · intro i ha hb; have := p.bounded i ha hb
    change _ ≤ (standard (n+1)).length+(standard n).length+(standard (n+1)).length
    omega
  · intro i ha hb; rw [left_leg (p.bounded i ha hb),p.correct i ha hb]

def Factors.middle {n a b : ℕ} {f : ℕ → ℤ} (p : Factors n (fun i => (n:ℤ)+1-f i) a b) :
    Factors (n+2) f a b := by
  refine ⟨fun i => (standard (n+1)).length+p.atTime i,?_,?_,?_⟩
  · intro i ha hb; have := p.bounded i ha hb
    change _ ≤ (standard (n+1)).length+(standard n).length+(standard (n+1)).length
    omega
  · intro i ha hb
    rw [middle_leg (p.bounded i ha hb),p.correct i ha hb]; omega
  · intro i ha hb
    obtain ⟨u,v⟩ := p.step i ha hb; omega

def Factors.right {n a b : ℕ} {f : ℕ → ℤ} (p : Factors (n+1) (fun i => f i-1) a b) :
    Factors (n+2) f a b := by
  refine ⟨fun i => (standard (n+1)).length+(standard n).length+p.atTime i,?_,?_,?_⟩
  · intro i ha hb; have := p.bounded i ha hb
    change _ ≤ (standard (n+1)).length+(standard n).length+(standard (n+1)).length
    omega
  · intro i ha hb
    rw [right_leg (p.bounded i ha hb),p.correct i ha hb]; omega
  · intro i ha hb
    obtain ⟨u,v⟩ := p.step i ha hb; omega

def Factors.reflect {n a b : ℕ} {f : ℕ → ℤ} (p : Factors n (fun i => n-f i) a b) :
    Factors n f a b := by
  refine ⟨fun i => (standard n).length-p.atTime i,?_,?_,?_⟩
  · intro i _ _; exact Nat.sub_le _ _
  · intro i ha hb
    rw [symmetric n _ (p.bounded i ha hb),p.correct i ha hb]; omega
  · intro i ha hb
    obtain ⟨u,v⟩ := p.step i ha hb
    have := p.bounded i ha hb.le; have := p.bounded (i+1) (by omega) (by omega)
    omega

end OMA.S_mo_495605.CrookedLimits.StandardFactor
end

/- Source module StandardCuts -/
section
namespace OMA.S_mo_495605.CrookedLimits.StandardFactor

structure CrookedOn (n : ℕ) (f : ℕ → ℤ) (a b : ℕ) : Prop where
  bounds : ∀ i, a ≤ i → i ≤ b → 0 ≤ f i ∧ f i ≤ n
  step : ∀ i, a ≤ i → i < b → |f (i+1)-f i| ≤ 1
  up : CutsOn f a b
  down : CutsOn (fun i => -f i) a b

theorem CrookedOn.of_absolute {n a b : ℕ} {f : ℕ → ℤ}
    (bounds : ∀ i, a ≤ i → i ≤ b → 0 ≤ f i ∧ f i ≤ n)
    (step : ∀ i, a ≤ i → i < b → |f (i+1)-f i| ≤ 1)
    (cross : ∀ i j, a ≤ i → i ≤ j → j ≤ b →
      ∃ u v, i ≤ u ∧ u ≤ v ∧ v ≤ j ∧ |f u-f j| ≤ 1 ∧ |f v-f i| ≤ 1) : CrookedOn n f a b := by
  refine ⟨bounds,step,?_,?_⟩ <;> intro i j hi hij hj <;>
    obtain ⟨u,v,hu,huv,hv,h1,h2⟩ := cross i j hi hij hj <;>
    obtain ⟨h1l,h1u⟩ := abs_le.mp h1 <;> obtain ⟨h2l,h2u⟩ := abs_le.mp h2 <;>
    exact ⟨u,v,hu,huv,hv,by first | dsimp; omega | omega,by first | dsimp; omega | omega⟩

theorem CrookedOn.crop {n a b m r s : ℕ} {f : ℕ → ℤ} (w : CrookedOn n f a b)
    (hr : a ≤ r) (hs : s ≤ b) (bound : ∀ i, r ≤ i → i ≤ s → 0 ≤ f i ∧ f i ≤ m) :
    CrookedOn m f r s :=
  ⟨bound,fun i h h' => w.step i (by omega) (by omega),fun i j h h' h'' => w.up i j (by omega) h' (by omega),
    fun i j h h' h'' => w.down i j (by omega) h' (by omega)⟩

theorem CrookedOn.translate {n a b m r s : ℕ} {f : ℕ → ℤ} (w : CrookedOn n f a b)
    (d : ℤ) (hr : a ≤ r) (hs : s ≤ b)
    (bound : ∀ i, r ≤ i → i ≤ s → 0 ≤ f i-d ∧ f i-d ≤ m) :
    CrookedOn m (fun i => f i-d) r s := by
  refine ⟨bound,?_,?_,?_⟩
  · intro i hi hj; simpa using w.step i (by omega) (by omega)
  · intro i j hi hij hj
    obtain ⟨u,v,hu,huv,hv,h1,h2⟩ := w.up i j (by omega) hij (by omega)
    exact ⟨u,v,hu,huv,hv,by dsimp; omega,by dsimp; omega⟩
  · intro i j hi hij hj
    obtain ⟨u,v,hu,huv,hv,h1,h2⟩ := w.down i j (by omega) hij (by omega)
    dsimp at h1 h2
    exact ⟨u,v,hu,huv,hv,by dsimp; omega,by dsimp; omega⟩

theorem CrookedOn.invert {n a b m r s : ℕ} {f : ℕ → ℤ} (w : CrookedOn n f a b)
    (d : ℤ) (hr : a ≤ r) (hs : s ≤ b)
    (bound : ∀ i, r ≤ i → i ≤ s → 0 ≤ d-f i ∧ d-f i ≤ m) :
    CrookedOn m (fun i => d-f i) r s := by
  refine ⟨bound,?_,?_,?_⟩
  · intro i hi hj
    have h := abs_le.mp (w.step i (by omega) (by omega))
    rw [abs_le]; omega
  · intro i j hi hij hj
    obtain ⟨u,v,hu,huv,hv,h1,h2⟩ := w.down i j (by omega) hij (by omega)
    dsimp at h1 h2
    exact ⟨u,v,hu,huv,hv,by dsimp; omega,by dsimp; omega⟩
  · intro i j hi hij hj
    obtain ⟨u,v,hu,huv,hv,h1,h2⟩ := w.up i j (by omega) hij (by omega)
    exact ⟨u,v,hu,huv,hv,by dsimp; omega,by dsimp; omega⟩

def Solves (n : ℕ) : Prop :=
  ∀ (f : ℕ → ℤ) (a b : ℕ), a ≤ b → CrookedOn n f a b → Nonempty (Factors n f a b)

theorem solves_zero : Solves 0 := by
  intro f a b _ w
  refine ⟨⟨fun _ => 0,fun _ _ _ => le_rfl,?_,by simp⟩⟩
  intro i ha hb; have h := w.bounds i ha hb
  change (0:ℤ) = f i; omega

theorem solves_one : Solves 1 := by
  intro f a b _ w
  refine ⟨⟨fun i => (f i).toNat,?_,?_,?_⟩⟩
  · intro i hi hj; have hb := w.bounds i hi hj
    change _ ≤ 1; omega
  · intro i hi hj; have hb := w.bounds i hi hj
    change (if (f i).toNat = 0 then 0 else (1:ℤ)) = f i
    split <;> omega
  · intro i hi hj
    have h := abs_le.mp (w.step i hi hj); have h0 := w.bounds i hi hj.le
    have h1 := w.bounds (i+1) (by omega) (by omega); omega

end OMA.S_mo_495605.CrookedLimits.StandardFactor
end

/- Source module StandardCore -/
section
namespace OMA.S_mo_495605.CrookedLimits.StandardFactor

theorem Factors.join_from_cut {n a k b : ℕ} {f : ℕ → ℤ} (p : Factors n f a k) (q : Factors n f k b)
    (same : p.atTime k = q.atTime k) (i : ℕ) (hi : k ≤ i) :
    (p.join q same).atTime i = q.atTime i := by
  change (if i ≤ k then p.atTime i else q.atTime i) = q.atTime i
  split
  · have eqn : i = k := by omega
    simpa [eqn] using same
  · rfl

theorem ascending_core (n : ℕ) (lo : Solves n) (hi : Solves (n+1))
    {f : ℕ → ℤ} {a b : ℕ} (hab : a ≤ b) (w : CrookedOn (n+2) f a b)
    (fa : f a = 0) (fb : f b = ((n+2:ℕ):ℤ))
    (interior : ∀ i, a < i → i < b → 0 < f i ∧ f i < ((n+2:ℕ):ℤ)) :
    Nonempty (Factors (n+2) f a b) := by
  obtain ⟨u,v,hau,huv,hvb,high,low⟩ := w.up a b le_rfl hab le_rfl
  have hau' : a < u := by
    by_contra! hh
    have eqn : u = a := by omega
    rw [eqn,fa,fb] at high; omega
  have hvb' : v < b := by
    by_contra! hh
    have eqn : v = b := by omega
    rw [eqn,fa,fb] at low; omega
  have bu := interior u hau' (by omega)
  have bv := interior v (by omega) hvb'
  have fu : f u = (n:ℤ)+1 := by omega
  have fv : f v = 1 := by omega
  obtain ⟨p⟩ := hi f a u hau (w.crop le_rfl (by omega) (by
    intro i ha hb; obtain ⟨il,ir⟩ := w.bounds i ha (by omega)
    by_cases hh : i = a
    · rw [hh,fa]; omega
    · have := interior i (by omega) (by omega); omega))
  obtain ⟨q⟩ := lo (fun i => (n:ℤ)+1-f i) u v huv (w.invert ((n:ℤ)+1) hau hvb (by
    intro i hu hv; have := interior i (by omega) (by omega); omega))
  obtain ⟨r⟩ := hi (fun i => f i-1) v b hvb (w.translate 1 (by omega) le_rfl (by
    intro i hv hb; obtain ⟨il,ir⟩ := w.bounds i (by omega) hb
    by_cases hh : i = b
    · rw [hh,fb]; omega
    · have := interior i (by omega) (by omega); omega))
  have pEnd : p.atTime u = (standard (n+1)).length := p.at_max hau le_rfl (by exact_mod_cast fu)
  have qStart : q.atTime u = 0 := q.at_min le_rfl huv (by omega)
  have qEnd : q.atTime v = (standard n).length := q.at_max huv le_rfl (by omega)
  have rStart : r.atTime v = 0 := r.at_min le_rfl hvb (by omega)
  have sameU : p.left.atTime u = (Factors.middle (f := f) q).atTime u := by
    change p.atTime u = (standard (n+1)).length + q.atTime u; omega
  let pm := p.left.join (Factors.middle (f := f) q) sameU
  refine ⟨pm.join (Factors.right (f := f) r) ?_⟩
  change (p.left.join (Factors.middle (f := f) q) sameU).atTime v = _
  rw [Factors.join_from_cut _ _ _ v huv]
  change (standard (n+1)).length + q.atTime v =
    (standard (n+1)).length + (standard n).length + r.atTime v
  omega

end OMA.S_mo_495605.CrookedLimits.StandardFactor
end

/- Source module StandardFactor -/
section
namespace OMA.S_mo_495605.CrookedLimits.StandardFactor

private theorem solves_succ2 (n : ℕ) (lo : Solves n) (hi : Solves (n+1)) : Solves (n+2) := by
  intro f A B hab w
  have go (d : ℕ) : ∀ a b : ℕ, b-a = d → a ≤ b → CrookedOn (n+2) f a b →
      Nonempty (Factors (n+2) f a b) := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro a b hd hab w
      by_cases splitAt : ∃ i, a < i ∧ i < b ∧ (f i = 0 ∨ f i = ((n+2:ℕ):ℤ))
      · obtain ⟨i,hai,hib,extreme⟩ := splitAt
        obtain ⟨p⟩ := ih (i-a) (by omega) a i rfl hai.le (w.crop le_rfl hib.le
          (fun j hj hj' => w.bounds j hj (by omega)))
        obtain ⟨q⟩ := ih (b-i) (by omega) i b rfl hib.le (w.crop hai.le le_rfl
          (fun j hj hj' => w.bounds j (by omega) hj'))
        refine ⟨p.join q ?_⟩
        rcases extreme with hz | ht
        · rw [p.at_min hai.le le_rfl hz,q.at_min le_rfl hib.le hz]
        · rw [p.at_max hai.le le_rfl ht,q.at_max le_rfl hib.le ht]
      have inside (i : ℕ) (ha : a < i) (hb : i < b) : 0 < f i ∧ f i < ((n+2:ℕ):ℤ) := by
        have hbound := w.bounds i ha.le hb.le
        have nozero : f i ≠ 0 := fun eqn => splitAt ⟨i,ha,hb,Or.inl eqn⟩
        have notop : f i ≠ ((n+2:ℕ):ℤ) := fun eqn => splitAt ⟨i,ha,hb,Or.inr eqn⟩
        omega
      by_cases top : ∃ i, a ≤ i ∧ i ≤ b ∧ f i = ((n+2:ℕ):ℤ)
      swap
      · obtain ⟨p⟩ := hi f a b hab (w.crop le_rfl le_rfl (by
          intro i ha hb
          have hbound := w.bounds i ha hb
          have notop : f i ≠ ((n+2:ℕ):ℤ) := fun eqn => top ⟨i,ha,hb,eqn⟩
          omega))
        exact ⟨p.left⟩
      by_cases bot : ∃ i, a ≤ i ∧ i ≤ b ∧ f i = 0
      swap
      · obtain ⟨p⟩ := hi (fun i => f i-1) a b hab (w.translate 1 le_rfl le_rfl (by
          intro i ha hb
          have hbound := w.bounds i ha hb
          have nozero : f i ≠ 0 := fun eqn => bot ⟨i,ha,hb,eqn⟩
          omega))
        exact ⟨p.right⟩
      obtain ⟨i,hai,hib,hbot⟩ := bot
      obtain ⟨j,haj,hjb,htop⟩ := top
      have zeroEnd : f a = 0 ∨ f b = 0 := by
        by_cases heq : i = a
        · exact Or.inl (heq ▸ hbot)
        · by_cases heq' : i = b
          · exact Or.inr (heq' ▸ hbot)
          · exact False.elim (splitAt ⟨i,by omega,by omega,Or.inl hbot⟩)
      have topEnd : f a = ((n+2:ℕ):ℤ) ∨ f b = ((n+2:ℕ):ℤ) := by
        by_cases heq : j = a
        · exact Or.inl (heq ▸ htop)
        · by_cases heq' : j = b
          · exact Or.inr (heq' ▸ htop)
          · exact False.elim (splitAt ⟨j,by omega,by omega,Or.inr htop⟩)
      rcases zeroEnd with za | zb
      · have tb : f b = ((n+2:ℕ):ℤ) := by rcases topEnd with h|h <;> omega
        exact ascending_core n lo hi hab w za tb inside
      · have ta : f a = ((n+2:ℕ):ℤ) := by rcases topEnd with h|h <;> omega
        let g := fun i => ((n+2:ℕ):ℤ)-f i
        have wg : CrookedOn (n+2) g a b := w.invert ((n+2:ℕ):ℤ) le_rfl le_rfl (by
          intro i ha hb; have hb' := w.bounds i ha hb; omega)
        obtain ⟨p⟩ := ascending_core n lo hi hab wg (by dsimp [g]; omega) (by dsimp [g]; omega)
          (by intro i ha hb; have h' := inside i ha hb; dsimp [g]; omega)
        exact ⟨Factors.reflect (f := f) p⟩
  exact go (B-A) A B rfl hab w

theorem factors_all : ∀ n, Solves n
  | 0 => solves_zero
  | 1 => solves_one
  | n+2 => solves_succ2 n (factors_all n) (factors_all (n+1))

end OMA.S_mo_495605.CrookedLimits.StandardFactor
end

/- Source module StandardSurjection -/
section
namespace OMA.S_mo_495605.CrookedLimits.StandardFactor

theorem Factors.onto {n m : ℕ} {f : ℕ → ℤ} (p : Factors n f 0 m)
    (hit0 : ∃ i ≤ m, f i = 0) (hitN : ∃ i ≤ m, f i = n) :
    ∀ j ≤ (standard n).length, ∃ i ≤ m, p.atTime i = j := by
  obtain ⟨l,hl,hlv⟩ := hit0
  obtain ⟨u,hu,huv⟩ := hitN
  have p0 := p.at_min (Nat.zero_le l) hl hlv
  have pN := p.at_max (Nat.zero_le u) hu huv
  intro j hj
  by_contra! missing
  have sides (i : ℕ) (hi : i ≤ m) : p.atTime i < j ↔ p.atTime 0 < j := by
    induction i with
    | zero => rfl
    | succ i ih =>
      obtain ⟨sa,sb⟩ := p.step i (Nat.zero_le _) (by omega)
      have hpre := ih (by omega)
      have hn0 := missing i (by omega)
      have hn1 := missing (i+1) hi
      omega
  have ml := missing l hl
  have sl := sides l hl
  have su := sides u hu
  omega

theorem crooked_factors_surjectively (n m : ℕ) (f : ℕ → ℤ)
    (bounds : ∀ i ≤ m, 0 ≤ f i ∧ f i ≤ n)
    (step : ∀ i < m, |f (i+1)-f i| ≤ 1)
    (crooked : ∀ i j, i ≤ j → j ≤ m →
      ∃ u v, i ≤ u ∧ u ≤ v ∧ v ≤ j ∧ |f u-f j| ≤ 1 ∧ |f v-f i| ≤ 1)
    (hit0 : ∃ i ≤ m, f i = 0) (hitN : ∃ i ≤ m, f i = n) :
    ∃ h : ℕ → ℕ, (∀ i ≤ m, h i ≤ (standard n).length) ∧
      (∀ i < m, h i ≤ h (i+1)+1 ∧ h (i+1) ≤ h i+1) ∧
      (∀ i ≤ m, (standard n).height (h i) = f i) ∧
      (∀ j ≤ (standard n).length, ∃ i ≤ m, h i = j) ∧
      (f 0 = 0 → h 0 = 0) ∧ (f m = n → h m = (standard n).length) := by
  have w : CrookedOn n f 0 m := CrookedOn.of_absolute (fun i _ h => bounds i h) (fun i _ h => step i h)
    (fun i j _ hij hj => crooked i j hij hj)
  obtain ⟨p⟩ := factors_all n f 0 m (Nat.zero_le _) w
  exact ⟨p.atTime,fun i hm => p.bounded i (Nat.zero_le _) hm,
    fun i hm => p.step i (Nat.zero_le _) hm,fun i hm => p.correct i (Nat.zero_le _) hm,
    p.onto hit0 hitN,p.at_min le_rfl (Nat.zero_le _),p.at_max (Nat.zero_le _) le_rfl⟩

end OMA.S_mo_495605.CrookedLimits.StandardFactor
end

/- Source module ExactFactor -/
section
namespace OMA.S_mo_495605.CrookedLimits.Factorization

structure Lift {V : Type*} (adj : V → V → Prop) (s : V → ℤ) (a b : V)
    (offset slope : ℤ) {n : ℕ} (w : BendWalk n) where
  atTime : ℕ → V
  first : atTime 0 = a
  last : atTime w.length = b
  step : ∀ t < w.length, adj (atTime t) (atTime (t+1))
  exact : ∀ t ≤ w.length, s (atTime t) = offset + slope * w.height t

private structure Path (V : Type*) (adj : V → V → Prop) (a b : V) (length : ℕ) where
  atTime : ℕ → V
  first : atTime 0 = a
  last : atTime length = b
  step : ∀ t < length, adj (atTime t) (atTime (t+1))

private def join {V : Type*} {adj : V → V → Prop} {a b c : V} {l k : ℕ}
    (p : Path V adj a b l) (q : Path V adj b c k) : Path V adj a c (l+k) := by
  let f (t : ℕ) := if t ≤ l then p.atTime t else q.atTime (t-l)
  have left (i : ℕ) (hi : i ≤ l) : f i = p.atTime i := by simp [f,hi]
  have right (i : ℕ) : f (l+i) = q.atTime i := by
    cases i with
    | zero => simp [f,p.last,q.first]
    | succ i => simp [f]
  refine ⟨f,by simpa [f] using p.first,(right k).trans q.last,?_⟩
  intro i hi
  by_cases h : i < l
  · rw [left i (by omega),left (i+1) (by omega)]; exact p.step i h
  · obtain ⟨h', rfl⟩ := Nat.exists_eq_add_of_le (by omega : l ≤ i)
    rw [right, Nat.add_assoc, right]; exact q.step h' (by omega)

private def Lift.toPath {V : Type*} {adj : V → V → Prop} {s : V → ℤ} {a b : V}
    {offset slope : ℤ} {n : ℕ} {w : BendWalk n} (p : Lift adj s a b offset slope w) :
    Path V adj a b w.length := ⟨p.atTime,p.first,p.last,p.step⟩

private theorem join_left {V : Type*} {adj : V → V → Prop} {a b c : V} {l k : ℕ}
    (p : Path V adj a b l) (q : Path V adj b c k) {i : ℕ} (hi : i ≤ l) :
    (join p q).atTime i = p.atTime i := by simp [join,hi]

private theorem join_right {V : Type*} {adj : V → V → Prop} {a b c : V} {l k : ℕ}
    (p : Path V adj a b l) (q : Path V adj b c k) {i : ℕ} :
    (join p q).atTime (l+i) = q.atTime i := by
  cases i with
  | zero => simp [join,p.last,q.first]
  | succ i => simp [join]

def liftBendStep {V : Type*} {adj : V → V → Prop} {s : V → ℤ}
    {p u v q : V} {o d : ℤ} {n : ℕ} (A : BendWalk (n+1)) (B : BendWalk n)
    (l : Lift adj s p u o d A) (m : Lift adj s u v (o+d*(n+1)) (-d) B)
    (r : Lift adj s v q (o+d) d A) : Lift adj s p q o d (bendStep A B) := by
  let path := join (join l.toPath m.toPath) r.toPath
  refine ⟨path.atTime,path.first,path.last,path.step,?_⟩
  intro i hi
  change i ≤ A.length + B.length + A.length at hi
  by_cases h₁ : i ≤ A.length
  · have hle : i ≤ A.length + B.length := by omega
    simp only [path,join_left _ _ hle,join_left _ _ h₁, Lift.toPath]
    change s (l.atTime i) = o + d*(if _ then _ else _)
    simpa only [if_pos h₁] using l.exact i h₁
  by_cases h₂ : i ≤ A.length + B.length
  · let j := i - A.length
    have hj : A.length + j = i := by dsimp [j]; omega
    have hle : j ≤ B.length := by dsimp [j]; omega
    have hav : path.atTime i = m.atTime j := by
      dsimp [path]; rw [join_left _ _ h₂,← hj,join_right]; rfl
    rw [hav, m.exact j hle]
    change _ = o + d*(if _ then _ else if _ then _ else _)
    rw [if_neg h₁,if_pos h₂]; change _ = o + d*((n : ℤ)+1-B.height j); ring
  · let j := i - (A.length+B.length)
    have hj : A.length+B.length + j = i := by dsimp [j]; omega
    have hle : j ≤ A.length := by dsimp [j]; omega
    have hav : path.atTime i = r.atTime j := by dsimp [path]; rw [← hj,join_right]; rfl
    rw [hav,r.exact j hle]
    change _ = o + d*(if _ then _ else if _ then _ else _)
    rw [if_neg h₁,if_neg h₂]; change _ = o + d*(1+A.height j); ring

inductive FactorTree {V : Type*} (adj : V → V → Prop) (s : V → ℤ) :
    ℕ → V → V → ℤ → ℤ → Prop
  | zero {p : V} {o d : ℤ} (stationary : adj p p) (height : s p = o) :
      FactorTree adj s 0 p p o d
  | one {p q : V} {o d : ℤ} (edge : adj p q) (h₀ : s p = o) (h₁ : s q = o+d) :
      FactorTree adj s 1 p q o d
  | split {n : ℕ} {p u v q : V} {o d : ℤ}
      (left : FactorTree adj s (n+1) p u o d)
      (middle : FactorTree adj s n u v (o+d*(n+1)) (-d))
      (right : FactorTree adj s (n+1) v q (o+d) d) : FactorTree adj s (n+2) p q o d

theorem exact_lift_of_tree {V : Type*} {adj : V → V → Prop} {s : V → ℤ}
    {n : ℕ} {p q : V} {o d : ℤ} (cert : FactorTree adj s n p q o d) :
    Nonempty (Lift adj s p q o d (bendWalk n)) := by
  induction cert with
  | @zero p o d h hp =>
    exact ⟨⟨fun _ => p,rfl,rfl,fun _ _ => h,fun i _ => by simp [bendWalk,baseWalk,hp]⟩⟩
  | @one p q o d h hp hq =>
    refine ⟨⟨fun i => if i = 0 then p else q,by simp,by simp [bendWalk,baseWalk],?_,?_⟩⟩
    · intro i hi
      change i < 1 at hi
      have he : i = 0 := by omega
      subst i
      simpa using h
    · intro i hi; by_cases he : i = 0 <;> simp [he,bendWalk,baseWalk,hp,hq]
  | split _ _ _ ih₀ ih₁ ih₂ =>
    obtain ⟨l⟩ := ih₀; obtain ⟨m⟩ := ih₁; obtain ⟨r⟩ := ih₂
    exact ⟨liftBendStep _ _ l m r⟩

end OMA.S_mo_495605.CrookedLimits.Factorization
end

/- Source module GenericCut -/
section
namespace OMA.S_mo_495605.CrookedLimits.Factorization

def Between (a x b : ℤ) : Prop := (a ≤ x ∧ x ≤ b) ∨ (b ≤ x ∧ x ≤ a)

def Inside (a x b : ℤ) : Prop := (a < x ∧ x < b) ∨ (b < x ∧ x < a)

def Neighbors (x y : ℤ) : Prop := x + 1 = y ∨ y + 1 = x

def Turn (f : ℤ → ℤ) (x : ℤ) : Prop := f (x-1) = f (x+1)

structure Generic (f : ℤ → ℤ) (p q lo : ℤ) (n : ℕ) : Prop where
  start : f p = lo
  finish : f q = lo + n
  internal : ∀ x, Inside p x q → lo < f x ∧ f x < lo + n
  edge : ∀ x y, Between p x q → Between p y q → Neighbors x y → Neighbors (f x) (f y)
  turns : ∀ x y, Inside p x q → Inside p y q → Turn f x → Turn f y → f x = f y → x = y

theorem Generic.bounds {f : ℤ → ℤ} {p q lo : ℤ} {n : ℕ} (h : Generic f p q lo n)
    (x : ℤ) (hx : Between p x q) : lo ≤ f x ∧ f x ≤ lo + n := by
  by_cases hp : x = p
  · subst x; rw [h.start]; omega
  by_cases hq : x = q
  · subst x; rw [h.finish]; omega
  have hi := h.internal x (by unfold Inside; unfold Between at hx; omega)
  omega

theorem Generic.reverseNeg {f : ℤ → ℤ} {p q lo : ℤ} {n : ℕ} (h : Generic f p q lo n) :
    Generic (fun x => -f x) q p (-(lo + n)) n := by
  refine ⟨by rw [h.finish], by rw [h.start]; omega, ?_, ?_, ?_⟩
  · intro x hx
    have hi := h.internal x (by unfold Inside at *; tauto)
    omega
  · intro x y hx hy hxy
    have e := h.edge x y (by unfold Between at *; tauto) (by unfold Between at *; tauto) hxy
    unfold Neighbors at *; omega
  · intro x y hx hy hx' hy' hxy
    apply h.turns x y (by unfold Inside at *; tauto) (by unfold Inside at *; tauto)
    · simpa [Turn] using hx'
    · simpa [Turn] using hy'
    · simpa using hxy

private theorem Generic.restrictPiece {f : ℤ → ℤ} {p q lo : ℤ} {n : ℕ}
    (h : Generic f p q lo n) {a b c : ℤ} {k : ℕ}
    (ha : Between p a q) (hb : Between p b q)
    (hs : f a = c) (ht : f b = c+k)
    (hi : ∀ x, Inside a x b → c < f x ∧ f x < c+k) : Generic f a b c k := by
  refine ⟨hs,ht,hi,?_,?_⟩
  · intro x y hx hy hxy
    apply h.edge x y _ _ hxy <;> unfold Between at * <;> omega
  · intro x y hx hy hx' hy' hxy
    apply h.turns x y _ _ hx' hy' hxy <;> unfold Between Inside at * <;> omega

private def predecessor (p q : ℤ) := if p ≤ q then q-1 else q+1

private theorem predecessor_between (p q : ℤ) (h : p ≠ q) : Between p (predecessor p q) q := by
  unfold predecessor Between; split <;> omega

private theorem predecessor_edge (p q : ℤ) : Neighbors (predecessor p q) q := by
  unfold predecessor Neighbors; split <;> omega

private theorem predecessor_extreme (p q a x : ℤ) (ha : Inside p a q)
    (hx : Inside p x a) : x ≠ predecessor p q := by
  unfold predecessor Inside at *; split <;> omega

private theorem predecessor_between_internal (p q a b x : ℤ) (ha : Inside p a q)
    (hb : Inside p b q) (hx : Inside a x b) : x ≠ predecessor p q := by
  unfold predecessor Inside at *; split <;> omega

private theorem Generic.topCut {f : ℤ → ℤ} {p q lo : ℤ} {n : ℕ}
    (h : Generic f p q lo (n+2)) :
    ∃ a, Inside p a q ∧ f a = lo+n+1 ∧
      (∀ x, Inside p x q → f x = lo+n+1 → x = a ∨ x = predecessor p q) := by
  have hs := h.start
  have hf : f q = lo + n + 2 := by simpa [Nat.cast_add, add_assoc] using h.finish
  have hpq : p ≠ q := by rintro rfl; omega
  let t := predecessor p q
  have ht : Between p t q := predecessor_between p q hpq
  have hq : Between p q q := by unfold Between; omega
  have e := h.edge t q ht hq (predecessor_edge p q)
  have bound := h.bounds t ht
  have htval : f t = lo+n+1 := by unfold Neighbors at e; push_cast at bound; omega
  have hti : Inside p t q := by
    have : t ≠ p := by intro eq; rw [eq] at htval; omega
    have : t ≠ q := by have := predecessor_edge p q; change Neighbors t q at this; unfold Neighbors at this; omega
    unfold Inside Between at *; omega
  have turning (x : ℤ) (hx : Inside p x q) (v : f x = lo+n+1) (hne : x ≠ t) : Turn f x := by
    have low (y : ℤ) (hy : Neighbors x y) : f y = lo+n := by
      have hyv : Between p y q := by unfold Inside Neighbors Between at *; omega
      have hyq : y ≠ q := by
        dsimp [t,predecessor] at hne
        split at hne <;> unfold Inside Neighbors at * <;> omega
      have hyu : f y < lo+n+2 := by
        by_cases hyp : y = p
        · subst y; omega
        have hh := h.internal y (by unfold Inside Between at *; omega)
        push_cast at hh; omega
      have ee := h.edge x y (by unfold Inside Between at *; omega) hyv hy
      unfold Neighbors at ee; omega
    have hleft := low (x-1) (by unfold Neighbors; omega)
    have hright := low (x+1) (by unfold Neighbors; omega)
    unfold Turn; omega
  by_cases witness : ∃ a, Inside p a q ∧ f a = lo+n+1 ∧ a ≠ t
  · obtain ⟨a,ha,hav,hne⟩ := witness
    refine ⟨a,ha,hav,?_⟩
    intro x hx hv
    by_cases he : x = t
    · exact Or.inr he
    · exact Or.inl (h.turns x a hx ha (turning x hx hv he) (turning a ha hav hne) (hv.trans hav.symm))
  · refine ⟨t,hti,htval,?_⟩
    intro x hx hv
    exact Or.inr (by by_contra hne; exact witness ⟨x,hx,hv,hne⟩)

theorem Generic.split {f : ℤ → ℤ} {p q lo : ℤ} {n : ℕ} (h : Generic f p q lo (n+2)) :
    ∃ a b, Between p a q ∧ Between p b q ∧ Generic f p a lo (n+1) ∧
      Generic (fun x => -f x) a b (-(lo+(n:ℤ)+1)) n ∧
      Generic f b q (lo+1) (n+1) := by
  obtain ⟨a,ha,hav,haut⟩ := h.topCut
  obtain ⟨b,hb,hbv,hbot⟩ := h.reverseNeg.topCut
  dsimp at hbv hbot
  have hb' : Inside p b q := by unfold Inside at *; tauto
  have hbval : f b = lo + 1 := by omega
  have al : Between p a q := by unfold Inside Between at *; omega
  have bl : Between p b q := by unfold Inside Between at *; omega
  have below (x : ℤ) (hi : Inside p x q) (ha' : x ≠ a) (ht : x ≠ predecessor p q) :
      f x < lo+n+1 := by
    have hh := h.internal x hi
    push_cast at hh
    by_contra hn; exact (haut x hi (by omega)).elim ha' ht
  have above (x : ℤ) (hi : Inside p x q) (hb'' : x ≠ b) (hu : x ≠ predecessor q p) :
      lo+1 < f x := by
    have hh := h.internal x hi
    push_cast at hh
    by_contra hn
    have hxr : Inside q x p := by unfold Inside at *; tauto
    exact (hbot x hxr (by omega)).elim hb'' hu
  refine ⟨a,b,al,bl,?_,?_,?_⟩
  · apply h.restrictPiece (by unfold Between; omega) al h.start (by push_cast; omega)
    intro x hx
    have hi : Inside p x q := by unfold Inside at *; omega
    have hh := h.internal x hi
    have hh' := below x hi (by unfold Inside at *; omega) (predecessor_extreme p q a x ha hx)
    push_cast; omega
  · have hsa : Between q a p := by unfold Between at *; omega
    have hsb : Between q b p := by unfold Between at *; omega
    apply h.reverseNeg.restrictPiece hsa hsb (by omega) (by omega)
    intro x hx
    have hi : Inside p x q := by unfold Inside at *; omega
    have hh := below x hi (by unfold Inside at *; omega) (predecessor_between_internal p q a b x ha hb' hx)
    have hx' := above x hi (by unfold Inside at *; omega)
      (predecessor_between_internal q p a b x (by unfold Inside at *; tauto) hb hx)
    omega
  · apply h.restrictPiece bl (by unfold Between; omega) hbval (by rw [h.finish]; push_cast; omega)
    intro x hx
    have hi : Inside p x q := by unfold Inside at *; omega
    have hh := h.internal x hi
    have hh' := above x hi (by unfold Inside at *; omega)
      (predecessor_extreme q p b x hb (by unfold Inside at *; tauto))
    push_cast at *; omega

theorem Generic.zero_eq {f : ℤ → ℤ} {p q lo : ℤ} (h : Generic f p q lo 0) : p = q := by
  by_contra hpq
  let t := predecessor p q
  have ht : Between p t q := predecessor_between p q hpq
  have e := h.edge t q ht (by unfold Between; omega) (predecessor_edge p q)
  have b := h.bounds t ht
  have hq := h.finish
  unfold Neighbors at e; simp at b hq; omega

theorem Generic.one {f : ℤ → ℤ} {p q lo : ℤ} (h : Generic f p q lo 1) : Neighbors p q := by
  have hpq : p ≠ q := by have a := h.start; have b := h.finish; rintro rfl; simp at b; omega
  by_contra hn
  have hi : Inside p (predecessor p q) q := by
    unfold Inside predecessor; split <;> unfold Neighbors at hn <;> omega
  have he := h.internal _ hi
  simp at he
  omega

theorem Generic.one_adj {f : ℤ → ℤ} {p q lo : ℤ} (h : Generic f p q lo 1) :
    |q-p| ≤ 1 := by
  have hn := h.one
  unfold Neighbors at hn; rw [abs_le]; omega

end OMA.S_mo_495605.CrookedLimits.Factorization
end

/- Source module GenericFactor -/
section
namespace OMA.S_mo_495605.CrookedLimits.Factorization

def DomainEdge (m : ℕ) (x y : ℤ) : Prop :=
  (0 ≤ x ∧ x ≤ m) ∧ (0 ≤ y ∧ y ≤ m) ∧ |y-x| ≤ 1

private theorem bundlePrivate37_signed_certificate (m : ℕ) (target : ℤ → ℤ) (n : ℕ) :
    ∀ (g : ℤ → ℤ) (p q l o d : ℤ), Generic g p q l n →
      (0 ≤ p ∧ p ≤ m) → (0 ≤ q ∧ q ≤ m) →
      (∀ x, target x = o+d*(g x-l)) → FactorTree (DomainEdge m) target n p q o d := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro g p q l o d hg hp hq rep
    match n with
    | 0 =>
      obtain rfl := hg.zero_eq
      exact FactorTree.zero ⟨hp,hp,by simp⟩ (by rw [rep,hg.start]; ring)
    | 1 =>
      exact FactorTree.one ⟨hp,hq,hg.one_adj⟩ (by rw [rep,hg.start]; ring)
        (by rw [rep,hg.finish]; push_cast; ring)
    | k+2 =>
      obtain ⟨a,b,ha,hb,hl,hm,hr⟩ := hg.split
      have dom (x : ℤ) (hx : Between p x q) : 0 ≤ x ∧ x ≤ m := by unfold Between at hx; omega
      apply FactorTree.split
      · exact ih (k+1) (by omega) g p a l o d hl hp (dom _ ha) rep
      · apply ih k (by omega) (fun x => -g x) a b (-(l+(k:ℤ)+1)) (o+d*(k+1)) (-d) hm (dom _ ha) (dom _ hb)
        intro x; rw [rep]; ring
      · apply ih (k+1) (by omega) g b q (l+1) (o+d) d hr (dom _ hb) hq
        intro x; rw [rep]; ring

private theorem bundlePrivate37_discrete_ivt (u : ℕ → ℤ) (k : ℕ) (z : ℤ)
    (h₀ : u 0 ≤ z) (hₖ : z ≤ u k) (hstep : ∀ t < k, |u (t+1)-u t| ≤ 1) :
    ∃ i ≤ k, u i = z := by
  induction k with
  | zero => exact ⟨0,le_rfl,by omega⟩
  | succ k ih =>
    by_cases hh : z ≤ u k
    · obtain ⟨i,hi,he⟩ := ih hh (fun t ht => hstep t (by omega))
      exact ⟨i,by omega,he⟩
    · have hs := abs_le.mp (hstep k (by omega))
      exact ⟨k+1,le_rfl,by omega⟩

theorem canonical_factors_through_generic {m n : ℕ} {s : ℤ → ℤ} (h : Generic s 0 m 0 n) :
    ∃ lift : ℕ → ℤ, lift 0 = 0 ∧ lift (bendWalk n).length = m ∧
      (∀ t ≤ (bendWalk n).length, 0 ≤ lift t ∧ lift t ≤ m) ∧
      (∀ t < (bendWalk n).length, |lift (t+1)-lift t| ≤ 1) ∧
      (∀ t ≤ (bendWalk n).length, s (lift t) = (bendWalk n).height t) ∧
      ∀ j : ℤ, 0 ≤ j → j ≤ m → ∃ t ≤ (bendWalk n).length, lift t = j := by
  have cert := bundlePrivate37_signed_certificate m s n s 0 m 0 0 1 h (by constructor <;> omega)
    (by constructor <;> omega) (by intro x; ring)
  obtain ⟨v⟩ := exact_lift_of_tree cert
  refine ⟨v.atTime,v.first,v.last,?_,?_,?_,?_⟩
  · intro t ht
    cases t with
    | zero => rw [v.first]; omega
    | succ k => exact (v.step k (by omega)).2.1
  · intro t ht; exact (v.step t ht).2.2
  · intro t ht; simpa using v.exact t ht
  · intro j hj hk
    exact bundlePrivate37_discrete_ivt v.atTime _ j (by rwa [v.first]) (by rwa [v.last])
      (fun t ht => (v.step t ht).2.2)

end OMA.S_mo_495605.CrookedLimits.Factorization
end

/- Source module RealizeFactor -/
section
open Set
namespace OMA.S_mo_495605.CrookedLimits.Factorization

private theorem plateauAfter (a : ℕ → ℝ) {M : ℕ} {t : ℝ} (ht : (M : ℝ) ≤ t) :
    walkLine a M t = a M := by
  induction M with
  | zero => rfl
  | succ M ih =>
    have hu : (M:ℝ)+1 ≤ t := by simpa using ht
    change walkLine a M t + (a (M+1)-a M) * min 1 (max 0 (t-M)) = _
    rw [ih (by linarith),max_eq_right (by linarith),min_eq_left (by linarith)]
    ring

private theorem cell (a : ℕ → ℝ) {M i : ℕ} (hi : i < M) {t : ℝ}
    (ht : (i:ℝ) ≤ t) (hu : t ≤ (i:ℝ)+1) :
    walkLine a M t = a i + (a (i+1)-a i)*(t-i) := by
  induction M with
  | zero => omega
  | succ M ih =>
    change walkLine a M t + (a (M+1)-a M)*min 1 (max 0 (t-M)) = _
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · have hs : t ≤ (M:ℝ) := hu.trans (by exact_mod_cast h)
      rw [max_eq_left (sub_nonpos.mpr hs),min_eq_right zero_le_one,mul_zero,add_zero,ih h]
    · rw [plateauAfter a ht,max_eq_right (sub_nonneg.mpr ht),min_eq_right (by linarith)]

private theorem vertex (a : ℕ → ℝ) {M i : ℕ} (h : i ≤ M) : walkLine a M i = a i := by
  rcases lt_or_eq_of_le h with h | rfl
  · rw [cell a h le_rfl (by linarith),sub_self,mul_zero,add_zero]
  · exact plateauAfter a le_rfl

private theorem affine_cell (h : ℕ → ℝ) (M a b : ℕ) (ha : a ≤ M) (hb : b ≤ M)
    (hab : a=b ∨ b=a+1 ∨ a=b+1) (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    walkLine h M (a+((b:ℝ)-a)*u) = h a+(h b-h a)*u := by
  rcases hab with rfl|rfl|rfl
  · simp [vertex h ha]
  · have e : (a:ℝ)+(((a+1:ℕ):ℝ)-a)*u = a+u := by push_cast; ring
    rw [e,cell h (by omega : a<M) (by linarith) (by linarith)]
    ring
  · have e : ((b+1:ℕ):ℝ)+((b:ℝ)-((b+1:ℕ):ℝ))*u = b+(1-u) := by push_cast; ring
    rw [e,cell h (by omega : b<M) (by linarith) (by linarith)]
    ring

theorem walkLine_composition (h : ℕ → ℝ) (u : ℕ → ℕ) (L M : ℕ)
    (bounded : ∀ i ≤ L, u i ≤ M) (adj : ∀ i < L, u i = u (i+1) ∨ u (i+1) = u i + 1 ∨ u i = u (i+1)+1)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ L) :
    walkLine h M (walkLine (fun i => (u i : ℝ)) L t) = walkLine (fun i => h (u i)) L t := by
  rcases lt_or_eq_of_le ht' with hlt | rfl
  · let i := ⌊t⌋₊
    have hi : (i:ℝ) ≤ t := Nat.floor_le ht
    have hu : t < (i:ℝ)+1 := Nat.lt_floor_add_one t
    have hiL : i < L := by exact_mod_cast hi.trans_lt hlt
    rw [cell _ hiL hi hu.le,cell (fun i => h (u i)) hiL hi hu.le]
    exact affine_cell h M _ _ (bounded _ hiL.le) (bounded _ hiL) (adj i hiL) _ (by linarith) (by linarith)
  · rw [vertex _ le_rfl,vertex _ (bounded L le_rfl),vertex _ le_rfl]

private theorem continuous_realization (a : ℕ → ℝ) (M : ℕ) : Continuous (walkLine a M) := by
  induction M with
  | zero => exact continuous_const
  | succ M ih =>
    change Continuous (fun t : ℝ => walkLine a M t + (a (M+1)-a M)*min 1 (max 0 (t-M)))
    fun_prop

private theorem same_realization (a b : ℕ → ℝ) (L : ℕ) (same : ∀ i ≤ L, a i = b i) :
    walkLine a L = walkLine b L := by
  induction L with
  | zero => funext x; exact same 0 le_rfl
  | succ L ih =>
    funext x
    change walkLine a L x + (a (L+1)-a L)*_ = walkLine b L x + (b (L+1)-b L)*_
    rw [ih (fun i hi => same _ (by omega)),same (L+1) le_rfl,same L (by omega)]

theorem realized_canonical_factors {s : ℤ → ℤ} {m n : ℕ} (hs : Generic s 0 m 0 n) :
    ∃ u : ℕ → ℕ, let H := walkLine (fun i => (u i : ℝ)) (bendWalk n).length
      Continuous H ∧ H 0 = 0 ∧ H (bendWalk n).length = m ∧
        H '' Icc 0 ((bendWalk n).length : ℝ) = Icc 0 (m:ℝ) ∧
        ∀ t ∈ Icc 0 ((bendWalk n).length : ℝ),
          walkLine (fun i => (s i : ℝ)) m (H t) = walkLine (fun i => ((bendWalk n).height i : ℝ)) (bendWalk n).length t := by
  obtain ⟨v,h₀,h₁,hr,he,hv,_⟩ := canonical_factors_through_generic hs
  let L := (bendWalk n).length
  let u (i : ℕ) := (v i).toNat
  have hu (i : ℕ) (hi : i ≤ L) : (u i : ℤ) = v i := Int.toNat_of_nonneg (hr i hi).1
  have ub (i : ℕ) (hi : i ≤ L) : u i ≤ m := by
    have hh := (hr i hi).2; rw [← hu i hi] at hh; exact_mod_cast hh
  have ux (i : ℕ) (hi : i < L) : u i = u (i+1) ∨ u (i+1) = u i+1 ∨ u i = u (i+1)+1 := by
    have h := abs_le.mp (he i hi); rw [← hu i hi.le,← hu (i+1) hi] at h; omega
  let F := walkLine (fun i => (u i : ℝ)) L
  have h0 : F 0 = 0 := by
    simpa [F,u,h₀] using vertex (fun i => (u i : ℝ)) (Nat.zero_le L)
  have hL : F L = m := by simp [F,vertex _ le_rfl,u,L,h₁]
  have hc : Continuous F := continuous_realization _ _
  refine ⟨u,hc,h0,hL,?_,?_⟩
  · apply le_antisymm
    · rintro t ⟨x,⟨hx,hx'⟩,rfl⟩
      change 0 ≤ F x ∧ F x ≤ m
      rcases lt_or_eq_of_le hx' with lt | eq
      · let i := ⌊x⌋₊
        have hi : (i:ℝ) ≤ x := Nat.floor_le hx
        have hj : x < (i:ℝ)+1 := Nat.lt_floor_add_one x
        have hiL : i < L := by exact_mod_cast hi.trans_lt lt
        change 0 ≤ walkLine _ L x ∧ walkLine _ L x ≤ m
        rw [cell _ hiL hi hj.le]
        have ma : (u i : ℝ) ≤ m := by exact_mod_cast ub i hiL.le
        have mb : (u (i+1): ℝ) ≤ m := by exact_mod_cast ub (i+1) hiL
        constructor
        · nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (u i)) (show 0 ≤ 1-(x-i) by linarith),mul_nonneg (Nat.cast_nonneg (α := ℝ) (u (i+1))) (sub_nonneg.mpr hi)]
        · nlinarith [mul_nonneg (sub_nonneg.mpr ma) (show 0 ≤ 1-(x-i) by linarith),mul_nonneg (sub_nonneg.mpr mb) (sub_nonneg.mpr hi)]
      · change x = (L:ℝ) at eq; rw [eq,hL]; exact ⟨by positivity, le_rfl⟩
    · have mem := intermediate_value_Icc (show (0:ℝ) ≤ L by positivity) hc.continuousOn
      simpa [h0,hL] using mem
  · intro t ht
    change walkLine _ m (F t) = _
    rw [walkLine_composition _ u L m ub ux ht.1 ht.2]
    apply congrFun
    apply same_realization
    intro i hi; rw [hu i hi]; exact_mod_cast hv i hi

end OMA.S_mo_495605.CrookedLimits.Factorization
end

/- Source module PointedCanonical -/
section
open Set
namespace OMA.S_mo_495605.CrookedLimits.PointedDiscretization

noncomputable def standardProfile (n : ℕ) (hn : 0 < n) : C(Interval,Interval) :=
  normalizedWord (StandardFactor.standard n).length n hn
    (fun i => ((StandardFactor.standard n).height i : ℝ))
    (fun i hi => by obtain ⟨l,u⟩ := (StandardFactor.standard n).bounds i hi
                    exact ⟨by exact_mod_cast l,by exact_mod_cast u⟩)

theorem pointed_crooked_through_standard (f : C(Interval,Interval)) (n : ℕ) (hn : 0 < n)
    (f0 : f 0=0) (fs : Function.Surjective f) (fc : EpsilonCrooked f (1/(4*(n:ℝ)))) :
    ∃ u : C(Interval,Interval), u 0=0 ∧ Function.Surjective u ∧
      ∀ x : Interval, dist ((standardProfile n hn) (u x)) (f x) < 5/(8*(n:ℝ)) := by
  obtain ⟨m,s,hm,s0,bs,ss,onto,cross,near⟩ := pointed_simplicial_approximation f n hn f0 fs fc
  let w := StandardFactor.standard n
  have hl : 0 < w.length := by
    by_contra! he
    have eqn := w.finish
    rw [Nat.le_zero.mp he,w.start] at eqn
    omega
  obtain ⟨t,bnd,st,correct,sur,hs0,_⟩ := StandardFactor.crooked_factors_surjectively n m s
    bs ss cross ⟨0,Nat.zero_le _,s0⟩ (onto n (by positivity) le_rfl)
  let a (i : ℕ) : ℝ := t i
  have ba (i : ℕ) (hi : i ≤ m) : a i ∈ Icc 0 (w.length:ℝ) :=
    ⟨Nat.cast_nonneg _,by change (t i:ℝ) ≤ ((StandardFactor.standard n).length:ℝ); exact_mod_cast bnd i hi⟩
  let u := normalizedWord m w.length hl a ba
  have hz : grid m 0 hm = 0 := by apply Subtype.ext; simp [grid]
  have u0 : u 0=0 := by
    apply Subtype.ext
    calc
      (u 0).val = (u (grid m 0 hm)).val := by rw [hz]
      _ = _ := by rw [normalizedWord_vertex m w.length hm hl a ba (Nat.zero_le _)]; simp [a,hs0 s0]
  have us : Function.Surjective u := by
    obtain ⟨k,hk,hend⟩ := sur w.length le_rfl
    have h1 : u (grid m k hm)=1 := by
      apply Subtype.ext
      rw [normalizedWord_vertex m w.length hm hl a ba hk]
      simp [a,hend,show w.length≠0 by omega]
    intro y
    apply intermediate_value_univ (0 : Interval) (grid m k hm) u.continuous
    rw [u0,h1]
    exact y.2
  refine ⟨u,u0,us,?_⟩
  intro x
  have hL : (w.length:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hl)
  have cancel : (w.length:ℝ)*(u x).val = walkLine a m ((m:ℝ)*x.val) := by
    change (w.length:ℝ)*(walkLine a m _ / w.length) = _
    field_simp
  have order (i : ℕ) (hi : i < m) : t i=t (i+1) ∨ t (i+1)=t i+1 ∨ t i=t (i+1)+1 := by
    obtain ⟨v,z⟩ := st i hi; omega
  have heq := Factorization.walkLine_composition (fun i => (w.height i : ℝ)) t m w.length bnd order
    (mul_nonneg (Nat.cast_nonneg _) x.2.1)
    (by simpa using mul_le_mul_of_nonneg_left x.2.2 (Nat.cast_nonneg m : 0 ≤ (m:ℝ)))
  have same : walkLine (fun i => (w.height (t i):ℝ)) m = walkLine (fun i => (s i:ℝ)) m :=
    walkLine_congr (fun i hi => by exact_mod_cast correct i hi)
  change |walkLine (fun i => (w.height i : ℝ)) w.length ((w.length:ℝ)*(u x).val)/n-(f x).val| < _
  rw [cancel,heq,same]
  exact near x

end OMA.S_mo_495605.CrookedLimits.PointedDiscretization
end

/- Source module StandardWalk -/
section
namespace OMA.S_mo_495605.CrookedLimits.Factorization

def Breakpoint (f : ℤ → ℤ) (p q x : ℤ) : Prop :=
  x = p ∨ x = q ∨ f (x+1) - f x ≠ f x - f (x-1)

private theorem flat_left (f : ℤ → ℤ) (p q x : ℤ) (hp : p ≤ x) (hx : x < q)
    (flat : f (x+1) = f x) :
    ∃ a, p ≤ a ∧ a ≤ x ∧ Breakpoint f p q a ∧ f a = f x := by
  by_cases hb : Breakpoint f p q x
  · exact ⟨x,hp,le_rfl,hb,rfl⟩
  · simp only [Breakpoint, not_or, ne_eq, not_not] at hb
    have eqn : f x = f (x-1) := by omega
    have eqn' : f ((x-1)+1) = f (x-1) := by simpa using eqn
    obtain ⟨a,ha,ha',hab,hav⟩ := flat_left f p q (x-1) (by omega) (by omega) eqn'
    exact ⟨a,ha,by omega,hab,hav.trans eqn.symm⟩
termination_by (x-p).toNat
decreasing_by
  simp only [Breakpoint, not_or] at hb
  omega

private theorem flat_right (f : ℤ → ℤ) (p q x : ℤ) (hp : p < x) (hx : x ≤ q)
    (flat : f (x-1) = f x) :
    ∃ b, x ≤ b ∧ b ≤ q ∧ Breakpoint f p q b ∧ f b = f x := by
  by_cases hb : Breakpoint f p q x
  · exact ⟨x,le_rfl,hx,hb,rfl⟩
  · simp only [Breakpoint, not_or, ne_eq, not_not] at hb
    have eqn : f (x+1) = f x := by omega
    have eqn' : f ((x+1)-1) = f (x+1) := by simpa using eqn.symm
    obtain ⟨b,hb,hb',hbb,hbv⟩ := flat_right f p q (x+1) (by omega) (by omega) eqn'
    exact ⟨b,by omega,hb',hbb,hbv.trans eqn⟩
termination_by (q-x).toNat
decreasing_by
  simp only [Breakpoint, not_or] at hb
  omega

theorem generic_of_injOn_breakpoints {f : ℤ → ℤ} {p q lo : ℤ} {n : ℕ} (hpq : p ≤ q)
    (hs : f p = lo) (ht : f q = lo+n)
    (hb : ∀ x, p ≤ x → x ≤ q → lo ≤ f x ∧ f x ≤ lo+n)
    (step : ∀ x, p ≤ x → x < q → |f (x+1) - f x| ≤ 1)
    (inj : ∀ x y, p ≤ x → x ≤ q → p ≤ y → y ≤ q →
      Breakpoint f p q x → Breakpoint f p q y → f x = f y → x = y) :
    Generic f p q lo n := by
  have unit (x : ℤ) (hx : p ≤ x) (hx' : x < q) : Neighbors (f x) (f (x+1)) := by
    have small := abs_le.mp (step x hx hx')
    by_contra bad
    unfold Neighbors at bad
    have hflat : f (x+1) = f x := by omega
    obtain ⟨a,ha,ha',hab,hav⟩ := flat_left f p q x hx hx' hflat
    obtain ⟨b,hb',hb'',hbb,hbv⟩ := flat_right f p q (x+1) (by omega) (by omega) (by simpa using hflat.symm)
    have he := inj a b ha (by omega) (by omega) hb'' hab hbb (by omega)
    omega
  have ist (x : ℤ) (hx : Inside p x q) (turn : Turn f x) : Breakpoint f p q x := by
    have h := unit x (by unfold Inside at hx; omega) (by unfold Inside at hx; omega)
    right; right
    unfold Turn at turn; unfold Neighbors at h; omega
  refine ⟨hs,ht,?_,?_,?_⟩
  · intro x hx
    have range := hb x (by unfold Inside at hx; omega) (by unfold Inside at hx; omega)
    have a := hb (x-1) (by unfold Inside at hx; omega) (by unfold Inside at hx; omega)
    have b := hb (x+1) (by unfold Inside at hx; omega) (by unfold Inside at hx; omega)
    have e := unit (x-1) (by unfold Inside at hx; omega) (by unfold Inside at hx; omega)
    simp only [sub_add_cancel] at e
    have e' := unit x (by unfold Inside at hx; omega) (by unfold Inside at hx; omega)
    by_contra bad
    have turn : Turn f x := by unfold Turn; unfold Neighbors at e e'; omega
    have br := ist x hx turn
    by_cases he : f x = lo
    · have eqn := inj x p (by unfold Inside at hx; omega) (by unfold Inside at hx; omega)
        le_rfl hpq br (Or.inl rfl) (he.trans hs.symm)
      unfold Inside at hx; omega
    · have he' : f x = lo+n := by omega
      have eqn := inj x q (by unfold Inside at hx; omega) (by unfold Inside at hx; omega)
        hpq le_rfl br (Or.inr (Or.inl rfl)) (he'.trans ht.symm)
      unfold Inside at hx; omega
  · intro x y hx hy hxy
    rcases hxy with hxy|hxy
    · subst y
      exact unit x (by unfold Between at *; omega) (by unfold Between at *; omega)
    · subst x
      have e := unit y (by unfold Between at *; omega) (by unfold Between at *; omega)
      unfold Neighbors at *; tauto
  · intro x y hx hy tx ty eqn
    apply inj x y _ _ _ _ (ist x hx tx) (ist y hy ty) eqn <;> unfold Inside at * <;> omega

end OMA.S_mo_495605.CrookedLimits.Factorization
end

/- Source module PublishedFactor -/
section
namespace OMA.S_mo_495605.CrookedLimits.Factorization

theorem canonical_factor_of_injOn_breakpoints {m n : ℕ} {s : ℤ → ℤ}
    (hs : s 0 = 0) (he : s m = n)
    (hb : ∀ x : ℤ, 0 ≤ x → x ≤ m → 0 ≤ s x ∧ s x ≤ n)
    (step : ∀ x : ℤ, 0 ≤ x → x < m → |s (x+1)-s x| ≤ 1)
    (inj : ∀ x y : ℤ, 0 ≤ x → x ≤ m → 0 ≤ y → y ≤ m →
      Breakpoint s 0 m x → Breakpoint s 0 m y → s x = s y → x = y) :
    ∃ lift : ℕ → ℤ, lift 0 = 0 ∧ lift (bendWalk n).length = m ∧
      (∀ t ≤ (bendWalk n).length, 0 ≤ lift t ∧ lift t ≤ m) ∧
      (∀ t < (bendWalk n).length, |lift (t+1)-lift t| ≤ 1) ∧
      (∀ t ≤ (bendWalk n).length, s (lift t) = (bendWalk n).height t) ∧
      ∀ j : ℤ, 0 ≤ j → j ≤ m → ∃ t ≤ (bendWalk n).length, lift t = j := by
  apply canonical_factors_through_generic
  exact generic_of_injOn_breakpoints (by omega) hs (by simpa using he)
    (by simpa using hb) step inj

def clampedVertex (m : ℕ) (x : ℤ) : Fin (m+1) := ⟨min x.toNat m, by omega⟩

private theorem clampedVertex_val {m : ℕ} {x : ℤ} (h0 : 0 ≤ x) (hm : x ≤ m) :
    ((clampedVertex m x).val : ℤ) = x := by
  change ((min x.toNat m : ℕ) : ℤ) = x
  rw [min_eq_left (by omega)]
  omega

def intHeights {m n : ℕ} (s : Fin (m+1) → Fin (n+1)) (x : ℤ) : ℤ :=
  (s (clampedVertex m x)).val

theorem canonical_factor_fin {m n : ℕ} (s : Fin (m+1) → Fin (n+1))
    (hs : intHeights s 0 = 0) (he : intHeights s m = n)
    (step : ∀ x : ℤ, 0 ≤ x → x < m → |intHeights s (x+1)-intHeights s x| ≤ 1)
    (inj : ∀ x y : ℤ, 0 ≤ x → x ≤ m → 0 ≤ y → y ≤ m →
      Breakpoint (intHeights s) 0 m x → Breakpoint (intHeights s) 0 m y →
      intHeights s x = intHeights s y → x = y) :
    ∃ h : Fin ((bendWalk n).length+1) → Fin (m+1), Function.Surjective h ∧
      (∀ i j, i.val+1 = j.val → |((h j).val : ℤ)-(h i).val| ≤ 1) ∧
      (∀ i, ((s (h i)).val : ℤ) = (bendWalk n).height i.val) ∧
      (∀ i, i.val = 0 → (h i).val = 0) ∧
      (∀ i, i.val = (bendWalk n).length → (h i).val = m) := by
  have bound (x : ℤ) (_h₀ : 0 ≤ x) (_hm : x ≤ m) :
      0 ≤ intHeights s x ∧ intHeights s x ≤ n := by
    have := (s (clampedVertex m x)).isLt
    unfold intHeights
    omega
  obtain ⟨v,hfirst,hlast,hrange,hstep,hexact,honto⟩ :=
    canonical_factor_of_injOn_breakpoints hs he bound step inj
  let h (i : Fin ((bendWalk n).length+1)) : Fin (m+1) := clampedVertex m (v i.val)
  have coords (i : Fin ((bendWalk n).length+1)) : ((h i).val : ℤ) = v i.val :=
    clampedVertex_val (hrange _ (by omega)).1 (hrange _ (by omega)).2
  refine ⟨h,?_,?_,?_,?_,?_⟩
  · intro j
    obtain ⟨t,ht,hej⟩ := honto j.val (by omega) (by omega)
    let i : Fin ((bendWalk n).length+1) := ⟨t,by omega⟩
    refine ⟨i, Fin.ext ?_⟩
    exact_mod_cast (coords i).trans hej
  · intro i j hij
    rw [coords i,coords j,← hij]
    exact hstep i.val (by omega)
  · intro i
    exact hexact i.val (by omega)
  · intro i hi
    have hh := coords i
    rw [hi,hfirst] at hh; omega
  · intro i hi
    have hh := coords i
    rw [hi,hlast] at hh; omega

end OMA.S_mo_495605.CrookedLimits.Factorization
end

/- Source module StretchInteger -/
section
open Set
namespace OMA.S_mo_495605.CrookedLimits.PointedDiscretization
open Factorization

def width (H : ℕ → ℤ) (i : ℕ) : ℕ := (H (i+1)-H i).natAbs

def knot (H : ℕ → ℤ) : ℕ → ℕ
  | 0 => 0
  | i+1 => knot H i + width H i

def leg (a b k : ℤ) : ℤ := if a≤b then a+k else a-k

def expanded (H : ℕ → ℤ) : ℕ → ℤ → ℤ
  | 0,_ => H 0
  | i+1,k => if k ≤ (knot H i:ℤ) then expanded H i k else leg (H i) (H (i+1)) (k-knot H i)

theorem width_value (H : ℕ → ℤ) (i : ℕ) : (width H i:ℤ) = |H (i+1)-H i| := Int.natCast_natAbs _

theorem knot_mono (H : ℕ → ℤ) : Monotone (knot H) :=
  monotone_nat_of_le_succ (fun _ => Nat.le_add_right _ _)

theorem leg_end (a b : ℤ) : leg a b |b-a| = b := by
  dsimp [leg]
  split <;> rename_i h
  · rw [abs_of_nonneg (by omega)]; omega
  · rw [abs_of_nonpos (by omega)]; omega

theorem expanded_end (H : ℕ → ℤ) (i : ℕ) : expanded H i (knot H i) = H i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [knot,expanded,Nat.cast_add]
    split
    · rename_i h
      have w : width H i=0 := by omega
      have e := width_value H i
      rw [w] at e
      have diff : H (i+1)-H i=0 := abs_eq_zero.mp (by simpa using e.symm)
      simp [w,ih]; omega
    · rw [add_sub_cancel_left,width_value,leg_end]

theorem expanded_leg (H : ℕ → ℤ) {m i : ℕ} (hi : i < m) {x : ℤ}
    (lo : (knot H i:ℤ) ≤ x) (up : x ≤ (knot H (i+1):ℤ)) :
    expanded H m x = leg (H i) (H (i+1)) (x-knot H i) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
    · have le : (knot H (i+1):ℤ) ≤ knot H m := by exact_mod_cast knot_mono H h
      rw [expanded,if_pos (up.trans le)]
      exact ih h
    · rw [expanded]
      split
      · rename_i h
        have e : x=(knot H i:ℤ) := by omega
        rw [e,expanded_end]; simp [leg]
      · rfl

theorem expanded_vertex (H : ℕ → ℤ) {i m : ℕ} (hi : i ≤ m) :
    expanded H m (knot H i) = H i := by
  rcases lt_or_eq_of_le hi with h|rfl
  · rw [expanded_leg H h le_rfl (by exact_mod_cast knot_mono H (Nat.le_succ i))]
    simp [leg]
  · exact expanded_end _ _

theorem edge_cover (H : ℕ → ℤ) {m : ℕ} {x : ℤ} (lo : 0 ≤ x) (up : x < (knot H m:ℤ)) :
    ∃ i < m, (knot H i:ℤ) ≤ x ∧ x < (knot H (i+1):ℤ) := by
  induction m with
  | zero => simp [knot] at up; omega
  | succ m ih =>
    by_cases h : x < (knot H m:ℤ)
    · obtain ⟨i,hi,l,u⟩ := ih h
      exact ⟨i,by omega,l,u⟩
    · exact ⟨m,Nat.lt_succ_self _,by omega,up⟩

theorem leg_bounds (a b k : ℤ) (lo : 0 ≤ k) (hi : k ≤ |b-a|) :
    min a b ≤ leg a b k ∧ leg a b k ≤ max a b := by
  dsimp [leg]
  split <;> rename_i h
  · rw [abs_of_nonneg (by omega)] at hi
    rw [min_eq_left h,max_eq_right h]; omega
  · rw [abs_of_nonpos (by omega)] at hi
    rw [min_eq_right (by omega),max_eq_left (by omega)]; omega

theorem expanded_bounded {H : ℕ → ℤ} {m n : ℕ} (bound : ∀ i ≤ m, 0≤H i ∧ H i≤n)
    (x : ℤ) (hx : 0 ≤ x) (ht : x ≤ (knot H m:ℤ)) : 0 ≤ expanded H m x ∧ expanded H m x ≤ n := by
  rcases lt_or_eq_of_le ht with h|rfl
  · obtain ⟨i,hi,hl,hu⟩ := edge_cover H hx h
    rw [expanded_leg H hi hl hu.le]
    have ed := width_value H i
    simp only [knot,Nat.cast_add] at hu
    have pair := leg_bounds (H i) (H (i+1)) (x-knot H i) (by omega) (by omega)
    obtain ⟨a,b⟩ := bound i hi.le
    obtain ⟨c,d⟩ := bound (i+1) hi
    exact ⟨(le_min a c).trans pair.1,pair.2.trans (max_le b d)⟩
  · rw [expanded_end]; exact bound _ le_rfl

theorem expanded_step (H : ℕ → ℤ) (m : ℕ) (x : ℤ) (hx : 0 ≤ x) (ht : x < (knot H m:ℤ)) :
    |expanded H m (x+1)-expanded H m x| ≤ 1 := by
  obtain ⟨i,hi,hl,hu⟩ := edge_cover H hx ht
  rw [expanded_leg H hi (x:=x+1) (by omega) (by omega),expanded_leg H hi hl hu.le]
  dsimp [leg]; split <;> exact abs_le.mpr ⟨by omega,by omega⟩

theorem breakpoint_is_knot (H : ℕ → ℤ) (m : ℕ) (x : ℤ) (hx : 0 ≤ x)
    (ht : x ≤ (knot H m:ℤ)) (br : Breakpoint (expanded H m) 0 (knot H m) x) :
    ∃ i ≤ m, x=(knot H i:ℤ) := by
  rcases lt_or_eq_of_le ht with h|h
  swap
  · exact ⟨m,le_rfl,h⟩
  obtain ⟨i,hi,hl,hu⟩ := edge_cover H hx h
  by_cases eqn : x=(knot H i:ℤ)
  · exact ⟨i,hi.le,eqn⟩
  have positive : 0<x := by omega
  have bad := br.resolve_left (by omega) |>.resolve_left (by omega)
  exfalso; apply bad
  rw [expanded_leg H hi (x:=x+1) (by omega) (by omega),expanded_leg H hi hl hu.le,
    expanded_leg H hi (x:=x-1) (by omega) (by omega)]
  dsimp [leg]; split <;> omega

theorem expanded_generic {H : ℕ → ℤ} {m n : ℕ} (h0 : H 0=0) (h1 : H m=n)
    (bound : ∀ i ≤ m, 0≤H i ∧ H i≤n)
    (injective : ∀ i ≤ m, ∀ j ≤ m, H i=H j → i=j) :
    Generic (expanded H m) 0 (knot H m) 0 n := by
  apply generic_of_injOn_breakpoints (by positivity)
  · exact (expanded_vertex H (Nat.zero_le m)).trans h0
  · simpa [expanded_end] using h1
  · simpa only [zero_add] using expanded_bounded bound
  · exact expanded_step H m
  · intro x y hx hxm hy hym bx by' eqn
    obtain ⟨i,hi,rfl⟩ := breakpoint_is_knot H m x hx hxm bx
    obtain ⟨j,hj,rfl⟩ := breakpoint_is_knot H m y hy hym by'
    rw [expanded_vertex H hi,expanded_vertex H hj] at eqn
    rw [injective i hi j hj eqn]

end OMA.S_mo_495605.CrookedLimits.PointedDiscretization
end

/- Source module StretchClock -/
section
open Set
namespace OMA.S_mo_495605.CrookedLimits.PointedDiscretization

noncomputable def clock (H : ℕ → ℤ) : ℕ → ℝ → ℝ
  | 0,_ => 0
  | i+1,x => clock H i x + min 1 (max 0 ((x - knot H i) / width H i))

theorem clock_continuous (H : ℕ → ℤ) (m : ℕ) : Continuous (clock H m) := by
  induction m with
  | zero => exact continuous_const
  | succ m ih => exact ih.add (continuous_const.min (continuous_const.max
      ((continuous_id.sub continuous_const).div_const _)))

theorem clock_bounds (H : ℕ → ℤ) (m : ℕ) (t : ℝ) : 0 ≤ clock H m t ∧ clock H m t ≤ m := by
  induction m with
  | zero => simp [clock]
  | succ m ih =>
    simp only [clock,Nat.cast_add,Nat.cast_one]
    constructor
    · exact add_nonneg ih.1 (le_min zero_le_one (le_max_left _ _))
    · exact add_le_add ih.2 (min_le_left _ _)

theorem clock_zero (H : ℕ → ℤ) (m : ℕ) : clock H m 0=0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [clock,ih,max_eq_left (div_nonpos_of_nonpos_of_nonneg (by simp) (Nat.cast_nonneg _))]
    simp

theorem clock_full (H : ℕ → ℤ) (m : ℕ) (nonflat : ∀ i < m, 0<width H i) {x : ℝ}
    (hx : (knot H m:ℝ) ≤ x) : clock H m x = m := by
  induction m with
  | zero => simp [clock]
  | succ m ih =>
    have hp : 0 < (width H m:ℝ) := by exact_mod_cast nonflat m (by omega)
    simp only [knot,Nat.cast_add] at hx
    have q : 1 ≤ (x-knot H m)/width H m := (le_div_iff₀ hp).mpr (by linarith)
    rw [clock,ih (fun i hi => nonflat i (by omega)) (by linarith),max_eq_right (by linarith),
      min_eq_left q]; simp

theorem clock_leg (H : ℕ → ℤ) {m i : ℕ} (nonflat : ∀ j < m, 0<width H j) (hi : i < m)
    {x : ℝ} (hl : (knot H i:ℝ) ≤ x) (hr : x ≤ (knot H (i+1):ℝ)) :
    clock H m x = i + (x-knot H i)/width H i := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
    · have hm : (knot H (i+1):ℝ) ≤ knot H m := by exact_mod_cast knot_mono H h
      rw [clock,max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))]
      simpa using ih (fun j hj => nonflat j (by omega)) h
    · have hw : (0:ℝ)<width H i := by exact_mod_cast nonflat i (by omega)
      simp only [knot,Nat.cast_add] at hr
      rw [clock,clock_full H i (fun j hj => nonflat j (by omega)) hl,
        max_eq_right (div_nonneg (by linarith) hw.le), min_eq_right ((div_le_one hw).mpr (by linarith))]

noncomputable def timeChange (H : ℕ → ℤ) (m : ℕ) (hm : 0 < m) : C(Interval,Interval) :=
  ⟨fun x => ⟨clock H m ((knot H m:ℝ)*x.val) / m,
    div_nonneg (clock_bounds _ _ _).1 (Nat.cast_nonneg _),
    (div_le_one (Nat.cast_pos.mpr hm : (0:ℝ) < m)).mpr (clock_bounds _ _ _).2⟩,
    (((clock_continuous H m).comp (continuous_const.mul continuous_subtype_val)).div_const _).subtype_mk _⟩

theorem timeChange_start (H : ℕ → ℤ) (m : ℕ) (hm : 0 < m) : timeChange H m hm 0=0 := by
  apply Subtype.ext; change clock H m ((knot H m:ℝ)*0)/m=0; simp [clock_zero]

theorem timeChange_end (H : ℕ → ℤ) (m : ℕ) (hm : 0 < m) (nonflat : ∀ i < m, 0<width H i) :
    timeChange H m hm 1=1 := by
  apply Subtype.ext; change clock H m ((knot H m:ℝ)*1)/m=1
  rw [mul_one,clock_full H m nonflat le_rfl]; exact div_self (by positivity)

theorem timeChange_onto (H : ℕ → ℤ) (m : ℕ) (hm : 0 < m) (nonflat : ∀ i < m, 0<width H i) :
    Function.Surjective (timeChange H m hm) := by
  intro y
  apply intermediate_value_univ (0:Interval) 1 (timeChange H m hm).continuous
  rw [timeChange_start,timeChange_end H m hm nonflat]; exact y.2

theorem nonflat_of_distinct {H : ℕ → ℤ} {m : ℕ}
    (inj : ∀ i ≤ m, ∀ j ≤ m, H i = H j → i=j) (i : ℕ) (hi : i < m) : 0<width H i := by
  have ne : H (i+1) ≠ H i := fun h => by have eqn := inj (i+1) hi i hi.le h; omega
  dsimp [width]
  exact Int.natAbs_pos.mpr (sub_ne_zero.mpr ne)

end OMA.S_mo_495605.CrookedLimits.PointedDiscretization
end

/- Source module StretchReal -/
section
open Set
namespace OMA.S_mo_495605.CrookedLimits.PointedDiscretization

theorem stretch_identity (H : ℕ → ℤ) (m : ℕ) (nonflat : ∀ j < m, 0<width H j)
    {t : ℝ} (ht : 0≤t) (ht' : t≤(knot H m:ℝ)) :
    walkLine (fun i => (H i:ℝ)) m (clock H m t) =
      walkLine (fun k => (expanded H m k:ℝ)) (knot H m) t := by
  rcases lt_or_eq_of_le ht' with hlt|rfl
  swap
  · rw [clock_full H m nonflat le_rfl,raw_vertex _ _ _ le_rfl,raw_vertex _ _ _ le_rfl,expanded_end]
  let k := ⌊t⌋₊
  have kl : (k:ℝ) ≤ t := Nat.floor_le ht
  have ku : t < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hkm : k < knot H m := by exact_mod_cast kl.trans_lt hlt
  obtain ⟨i,hi,il,iu⟩ := edge_cover H (x:=(k:ℤ)) (by positivity) (by exact_mod_cast hkm)
  have ik : (knot H i:ℝ) ≤ k := by exact_mod_cast il
  have ki : (k:ℝ)+1 ≤ knot H (i+1) := by exact_mod_cast (show k+1≤knot H (i+1) by omega)
  have hl := ik.trans kl
  have hu := ku.le.trans ki
  have hw : (0:ℝ)<width H i := by exact_mod_cast nonflat i hi
  have hp : (t-knot H i)/width H i ≤ (1:ℝ) := (div_le_one hw).mpr (by
    have hh : t ≤ (knot H i:ℝ) + width H i := by simpa only [knot,Nat.cast_add] using hu
    linarith)
  have hn : (0:ℝ)≤(t-knot H i)/width H i := div_nonneg (by linarith) hw.le
  rw [clock_leg H nonflat hi hl hu,raw_cell _ hi (by linarith) (by linarith),
    raw_cell _ hkm kl ku.le]
  have a0 := expanded_leg H hi il iu.le
  have a1 := expanded_leg H hi (x:=(k:ℤ)+1) (by omega) (by omega)
  simp only [Nat.cast_add,Nat.cast_one]
  rw [a0,a1]
  have wv := width_value H i
  by_cases rise : H i≤H (i+1)
  · rw [abs_of_nonneg (by omega)] at wv
    have dy : (H (i+1):ℝ)-(H i:ℝ) = width H i := by exact_mod_cast wv.symm
    simp only [leg,if_pos rise,Int.cast_add,Int.cast_sub,Int.cast_natCast,Int.cast_one,add_sub_cancel_left]
    rw [dy]; field_simp; ring
  · rw [abs_of_nonpos (by omega)] at wv
    have dy : (H (i+1):ℝ)-(H i:ℝ) = -(width H i:ℝ) := by
      have eqn : (width H i:ℝ) = -((H (i+1):ℝ)-(H i:ℝ)) := by exact_mod_cast wv
      linarith
    simp only [leg,if_neg rise,Int.cast_add,Int.cast_sub,Int.cast_natCast,Int.cast_one,add_sub_cancel_left]
    rw [dy]; field_simp; ring

theorem normalized_stretch_identity (H : ℕ → ℤ) (m : ℕ) (hm : 0 < m)
    (nonflat : ∀ i < m, 0<width H i) (x : Interval) :
    walkLine (fun i => (H i:ℝ)) m ((m:ℝ)*(timeChange H m hm x).val) =
      walkLine (fun k => (expanded H m k:ℝ)) (knot H m) ((knot H m:ℝ)*x.val) := by
  have eqn : (m:ℝ)*(timeChange H m hm x).val = clock H m ((knot H m:ℝ)*x.val) := by
    change (m:ℝ)*(clock H m _ / m) = _
    field_simp
  rw [eqn]
  exact stretch_identity H m nonflat (mul_nonneg (Nat.cast_nonneg _) x.2.1)
    (by simpa using mul_le_mul_of_nonneg_left x.2.2 (Nat.cast_nonneg (knot H m) : 0 ≤ (knot H m:ℝ)))

end OMA.S_mo_495605.CrookedLimits.PointedDiscretization
end

/- Source module NormalizeLift -/
section
open Set
namespace OMA.S_mo_495605.CrookedLimits.PointedDiscretization

theorem normalize_vertex_factor (L K : ℕ) (_hL : 0<L) (hK : 0<K) (s : ℤ → ℤ)
    (W : ℕ → ℤ) (v : ℕ → ℤ) (v0 : v 0=0) (ve : v L=K)
    (vb : ∀ i≤L, 0≤v i ∧ v i≤K) (vs : ∀ i<L, |v (i+1)-v i|≤1)
    (correct : ∀ i≤L, s (v i)=W i) :
    ∃ u : C(Interval,Interval), Function.Surjective u ∧ u 0=0 ∧ u 1=1 ∧
      ∀ x : Interval, walkLine (fun j => (s j:ℝ)) K ((K:ℝ)*(u x).val) =
        walkLine (fun j => (W j:ℝ)) L ((L:ℝ)*x.val) := by
  let t (i : ℕ) := (v i).toNat
  have vnat (i : ℕ) (hi : i ≤L) : (t i:ℤ)=v i := Int.toNat_of_nonneg (vb i hi).1
  have tb (i : ℕ) (hi : i ≤ L) : t i ≤ K := by
    have hh := (vb i hi).2
    rw [← vnat i hi] at hh
    exact_mod_cast hh
  let a (i : ℕ) : ℝ := t i
  have ba (i : ℕ) (hi : i ≤ L) : a i ∈ Icc 0 (K:ℝ) :=
    ⟨Nat.cast_nonneg _,by change (t i:ℝ) ≤ K; exact_mod_cast tb i hi⟩
  let u := normalizedWord L K hK a ba
  have u0 : u 0=0 := by
    apply Subtype.ext; change walkLine a L ((L:ℝ)*0)/K=0
    rw [mul_zero,← Nat.cast_zero (R:=ℝ),raw_vertex a L 0 (Nat.zero_le _)]
    simp [a,t,v0]
  have u1 : u 1=1 := by
    apply Subtype.ext; change walkLine a L ((L:ℝ)*1)/K=1
    rw [mul_one,raw_vertex a L L le_rfl]
    simp [a,t,ve,show K≠0 by omega]
  refine ⟨u,?_,u0,u1,?_⟩
  · intro y
    apply intermediate_value_univ (0:Interval) 1 u.continuous
    rw [u0,u1]; exact y.2
  intro x
  have cc : (K:ℝ)*(u x).val = walkLine a L ((L:ℝ)*x.val) := by
    change (K:ℝ)*(walkLine a L _ / K) = _
    field_simp
  rw [cc]
  have adj (i : ℕ) (hi : i<L) : t i = t (i+1) ∨ t (i+1)=t i+1 ∨ t i=t (i+1)+1 := by
    have hv := abs_le.mp (vs i hi)
    rw [←vnat i hi.le,←vnat (i+1) hi] at hv
    omega
  have heq := Factorization.walkLine_composition (fun j => (s j:ℝ)) t L K tb adj
    (mul_nonneg (Nat.cast_nonneg _) x.2.1)
    (by simpa using mul_le_mul_of_nonneg_left x.2.2 (Nat.cast_nonneg L : 0≤(L:ℝ)))
  rw [heq]
  rw [walkLine_congr (b:=fun j => (W j:ℝ)) (fun i hi => by rw [vnat i hi,correct i hi])]

theorem positive_knots {H : ℕ → ℤ} {m : ℕ} (hm : 0 < m) (nonflat : ∀ i < m, 0<width H i) :
    0 < knot H m := by
  have h_1 : 0 < knot H 1 := by simpa [knot] using nonflat 0 hm
  exact h_1.trans_le (knot_mono H hm)

end OMA.S_mo_495605.CrookedLimits.PointedDiscretization
end

/- Source module EndpointTour -/
section
open Set
namespace OMA.S_mo_495605.CrookedLimits.PointedDiscretization

theorem endpoint_tour (f : C(Interval,Interval)) (fs : Function.Surjective f) (f0 : f 0=0) :
    ∃ u : C(Interval,Interval), Function.Surjective u ∧ u 0=0 ∧
      (f.comp u) 0=0 ∧ (f.comp u) 1=1 := by
  obtain ⟨z,hz⟩ := fs 1
  let r : Path (1:Interval) z :=
    ⟨⟨fun t => Set.Icc.convexComb 1 z t,by fun_prop⟩,by simp,by simp⟩
  let p : Path (0:Interval) z := Path.id.trans r
  refine ⟨p.toContinuousMap,?_,p.source,?_,?_⟩
  · intro y
    change y ∈ range (Path.id.trans r)
    rw [Path.trans_range]
    left; exact ⟨y,rfl⟩
  · change f (p 0) = 0
    rw [p.source,f0]
  · change f (p 1) = 1
    rw [p.target,hz]

end OMA.S_mo_495605.CrookedLimits.PointedDiscretization
end

/- Source module DistinctGrid -/
section
open Set
namespace OMA.S_mo_495605.CrookedLimits.PointedDiscretization

theorem distinct_grid_samples (g : C(Interval,Interval)) (g0 : g 0=0) (g1 : g 1=1)
    (m K : ℕ) (hm : 0 < m) (hK : 0 < K) :
    ∃ H : ℕ → ℤ, let N := (m+1)*K+m
      H 0 = 0 ∧ H m=N ∧ (∀ i ≤ m, 0 ≤ H i ∧ H i ≤ N) ∧
      (∀ i ≤ m, ∀ j ≤ m, H i=H j → i=j) ∧
      ∀ i ≤ m, |(H i:ℝ) / N - (g (grid m i hm)).val| ≤ 2/(K:ℝ) := by
  let y (i : ℕ) : ℝ := (g (grid m i hm)).val
  let v (i : ℕ) : ℕ := ⌊(K:ℝ)*y i⌋₊
  let h (i : ℕ) : ℕ := (m+1)*v i + i
  let N := (m+1)*K+m
  have ypos (i) : 0 ≤ y i := (g _).property.1
  have ysmall (i) : y i ≤ 1 := (g _).property.2
  have zero_grid : grid m 0 hm = 0 := Subtype.ext (by rw [grid_value hm (Nat.zero_le _)]; simp)
  have end_grid : grid m m hm = 1 := Subtype.ext (by rw [grid_value hm le_rfl]; simp [hm.ne'])
  have vz : v 0 = 0 := by simp [v,y,zero_grid,g0]
  have ve : v m = K := by simp [v,y,end_grid,g1]
  have vbound (i) : v i ≤ K := by
    apply Nat.floor_le_of_le
    calc (K:ℝ)*y i ≤ (K:ℝ)*1 := mul_le_mul_of_nonneg_left (ysmall _) (by positivity)
         _ = K := mul_one _
  have Kr : 0 < (K:ℝ) := by exact_mod_cast hK
  have Nr : 0 < (N:ℝ) := by dsimp [N]; positivity
  refine ⟨fun i => (h i : ℤ), ?_, ?_, ?_, ?_, ?_⟩
  · simp [h,vz]
  · simp [h,ve]
  · intro i hi
    have hh : h i ≤ N := Nat.add_le_add (Nat.mul_le_mul_left _ (vbound i)) hi
    change 0 ≤ (h i:ℤ) ∧ (h i:ℤ) ≤ (N:ℤ)
    exact ⟨by positivity,by exact_mod_cast hh⟩
  · intro i hi j hj e
    change (h i:ℤ) = (h j:ℤ) at e
    have e' : h i = h j := by exact_mod_cast e
    have residues := congrArg (fun a : ℕ => a % (m+1)) e'
    simpa [h,Nat.add_mod,Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi),
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le hj)] using residues
  · intro i hi
    change |((h i:ℕ):ℝ)/(N:ℝ)-y i| ≤ 2/(K:ℝ)
    have vf : (v i:ℝ) ≤ K*y i := Nat.floor_le (mul_nonneg Kr.le (ypos _))
    have vf' : (K:ℝ)*y i < v i+1 := Nat.lt_floor_add_one _
    have hir : (i:ℝ) ≤ m := by exact_mod_cast hi
    have ne : (N:ℝ) = ((m:ℝ)+1)*K+m := by simp [N]
    have he : (h i:ℝ) = ((m:ℝ)+1)*(v i:ℝ)+i := by simp [h]
    have inf : -(2*((m:ℝ)+1)) ≤ (h i:ℝ) - N*y i := by
      rw [ne,he]
      nlinarith [mul_nonneg (show (0:ℝ) ≤ m+1 by positivity) (sub_nonneg.mpr vf'.le),
        mul_nonneg (show (0:ℝ) ≤ m by positivity) (sub_nonneg.mpr (ysmall i)),
        Nat.cast_nonneg (α:=ℝ) i]
    have sup : (h i:ℝ) - N*y i ≤ 2*((m:ℝ)+1) := by
      rw [ne,he]
      nlinarith [mul_nonneg (show (0:ℝ) ≤ m+1 by positivity) (sub_nonneg.mpr vf),
        mul_nonneg (show (0:ℝ) ≤ m by positivity) (ypos i)]
    rw [show (h i:ℝ)/N-y i=((h i:ℝ)-N*y i)/N by field_simp, abs_div,abs_of_pos Nr]
    apply (div_le_div_iff₀ Nr Kr).mpr
    have hs := mul_le_mul_of_nonneg_right (abs_le.mpr ⟨inf,sup⟩) Kr.le
    apply hs.trans
    rw [ne]
    nlinarith [show (0:ℝ) ≤ m by positivity]

end OMA.S_mo_495605.CrookedLimits.PointedDiscretization
end

/- Source module GenericSample -/
section
open Set
namespace OMA.S_mo_495605.CrookedLimits.PointedDiscretization

private theorem generic_interp_bound (H : ℕ → ℤ) (m N : ℕ)
    (g : C(Interval,Interval)) (ε : ℝ) (sample : ∀ (x : Interval) (i : ℕ), i ≤ m →
      |(m:ℝ)*x.val-i| ≤ 1 → |(H i:ℝ)/(N:ℝ) - (g x).val| < ε) (x : Interval) :
    |walkLine (fun i => (H i:ℝ)) m ((m:ℝ)*x.val)/N - (g x).val| < ε := by
  let i := floorIndex m x
  have hi : i ≤ m := floorIndex_le m x
  obtain ⟨l,r⟩ := floorIndex_cell m x
  change (i:ℝ) ≤ (m:ℝ)*x.val at l
  change (m:ℝ)*x.val < (i:ℝ)+1 at r
  have left := sample x i hi (abs_le.mpr ⟨by linarith,by linarith⟩)
  rcases hi.lt_or_eq with lt | eq
  · have right := sample x (i+1) lt (by push_cast; exact abs_le.mpr ⟨by linarith,by linarith⟩)
    rw [walkLine_on_edge _ lt l r.le]
    let t := (m:ℝ)*x.val-i
    have h0 : 0 ≤ t := sub_nonneg.mpr l
    have h1 : 0 ≤ 1-t := by dsimp [t]; linarith
    have reduce : ((H i:ℝ) + (H (i+1)-H i : ℝ)*t)/N-(g x).val =
      (1-t)*((H i:ℝ)/N-(g x).val) + t*((H (i+1):ℝ)/N-(g x).val) := by ring
    change |((H i:ℝ) + (H (i+1)-H i : ℝ)*t)/N-(g x).val| < ε
    rw [reduce]
    have c := max_lt left right
    let e := max |(H i:ℝ)/N - (g x).val| |(H (i+1):ℝ)/N-(g x).val|
    have e0 : |(H i:ℝ)/N-(g x).val| ≤ e := le_max_left _ _
    have e1 : |(H (i+1):ℝ)/N-(g x).val| ≤ e := le_max_right _ _
    calc
      _ ≤ |(1-t)*((H i:ℝ)/N-(g x).val)| + |t*((H (i+1):ℝ)/N-(g x).val)| := abs_add_le _ _
      _ ≤ (1-t)*e+t*e := by
        rw [abs_mul,abs_of_nonneg h1,abs_mul,abs_of_nonneg h0]
        exact add_le_add (mul_le_mul_of_nonneg_left e0 h1) (mul_le_mul_of_nonneg_left e1 h0)
      _ = e := by ring
      _ < ε := c
  · rw [walkLine_finished _ (eq ▸ l),←eq]
    exact left

theorem generic_uniform_approximation (g : C(Interval,Interval)) (g0 : g 0=0) (g1 : g 1=1)
    (ε : ℝ) (hε : 0 < ε) (N₀ : ℕ) :
    ∃ (m N : ℕ) (H : ℕ → ℤ), 0 < m ∧ 0<N ∧ N₀≤N ∧ H 0=0 ∧ H m=N ∧
      (∀ i ≤ m, 0≤H i ∧ H i≤N) ∧ (∀ i ≤ m, ∀ j ≤ m, H i=H j → i=j) ∧
      ∀ x : Interval, |walkLine (fun i => (H i:ℝ)) m ((m:ℝ)*x.val)/N-(g x).val| < ε := by
  obtain ⟨δ,hδ,modulus⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous g.continuous) (ε/2) (half_pos hε)
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hδ
  let m := k+1
  have hm : 0 < m := Nat.succ_pos _
  have Mpos : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have mesh : 1/(m:ℝ)<δ := by simpa [m] using hk
  obtain ⟨l,hl⟩ := exists_nat_gt (4/ε)
  let K := l+N₀+1
  have hK : 0<K := by dsimp [K]; omega
  have Kpos : (0:ℝ)<K := Nat.cast_pos.mpr hK
  have res : 2/(K:ℝ) < ε/2 := by
    apply (div_lt_iff₀ Kpos).mpr
    have large := (div_lt_iff₀ hε).mp hl
    have ge : (l:ℝ) ≤ K := by exact_mod_cast (show l≤K by dsimp [K]; omega)
    nlinarith [mul_le_mul_of_nonneg_right ge hε.le]
  let N := (m+1)*K+m
  have hN : 0<N := by dsimp [N]; positivity
  have lower : N₀ ≤ N := by
    have a : K ≤ (m+1)*K := by simpa using Nat.mul_le_mul_right K (show 1 ≤ m+1 by omega)
    dsimp [N,K] at *; omega
  obtain ⟨H,h0,h1,bounds,inj,rounded⟩ := distinct_grid_samples g g0 g1 m K hm hK
  refine ⟨m,N,H,hm,hN,lower,h0,h1,bounds,inj,?_⟩
  apply generic_interp_bound H m N g ε
  intro x i hi hh
  have dt : dist x (grid m i hm) ≤ 1/(m:ℝ) := by
    change |x.val - (grid m i hm).val| ≤ 1/(m:ℝ)
    rw [grid_value hm hi,show x.val-(i:ℝ)/m=((m:ℝ)*x.val-i)/m by field_simp,
      abs_div,abs_of_pos Mpos]
    exact div_le_div_of_nonneg_right hh Mpos.le
  have near := modulus (dt.trans_lt mesh)
  change |(g x).val - (g (grid m i hm)).val| < ε/2 at near
  have he := rounded i hi
  change |(H i:ℝ)/N-(g (grid m i hm)).val| ≤ 2/(K:ℝ) at he
  have h := abs_sub_le ((H i:ℝ)/N) (g (grid m i hm)).val (g x).val
  rw [abs_sub_comm (g (grid m i hm)).val] at h
  linarith

end OMA.S_mo_495605.CrookedLimits.PointedDiscretization
end

/- Source module ForwardGlue -/
section
open Set
namespace OMA.S_mo_495605.CrookedLimits.PointedDiscretization

def StandardForward : Prop := ∀ (m n : ℕ) (s : ℤ → ℤ), Factorization.Generic s 0 m 0 n →
    ∃ v : ℕ → ℤ, v 0=0 ∧ v (StandardFactor.standard n).length=m ∧
      (∀ i≤(StandardFactor.standard n).length, 0≤v i ∧ v i ≤ m) ∧
      (∀ i<(StandardFactor.standard n).length, |v (i+1)-v i|≤1) ∧
      ∀ i≤(StandardFactor.standard n).length, s (v i)=(StandardFactor.standard n).height i

theorem standard_approximation_of_forward (forward : StandardForward) (g : C(Interval,Interval))
    (gs : Function.Surjective g) (g0 : g 0=0) (ε : ℝ) (hε : 0<ε) (N₀ : ℕ) :
    ∃ n : ℕ, ∃ hn : 0<n, N₀≤n ∧ ∃ h : C(Interval,Interval), Function.Surjective h ∧ h 0=0 ∧
      ∀ x : Interval, dist ((standardProfile n hn) x) (g (h x)) < ε := by
  obtain ⟨r,rs,r0,rg0,rg1⟩ := endpoint_tour g gs g0
  obtain ⟨m,n,H,hm,hn,large,H0,Hm,bound,injective,near⟩ :=
    generic_uniform_approximation (g.comp r) rg0 rg1 ε hε N₀
  let K := knot H m
  let w := StandardFactor.standard n
  have nonflat := nonflat_of_distinct injective
  have hK : 0<K := positive_knots hm nonflat
  have hL : 0<w.length := by
    by_contra! h
    have eqn := w.finish
    rw [Nat.le_zero.mp h,w.start] at eqn; omega
  obtain ⟨v,vs,ve,vb,steps,vc⟩ := forward K n (expanded H m) (expanded_generic H0 Hm bound injective)
  obtain ⟨u,us,u0,_,agree⟩ := normalize_vertex_factor w.length K hL hK (expanded H m) w.height v vs ve vb steps vc
  let q := timeChange H m hm
  have changeTime := normalized_stretch_identity H m hm nonflat
  let v' := r.comp (q.comp u)
  have v0 : v' 0=0 := by change r (timeChange H m hm (u 0))=0; rw [u0,timeChange_start,r0]
  refine ⟨n,hn,large,v',rs.comp ((timeChange_onto H m hm nonflat).comp us),v0,?_⟩
  intro x
  have e := near (q (u x))
  change |walkLine (fun j => (H j:ℝ)) m ((m:ℝ)*(timeChange H m hm (u x)).val)/n - (g (v' x)).val| < ε at e
  rw [changeTime,agree] at e
  exact e

theorem pointed_interval_of_forward (forward : StandardForward) :
    ∀ s : C(Interval,Interval), Function.Surjective s → s 0 = 0 → ∀ ε > 0,
      ∃ κ > 0, ∀ t : C(Interval,Interval), Function.Surjective t → t 0=0 → EpsilonCrooked t κ →
        ∃ h : C(Interval,Interval), Function.Surjective h ∧ h 0=0 ∧
          ∀ z, dist (t z) (s (h z)) < ε := by
  intro s ss s0 ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (5/ε)
  obtain ⟨n,hn,large,v,vs,v0,fwd⟩ := standard_approximation_of_forward forward s ss s0
    (ε/2) (half_pos hε) N
  have room : 5/(8*(n:ℝ)) < ε/2 := by
    apply (div_lt_iff₀ (show (0:ℝ)<8*n by positivity)).mpr
    have hh := (div_lt_iff₀ hε).mp hN
    have high := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr large : (N:ℝ) ≤ n) hε.le
    nlinarith
  refine ⟨1/(4*(n:ℝ)),by positivity,?_⟩
  intro t ts t0 tc
  obtain ⟨u,u0,us,rev⟩ := pointed_crooked_through_standard t n hn t0 ts tc
  refine ⟨v.comp u,vs.comp us,by simp [u0,v0],?_⟩
  intro z
  have a := (rev z).trans room
  have b := fwd (u z)
  rw [dist_comm] at a
  change dist (t z) (s (v (u z))) < ε
  linarith [dist_triangle (t z) ((standardProfile n hn) (u z)) (s (v (u z)))]

end OMA.S_mo_495605.CrookedLimits.PointedDiscretization
end

/- Source module StandardForward -/
section
namespace OMA.S_mo_495605.CrookedLimits.StandardFactor
open Factorization

theorem exact_standard_lift_of_tree {V : Type*} {adj : V → V → Prop} {s : V → ℤ}
    {n : ℕ} {p q : V} {o d : ℤ} (cert : FactorTree adj s n p q o d) :
    Nonempty (Lift adj s p q o d (standard n)) := by
  induction cert with
  | @zero p o d h hp =>
    exact ⟨⟨fun _ => p,rfl,rfl,(by intro i hi; change i < 0 at hi; omega),fun i _ => by simp [standard,vertex,hp]⟩⟩
  | @one p q o d h hp hq =>
    refine ⟨⟨fun i => if i = 0 then p else q,by simp,by simp [standard,baseWalk],?_,?_⟩⟩
    · intro i hi
      change i < 1 at hi
      have he : i = 0 := by omega
      subst i
      simpa using h
    · intro i hi; by_cases he : i = 0 <;> simp [he,standard,baseWalk,hp,hq]
  | split _ _ _ ih₀ ih₁ ih₂ =>
    obtain ⟨l⟩ := ih₀; obtain ⟨m⟩ := ih₁; obtain ⟨r⟩ := ih₂
    exact ⟨liftBendStep _ _ l m r⟩

private theorem bundlePrivate50_signed_certificate (m : ℕ) (target : ℤ → ℤ) (n : ℕ) :
    ∀ (g : ℤ → ℤ) (p q l o d : ℤ), Generic g p q l n →
      (0 ≤ p ∧ p ≤ m) → (0 ≤ q ∧ q ≤ m) →
      (∀ x, target x = o+d*(g x-l)) → FactorTree (DomainEdge m) target n p q o d := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro g p q l o d hg hp hq rep
    match n with
    | 0 =>
      obtain rfl := hg.zero_eq
      exact FactorTree.zero ⟨hp,hp,by simp⟩ (by rw [rep,hg.start]; ring)
    | 1 =>
      exact FactorTree.one ⟨hp,hq,hg.one_adj⟩ (by rw [rep,hg.start]; ring)
        (by rw [rep,hg.finish]; push_cast; ring)
    | k+2 =>
      obtain ⟨a,b,ha,hb,hl,hm,hr⟩ := hg.split
      have dom (x : ℤ) (hx : Between p x q) : 0 ≤ x ∧ x ≤ m := by unfold Between at hx; omega
      apply FactorTree.split
      · exact ih (k+1) (by omega) g p a l o d hl hp (dom _ ha) rep
      · apply ih k (by omega) (fun x => -g x) a b (-(l+(k:ℤ)+1)) (o+d*(k+1)) (-d) hm (dom _ ha) (dom _ hb)
        intro x; rw [rep]; ring
      · apply ih (k+1) (by omega) g b q (l+1) (o+d) d hr (dom _ hb) hq
        intro x; rw [rep]; ring

private theorem bundlePrivate50_discrete_ivt (u : ℕ → ℤ) (k : ℕ) (z : ℤ)
    (h₀ : u 0 ≤ z) (hₖ : z ≤ u k) (hstep : ∀ t < k, |u (t+1)-u t| ≤ 1) :
    ∃ i ≤ k, u i = z := by
  induction k with
  | zero => exact ⟨0,le_rfl,by omega⟩
  | succ k ih =>
    by_cases hh : z ≤ u k
    · obtain ⟨i,hi,he⟩ := ih hh (fun t ht => hstep t (by omega))
      exact ⟨i,by omega,he⟩
    · have hs := abs_le.mp (hstep k (by omega))
      exact ⟨k+1,le_rfl,by omega⟩

theorem standard_forward_of_generic {m n : ℕ} {s : ℤ → ℤ} (h : Generic s 0 m 0 n) :
    ∃ lift : ℕ → ℤ, lift 0 = 0 ∧ lift (standard n).length = m ∧
      (∀ t ≤ (standard n).length, 0 ≤ lift t ∧ lift t ≤ m) ∧
      (∀ t < (standard n).length, |lift (t+1)-lift t| ≤ 1) ∧
      (∀ t ≤ (standard n).length, s (lift t) = (standard n).height t) ∧
      ∀ j : ℤ, 0 ≤ j → j ≤ m → ∃ t ≤ (standard n).length, lift t = j := by
  have cert := bundlePrivate50_signed_certificate m s n s 0 m 0 0 1 h (by constructor <;> omega)
    (by constructor <;> omega) (by intro x; ring)
  obtain ⟨v⟩ := exact_standard_lift_of_tree cert
  refine ⟨v.atTime,v.first,v.last,?_,?_,?_,?_⟩
  · intro t ht
    cases t with
    | zero => rw [v.first]; omega
    | succ k => exact (v.step k (by omega)).2.1
  · intro t ht; exact (v.step t ht).2.2
  · intro t ht; simpa using v.exact t ht
  · intro j hj hk
    exact bundlePrivate50_discrete_ivt v.atTime _ j (by rwa [v.first]) (by rwa [v.last])
      (fun t ht => (v.step t ht).2.2)

theorem standard_forward_of_injOn_breakpoints {m n : ℕ} {s : ℤ → ℤ}
    (hs : s 0 = 0) (he : s m = n)
    (hb : ∀ x : ℤ, 0 ≤ x → x ≤ m → 0 ≤ s x ∧ s x ≤ n)
    (step : ∀ x : ℤ, 0 ≤ x → x < m → |s (x+1)-s x| ≤ 1)
    (inj : ∀ x y : ℤ, 0 ≤ x → x ≤ m → 0 ≤ y → y ≤ m →
      Breakpoint s 0 m x → Breakpoint s 0 m y → s x = s y → x = y) :
    ∃ lift : ℕ → ℤ, lift 0 = 0 ∧ lift (standard n).length = m ∧
      (∀ t ≤ (standard n).length, 0 ≤ lift t ∧ lift t ≤ m) ∧
      (∀ t < (standard n).length, |lift (t+1)-lift t| ≤ 1) ∧
      (∀ t ≤ (standard n).length, s (lift t) = (standard n).height t) ∧
      ∀ j : ℤ, 0 ≤ j → j ≤ m → ∃ t ≤ (standard n).length, lift t = j := by
  apply standard_forward_of_generic
  exact generic_of_injOn_breakpoints (by omega) hs (by simpa using he)
    (by simpa using hb) step inj

end OMA.S_mo_495605.CrookedLimits.StandardFactor
end

/- Source module PointedUniversality -/
section
open Set
namespace OMA.S_mo_495605.CrookedLimits.PointedDiscretization

theorem standard_forward : StandardForward := by
  intro m n s generic
  obtain ⟨v,vs,ve,vb,st,ok,_⟩ := StandardFactor.standard_forward_of_generic generic
  exact ⟨v,vs,ve,vb,st,ok⟩

theorem pointed_standard_approximation (g : C(Interval,Interval)) (gs : Function.Surjective g)
    (g0 : g 0=0) (ε : ℝ) (hε : 0<ε) (N₀ : ℕ) :
    ∃ n : ℕ, ∃ hn : 0<n, N₀≤n ∧ ∃ h : C(Interval,Interval), Function.Surjective h ∧ h 0=0 ∧
      ∀ x : Interval, dist ((standardProfile n hn) x) (g (h x)) < ε :=
  standard_approximation_of_forward standard_forward g gs g0 ε hε N₀

theorem pointed_interval_factorization :
    ∀ s : C(Interval,Interval), Function.Surjective s → s 0=0 → ∀ ε>0,
      ∃ κ>0, ∀ t : C(Interval,Interval), Function.Surjective t → t 0=0 → EpsilonCrooked t κ →
        ∃ h : C(Interval,Interval), Function.Surjective h ∧ h 0=0 ∧
          ∀ z, dist (t z) (s (h z)) < ε := pointed_interval_of_forward standard_forward

end OMA.S_mo_495605.CrookedLimits.PointedDiscretization
end

/- Source module ChartMatching -/
section
open Set Topology
namespace OMA.S_mo_495605

theorem compact_homeomorph_of_relations {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y] (R : ℕ → Set (X × Y)) (closed : ∀ n, IsClosed (R n))
    (down : ∀ n, R (n+1) ⊆ R n)
    (left : ∀ n (x : X), ∃ y, (x,y) ∈ R n) (right : ∀ n (y : Y), ∃ x, (x,y) ∈ R n)
    (thinX : ∀ ε > 0, ∃ n, ∀ x z y, (x,y) ∈ R n → (z,y) ∈ R n → dist x z ≤ ε)
    (thinY : ∀ ε > 0, ∃ n, ∀ x y w, (x,y) ∈ R n → (x,w) ∈ R n → dist y w ≤ ε) :
    ∃ h : X ≃ₜ Y, ∀ x y, h x = y ↔ ∀ n, (x,y) ∈ R n := by
  classical
  let G := ⋂ n, R n
  have closedG : IsClosed G := isClosed_iInter closed
  have l (x : X) : ∃ y : Y, (x,y) ∈ G := by
    let S (n : ℕ) := (fun y : Y => (x,y)) ⁻¹' R n
    have sc (n) : IsClosed (S n) := (closed n).preimage (continuous_const.prodMk continuous_id)
    obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
      (fun n _ hz => down n hz) (left · x) (sc 0).isCompact sc
    exact ⟨y,mem_iInter.mpr (fun n => show y ∈ S n from mem_iInter.mp hy n)⟩
  have r (y : Y) : ∃ x : X, (x,y) ∈ G := by
    let S (n : ℕ) := (fun x : X => (x,y)) ⁻¹' R n
    have sc (n) : IsClosed (S n) := (closed n).preimage (continuous_id.prodMk continuous_const)
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
      (fun n _ hz => down n hz) (right · y) (sc 0).isCompact sc
    exact ⟨x,mem_iInter.mpr (fun n => show x ∈ S n from mem_iInter.mp hx n)⟩
  have fx {x z : X} {y : Y} (h : (x,y) ∈ G) (h' : (z,y) ∈ G) : x=z := by
    apply eq_of_forall_dist_le
    intro ε he
    obtain ⟨n,hn⟩ := thinX ε he
    exact hn _ _ _ (mem_iInter.mp h n) (mem_iInter.mp h' n)
  have fy {x : X} {y w : Y} (h : (x,y) ∈ G) (h' : (x,w) ∈ G) : y=w := by
    apply eq_of_forall_dist_le
    intro ε he
    obtain ⟨n,hn⟩ := thinY ε he
    exact hn _ _ _ (mem_iInter.mp h n) (mem_iInter.mp h' n)
  let F (x : X) := (l x).choose
  have hF (x) : (x,F x) ∈ G := (l x).choose_spec
  have bij : Function.Bijective F := by
    refine ⟨fun x z e => fx (e ▸ hF x) (hF z),?_⟩
    intro y
    obtain ⟨x,hx⟩ := r y
    exact ⟨x,fy (hF x) hx⟩
  have cont : Continuous F := by
    apply continuous_iff_isClosed.mpr
    intro K hk
    have heq : F ⁻¹' K = Prod.fst '' (G ∩ Prod.snd ⁻¹' K) := by
      ext x
      constructor
      · intro hx
        exact ⟨(x,F x),⟨hF x,hx⟩,rfl⟩
      · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
        exact (fy (hF u) hu).symm ▸ hv
    rw [heq]
    exact isClosedMap_fst_of_compactSpace _ (closedG.inter (hk.preimage continuous_snd))
  let h : X ≃ₜ Y := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F bij) cont
  exact ⟨h,fun x y => ⟨fun e => mem_iInter.mp (e ▸ hF x),fun hyp => fy (hF x) (mem_iInter.mpr hyp)⟩⟩

theorem homeomorph_of_approximate_charts {X Y Z : Type*}
    [MetricSpace X] [MetricSpace Y] [PseudoMetricSpace Z] [CompactSpace X] [CompactSpace Y]
    (a : ℕ → C(X,Z)) (b : ℕ → C(Y,Z)) (ontoA : ∀ n, Function.Surjective (a n))
    (ontoB : ∀ n, Function.Surjective (b n)) (s : ℕ → Z → Z) (η : ℕ → ℝ) (hη : ∀ n, 0 ≤ η n)
    (left : ∀ n x, dist (a n x) (s n (a (n+1) x)) ≤ η n/3)
    (right : ∀ n y, dist (b n y) (s n (b (n+1) y)) ≤ η n/3)
    (modu : ∀ n u v, dist u v ≤ η (n+1) → dist (s n u) (s n v) ≤ η n/3)
    (fineX : ∀ ε > 0, ∃ n, ∀ x z, dist (a n x) (a n z) ≤ 2*η n → dist x z ≤ ε)
    (fineY : ∀ ε > 0, ∃ n, ∀ y w, dist (b n y) (b n w) ≤ 2*η n → dist y w ≤ ε)
    (p : X) (q : Y) (mark : ∀ n, dist (a n p) (b n q) ≤ η n) :
    ∃ h : X ≃ₜ Y, h p = q := by
  let R (n : ℕ) : Set (X × Y) := {z | dist (a n z.1) (b n z.2) ≤ η n}
  have closed (n) : IsClosed (R n) := isClosed_le
    (((a n).continuous.comp continuous_fst).dist ((b n).continuous.comp continuous_snd)) continuous_const
  have down (n) : R (n+1) ⊆ R n := by
    rintro ⟨x,y⟩ h
    have mid := modu n (a (n+1) x) (b (n+1) y) h
    have l := left n x
    have r := right n y
    have t₁ := dist_triangle (a n x) (s n (a (n+1) x)) (b n y)
    have t₂ := dist_triangle (s n (a (n+1) x)) (s n (b (n+1) y)) (b n y)
    rw [dist_comm (s n (b (n+1) y)) (b n y)] at t₂
    change dist (a n x) (b n y) ≤ η n
    linarith
  have l (n) (x : X) : ∃ y, (x,y) ∈ R n := by
    obtain ⟨y,hy⟩ := ontoB n (a n x)
    exact ⟨y,by change dist (a n x) (b n y) ≤ η n; simpa [hy] using hη n⟩
  have r (n) (y : Y) : ∃ x, (x,y) ∈ R n := by
    obtain ⟨x,hx⟩ := ontoA n (b n y)
    exact ⟨x,by change dist (a n x) (b n y) ≤ η n; simpa [hx] using hη n⟩
  obtain ⟨h,hh⟩ := compact_homeomorph_of_relations R closed down l r (by
    intro ε he
    obtain ⟨n,hn⟩ := fineX ε he
    refine ⟨n,fun x z y hx hz => hn x z ?_⟩
    change dist (a n x) (b n y) ≤ η n at hx
    change dist (a n z) (b n y) ≤ η n at hz
    have t := dist_triangle_right (a n x) (a n z) (b n y)
    linarith) (by
    intro ε he
    obtain ⟨n,hn⟩ := fineY ε he
    refine ⟨n,fun x y w hy hw => hn y w ?_⟩
    change dist (a n x) (b n y) ≤ η n at hy
    change dist (a n x) (b n w) ≤ η n at hw
    have t := dist_triangle_left (b n y) (b n w) (a n x)
    linarith)
  exact ⟨h,(hh p q).2 mark⟩

end OMA.S_mo_495605
end

/- Source module ChartExtension -/
section
open Set Topology
namespace OMA.S_mo_495605

structure MatchedCharts {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (Z : Type*) [TopologicalSpace Z] [Zero Z] (p : X) (q : Y) where
  a : C(X,Z)
  b : C(Y,Z)
  ontoA : Function.Surjective a
  ontoB : Function.Surjective b
  zeroA : a p = 0
  zeroB : b q = 0

def HasChartExtensions {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [PseudoMetricSpace Z] [Zero Z]
    (p : X) (q : Y) : Prop :=
  ∀ A : MatchedCharts Z p q, ∀ left : Bool, ∀ ε θ : ℝ, 0 < ε → 0 < θ →
    ∃ (B : MatchedCharts Z p q) (s : C(Z,Z)) (ρ : ℝ), 0 < ρ ∧
      (∀ x, dist (A.a x) (s (B.a x)) ≤ ε) ∧ (∀ y, dist (A.b y) (s (B.b y)) ≤ ε) ∧
      if left then ∀ x z, dist (B.a x) (B.a z) < ρ → dist x z ≤ θ
      else ∀ y w, dist (B.b y) (B.b w) < ρ → dist y w ≤ θ

private structure ChartWindow {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (Z : Type*) [TopologicalSpace Z] [Zero Z] (p : X) (q : Y) extends MatchedCharts Z p q where
  radius : ℝ
  pos : 0 < radius

private def ChartWindow.region {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [PseudoMetricSpace Z] [Zero Z]
    {p : X} {q : Y} (A : ChartWindow Z p q) : Set (X × Y) :=
  {z | dist (A.a z.1) (A.b z.2) ≤ A.radius}

private theorem advance_window {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [PseudoMetricSpace Z] [Zero Z]
    [CompactSpace Z] {p : X} {q : Y} (extend : HasChartExtensions (Z := Z) p q)
    (A : ChartWindow Z p q) (left : Bool) {θ : ℝ} (ht : 0 < θ) :
    ∃ B : ChartWindow Z p q, B.region ⊆ A.region ∧
      if left then ∀ x z y, (x,y) ∈ B.region → (z,y) ∈ B.region → dist x z ≤ θ
      else ∀ x y w, (x,y) ∈ B.region → (x,w) ∈ B.region → dist y w ≤ θ := by
  obtain ⟨B,s,ρ,hρ,fa,fb,hfine⟩ := extend A.toMatchedCharts left (A.radius/3) θ
    (by have := A.pos; positivity) ht
  obtain ⟨σ,hσ,modu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous s.continuous) (A.radius/3) (by have := A.pos; positivity)
  let r := min (σ/2) (ρ/4)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  let W : ChartWindow Z p q := ⟨B,r,hr⟩
  refine ⟨W,?_,?_⟩
  · rintro ⟨x,y⟩ h
    change dist (B.a x) (B.b y) ≤ r at h
    have mid := modu ((h.trans (min_le_left _ _)).trans_lt (half_lt_self hσ))
    have l := fa x
    have u := fb y
    have t₁ := dist_triangle (A.a x) (s (B.a x)) (A.b y)
    have t₂ := dist_triangle (s (B.a x)) (s (B.b y)) (A.b y)
    rw [dist_comm (s (B.b y)) (A.b y)] at t₂
    change dist (A.a x) (A.b y) ≤ A.radius
    linarith
  · have rρ : r ≤ ρ/4 := min_le_right _ _
    cases left with
    | true =>
      simp only [if_true] at hfine ⊢
      intro x z y hx hz
      apply hfine
      change dist (B.a x) (B.b y) ≤ r at hx
      change dist (B.a z) (B.b y) ≤ r at hz
      have t := dist_triangle_right (B.a x) (B.a z) (B.b y)
      linarith
    | false =>
      simp only [Bool.false_eq_true,if_false] at hfine ⊢
      intro x y w hy hw
      apply hfine
      change dist (B.a x) (B.b y) ≤ r at hy
      change dist (B.a x) (B.b w) ≤ r at hw
      have t := dist_triangle_left (B.b y) (B.b w) (B.a x)
      linarith

theorem homeomorph_of_chart_extensions {X Y Z : Type*} [MetricSpace X] [MetricSpace Y]
    [PseudoMetricSpace Z] [Zero Z] [CompactSpace X] [CompactSpace Y] [CompactSpace Z]
    (p : X) (q : Y) (start : MatchedCharts Z p q) (extend : HasChartExtensions (Z := Z) p q) :
    ∃ h : X ≃ₜ Y, h p = q := by
  classical
  let θ (n : ℕ) := 1/((n:ℝ)+1)
  have hθ (n) : 0 < θ n := by dsimp [θ]; positivity
  have paired (n) (A : ChartWindow Z p q) : ∃ C : ChartWindow Z p q, C.region ⊆ A.region ∧
      (∀ x z y, (x,y) ∈ C.region → (z,y) ∈ C.region → dist x z ≤ θ n) ∧
      (∀ x y w, (x,y) ∈ C.region → (x,w) ∈ C.region → dist y w ≤ θ n) := by
    obtain ⟨B,hBA,hx⟩ := advance_window extend A true (hθ n)
    obtain ⟨C,hCB,hy⟩ := advance_window extend B false (hθ n)
    exact ⟨C,hCB.trans hBA,fun x z y hu hv => hx x z y (hCB hu) (hCB hv),hy⟩
  let T (n : ℕ) : ChartWindow Z p q := Nat.rec (⟨start,1,by norm_num⟩ : ChartWindow Z p q)
    (fun k prev => (paired k prev).choose) n
  let R (n : ℕ) := (T n).region
  obtain ⟨h,hh⟩ := compact_homeomorph_of_relations R
    (fun n => isClosed_le ((((T n).a.continuous.comp continuous_fst).dist
      ((T n).b.continuous.comp continuous_snd))) continuous_const)
    (fun n => (paired n (T n)).choose_spec.1) (by
      intro n x
      obtain ⟨y,hy⟩ := (T n).ontoB ((T n).a x)
      exact ⟨y,by change dist ((T n).a x) ((T n).b y) ≤ _; simpa [hy] using (T n).pos.le⟩) (by
      intro n y
      obtain ⟨x,hx⟩ := (T n).ontoA ((T n).b y)
      exact ⟨x,by change dist ((T n).a x) ((T n).b y) ≤ _; simpa [hx] using (T n).pos.le⟩) (by
      intro ε he
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt he
      exact ⟨n+1,fun x z y h₁ h₂ => ((paired n (T n)).choose_spec.2.1 x z y h₁ h₂).trans hn.le⟩) (by
      intro ε he
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt he
      exact ⟨n+1,fun x y w h₁ h₂ => ((paired n (T n)).choose_spec.2.2 x y w h₁ h₂).trans hn.le⟩)
  refine ⟨h,(hh p q).2 (fun n => ?_)⟩
  change dist ((T n).a p) ((T n).b q) ≤ _
  simpa [(T n).zeroA,(T n).zeroB] using (T n).pos.le

end OMA.S_mo_495605
end

/- Source module FineNestingCore -/
section
open Set Filter Topology
namespace OMA.S_mo_495605

def FinePathComponentLimit (X : Type*) [MetricSpace X] : Prop :=
  ∀ {S : Set X}, IsClosed S → ∀ (n : ℕ → ℕ) (f : (k : ℕ) → Fin (n k+1) → X) {r : ℕ → ℝ},
    Tendsto r atTop (𝓝 0) →
    (∀ k i j, j.val=i.val+1 → dist (f k i) (f k j) < r k) →
    (∀ᶠ k in atTop, ∀ i, f k i ∈ S) → ∀ {a b : X},
    Tendsto (fun k => f k 0) atTop (𝓝 a) → Tendsto (fun k => f k (Fin.last (n k))) atTop (𝓝 b) →
      b ∈ connectedComponentIn S a

private theorem clamp_chain_step {X : Type*} [MetricSpace X] {N : ℕ}
    (x : Fin (N+1) → X) (j : Fin (N+1)) {r : ℝ} (hr : 0 < r)
    (step : ∀ i k : Fin (N+1), k.val=i.val+1 → dist (x i) (x k) < r)
    (i k : Fin (N+1)) (hik : k.val=i.val+1) :
    dist (x (min i j)) (x (min k j)) < r ∧ dist (x (max i j)) (x (max k j)) < r := by
  by_cases hj : j ≤ i
  · have hjk : j ≤ k := hj.trans (by omega)
    simp only [min_eq_right hj,min_eq_right hjk,max_eq_left hj,max_eq_left hjk,dist_self]
    exact ⟨hr,step _ _ hik⟩
  · have hij : i ≤ j := le_of_not_ge hj
    have hkj : k ≤ j := by omega
    simp only [min_eq_left hij,min_eq_left hkj,max_eq_right hij,max_eq_right hkj,dist_self]
    exact ⟨step _ _ hik,hr⟩

private theorem compact_component_in_closed {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {S : Set X} (hs : IsClosed S) {p : X} (hp : p ∈ S) :
    IsCompact (connectedComponentIn S p) := by
  rw [connectedComponentIn_eq_image hp]
  exact (hs.isClosedMap_subtype_val _ isClosed_connectedComponent).isCompact

theorem fine_path_nesting_of_chain_limit {X : Type*} [MetricSpace X] [CompactSpace X]
    (componentLimit : FinePathComponentLimit X)
    (nested : ∀ A B : Set X, IsCompact A → IsCompact B → IsConnected A → IsConnected B →
      (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (x : Fin (n+1) → X),
      (∀ i k : Fin (n+1), k.val=i.val+1 → dist (x i) (x k) < δ) →
      ∀ j : Fin (n+1), (∃ i ≤ j, dist (x i) (x (Fin.last n)) < ρ) ∨
        (∃ k ≥ j, dist (x k) (x 0) < ρ) := by
  classical
  by_contra! bad
  let d (k : ℕ) : ℝ := 1 / ((k:ℝ)+1)
  have pos (k) : 0 < d k := by dsimp [d]; positivity
  choose n x step j left right using fun k : ℕ => bad (d k) (pos k)
  let triple (k : ℕ) := (x k 0,x k (j k),x k (Fin.last (n k)))
  obtain ⟨⟨a,c,b⟩,u,inc,lim⟩ := CompactSpace.tendsto_subseq triple
  have ha : Tendsto (fun k => x (u k) 0) atTop (𝓝 a) := (continuous_fst.tendsto (a,c,b)).comp lim
  have hc : Tendsto (fun k => x (u k) (j (u k))) atTop (𝓝 c) := ((continuous_fst.comp continuous_snd).tendsto (a,c,b)).comp lim
  have hb : Tendsto (fun k => x (u k) (Fin.last (n (u k)))) atTop (𝓝 b) := ((continuous_snd.comp continuous_snd).tendsto (a,c,b)).comp lim
  have hdu : Tendsto (fun k => d (u k)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp inc.tendsto_atTop
  let S : Set X := {v | ρ/2 ≤ dist v b}
  let T : Set X := {v | ρ/2 ≤ dist v a}
  have cs : IsClosed S := isClosed_le continuous_const (continuous_id.dist continuous_const)
  have ct : IsClosed T := isClosed_le continuous_const (continuous_id.dist continuous_const)
  let L (k : ℕ) (i : Fin (n (u k)+1)) := x (u k) (min i (j (u k)))
  let R (k : ℕ) (i : Fin (n (u k)+1)) := x (u k) (max i (j (u k)))
  have startL (k : ℕ) : L k 0 = x (u k) 0 := by simp [L]
  have endL (k : ℕ) : L k (Fin.last _) = x (u k) (j (u k)) := by simp [L,min_eq_right (Fin.le_last _)]
  have startR (k : ℕ) : R k 0 = x (u k) (j (u k)) := by simp [R]
  have endR (k : ℕ) : R k (Fin.last _) = x (u k) (Fin.last _) := by simp [R,max_eq_left (Fin.le_last _)]
  have ld (k) (i m : Fin (n (u k)+1)) (eq : m.val=i.val+1) :
      dist (L k i) (L k m) < d (u k) :=
    (clamp_chain_step _ _ (pos _) (step _) i m eq).1
  have rd (k) (i m : Fin (n (u k)+1)) (eq : m.val=i.val+1) :
      dist (R k i) (R k m) < d (u k) :=
    (clamp_chain_step _ _ (pos _) (step _) i m eq).2
  have ins : ∀ᶠ k in atTop, ∀ i, L k i ∈ S := by
    filter_upwards [(Metric.tendsto_nhds.mp hb) (ρ/2) (half_pos hρ)] with k near
    intro i
    have sep := left (u k) (min i (j (u k))) (min_le_right _ _)
    have tri := dist_triangle (L k i) b (x (u k) (Fin.last _))
    rw [dist_comm b] at tri
    change ρ ≤ dist (L k i) (x (u k) (Fin.last _)) at sep
    change ρ/2 ≤ dist (L k i) b
    linarith
  have int' : ∀ᶠ k in atTop, ∀ i, R k i ∈ T := by
    filter_upwards [(Metric.tendsto_nhds.mp ha) (ρ/2) (half_pos hρ)] with k near
    intro i
    have sep := right (u k) (max i (j (u k))) (le_max_right _ _)
    have tri := dist_triangle (R k i) a (x (u k) 0)
    rw [dist_comm a] at tri
    change ρ ≤ dist (R k i) (x (u k) 0) at sep
    change ρ/2 ≤ dist (R k i) a
    linarith
  have ca : c ∈ connectedComponentIn S a := componentLimit cs
    (fun k => n (u k)) L hdu ld ins (by simpa only [startL] using ha) (by simpa only [endL] using hc)
  have bc : b ∈ connectedComponentIn T c := componentLimit ct
    (fun k => n (u k)) R hdu rd int' (by simpa only [startR] using hc) (by simpa only [endR] using hb)
  have aS : a ∈ S := connectedComponentIn_nonempty_iff.mp ⟨c,ca⟩
  have cT : c ∈ T := connectedComponentIn_nonempty_iff.mp ⟨b,bc⟩
  rcases nested _ _ (compact_component_in_closed cs aS) (compact_component_in_closed ct cT)
      (isConnected_connectedComponentIn_iff.mpr aS) (isConnected_connectedComponentIn_iff.mpr cT)
      ⟨c,ca,mem_connectedComponentIn cT⟩ with sub | sub
  · have no : ρ/2 ≤ dist a a := connectedComponentIn_subset T c (sub (mem_connectedComponentIn aS))
    simpa [not_le_of_gt (half_pos hρ)] using no
  · have no : ρ/2 ≤ dist b b := connectedComponentIn_subset S a (sub bc)
    simpa [not_le_of_gt (half_pos hρ)] using no

end OMA.S_mo_495605
end

/- Source module ChainLimit -/
section
open Set Filter Topology
namespace OMA.S_mo_495605

theorem limit_mem_connectedComponentIn_of_fine_paths {X : Type*} [MetricSpace X] [CompactSpace X]
    {S : Set X} (closedS : IsClosed S) (n : ℕ → ℕ) (f : (k : ℕ) → Fin (n k+1) → X)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (step : ∀ k i j, j.val = i.val+1 → dist (f k i) (f k j) < r k)
    (inside : ∀ᶠ k in atTop, ∀ i, f k i ∈ S) {a b : X}
    (ha : Tendsto (fun k => f k 0) atTop (𝓝 a))
    (hb : Tendsto (fun k => f k (Fin.last (n k))) atTop (𝓝 b)) :
    b ∈ connectedComponentIn S a := by
  classical
  have aS := closedS.mem_of_tendsto ha (inside.mono (fun k hk => hk 0))
  have bS := closedS.mem_of_tendsto hb (inside.mono (fun k hk => hk (Fin.last (n k))))
  let : CompactSpace S := isCompact_iff_compactSpace.mp closedS.isCompact
  rw [connectedComponentIn_eq_image aS]
  refine ⟨⟨b,bS⟩,?_,rfl⟩
  rw [connectedComponent_eq_iInter_isClopen,mem_iInter]
  intro C
  by_contra hbC
  let A := (Subtype.val : S → X) '' C.val
  let B := (Subtype.val : S → X) '' C.valᶜ
  have ca : IsCompact A := C.property.1.isClosed.isCompact.image continuous_subtype_val
  have cb : IsCompact B := C.property.1.compl.isClosed.isCompact.image continuous_subtype_val
  have haA : a ∈ A := ⟨⟨a,aS⟩,C.property.2,rfl⟩
  have hbB : b ∈ B := ⟨⟨b,bS⟩,hbC,rfl⟩
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    exact hy (Subtype.ext he ▸ hx)
  have cover (x : X) (hx : x ∈ S) : x ∈ A ∨ x ∈ B := by
    by_cases h : (⟨x,hx⟩ : S) ∈ C.val
    · exact Or.inl ⟨⟨x,hx⟩,h,rfl⟩
    · exact Or.inr ⟨⟨x,hx⟩,h,rfl⟩
  let d (z : X × X) := dist z.1 z.2
  have cont : Continuous d := continuous_fst.dist continuous_snd
  obtain ⟨⟨u,v⟩,huv,smallest⟩ := (ca.prod cb).exists_isMinOn
    (show (A ×ˢ B).Nonempty from ⟨(a,b),haA,hbB⟩) cont.continuousOn
  have hn : u ≠ v := by
    rintro rfl
    exact disjoint_left.mp dis huv.1 huv.2
  have pos : 0 < dist u v := dist_pos.mpr hn
  have fine : ∀ᶠ k in atTop, r k < dist u v := hr.eventually (gt_mem_nhds pos)
  have first : ∀ᶠ k in atTop, f k 0 ∉ B :=
    ha.eventually (cb.isClosed.isOpen_compl.mem_nhds (disjoint_left.mp dis haA))
  have last : ∀ᶠ k in atTop, f k (Fin.last (n k)) ∉ A :=
    hb.eventually (ca.isClosed.isOpen_compl.mem_nhds (disjoint_left.mp dis.symm hbB))
  obtain ⟨k,hk,short,h0,h1⟩ := (inside.and (fine.and (first.and last))).exists
  have all (i : Fin (n k+1)) : f k i ∈ A := by
    induction i using Fin.induction with
    | zero => exact (cover _ (hk _)).resolve_right h0
    | succ i ih =>
      apply (cover _ (hk _)).resolve_right
      intro hB
      have gap : dist u v ≤ dist (f k i.castSucc) (f k i.succ) :=
        isMinOn_iff.mp smallest (f k i.castSucc,f k i.succ) ⟨ih,hB⟩
      exact (not_lt_of_ge gap) ((step k i.castSucc i.succ rfl).trans short)
  exact h1 (all _)

end OMA.S_mo_495605
end

/- Source module FineNesting -/
section
open Set
namespace OMA.S_mo_495605

theorem fine_path_nesting {X : Type*} [MetricSpace X] [CompactSpace X]
    (nested : ∀ A B : Set X, IsCompact A → IsCompact B → IsConnected A → IsConnected B →
      (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (x : Fin (n+1) → X),
      (∀ i k : Fin (n+1), k.val=i.val+1 → dist (x i) (x k) < δ) →
      ∀ j : Fin (n+1), (∃ i ≤ j, dist (x i) (x (Fin.last n)) < ρ) ∨
        (∃ k ≥ j, dist (x k) (x 0) < ρ) :=
  fine_path_nesting_of_chain_limit (fun {_} => limit_mem_connectedComponentIn_of_fine_paths) nested ρ hρ

end OMA.S_mo_495605
end

/- Source module FirstCrookedHit -/
section
namespace OMA.S_mo_495605

theorem split_uncrooked_walk {Y : Type*} [PseudoMetricSpace Y] {n : ℕ}
    (v : Fin (n+1) → Y) {ε : ℝ} (he : 0 < ε)
    (steps : ∀ i j : Fin (n+1), j.val = i.val+1 → dist (v i) (v j) < ε/4)
    (fail : ¬∃ i j, i ≤ j ∧ dist (v i) (v (Fin.last n)) < ε ∧ dist (v j) (v 0) < ε) :
    ∃ j, (∀ i ≤ j, ε/4 ≤ dist (v i) (v (Fin.last n))) ∧
      (∀ k ≥ j, ε ≤ dist (v k) (v 0)) := by
  classical
  let S := Finset.univ.filter fun i => dist (v i) (v (Fin.last n)) < ε/2
  have mem (i : Fin (n+1)) : i ∈ S ↔ dist (v i) (v (Fin.last n)) < ε/2 := by simp [S]
  have hn : S.Nonempty := ⟨Fin.last n,(mem _).2 (by simpa using half_pos he)⟩
  let j := S.min' hn
  have hj := (mem j).1 (S.min'_mem hn)
  have early (i : Fin (n+1)) (lt : i < j) : ε/2 ≤ dist (v i) (v (Fin.last n)) := by
    by_contra! below
    exact lt.not_ge (S.min'_le i ((mem i).2 below))
  have jpos : 0 < j.val := by
    by_contra! h
    have jzero : j = 0 := Fin.ext (by change j.val = 0; omega)
    apply fail
    exact ⟨j,j,le_rfl,by linarith,by simp [jzero,he]⟩
  let prev : Fin (n+1) := ⟨j.val-1,by have := j.isLt; omega⟩
  have ev : j.val = prev.val + 1 := by change j.val = j.val-1+1; omega
  have sep := early prev (by change j.val-1 < j.val; omega)
  have first := dist_triangle (v prev) (v j) (v (Fin.last n))
  have Δ := steps prev j ev
  refine ⟨j,?_,?_⟩
  · intro i h
    rcases h.eq_or_lt with rfl | lt
    · linarith
    · have h' := early i lt
      linarith
  · intro k le
    by_contra! bad
    exact fail ⟨j,k,le,by linarith,bad⟩

end OMA.S_mo_495605
end

/- Source module ScalarCrooked -/
section
open Set Topology Metric
namespace OMA.S_mo_495605
open CrookedLimits

def UniformWalkNesting (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ δ > 0, ∀ {n : ℕ} (x : Fin (n+1) → X),
    (∀ i j : Fin (n+1), j.val=i.val+1 → dist (x i) (x j) < δ) →
    ∀ j, (∃ i ≤ j, dist (x i) (x (Fin.last n)) < ρ) ∨ (∃ k ≥ j, dist (x k) (x 0) < ρ)

theorem crooked_finite_scalar_trace {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (nest : UniformWalkNesting X) (f : X → Y) (hfu : UniformContinuous f) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ {n : ℕ} (x : Fin (n+1) → X) (v : Fin (n+1) → Y),
      (∀ i j : Fin (n+1), j.val = i.val+1 → dist (x i) (x j) < δ) →
      (∀ i, dist (v i) (f (x i)) < ε/16) →
      ∃ i j, i ≤ j ∧ dist (v i) (v (Fin.last n)) < ε ∧ dist (v j) (v 0) < ε := by
  obtain ⟨ρ,hρ,modu⟩ := Metric.uniformContinuous_iff.mp hfu (ε/16) (by positivity)
  obtain ⟨δ,hd,walk⟩ := nest ρ hρ
  refine ⟨min ρ δ,lt_min hρ hd,?_⟩
  intro n x v st err
  have near (i j) (h : dist (x i) (x j) < ρ) : dist (v i) (v j) < ε/4 := by
    have mf := modu h
    have e₁ := err i
    have e₂ := err j
    have t₁ := dist_triangle (v i) (f (x i)) (v j)
    have t₂ := dist_triangle (f (x i)) (f (x j)) (v j)
    rw [dist_comm (f (x j)) (v j)] at t₂
    linarith
  by_contra h
  obtain ⟨j,hl,hr⟩ := split_uncrooked_walk v he
    (fun k l e => near k l ((st k l e).trans_le (min_le_left _ _))) h
  rcases walk x (fun i j e => (st i j e).trans_le (min_le_right _ _)) j with hit | hit
  · obtain ⟨i,hij,hi⟩ := hit
    exact (hl i hij).not_gt (near i _ hi)
  · obtain ⟨k,hjk,hk⟩ := hit
    have := near k 0 hk
    have := hr k hjk
    linarith

theorem interval_sampling (s t : Interval) (hst : s ≤ t) {η : ℝ} (hη : 0 < η) :
    ∃ (n : ℕ) (u : Fin (n+1) → Interval), u 0 = s ∧ u (Fin.last n) = t ∧ Monotone u ∧
      ∀ i j : Fin (n+1), j.val = i.val+1 → dist (u i) (u j) < η := by
  obtain ⟨n,hε⟩ := exists_nat_gt (1/η)
  have hn : 0 < (n : ℝ) := lt_trans (one_div_pos.mpr hη) hε
  have a : 0 ≤ s.val := s.property.1
  have b : t.val ≤ 1 := t.property.2
  have h : s.val ≤ t.val := hst
  let val (i : Fin (n+1)) := s.val + (t.val-s.val)*i.val/n
  have low (i : Fin (n+1)) : s.val ≤ val i := by
    have : 0 ≤ (t.val-s.val)*(i.val : ℝ)/(n : ℝ) := by positivity
    dsimp [val]
    linarith
  have high (i : Fin (n+1)) : val i ≤ t.val := by
    have hi : (i.val : ℝ) ≤ n := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
    dsimp [val]
    apply (le_sub_iff_add_le').mp
    rw [div_le_iff₀ hn]
    exact mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr h)
  let u (i : Fin (n+1)) : Interval := ⟨val i,a.trans (low i),(high i).trans b⟩
  have mono : Monotone u := by
    intro i j hij
    change s.val + (t.val-s.val)*i.val/n ≤ s.val + (t.val-s.val)*j.val/n
    gcongr
    exact_mod_cast (show i.val ≤ j.val from hij)
  refine ⟨n,u,Subtype.ext (by simp [u,val]),Subtype.ext (by simp [u,val,hn.ne']),mono,?_⟩
  intro i j e
  have eq : (j.val : ℝ) = i.val+1 := by exact_mod_cast e
  have lt : (1 : ℝ) / n < η := (div_lt_iff₀ hn).2 (by have := (div_lt_iff₀ hη).1 hε; linarith)
  have le : (t.val-s.val)/(n : ℝ) ≤ 1/n := by gcongr; linarith
  change |val i-val j| < η
  have ij : val i ≤ val j := mono (show i ≤ j by change i.val ≤ j.val; omega)
  rw [abs_of_nonpos (sub_nonpos.mpr ij)]
  have dex : -(val i-val j) = (t.val-s.val)/(n : ℝ) := by simp only [val,eq]; ring
  exact dex ▸ le.trans_lt lt

theorem scalar_approximate_factor_crooked {X : Type*} [PseudoMetricSpace X]
    (nest : UniformWalkNesting X) (f : X → Interval) (hu : UniformContinuous f)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ (q : X → Interval) (g : Interval → Interval), Function.Surjective q →
      (∃ η > 0, ∀ x y, dist (q x) (q y) < η → dist x y < δ) →
      (∀ x, dist (g (q x)) (f x) < ε/16) → EpsilonCrooked g ε := by
  classical
  obtain ⟨δ,hd,crook⟩ := crooked_finite_scalar_trace nest f hu he
  refine ⟨δ,hd,?_⟩
  rintro q g onto ⟨η,hη,fine⟩ err s t hst
  obtain ⟨n,u,u0,un,mono,step⟩ := interval_sampling s t hst hη
  choose x hx using fun i => onto (u i)
  obtain ⟨i,j,ij,hi,hj⟩ := crook x (fun k => g (u k))
    (fun k l e => fine _ _ (by rw [hx,hx]; exact step k l e))
    (fun k => by simpa only [hx] using err (x k))
  refine ⟨u i,u j,u0 ▸ mono (Fin.zero_le i),mono ij,un ▸ mono (Fin.le_last j),?_,?_⟩
  · simpa only [un] using hi
  · simpa only [u0] using hj

end OMA.S_mo_495605
end

/- Source module ExtremeContacts -/
section
open Set
namespace OMA.S_mo_495605

theorem extremal_coarse_contacts {X : Type*} {n r : ℕ}
    (D : Fin n → Set X) (F : Fin (r+1) → Set X) (L : Set X)
    (w : Fin (r+1) → Fin n) (a b : Fin n)
    (active : ∀ k, a ≤ w k ∧ w k ≤ b)
    (adj : ∀ i j, (D i ∩ D j).Nonempty → i.val ≤ j.val+1)
    (refines : ∀ k, F k ⊆ D (w k))
    (used : ∀ k, (L ∩ F k).Nonempty) (cov : L ⊆ ⋃ k, F k)
    (left : (L ∩ D a).Nonempty) (right : (L ∩ D b).Nonempty) :
    ∃ u v : Fin (r+1), (∀ k, w u ≤ w k ∧ w k ≤ w v) ∧
      (L ∩ F u ∩ D a).Nonempty ∧ (L ∩ F v ∩ D b).Nonempty := by
  classical
  have low : ∃ u, (∀ k, w u ≤ w k) ∧ (L ∩ F u ∩ D a).Nonempty := by
    by_cases found : ∃ u, w u = a
    · obtain ⟨u,hu⟩ := found
      obtain ⟨z,hz,hu'⟩ := used u
      exact ⟨u,fun k => by rw [hu]; exact (active k).1, z,⟨hz,hu'⟩,hu ▸ refines u hu'⟩
    · obtain ⟨z,hz,hd⟩ := left
      obtain ⟨u,hu⟩ := mem_iUnion.mp (cov hz)
      have step := adj (w u) a ⟨z,refines u hu,hd⟩
      refine ⟨u,?_,z,⟨hz,hu⟩,hd⟩
      intro k
      have gt := lt_of_le_of_ne (active k).1 (fun e => found ⟨k,e.symm⟩)
      change a.val < (w k).val at gt
      change (w u).val ≤ (w k).val
      omega
  have high : ∃ v, (∀ k, w k ≤ w v) ∧ (L ∩ F v ∩ D b).Nonempty := by
    by_cases found : ∃ v, w v = b
    · obtain ⟨v,hv⟩ := found
      obtain ⟨z,hz,hv'⟩ := used v
      exact ⟨v,fun k => by rw [hv]; exact (active k).2, z,⟨hz,hv'⟩,hv ▸ refines v hv'⟩
    · obtain ⟨z,hz,hd⟩ := right
      obtain ⟨v,hv⟩ := mem_iUnion.mp (cov hz)
      have step := adj b (w v) ⟨z,hd,refines v hv⟩
      refine ⟨v,?_,z,⟨hz,hv⟩,hd⟩
      intro k
      have lt := lt_of_le_of_ne (active k).2 (fun e => found ⟨k,e⟩)
      change (w k).val < b.val at lt
      change (w k).val ≤ (w v).val
      omega
  obtain ⟨u,hu,cu⟩ := low
  obtain ⟨v,hv,cv⟩ := high
  exact ⟨u,v,fun k => ⟨hu k,hv k⟩,cu,cv⟩

end OMA.S_mo_495605
end

/- Source module CoarseSegment -/
section
open Set
namespace OMA.S_mo_495605

theorem active_coarse_bounds {X : Type*} {n : ℕ} {M : Set X} (hn : M.Nonempty)
    (D : Fin n → Set X) (cov : M ⊆ ⋃ i, D i) :
    ∃ a b : Fin n, a ≤ b ∧ (M ∩ D a).Nonempty ∧ (M ∩ D b).Nonempty ∧
      ∀ i, (M ∩ D i).Nonempty → a ≤ i ∧ i ≤ b := by
  classical
  let H := Finset.univ.filter fun i : Fin n => (M ∩ D i).Nonempty
  have mem (i : Fin n) : i ∈ H ↔ (M ∩ D i).Nonempty := by simp [H]
  obtain ⟨x,hx⟩ := hn
  obtain ⟨i,hi⟩ := mem_iUnion.mp (cov hx)
  have used : H.Nonempty := ⟨i,(mem i).mpr ⟨x,hx,hi⟩⟩
  refine ⟨H.min' used,H.max' used,H.min'_le_max' used,
    (mem _).mp (H.min'_mem used),(mem _).mp (H.max'_mem used),?_⟩
  intro j hj
  exact ⟨H.min'_le j ((mem j).mpr hj),H.le_max' j ((mem j).mpr hj)⟩

theorem coarse_segment_from_end {X : Type*} [TopologicalSpace X] {n : ℕ} {M : Set X}
    (D : Fin n → Set X) (a b : Fin n) (ab : a ≤ b)
    (cov : M ⊆ ⋃ i, D i) (op : ∀ i, IsOpen (D i))
    (sep : ∀ i j, i.val+1 < j.val → Disjoint (D i) (D j))
    (bounds : ∀ i, (M ∩ D i).Nonempty → a ≤ i ∧ i ≤ b) (rev : Bool) :
    ∃ C : Fin (b.val-a.val+1) → Set X, C 0 = D (if rev then b else a) ∧
      M ⊆ ⋃ j, C j ∧ (∀ j, IsOpen (C j)) ∧ (∀ j, ∃ i, C j ⊆ D i) ∧
      ∀ i j, i.val+1 < j.val → Disjoint (C i) (C j) := by
  have hab : a.val ≤ b.val := ab
  let asc (j : Fin (b.val-a.val+1)) : Fin n :=
    ⟨a.val+j.val, by have := j.isLt; have := b.isLt; omega⟩
  let desc (j : Fin (b.val-a.val+1)) : Fin n :=
    ⟨b.val-j.val, by have := b.isLt; omega⟩
  let index (j : Fin (b.val-a.val+1)) := if rev then desc j else asc j
  refine ⟨fun j => D (index j),?_,?_,fun j => op (index j),
    fun j => ⟨index j,Subset.rfl⟩,?_⟩
  · cases rev <;> simp [index,asc,desc]
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (cov hx)
    obtain ⟨lo,up⟩ := bounds i ⟨x,hx,hi⟩
    change a.val ≤ i.val at lo
    change i.val ≤ b.val at up
    cases rev with
    | false =>
      let j : Fin (b.val-a.val+1) := ⟨i.val-a.val,by omega⟩
      have eq : index j = i := Fin.ext (by simp [index,asc,j]; omega)
      exact mem_iUnion.mpr ⟨j,eq.symm ▸ hi⟩
    | true =>
      let j : Fin (b.val-a.val+1) := ⟨b.val-i.val,by omega⟩
      have eq : index j = i := Fin.ext (by simp [index,desc,j]; omega)
      exact mem_iUnion.mpr ⟨j,eq.symm ▸ hi⟩
  · intro i j hj
    cases rev with
    | false => apply sep; simp [index,asc]; omega
    | true =>
      apply Disjoint.symm
      apply sep
      have := j.isLt
      simp [index,desc]
      omega

end OMA.S_mo_495605
end

/- Source module RefoldWalk -/
section
namespace OMA.S_mo_495605

def UnitLabelWalk {r : ℕ} (w : Fin (r+1) → ℤ) : Prop :=
  ∀ k l, l.val = k.val+1 → w l ≤ w k + 1 ∧ w k ≤ w l + 1

def UnitIndexWalk {r m : ℕ} (h : Fin (r+1) → Fin (m+1)) : Prop :=
  ∀ k l, l.val = k.val+1 → (h l).val ≤ (h k).val+1 ∧ (h k).val ≤ (h l).val+1

private theorem covers_between_ends {r m : ℕ} {h : Fin (r+1) → Fin (m+1)}
    (start : h 0 = 0) (step : UnitIndexWalk h) (j : Fin (r+1)) (last : h j = Fin.last m) :
    Function.Surjective h := by
  have reaches (k : Fin (r+1)) : ∀ t : Fin (m+1), t.val ≤ (h k).val → ∃ d, h d = t := by
    induction k using Fin.induction with
    | zero =>
      intro t ht
      rw [start] at ht
      exact ⟨0,start.trans (Fin.ext (by change 0 = t.val; change t.val ≤ 0 at ht; omega))⟩
    | succ k ih =>
      intro t ht
      by_cases small : t.val ≤ (h k.castSucc).val
      · exact ih t small
      · have inc := (step k.castSucc k.succ rfl).1
        exact ⟨k.succ, Fin.ext (by omega)⟩
  intro t
  apply reaches j t
  rw [last]
  exact Nat.le_of_lt_succ t.isLt

structure ExtremalRefold {r : ℕ} (w : Fin (r+1) → ℤ) (j : Fin (r+1)) where
  length : ℕ
  shorter : length ≤ r
  indexMap : Fin (r+1) → Fin (length+1)
  onto : Function.Surjective indexMap
  start : indexMap 0 = 0
  marked : indexMap j = Fin.last length
  steps : UnitIndexWalk indexMap
  labels : Fin (length+1) → ℤ
  label_eq : ∀ k, labels (indexMap k) = w k

noncomputable def refold_at_ordered_extrema {r : ℕ} (w : Fin (r+1) → ℤ)
    (step : UnitLabelWalk w) (i j : Fin (r+1)) (order : i ≤ j)
    (bounds : ∀ k, w i ≤ w k ∧ w k ≤ w j) : ExtremalRefold w j := by
  let m := i.val + (w j - w i).toNat
  let h (k : Fin (r+1)) : Fin (m+1) :=
    ⟨if k.val ≤ i.val then k.val else i.val + (w k - w i).toNat, by
      have hk := bounds k
      dsimp [m]
      split_ifs <;> omega⟩
  have start : h 0 = 0 := Fin.ext (by simp [h])
  have marked : h j = Fin.last m := by
    apply Fin.ext
    have ord : i.val ≤ j.val := order
    by_cases same : i = j
    · subst j; simp [h,m]
    · have ne : i.val ≠ j.val := fun e => same (Fin.ext e)
      have no : ¬ j.val ≤ i.val := by omega
      simp [h,m,no]
  have steps : UnitIndexWalk h := by
    intro k l adj
    have inc := step k l adj
    have bk := bounds k
    have bl := bounds l
    by_cases hk : k.val < i.val
    · have hk' : k.val ≤ i.val := hk.le
      have hl : l.val ≤ i.val := by omega
      simp only [h,if_pos hk',if_pos hl]; omega
    · by_cases eq : k.val = i.val
      · have same : k = i := Fin.ext eq
        subst k
        have hl : ¬ l.val ≤ i.val := by omega
        simp only [h,if_pos (le_refl i.val),if_neg hl]; omega
      · have hk' : ¬ k.val ≤ i.val := by omega
        have hl : ¬ l.val ≤ i.val := by omega
        simp only [h,if_neg hk',if_neg hl]; omega
  let c (s : Fin (m+1)) : ℤ := if hs : s.val ≤ i.val then
      w ⟨s.val,lt_of_le_of_lt hs i.isLt⟩ else w i + (s.val : ℤ) - (i.val : ℤ)
  have factor (k : Fin (r+1)) : c (h k) = w k := by
    have bk := (bounds k).1
    by_cases before : k.val ≤ i.val
    · have he : (h k).val = k.val := if_pos before
      have hs : (h k).val ≤ i.val := he ▸ before
      dsimp only [c]; rw [dif_pos hs]
      exact congrArg w (Fin.ext he)
    · have he : (h k).val = i.val + (w k - w i).toNat := by simp [h,before]
      by_cases atMin : w k = w i
      · have hi : (h k).val = i.val := by rw [he,atMin]; simp
        dsimp only [c]
        split_ifs with hs
        · exact (congrArg w (Fin.ext hi)).trans atMin.symm
        · omega
      · have hs : ¬(h k).val ≤ i.val := by omega
        dsimp only [c]; rw [dif_neg hs]; omega
  have onto := covers_between_ends start steps j marked
  have card : m+1 ≤ r+1 := by simpa using Fintype.card_le_of_surjective h onto
  exact ⟨m,by omega,h,onto,start,marked,steps,c,factor⟩

section
variable {r : ℕ} (w : Fin (r+1) → ℤ) (step : UnitLabelWalk w)
    (i j : Fin (r+1)) (order : i ≤ j) (bounds : ∀ k, w i ≤ w k ∧ w k ≤ w j)

theorem refold_length_eq :
    (refold_at_ordered_extrema w step i j order bounds).length = i.val+(w j-w i).toNat := rfl

theorem refold_index_eq (k : Fin (r+1)) :
    ((refold_at_ordered_extrema w step i j order bounds).indexMap k).val =
      if k.val ≤ i.val then k.val else i.val+(w k-w i).toNat := rfl
end

noncomputable def refold_at_extrema {r : ℕ} (w : Fin (r+1) → ℤ)
    (step : UnitLabelWalk w) (i j : Fin (r+1)) (order : i ≤ j)
    (bounds : (∀ k, w i ≤ w k ∧ w k ≤ w j) ∨ (∀ k, w j ≤ w k ∧ w k ≤ w i)) :
    ExtremalRefold w j := by
  classical
  by_cases forward : ∀ k, w i ≤ w k ∧ w k ≤ w j
  · exact refold_at_ordered_extrema w step i j order forward
  · have down := bounds.resolve_left forward
    let v : Fin (r+1) → ℤ := fun k => -(w k)
    have vs : UnitLabelWalk v := by
      intro k l adj
      have s := step k l adj
      dsimp [v]; omega
    have vb (k) : v i ≤ v k ∧ v k ≤ v j := by have b := down k; dsimp [v]; omega
    let R := refold_at_ordered_extrema v vs i j order vb
    exact ⟨R.length,R.shorter,R.indexMap,R.onto,R.start,R.marked,R.steps,
      fun k => -(R.labels k),fun k => by rw [R.label_eq]; simp [v]⟩

theorem ExtremalRefold.edge_preimage {r : ℕ} {w : Fin (r+1) → ℤ} {j : Fin (r+1)}
    (R : ExtremalRefold w j) {a b : Fin (R.length+1)} (hab : b.val = a.val+1) :
    ∃ k l, l.val = k.val+1 ∧ R.indexMap k = a ∧ R.indexMap l = b := by
  have reaches (z : Fin (r+1)) : b.val ≤ (R.indexMap z).val →
      ∃ k l, l.val = k.val+1 ∧ R.indexMap k = a ∧ R.indexMap l = b := by
    induction z using Fin.induction with
    | zero =>
      intro ht
      rw [R.start] at ht
      change b.val ≤ 0 at ht
      omega
    | succ k ih =>
      intro ht
      by_cases before : b.val ≤ (R.indexMap k.castSucc).val
      · exact ih before
      · have inc := (R.steps k.castSucc k.succ rfl).1
        exact ⟨k.castSucc,k.succ,rfl,Fin.ext (by omega),Fin.ext (by omega)⟩
  apply reaches j
  rw [R.marked]
  exact Nat.le_of_lt_succ b.isLt

theorem ExtremalRefold.label_steps {r : ℕ} {w : Fin (r+1) → ℤ} {j : Fin (r+1)}
    (R : ExtremalRefold w j) (step : UnitLabelWalk w) : UnitLabelWalk R.labels := by
  intro a b hab
  obtain ⟨k,l,adj,hk,hl⟩ := R.edge_preimage hab
  rw [←hk,←hl,R.label_eq,R.label_eq]
  exact step k l adj

end OMA.S_mo_495605
end

/- Source module Boundary -/
section
namespace OMA.S_mo_495605
open Set Topology

theorem boundary_bumping {P : Type*} [TopologicalSpace P] [CompactSpace P] [T2Space P]
    [ConnectedSpace P] {F : Set P} (hF : IsClosed F) (hproper : F ≠ univ)
    {x : P} (hx : x ∈ F) : (connectedComponentIn F x ∩ frontier F).Nonempty := by
  classical
  let : CompactSpace F := isCompact_iff_compactSpace.mp hF.isCompact
  let xF : F := ⟨x, hx⟩
  let B : Set F := Subtype.val ⁻¹' frontier F
  have hBc : IsCompact B := (isClosed_frontier.preimage continuous_subtype_val).isCompact
  by_contra hmiss
  have avoid : B ∩ connectedComponent xF = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    apply hmiss
    refine ⟨y.val, ?_, hy.1⟩
    rw [connectedComponentIn_eq_image hx]
    exact ⟨y, hy.2, rfl⟩
  rw [connectedComponent_eq_iInter_isClopen] at avoid
  obtain ⟨I, hI⟩ := hBc.elim_finite_subfamily_closed
    (fun A : {A : Set F // IsClopen A ∧ xF ∈ A} => A.val) (fun A => A.2.1.1) avoid
  let V : Set F := ⋂ A ∈ I, A.val
  have hxV : xF ∈ V := mem_iInter₂.mpr fun A _ => A.2.2
  have hcV : IsClopen V := isClopen_biInter_finset fun A _ => A.2.1
  have hVi : ∀ y ∈ V, (y : P) ∈ interior F := by
    intro y hy
    rw [← self_sdiff_frontier]
    refine ⟨y.property, ?_⟩
    intro h
    exact Set.notMem_empty y (hI ▸ (show y ∈ B ∩ V from ⟨h, hy⟩))
  let W : Set P := Subtype.val '' V
  have hcW : IsClosed W := hF.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp hcV.1
  obtain ⟨U, hU, hUV⟩ := isOpen_induced_iff.mp hcV.2
  have hW : W = U ∩ interior F := by
    ext y
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨show k ∈ Subtype.val ⁻¹' U from hUV.symm ▸ hk, hVi k hk⟩
    · rintro ⟨hyU, hyF⟩
      exact ⟨⟨y, interior_subset hyF⟩, hUV ▸ hyU, rfl⟩
  have hopen : IsOpen W := hW ▸ hU.inter isOpen_interior
  have hwhole : W = univ := (show IsClopen W from ⟨hcW, hopen⟩).eq_univ ⟨x, xF, hxV, rfl⟩
  apply hproper
  apply univ_subset_iff.mp
  rw [← hwhole]
  rintro y ⟨z, _, rfl⟩
  exact z.property

end OMA.S_mo_495605
end

/- Source module Orbit -/
section
namespace OMA.S_mo_495605

open Set Filter

variable {P : Type} [MetricSpace P]

def reparametrize (a : P ≃ₜ P) : PlanarEmbeddings P ≃ₜ PlanarEmbeddings P where
  toFun g := ⟨g.val.comp ⟨a, a.continuous⟩, g.property.comp a.isEmbedding⟩
  invFun g := ⟨g.val.comp ⟨a.symm, a.symm.continuous⟩, g.property.comp a.symm.isEmbedding⟩
  left_inv g := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    exact congrArg g.val (a.apply_symm_apply x)
  right_inv g := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    exact congrArg g.val (a.symm_apply_apply x)
  continuous_toFun :=
    ((ContinuousMap.continuous_precomp (⟨a, a.continuous⟩ : C(P,P))).comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((ContinuousMap.continuous_precomp (⟨a.symm, a.symm.continuous⟩ : C(P,P))).comp continuous_subtype_val).subtype_mk _

theorem extends_of_comeager_orbit [BaireSpace (PlanarEmbeddings P)] (f : PlanarEmbeddings P)
    (h : IsMeagre ({g : PlanarEmbeddings P | ∃ b : (ℝ × ℝ) ≃ₜ (ℝ × ℝ),
      ∀ x : P, g.val x = b (f.val x)}ᶜ)) (a : P ≃ₜ P) :
    ∃ b : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), ∀ x, f.val (a x) = b (f.val x) := by
  let O : Set (PlanarEmbeddings P) :=
    {g | ∃ b : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), ∀ x, g.val x = b (f.val x)}
  let _ : Nonempty (PlanarEmbeddings P) := ⟨f⟩
  have hO : O ∈ residual (PlanarEmbeddings P) := by simpa only [IsMeagre, compl_compl] using h
  let r := reparametrize a
  have hr : r ⁻¹' O ∈ residual (PlanarEmbeddings P) :=
    tendsto_residual_of_isOpenMap r.continuous r.isOpenMap hO
  obtain ⟨g, hg, hg'⟩ := (dense_of_mem_residual (inter_mem hO hr)).nonempty
  obtain ⟨b, hb⟩ := hg
  obtain ⟨c, hc⟩ := hg'
  refine ⟨c.trans b.symm, fun x => ?_⟩
  have eq : b (f.val (a x)) = c (f.val x) := (hb (a x)).symm.trans (hc x)
  exact (b.symm_apply_apply _).symm.trans (congrArg b.symm eq)

end OMA.S_mo_495605
end

/- Source module Baire -/
section
namespace OMA.S_mo_495605
open Set Topology

private theorem gdelta_baire {X : Type*} [MetricSpace X] [CompleteSpace X] {s : Set X}
    (hs : IsGδ s) : BaireSpace s := by
  let t : Set (closure s) := Subtype.val ⁻¹' s
  have ht : IsGδ t := hs.preimage continuous_subtype_val
  have hd : Dense t := by
    intro x
    rw [closure_subtype]
    change (x.val : X) ∈ closure (Subtype.val '' (Subtype.val ⁻¹' s : Set (closure s)))
    rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_self_of_subset_left subset_closure]
    exact x.property
  let _ : CompleteSpace (closure s) := isClosed_closure.completeSpace_coe
  let _ : BaireSpace t := ht.baireSpace_of_dense hd
  let e : s ≃ₜ t :=
    { toFun := fun x => ⟨⟨x.val, subset_closure x.property⟩, x.property⟩
      invFun := fun y => ⟨y.val.val, y.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  exact e.isOpenEmbedding.baireSpace

private theorem embeddings_gdelta (P : Type) [MetricSpace P] [CompactSpace P] :
    IsGδ {g : C(P,ℝ × ℝ) | IsEmbedding g} := by
  let bad (n : ℕ) : Set (C(P,ℝ × ℝ) × (P × P)) :=
    {q | 1 / ((n : ℝ) + 1) ≤ dist q.2.1 q.2.2 ∧ q.1 q.2.1 = q.1 q.2.2}
  have hc (n : ℕ) : IsClosed (bad n) := by
    exact (isClosed_le continuous_const (continuous_snd.fst.dist continuous_snd.snd)).inter
      (isClosed_eq (continuous_eval.comp (continuous_fst.prodMk continuous_snd.fst))
        (continuous_eval.comp (continuous_fst.prodMk continuous_snd.snd)))
  apply isGδ_iff_eq_iInter_nat.mpr
  refine ⟨fun n => (Prod.fst '' bad n)ᶜ,
    fun n => (isClosedMap_fst_of_compactSpace _ (hc n)).isOpen_compl, ?_⟩
  ext f
  simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff]
  constructor
  · intro hf n hm
    obtain ⟨⟨_, x,y⟩, ⟨hd, he⟩, rfl⟩ := hm
    have hxy := hf.injective he
    rw [hxy, dist_self] at hd
    exact (not_le_of_gt (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))) hd
  · intro h
    apply (f.continuous.isClosedEmbedding ?_).isEmbedding
    intro x y hxy
    by_contra hne
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.mpr hne)
    exact h n ⟨(f,x,y), ⟨hn.le,hxy⟩, rfl⟩

theorem planarEmbeddings_baire (P : Type) [MetricSpace P] [CompactSpace P] :
    BaireSpace (PlanarEmbeddings P) := gdelta_baire (embeddings_gdelta P)

theorem extends_of_compact_comeager_orbit {P : Type} [MetricSpace P] [CompactSpace P]
    (f : PlanarEmbeddings P) (h : IsMeagre ({g : PlanarEmbeddings P |
      ∃ b : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), ∀ x : P, g.val x = b (f.val x)}ᶜ)) (a : P ≃ₜ P) :
    ∃ b : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), ∀ x, f.val (a x) = b (f.val x) := by
  let _ := planarEmbeddings_baire P
  exact extends_of_comeager_orbit f h a

end OMA.S_mo_495605
end

/- Source module Accessibility -/
section
namespace OMA.S_mo_495605

open Set Topology

abbrev Plane := ℝ × ℝ
abbrev ArcTime := Set.Icc (0 : ℝ) 1

def arcStart : ArcTime := ⟨0, le_rfl, zero_le_one⟩

def AccessibleFromOutside (K : Set Plane) (p : Plane) : Prop :=
  p ∈ K ∧ ∃ γ : C(ArcTime, Plane), IsEmbedding γ ∧ γ arcStart = p ∧
    ∀ t : ArcTime, 0 < t.val → γ t ∉ K

theorem accessible_of_rightmost {K : Set Plane} {p : Plane}
    (hp : p ∈ K) (hmax : ∀ q ∈ K, q.1 ≤ p.1) : AccessibleFromOutside K p := by
  let γ : C(ArcTime, Plane) :=
    ⟨fun t => (p.1 + t.val, p.2),
      (continuous_const.add continuous_subtype_val).prodMk continuous_const⟩
  have hinj : Function.Injective γ := by
    intro s t he
    have hs : p.1 + s.val = p.1 + t.val := congrArg Prod.fst he
    exact Subtype.ext (add_left_cancel hs)
  refine ⟨hp, γ, (γ.continuous.isClosedEmbedding hinj).isEmbedding, ?_, ?_⟩
  · change (p.1 + 0, p.2) = p
    simp
  · intro t ht htK
    exact (not_le_of_gt (lt_add_of_pos_right p.1 ht)) (hmax (γ t) htK)

theorem compact_has_accessible {K : Set Plane} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ p, AccessibleFromOutside K p := by
  obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn hne continuous_fst.continuousOn
  exact ⟨p, accessible_of_rightmost hp (isMaxOn_iff.mp hmax)⟩

private theorem accessible_transport {K L : Set Plane} (e : Plane ≃ₜ Plane)
    (hKL : ∀ z, z ∈ K ↔ e z ∈ L) {p : Plane}
    (hp : AccessibleFromOutside K p) : AccessibleFromOutside L (e p) := by
  obtain ⟨hpK, γ, hγ, hzero, haway⟩ := hp
  let δ : C(ArcTime, Plane) := (⟨e, e.continuous⟩ : C(Plane, Plane)).comp γ
  refine ⟨(hKL p).mp hpK, δ, e.isEmbedding.comp hγ, congrArg e hzero, ?_⟩
  intro t ht htL
  exact haway t ht ((hKL (γ t)).mpr htL)

theorem accessible_homeomorph_iff {K L : Set Plane} (e : Plane ≃ₜ Plane)
    (hKL : ∀ z, z ∈ K ↔ e z ∈ L) (p : Plane) :
    AccessibleFromOutside K p ↔ AccessibleFromOutside L (e p) := by
  refine ⟨accessible_transport e hKL, ?_⟩
  intro hp
  have hinv (z : Plane) : z ∈ L ↔ e.symm z ∈ K := by
    simpa using (hKL (e.symm z)).symm
  simpa using accessible_transport e.symm hinv hp

theorem all_accessible_of_comeager_orbit {P : Type} [MetricSpace P] [CompactSpace P]
    (hom : ∀ x y : P, ∃ a : P ≃ₜ P, a x = y) (f : PlanarEmbeddings P)
    (hc : IsMeagre ({g : PlanarEmbeddings P | ∃ b : Plane ≃ₜ Plane,
      ∀ x : P, g.val x = b (f.val x)}ᶜ)) (y : P) :
    AccessibleFromOutside (range f.val) (f.val y) := by
  obtain ⟨p, hp⟩ := compact_has_accessible (isCompact_range f.val.continuous)
    ⟨f.val y, y, rfl⟩
  obtain ⟨x, rfl⟩ := hp.1
  obtain ⟨a, hxy⟩ := hom x y
  obtain ⟨b, hb⟩ := extends_of_compact_comeager_orbit f hc a
  have hr (z : Plane) : z ∈ range f.val ↔ b z ∈ range f.val := by
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨a w, hb w⟩
    · rintro ⟨w, hw⟩
      refine ⟨a.symm w, b.injective ?_⟩
      calc
        b (f.val (a.symm w)) = f.val w := by simpa using (hb (a.symm w)).symm
        _ = b z := hw
  have hy := (accessible_homeomorph_iff b hr _).mp hp
  simpa only [← hb x, hxy] using hy

theorem no_comeager_orbit_of_inaccessible {P : Type} [MetricSpace P] [CompactSpace P]
    (hom : ∀ x y : P, ∃ a : P ≃ₜ P, a x = y)
    (hinacc : ∀ f : PlanarEmbeddings P, ∃ x : P,
      ¬ AccessibleFromOutside (range f.val) (f.val x)) :
    ¬ ∃ f : PlanarEmbeddings P,
      IsMeagre ({g : PlanarEmbeddings P | ∃ b : Plane ≃ₜ Plane,
        ∀ x : P, g.val x = b (f.val x)}ᶜ) := by
  rintro ⟨f, hc⟩
  obtain ⟨x, hx⟩ := hinacc f
  exact hx (all_accessible_of_comeager_orbit hom f hc x)

end OMA.S_mo_495605
end

/- Source module Composant -/
section
namespace OMA.S_mo_495605
open Set Topology

def composantOf {P : Type*} [TopologicalSpace P] (x : P) : Set P :=
  {y | ∃ A : Set P, IsCompact A ∧ IsConnected A ∧ A ≠ univ ∧ x ∈ A ∧ y ∈ A}

theorem mem_own_composant {P : Type*} [TopologicalSpace P] [Nontrivial P] (x : P) :
    x ∈ composantOf x := by
  obtain ⟨y, h⟩ := exists_ne x
  refine ⟨{x}, isCompact_singleton, isConnected_singleton, ?_, rfl, rfl⟩
  intro hu
  have : y ∈ ({x} : Set P) := hu ▸ mem_univ y
  exact h this

theorem composant_trans_of_comparable {P : Type*} [TopologicalSpace P]
    (hcomp : ∀ A B : Set P, IsCompact A → IsCompact B → IsConnected A → IsConnected B →
      (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A)
    {x y z : P} (hxy : y ∈ composantOf x) (hyz : z ∈ composantOf y) :
    z ∈ composantOf x := by
  obtain ⟨A, hAc, hAk, hAp, hxA, hyA⟩ := hxy
  obtain ⟨B, hBc, hBk, hBp, hyB, hzB⟩ := hyz
  rcases hcomp A B hAc hBc hAk hBk ⟨y, hyA, hyB⟩ with hAB | hBA
  · exact ⟨B, hBc, hBk, hBp, hAB hxA, hzB⟩
  · exact ⟨A, hAc, hAk, hAp, hxA, hBA hzB⟩

def twiceAccessibleComposants {P : Type} [MetricSpace P] (f : PlanarEmbeddings P) : Set (Set P) :=
  {C | C ∈ range (composantOf (P := P)) ∧
    (C ∩ {x | AccessibleFromOutside (range f.val) (f.val x)}).Nontrivial}

private theorem nontrivial_of_dense {P : Type*} [TopologicalSpace P] [T1Space P]
    [Nontrivial P] {s : Set P} (hd : Dense s) : s.Nontrivial := by
  obtain ⟨x, hx⟩ := hd.nonempty
  obtain ⟨y, hne⟩ := exists_ne x
  have hopen : IsOpen ({x} : Set P)ᶜ := isClosed_singleton.isOpen_compl
  obtain ⟨w, hw, hdiff⟩ := hd.exists_mem_open hopen ⟨y, hne⟩
  exact ⟨w, hw, x, hx, hdiff⟩

theorem inaccessible_of_countable_twiceAccessible {P : Type} [MetricSpace P] [Nontrivial P]
    (f : PlanarEmbeddings P)
    (hunc : ¬(range (composantOf (P := P))).Countable)
    (hd : ∀ x : P, Dense (composantOf x)) (hMaz : (twiceAccessibleComposants f).Countable) :
    ∃ x : P, ¬AccessibleFromOutside (range f.val) (f.val x) := by
  by_contra! hall
  apply hunc
  apply hMaz.mono
  rintro _ ⟨x, rfl⟩
  refine ⟨mem_range_self x, ?_⟩
  obtain ⟨a, ha, b, hb, hab⟩ := nontrivial_of_dense (hd x)
  exact ⟨a, ⟨ha, hall a⟩, b, ⟨hb, hall b⟩, hab⟩

theorem no_comeager_orbit_of_composants {P : Type} [MetricSpace P] [CompactSpace P] [Nontrivial P]
    (hom : ∀ x y : P, ∃ a : P ≃ₜ P, a x = y)
    (hunc : ¬(range (composantOf (P := P))).Countable)
    (hd : ∀ x : P, Dense (composantOf x))
    (hMaz : ∀ f : PlanarEmbeddings P, (twiceAccessibleComposants f).Countable) :
    ¬ ∃ f : PlanarEmbeddings P,
      IsMeagre ({g : PlanarEmbeddings P | ∃ b : Plane ≃ₜ Plane,
        ∀ x : P, g.val x = b (f.val x)}ᶜ) := by
  apply no_comeager_orbit_of_inaccessible hom
  exact fun f => inaccessible_of_countable_twiceAccessible f hunc hd (hMaz f)

end OMA.S_mo_495605
end

/- Source module ComposantMeagre -/
section
namespace OMA.S_mo_495605
open Set Topology TopologicalSpace

theorem composant_meagre_of_proper_nowhereDense {P : Type*} [TopologicalSpace P]
    [T2Space P] [CompactSpace P] [SecondCountableTopology P]
    (hnd : ∀ A : Set P, IsCompact A → IsConnected A → A ≠ univ → IsNowhereDense A)
    (x : P) : IsMeagre (composantOf x) := by
  let F (U : countableBasis P) := connectedComponentIn U.valᶜ x
  have hthin (U : countableBasis P) : IsMeagre (F U) := by
    by_cases hne : (F U).Nonempty
    · have hcl : closure (F U) ⊆ U.valᶜ :=
        closure_minimal (connectedComponentIn_subset U.valᶜ x)
          (isOpen_of_mem_countableBasis U.property).isClosed_compl
      obtain ⟨v, hv⟩ := nonempty_of_mem_countableBasis U.property
      have hproper : closure (F U) ≠ univ := by
        intro hu
        exact hcl (hu ▸ mem_univ v) hv
      have hcon : IsConnected (F U) := ⟨hne, isPreconnected_connectedComponentIn⟩
      exact (hnd _ isClosed_closure.isCompact hcon.closure hproper).isMeagre.mono subset_closure
    · rw [not_nonempty_iff_eq_empty.mp hne]
      exact IsMeagre.empty
  apply (isMeagre_iUnion hthin).mono
  rintro y ⟨A, hAc, hAk, hAp, hxA, hyA⟩
  obtain ⟨z, hz⟩ := (ne_univ_iff_exists_notMem A).mp hAp
  obtain ⟨U, hU, _, hUA⟩ := (isBasis_countableBasis P).exists_subset_of_mem_open
    (show z ∈ Aᶜ from hz) hAc.isClosed.isOpen_compl
  have hAU : A ⊆ Uᶜ := fun _ ha hu => hUA hu ha
  exact mem_iUnion.mpr ⟨⟨U, hU⟩, hAk.isPreconnected.subset_connectedComponentIn hxA hAU hyA⟩

theorem uncountable_composants_of_meagre {P : Type*} [TopologicalSpace P]
    [BaireSpace P] [Nontrivial P] (hm : ∀ x : P, IsMeagre (composantOf x)) :
    ¬(range (composantOf (P := P))).Countable := by
  intro hc
  have hcov : (univ : Set P) ⊆ ⋃ C ∈ range (composantOf (P := P)), C := by
    intro x _
    exact mem_biUnion (mem_range_self x) (mem_own_composant x)
  have hsub (C : Set P) (hC : C ∈ range (composantOf (P := P))) : IsMeagre C := by
    obtain ⟨x, rfl⟩ := hC
    exact hm x
  exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty ((isMeagre_biUnion hc hsub).mono hcov)

end OMA.S_mo_495605
end

/- Source module ComposantGeometry -/
section
namespace OMA.S_mo_495605
open Set Topology

section
variable {P : Type*} [TopologicalSpace P] [T2Space P] [CompactSpace P]

theorem proper_subcontinuum_visits_open
    (bump : ∀ (F : Set P) (x : P), IsClosed F → F ≠ univ → x ∈ F →
      (connectedComponentIn F x ∩ frontier F).Nonempty)
    {U : Set P} (hU : IsOpen U) {x y : P} (hx : x ∉ U) (hy : y ∈ U) :
    ∃ A : Set P, IsCompact A ∧ IsConnected A ∧ A ≠ univ ∧ x ∈ A ∧
      (A ∩ U).Nonempty ∧ y ∉ A := by
  obtain ⟨V, hV, hyV, hVU⟩ := (isCompact_singleton (x := y)).exists_isOpen_closure_subset
    (hU.mem_nhdsSet.mpr (singleton_subset_iff.mpr hy))
  have hyV' : y ∈ V := hyV (mem_singleton _)
  have hxV : x ∈ Vᶜ := fun hx' => hx (hVU (subset_closure hx'))
  have hproper : Vᶜ ≠ univ := by
    intro hv
    exact (show y ∈ Vᶜ from hv ▸ mem_univ y) hyV'
  obtain ⟨z, hzC, hzFr⟩ := bump Vᶜ x hV.isClosed_compl hproper hxV
  rw [frontier_compl] at hzFr
  let A := closure (connectedComponentIn Vᶜ x)
  have hAV : A ⊆ Vᶜ := closure_minimal (connectedComponentIn_subset _ _) hV.isClosed_compl
  have hyA : y ∉ A := fun h => hAV h hyV'
  exact ⟨A, isClosed_closure.isCompact, (isConnected_connectedComponentIn_iff.mpr hxV).closure,
    (ne_univ_iff_exists_notMem A).mpr ⟨y, hyA⟩, subset_closure (mem_connectedComponentIn hxV),
    ⟨z, subset_closure hzC, hVU (frontier_subset_closure hzFr)⟩, hyA⟩

theorem composant_dense_of_boundary [Nontrivial P]
    (bump : ∀ (F : Set P) (x : P), IsClosed F → F ≠ univ → x ∈ F →
      (connectedComponentIn F x ∩ frontier F).Nonempty) (x : P) : Dense (composantOf x) := by
  apply dense_iff_inter_open.mpr
  rintro U hU ⟨y, hy⟩
  by_cases hx : x ∈ U
  · exact ⟨x, hx, mem_own_composant x⟩
  · obtain ⟨A, hAc, hAk, hAp, hxA, ⟨z, hzA, hzU⟩, _⟩ :=
      proper_subcontinuum_visits_open bump hU hx hy
    exact ⟨z, hzU, A, hAc, hAk, hAp, hxA, hzA⟩

theorem proper_nowhereDense_of_comparable
    (bump : ∀ (F : Set P) (x : P), IsClosed F → F ≠ univ → x ∈ F →
      (connectedComponentIn F x ∩ frontier F).Nonempty)
    (hcomp : ∀ A B : Set P, IsCompact A → IsCompact B → IsConnected A → IsConnected B →
      (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A)
    (K : Set P) (hKc : IsCompact K) (hKk : IsConnected K) (hKp : K ≠ univ) :
    IsNowhereDense K := by
  apply hKc.isClosed.isNowhereDense_iff.mpr
  apply Set.not_nonempty_iff_eq_empty.mp
  rintro ⟨y, hy⟩
  obtain ⟨x, hx⟩ := (ne_univ_iff_exists_notMem K).mp hKp
  obtain ⟨A, hAc, hAk, _, hxA, ⟨z, hzA, hzU⟩, hyA⟩ :=
    proper_subcontinuum_visits_open bump isOpen_interior (fun h => hx (interior_subset h)) hy
  rcases hcomp A K hAc hKc hAk hKk ⟨z, hzA, interior_subset hzU⟩ with hAK | hKA
  · exact hx (hAK hxA)
  · exact hyA (hKA (interior_subset hy))

end
end OMA.S_mo_495605
end

/- Source module ContinuumObstruction -/
section
namespace OMA.S_mo_495605
open Set Topology

theorem structure_of_composants {P : Type} [MetricSpace P] [CompactSpace P] [ConnectedSpace P]
    [Nontrivial P]
    (hcomp : ∀ A B : Set P, IsCompact A → IsCompact B → IsConnected A → IsConnected B →
      (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A) :
    (∀ x : P, Dense (composantOf x)) ∧ (∀ x : P, IsMeagre (composantOf x)) ∧
      ¬(range (composantOf (P := P))).Countable := by
  have bump (F : Set P) (x : P) (hc : IsClosed F) (hp : F ≠ univ) (hx : x ∈ F) :=
    boundary_bumping hc hp hx
  have hm := composant_meagre_of_proper_nowhereDense (proper_nowhereDense_of_comparable bump hcomp)
  exact ⟨composant_dense_of_boundary bump, hm, uncountable_composants_of_meagre hm⟩

theorem no_comeager_orbit_of_mazurkiewicz {P : Type} [MetricSpace P] [CompactSpace P]
    [ConnectedSpace P] [Nontrivial P]
    (hcomp : ∀ A B : Set P, IsCompact A → IsCompact B → IsConnected A → IsConnected B →
      (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A)
    (hom : ∀ x y : P, ∃ a : P ≃ₜ P, a x = y)
    (hMaz : ∀ f : PlanarEmbeddings P, (twiceAccessibleComposants f).Countable) :
    ¬ ∃ f : PlanarEmbeddings P,
      IsMeagre ({g : PlanarEmbeddings P | ∃ b : Plane ≃ₜ Plane,
        ∀ x : P, g.val x = b (f.val x)}ᶜ) := by
  obtain ⟨hd, _, hunc⟩ := structure_of_composants hcomp
  exact no_comeager_orbit_of_composants hom hunc hd hMaz

end OMA.S_mo_495605
end

/- Source module EndpointRefinement -/
section
open Set Topology
namespace OMA.S_mo_495605

theorem localize_marked_cut {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (nested : ∀ A B : Set X, IsCompact A → IsCompact B → IsConnected A → IsConnected B →
      (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A)
    {L N O : Set X} {p : X} (hL : IsCompact L) (hconn : IsConnected L) (hpL : p ∈ L)
    (hN : IsOpen N) (hp : p ∉ N) (hLN : (L ∩ N).Nonempty)
    (hO : IsOpen O) (hLO : L ⊆ O) :
    ∃ H T : Set X, IsCompact H ∧ IsCompact T ∧ Disjoint H T ∧ H ∪ T = Nᶜ ∧
      p ∈ H ∧ H ⊆ O := by
  classical
  let F := Nᶜ
  let : CompactSpace F := isCompact_iff_compactSpace.mp hN.isClosed_compl.isCompact
  let x : F := ⟨p,hp⟩
  let C := Subtype.val '' connectedComponent x
  have hC : IsCompact C := isClosed_connectedComponent.isCompact.image continuous_subtype_val
  have hCon : IsConnected C := isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  have hpC : p ∈ C := ⟨x,mem_connectedComponent,rfl⟩
  have hCF : C ⊆ F := by rintro _ ⟨z,_,rfl⟩; exact z.property
  have hCL : C ⊆ L := by
    rcases nested C L hC hL hCon hconn ⟨p,hpC,hpL⟩ with h | h
    · exact h
    · obtain ⟨z,hzL,hzN⟩ := hLN
      exact False.elim (hCF (h hzL) hzN)
  let B : Set F := Subtype.val ⁻¹' Oᶜ
  have hB : IsCompact B := (hO.isClosed_compl.preimage continuous_subtype_val).isCompact
  have hdis : B ∩ connectedComponent x = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact hz.1 (hLO (hCL ⟨z,hz.2,rfl⟩))
  rw [connectedComponent_eq_iInter_isClopen] at hdis
  obtain ⟨s,hs⟩ := hB.elim_finite_subfamily_closed
    (fun A : {A : Set F // IsClopen A ∧ x ∈ A} => A.val) (fun A => A.2.1.1) hdis
  let V : Set F := ⋂ A ∈ s, A.val
  have hV : IsClopen V := isClopen_biInter_finset fun A _ => A.2.1
  refine ⟨Subtype.val '' V, Subtype.val '' Vᶜ, hV.1.isCompact.image continuous_subtype_val,
    hV.compl.1.isCompact.image continuous_subtype_val,?_,?_,?_,?_⟩
  · apply disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
    exact hw ((Subtype.ext he : w = z).symm ▸ hz)
  · rw [← image_union,union_compl_self,image_univ,Subtype.range_coe]
  · exact ⟨x,mem_iInter₂.mpr fun A _ => A.2.2,rfl⟩
  · rintro _ ⟨z,hz,rfl⟩
    by_contra hout
    exact Set.notMem_empty z (hs ▸ (show z ∈ B ∩ V from ⟨hout,hz⟩))

theorem proper_marked_continuum_visits_finite_family {X : Type} [MetricSpace X]
    [CompactSpace X] [ConnectedSpace X] [Nontrivial X] {ι : Type*}
    (nested : ∀ A B : Set X, IsCompact A → IsCompact B → IsConnected A → IsConnected B →
      (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A)
    (p : X) (D : ι → Set X) (s : Finset ι)
    (ho : ∀ i ∈ s, IsOpen (D i)) (hne : ∀ i ∈ s, (D i).Nonempty) :
    ∃ L : Set X, IsCompact L ∧ IsConnected L ∧ L ≠ univ ∧ p ∈ L ∧
      ∀ i ∈ s, (L ∩ D i).Nonempty := by
  classical
  have hd := (structure_of_composants nested).1 p
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨L,hLc,hL,hpr,hp,_⟩ := mem_own_composant p
    exact ⟨L,hLc,hL,hpr,hp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨L,hLc,hL,hpr,hp,hvisit⟩ := ih
      (fun j hj => ho j (Finset.mem_insert_of_mem hj))
      (fun j hj => hne j (Finset.mem_insert_of_mem hj))
    obtain ⟨u,⟨M,hMc,hM,hmpr,hpm,hum⟩,huD⟩ :=
      hd.exists_mem_open (ho i (Finset.mem_insert_self _ _)) (hne i (Finset.mem_insert_self _ _))
    rcases nested L M hLc hMc hL hM ⟨p,hp,hpm⟩ with h | h
    · refine ⟨M,hMc,hM,hmpr,hpm,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨u,hum,huD⟩
      · exact (hvisit j hj).mono (inter_subset_inter_left _ h)
    · refine ⟨L,hLc,hL,hpr,hp,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨u,h hum,huD⟩
      · exact hvisit j hj

end OMA.S_mo_495605
end

/- Source module MinimalEndpointObstruction -/
section
open Set Topology
namespace OMA.S_mo_495605

private theorem some_stage_in_open {X ι : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty ι]
    (F : ι → Set X) (hF : ∀ i, IsClosed (F i)) (hd : Directed (· ⊇ ·) F)
    {U : Set X} (ho : IsOpen U) (hin : (⋂ i, F i) ⊆ U) : ∃ i, F i ⊆ U := by
  have he : Uᶜ ∩ (⋂ i, F i) = ∅ := eq_empty_iff_forall_notMem.mpr (fun _ hx => hx.1 (hin hx.2))
  obtain ⟨i,hi⟩ := ho.isClosed_compl.isCompact.elim_directed_family_closed F hF he hd
  refine ⟨i,fun x hx => ?_⟩
  by_contra hn
  exact notMem_empty x (hi ▸ (show x ∈ Uᶜ ∩ F i from ⟨hn,hx⟩))

private theorem directed_marked_continuum_inter {X ι : Type*}
    [TopologicalSpace X] [T2Space X] [CompactSpace X] [Nonempty ι]
    (F : ι → Set X) (hc : ∀ i, IsCompact (F i)) (hk : ∀ i, IsConnected (F i))
    (hd : Directed (· ⊇ ·) F) {p : X} (hp : ∀ i, p ∈ F i) : IsConnected (⋂ i, F i) := by
  let L := ⋂ i, F i
  have hL : IsClosed L := isClosed_iInter fun i => (hc i).isClosed
  refine ⟨⟨p,mem_iInter.mpr hp⟩,isPreconnected_closed_iff.mpr ?_⟩
  intro A B hA hB hcov hl hr
  by_contra hn
  have hdis : Disjoint (L ∩ A) (L ∩ B) :=
    disjoint_left.mpr fun _ ha hb => hn ⟨_,ha.1,ha.2,hb.2⟩
  obtain ⟨U,V,hU,hV,hAU,hBV,hUV⟩ :=
    SeparatedNhds.of_isCompact_isCompact (hL.inter hA).isCompact (hL.inter hB).isCompact hdis
  have hsub : L ⊆ U ∪ V := by
    intro x hx
    rcases hcov hx with h | h
    · exact Or.inl (hAU ⟨hx,h⟩)
    · exact Or.inr (hBV ⟨hx,h⟩)
  obtain ⟨i,hi⟩ := some_stage_in_open F (fun i => (hc i).isClosed) hd (hU.union hV) hsub
  obtain ⟨x,hx⟩ := hl
  obtain ⟨y,hy⟩ := hr
  obtain ⟨z,hz⟩ := (hk i).2 U V hU hV hi ⟨x,mem_iInter.mp hx.1 i,hAU hx⟩
    ⟨y,mem_iInter.mp hy.1 i,hBV hy⟩
  exact hUV.le_bot hz.2

theorem least_marked_refinement_obstruction {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] (nested : ∀ A B : Set X, IsCompact A → IsCompact B → IsConnected A →
      IsConnected B → (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A) (p : X) (Good : Set X → Prop)
    (stable : ∀ K : Set X, Good K → ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧
      ∀ M : Set X, K ⊆ M → M ⊆ U → Good M)
    (failure : ∃ M : Set X, IsCompact M ∧ IsConnected M ∧ p ∈ M ∧ ¬Good M) :
    ∃ L : Set X, IsCompact L ∧ IsConnected L ∧ p ∈ L ∧ ¬Good L ∧
      ∀ M : Set X, IsCompact M → IsConnected M → p ∈ M → ¬Good M → L ⊆ M := by
  classical
  let B := {M : Set X | IsCompact M ∧ IsConnected M ∧ p ∈ M ∧ ¬Good M}
  let : Nonempty B := by
    obtain ⟨M,hM⟩ := failure
    exact ⟨⟨M,hM⟩⟩
  let F (M : B) := M.val
  have hc (M : B) : IsCompact (F M) := M.property.1
  have hk (M : B) : IsConnected (F M) := M.property.2.1
  have hp (M : B) : p ∈ F M := M.property.2.2.1
  have hd : Directed (· ⊇ ·) F := by
    intro i j
    rcases nested _ _ (hc i) (hc j) (hk i) (hk j) ⟨p,hp i,hp j⟩ with h | h
    · exact ⟨i,Subset.rfl,h⟩
    · exact ⟨j,h,Subset.rfl⟩
  let L := ⋂ M, F M
  have hmin (M : B) : L ⊆ F M := iInter_subset F M
  refine ⟨L,(isClosed_iInter fun i => (hc i).isClosed).isCompact,
    directed_marked_continuum_inter F hc hk hd hp,mem_iInter.mpr hp,?_,
    fun M h₁ h₂ h₃ h₄ => hmin ⟨M,h₁,h₂,h₃,h₄⟩⟩
  intro h
  obtain ⟨U,hU,hin,ext⟩ := stable L h
  obtain ⟨M,hM⟩ := some_stage_in_open F (fun i => (hc i).isClosed) hd hU hin
  exact M.property.2.2.2 (ext _ (hmin M) hM)

end OMA.S_mo_495605
end

/- Source module PointedChain -/
section
open Set Topology
namespace OMA.S_mo_495605

def HasPointedChain {X ι : Type*} [TopologicalSpace X] (p : X) (D : ι → Set X) (K : Set X) : Prop :=
  ∃ (n : ℕ) (E : Fin (n+1) → Set X), K ⊆ ⋃ j, E j ∧ (∀ j, IsOpen (E j)) ∧
    (∀ j, ∃ i, E j ⊆ D i) ∧ (∀ j, p ∈ E j ↔ j = 0) ∧
    (∀ i j, i.val ≤ j.val+1 → j.val ≤ i.val+1 → (K ∩ (E i ∩ E j)).Nonempty) ∧
    ∀ i j, i.val+1 < j.val → Disjoint (E i) (E j)

theorem pointed_chain_stable {X ι : Type*} [TopologicalSpace X] {p : X} {D : ι → Set X}
    {K : Set X} (h : HasPointedChain p D K) : ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧
      ∀ M : Set X, K ⊆ M → M ⊆ U → HasPointedChain p D M := by
  obtain ⟨n,E,hcov,ho,hD,hp,hmeet,hdis⟩ := h
  refine ⟨⋃ j, E j,isOpen_iUnion ho,hcov,fun M hKM hMU =>
    ⟨n,E,hMU,ho,hD,hp,?_,hdis⟩⟩
  intro i j h₁ h₂
  exact (hmeet i j h₁ h₂).mono (fun x hx => ⟨hKM hx.1,hx.2⟩)

theorem least_pointed_chain_obstruction {X ι : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ConnectedSpace X]
    (nested : ∀ A B : Set X, IsCompact A → IsCompact B → IsConnected A → IsConnected B →
      (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A) (p : X) (D : ι → Set X) (hbad : ¬HasPointedChain p D univ) :
    ∃ L : Set X, IsCompact L ∧ IsConnected L ∧ p ∈ L ∧ ¬HasPointedChain p D L ∧
      ∀ M : Set X, IsCompact M → IsConnected M → p ∈ M → M ⊂ L → HasPointedChain p D M := by
  obtain ⟨L,hc,hk,hp,hn,hmin⟩ := least_marked_refinement_obstruction nested p
    (HasPointedChain p D) (fun _ => pointed_chain_stable) ⟨univ,isCompact_univ,isConnected_univ,mem_univ _,hbad⟩
  refine ⟨L,hc,hk,hp,hn,?_⟩
  intro M h₁ h₂ h₃ hML
  by_contra h
  exact hML.not_ge (hmin M h₁ h₂ h₃ h)

end OMA.S_mo_495605
end

/- Source module PrefixIncidence -/
section
open Set Topology
namespace OMA.S_mo_495605

theorem chain_incidences_between_ends {X : Type*} [TopologicalSpace X] {K : Set X}
    (cK : IsPreconnected K) {n : ℕ} (F : Fin (n+1) → Set X)
    (ho : ∀ i, IsOpen (F i)) (cov : K ⊆ ⋃ i, F i)
    (sep : ∀ i j : Fin (n+1), i.val+1<j.val → Disjoint (F i) (F j))
    (start : (K∩F 0).Nonempty) (finish : (K∩F (Fin.last n)).Nonempty) :
    ∀ i j : Fin (n+1), i.val ≤ j.val+1 → j.val ≤ i.val+1 → (K ∩ (F i ∩ F j)).Nonempty := by
  have adj (i j : Fin (n+1)) (e : i.val+1=j.val) : (K ∩ (F i ∩ F j)).Nonempty := by
    let U := ⋃ k : {k : Fin (n+1) // k.val ≤ i.val}, F k.val
    let V := ⋃ k : {k : Fin (n+1) // i.val < k.val}, F k.val
    have hU : IsOpen U := isOpen_iUnion fun k => ho k.val
    have hV : IsOpen V := isOpen_iUnion fun k => ho k.val
    have cover : K ⊆ U ∪ V := by
      intro x hx
      obtain ⟨k,hk⟩ := mem_iUnion.mp (cov hx)
      rcases le_or_gt k.val i.val with l|r
      · exact Or.inl (mem_iUnion.mpr ⟨⟨k,l⟩,hk⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨⟨k,r⟩,hk⟩)
    obtain ⟨x,hx,hx0⟩ := start
    obtain ⟨y,hy,hyn⟩ := finish
    have us : (K∩U).Nonempty := ⟨x,hx,mem_iUnion.mpr ⟨⟨0,Nat.zero_le _⟩,hx0⟩⟩
    have vs : (K∩V).Nonempty := ⟨y,hy,mem_iUnion.mpr ⟨⟨Fin.last n,by simp only [Fin.val_last]; omega⟩,hyn⟩⟩
    obtain ⟨z,hz,hzu,hzv⟩ := cK U V hU hV cover us vs
    obtain ⟨a,ha⟩ := mem_iUnion.mp hzu
    obtain ⟨b,hb⟩ := mem_iUnion.mp hzv
    have na := a.property
    have nb := b.property
    have nn : ¬a.val.val+1<b.val.val := fun hbad => disjoint_left.mp (sep _ _ hbad) ha hb
    have ea : a.val=i := Fin.ext (by omega)
    have eb : b.val=j := Fin.ext (by omega)
    exact ⟨z,hz,ea ▸ ha,eb ▸ hb⟩
  intro i j h₁ h₂
  rcases lt_trichotomy i.val j.val with lt|eq|gt
  · exact adj i j (by omega)
  · have eij : i=j := Fin.ext eq
    have single : (K ∩ F i).Nonempty := by
      by_cases h0 : i.val=0
      · have ei : i=0 := Fin.ext (by simpa using h0)
        simpa [ei] using start
      · let a : Fin (n+1) := ⟨i.val-1,by omega⟩
        obtain ⟨x,hx,_,hi⟩ := adj a i (show i.val-1+1=i.val by omega)
        exact ⟨x,hx,hi⟩
    obtain ⟨x,hx,hf⟩ := single
    exact ⟨x,hx,hf,eij ▸ hf⟩
  · obtain ⟨x,hx,hj,hi⟩ := adj j i (by omega)
    exact ⟨x,hx,hi,hj⟩

end OMA.S_mo_495605
end

/- Source module SubcontinuumChains -/
section
open Set Topology
namespace OMA.S_mo_495605

theorem chain_cut_contact {P : Type*} [TopologicalSpace P] {n : ℕ} {K : Set P}
    (hc : IsPreconnected K) (C : Fin n → Set P) (op : ∀ i, IsOpen (C i))
    (cov : ∀ x, ∃ i, x ∈ C i)
    (adj : ∀ i j, (C i ∩ C j).Nonempty → i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1)
    {a b : Fin n} (hab : b.val = a.val+1) (hL : ∃ i ≤ a, (K ∩ C i).Nonempty)
    (hR : ∃ i ≥ b, (K ∩ C i).Nonempty) : ∃ x ∈ K, x ∈ C a ∧ x ∈ C b := by
  let L := ⋃ i : {t // t ≤ a}, C i.val
  let R := ⋃ j : {t // b ≤ t}, C j.val
  have hcov : K ⊆ L ∪ R := by
    intro x _
    obtain ⟨i,hx⟩ := cov x
    by_cases hi : i ≤ a
    · exact Or.inl (mem_iUnion.mpr ⟨⟨i,hi⟩,hx⟩)
    · have hbi : b ≤ i := by change b.val ≤ i.val; have := Fin.lt_def.mp (lt_of_not_ge hi); omega
      exact Or.inr (mem_iUnion.mpr ⟨⟨i,hbi⟩,hx⟩)
  obtain ⟨i,hi,x,hx,hl⟩ := hL
  obtain ⟨j,hj,y,hy,hr⟩ := hR
  obtain ⟨z,hz,hzL,hzR⟩ := hc L R (isOpen_iUnion fun i : {t // t ≤ a} => op i.val)
    (isOpen_iUnion fun j : {t // b ≤ t} => op j.val) hcov
    ⟨x,hx,mem_iUnion.mpr ⟨⟨i,hi⟩,hl⟩⟩ ⟨y,hy,mem_iUnion.mpr ⟨⟨j,hj⟩,hr⟩⟩
  obtain ⟨u,hu⟩ := mem_iUnion.mp hzL
  obtain ⟨v,hv⟩ := mem_iUnion.mp hzR
  have bound := (adj u.val v.val ⟨z,hu,hv⟩).2
  have hu' : u.val.val ≤ a.val := u.property
  have hv' : b.val ≤ v.val.val := v.property
  have e₁ : u.val = a := Fin.ext (by omega)
  have e₂ : v.val = b := Fin.ext (by omega)
  exact ⟨z,hz,e₁ ▸ hu,e₂ ▸ hv⟩

theorem restrict_metric_chain {P : Type*} [MetricSpace P] {K : Set P} (hc : IsConnected K)
    {n : ℕ} (C : Fin n → Set P) (hcov : (⋃ i, C i) = univ)
    {ε : ℝ} (hop : ∀ i, IsOpen (C i) ∧ ∀ x ∈ C i, ∀ y ∈ C i, dist x y < ε)
    (hadj : ∀ i j, (C i ∩ C j).Nonempty ↔ (i.val ≤ j.val+1 ∧ j.val ≤ i.val+1)) :
    ∃ m : ℕ, ∃ D : Fin m → Set K, (⋃ i, D i) = univ ∧
      (∀ i, IsOpen (D i) ∧ ∀ x ∈ D i, ∀ y ∈ D i, dist x y < ε) ∧
      ∀ i j, (D i ∩ D j).Nonempty ↔ (i.val ≤ j.val+1 ∧ j.val ≤ i.val+1) := by
  classical
  have cov (x : P) : ∃ i, x ∈ C i := mem_iUnion.mp (hcov ▸ mem_univ x)
  let H := Finset.univ.filter fun i : Fin n => (K ∩ C i).Nonempty
  have hh (i : Fin n) : i ∈ H ↔ (K ∩ C i).Nonempty := by simp [H]
  obtain ⟨x,hx⟩ := hc.nonempty
  obtain ⟨i,hi⟩ := cov x
  have hn : H.Nonempty := ⟨i,(hh i).mpr ⟨x,hx,hi⟩⟩
  let a := H.min' hn
  let b := H.max' hn
  have hab : a.val ≤ b.val := H.min'_le_max' hn
  let m := b.val-a.val+1
  let idx (i : Fin m) : Fin n := ⟨a.val+i.val,by have h₁ : i.val < b.val-a.val+1 := i.isLt; have := b.isLt; omega⟩
  let D := fun i : Fin m => (Subtype.val : K → P) ⁻¹' C (idx i)
  have ha := (hh a).mp (H.min'_mem hn)
  have hb := (hh b).mp (H.max'_mem hn)
  have leftbound (i : Fin m) : a ≤ idx i := by change a.val ≤ a.val+i.val; omega
  have rightbound (i : Fin m) : idx i ≤ b := by
    change a.val + i.val ≤ b.val
    have h₁ : i.val < b.val - a.val + 1 := i.isLt
    omega
  have hit (i : Fin m) : (K ∩ C (idx i)).Nonempty := by
    rcases (leftbound i).eq_or_lt with h | h
    · exact h ▸ ha
    rcases (rightbound i).eq_or_lt with h' | h'
    · exact h'.symm ▸ hb
    let u : Fin n := ⟨(idx i).val-1,by have := (idx i).isLt; omega⟩
    have h₀ : a.val < (idx i).val := h
    have e : (idx i).val = u.val+1 := by change (idx i).val = (idx i).val-1+1; omega
    have hau : a ≤ u := by change a.val ≤ (idx i).val-1; omega
    obtain ⟨z,hz,_,hzi⟩ := chain_cut_contact hc.2 C (fun j => (hop j).1) cov
      (fun u v => (hadj u v).mp) e ⟨a,hau,ha⟩ ⟨b,h'.le,hb⟩
    exact ⟨z,hz,hzi⟩
  have cross {i j : Fin m} (edge : j.val = i.val+1) : (D i ∩ D j).Nonempty := by
    have e : (idx j).val = (idx i).val+1 := by change a.val+j.val = a.val+i.val+1; omega
    obtain ⟨z,hz,hzi,hzj⟩ := chain_cut_contact hc.2 C (fun j => (hop j).1) cov
      (fun u v => (hadj u v).mp) e ⟨a,leftbound i,ha⟩ ⟨b,rightbound j,hb⟩
    exact ⟨⟨z,hz⟩,hzi,hzj⟩
  refine ⟨m,D,eq_univ_of_forall ?_,?_,?_⟩
  · intro y
    obtain ⟨k,hk⟩ := cov y.val
    have hH := (hh k).mpr ⟨y.val,y.property,hk⟩
    have h₁ : a.val ≤ k.val := H.min'_le k hH
    have h₂ : k.val ≤ b.val := H.le_max' k hH
    let j : Fin m := ⟨k.val-a.val,by change k.val-a.val < b.val-a.val+1; omega⟩
    have hj : idx j = k := Fin.ext (by change a.val+(k.val-a.val)=k.val; omega)
    exact mem_iUnion.mpr ⟨j,show y.val ∈ C (idx j) from hj.symm ▸ hk⟩
  · intro j
    exact ⟨(hop (idx j)).1.preimage continuous_subtype_val, fun x hxl y hyl =>
      (hop (idx j)).2 x.val hxl y.val hyl⟩
  · intro i j
    constructor
    · rintro ⟨z,h₁,h₂⟩
      have bound := (hadj (idx i) (idx j)).mp ⟨z.val,h₁,h₂⟩
      change a.val+i.val ≤ a.val+j.val+1 ∧ a.val+j.val ≤ a.val+i.val+1 at bound
      omega
    · rintro ⟨h₁,h₂⟩
      rcases lt_trichotomy i.val j.val with h | h | h
      · exact cross (by omega)
      · obtain rfl := Fin.ext h
        obtain ⟨z,hz,hm⟩ := hit i
        exact ⟨⟨z,hz⟩,hm,hm⟩
      · obtain ⟨z,hj,hi⟩ := cross (i := j) (j := i) (by omega)
        exact ⟨z,hi,hj⟩

end OMA.S_mo_495605
end

/- Source module BingSplice -/
section
open Set Topology
namespace OMA.S_mo_495605

theorem pointed_chain_of_weak_cover {X ι : Type*} [TopologicalSpace X]
    {p : X} {K : Set X} (hk : IsConnected K) (hp : p ∈ K)
    (D : ι → Set X) {n : ℕ} (F : Fin (n+1) → Set X)
    (cover : K ⊆ ⋃ i, F i) (op : ∀ i, IsOpen (F i))
    (refines : ∀ i, ∃ j, F i ⊆ D j) (mark : ∀ i, p ∈ F i ↔ i = 0)
    (sep : ∀ i j, i.val+1 < j.val → Disjoint (F i) (F j)) : HasPointedChain p D K := by
  classical
  let H := Finset.univ.filter fun i : Fin (n+1) => (K ∩ F i).Nonempty
  have memH (i : Fin (n+1)) : i ∈ H ↔ (K ∩ F i).Nonempty := by simp [H]
  have hzero := (memH 0).mpr ⟨p,hp,(mark 0).2 rfl⟩
  let b := H.max' ⟨0,hzero⟩
  have hb := (memH b).mp (H.max'_mem _)
  let inc (i : Fin (b.val+1)) : Fin (n+1) := ⟨i.val,by have := i.isLt; have := b.isLt; omega⟩
  let W (i : Fin (n+1)) := (Subtype.val : K → X) ⁻¹' F i
  have hW {i : Fin (n+1)} : (K ∩ F i).Nonempty → ((univ : Set K) ∩ W i).Nonempty :=
    fun ⟨x,hx,hf⟩ => ⟨⟨x,hx⟩,trivial,hf⟩
  let : ConnectedSpace K := isConnected_iff_connectedSpace.mp hk
  have adj (i j : Fin (n+1)) (h : (W i ∩ W j).Nonempty) :
      i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1 := by
    obtain ⟨x,hi,hj⟩ := h
    constructor <;> by_contra! h
    · exact disjoint_left.mp (sep j i h) hj hi
    · exact disjoint_left.mp (sep i j h) hi hj
  have edge (i j : Fin (b.val+1)) (he : j.val = i.val+1) :
      (K ∩ (F (inc i) ∩ F (inc j))).Nonempty := by
    obtain ⟨x,_,h₁,h₂⟩ := chain_cut_contact (K := (univ : Set K)) isPreconnected_univ W
      (fun t => (op t).preimage continuous_subtype_val)
      (fun x => by obtain ⟨i,hi⟩ := mem_iUnion.mp (cover x.property); exact ⟨i,hi⟩) adj
      (a := inc i) (b := inc j) he
      ⟨0,Fin.zero_le _,hW ((memH 0).mp hzero)⟩
      ⟨b, show inc j ≤ b by change j.val ≤ b.val; have := j.isLt; omega,hW hb⟩
    exact ⟨x.val,x.property,h₁,h₂⟩
  refine ⟨b.val,fun i => F (inc i),?_,fun i => op _,fun i => refines _,?_,?_,fun i j h => sep (inc i) (inc j) h⟩
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (cover hx)
    have hle : i.val ≤ b.val := H.le_max' i ((memH i).mpr ⟨x,hx,hi⟩)
    exact mem_iUnion.mpr ⟨⟨i.val,by omega⟩,hi⟩
  · intro i
    rw [mark]
    exact ⟨fun e => Fin.ext (congrArg (fun x : Fin (n+1) => x.val) e),fun e => e ▸ rfl⟩
  · intro i j h₁ h₂
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact edge i j (by omega)
    · obtain rfl := Fin.ext h
      by_cases hi : i.val = 0
      · have e : inc i = 0 := Fin.ext hi
        exact ⟨p,hp,(mark _).2 e,(mark _).2 e⟩
      · let u : Fin (b.val+1) := ⟨i.val-1,by have := i.isLt; omega⟩
        obtain ⟨x,hx,_,hxi⟩ := edge u i (by change i.val = i.val-1+1; omega)
        exact ⟨x,hx,hxi,hxi⟩
    · obtain ⟨x,hx,hj,hi⟩ := edge j i (by omega)
      exact ⟨x,hx,hi,hj⟩

private theorem pointed_chain_of_join {X ι : Type*} [TopologicalSpace X]
    {p : X} {M : Set X} (hm : IsConnected M) (hp : p ∈ M) (D : ι → Set X)
    {a b : ℕ} (L : Fin (a+1) → Set X) (R : Fin (b+1) → Set X)
    (cover : M ⊆ (⋃ i, L i) ∪ (⋃ j, R j)) (lo : ∀ i, IsOpen (L i)) (ro : ∀ j, IsOpen (R j))
    (lr : ∀ i, ∃ k, L i ⊆ D k) (rr : ∀ j, ∃ k, R j ⊆ D k)
    (lm : ∀ i, p ∈ L i ↔ i = 0) (rm : ∀ j, p ∉ R j)
    (ll : ∀ i j, i.val+1 < j.val → Disjoint (L i) (L j))
    (rs : ∀ i j, i.val+1 < j.val → Disjoint (R i) (R j))
    (cross : ∀ i j, i ≠ Fin.last a ∨ j ≠ 0 → Disjoint (L i) (R j)) :
    HasPointedChain p D M := by
  classical
  let F := Fin.append L R
  apply pointed_chain_of_weak_cover hm hp D (n := (a+1)+b) F
  · intro x hx
    rcases cover hx with h | h
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨i.castAdd (b+1), by simpa [F] using hi⟩
    · obtain ⟨j,hj⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨j.natAdd (a+1), by simpa [F] using hj⟩
  · exact Fin.addCases (m := a+1) (n := b+1) (fun i => by simpa [F] using lo i) (fun j => by simpa [F] using ro j)
  · exact Fin.addCases (m := a+1) (n := b+1) (fun i => by simpa [F] using lr i) (fun j => by simpa [F] using rr j)
  · refine Fin.addCases (m := a+1) (n := b+1) (fun i => ?_) (fun j => ?_)
    · simp only [F,Fin.append_left,lm]
      exact ⟨fun h => h ▸ rfl,fun e => Fin.ext (congrArg (fun x : Fin ((a+1)+(b+1)) => x.val) e)⟩
    · have hne : j.natAdd (a+1) ≠ 0 := by intro e; have h := congrArg Fin.val e; simp at h
      simp [F,rm,hne]
  · refine Fin.addCases (m := a+1) (n := b+1) (fun i => ?_) (fun j => ?_)
    · refine Fin.addCases (m := a+1) (n := b+1) (fun k => ?_) (fun k => ?_)
      · simpa [F] using ll i k
      · intro h
        simp only [Fin.val_castAdd,Fin.val_natAdd] at h
        have ht : i ≠ Fin.last a ∨ k ≠ 0 := by
          by_contra! hf
          rcases hf with ⟨rfl,rfl⟩
          simp at h
        simpa [F] using cross i k ht
    · refine Fin.addCases (m := a+1) (n := b+1) (fun k => ?_) (fun k => ?_)
      · intro h
        simp only [Fin.val_castAdd,Fin.val_natAdd] at h
        have := k.isLt
        omega
      · intro h
        simp only [Fin.val_natAdd] at h
        simpa [F] using rs j k (by omega)

theorem bing_terminal_splice {X ι : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (nested : ∀ A B : Set X, IsCompact A → IsCompact B → IsConnected A → IsConnected B →
      (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A)
    {p : X} {K M : Set X} (hk : IsCompact K) (hkc : IsConnected K) (hpK : p ∈ K)
    (hm : IsConnected M) (hpM : p ∈ M) (D : ι → Set X)
    {a b : ℕ} (F : Fin (a+1) → Set X) (C : Fin (b+1) → Set X)
    (fc : K ⊆ ⋃ i, F i) (cc : M ⊆ ⋃ i, C i)
    (fo : ∀ i, IsOpen (F i)) (co : ∀ i, IsOpen (C i))
    (fr : ∀ i, ∃ k, F i ⊆ D k) (cr : ∀ i, ∃ k, C i ⊆ D k)
    (fm : ∀ i, p ∈ F i ↔ i = 0)
    (fs : ∀ i j, i.val+1 < j.val → Disjoint (F i) (F j))
    (cs : ∀ i j, i.val+1 < j.val → Disjoint (C i) (C j))
    {z : X} (hz : z ∈ K) (hf : z ∈ F (Fin.last a)) (hc : z ∈ C 0) (hne : z ≠ p) :
    HasPointedChain p D M := by
  classical
  let Z := (F (Fin.last a) ∩ C 0) \ {p}
  have hopen : IsOpen Z := ((fo _).inter (co _)).sdiff isClosed_singleton
  obtain ⟨N,hNo,hzN',hNZ⟩ := normal_exists_closure_subset (s := {z}) isClosed_singleton hopen
    (singleton_subset_iff.mpr (show z ∈ Z from ⟨⟨hf,hc⟩,hne⟩))
  have hzN := singleton_subset_iff.mp hzN'
  have hpout : p ∉ closure N := fun h => (hNZ h).2 rfl
  obtain ⟨H,T,hH,hT,hHT,hcover,hpH,hHF⟩ :=
    localize_marked_cut nested hk hkc hpK hNo (fun h => hpout (subset_closure h))
      ⟨z,hz,hzN⟩ (isOpen_iUnion fo) fc
  obtain ⟨U,V,hU,hV,hHU,hTV,hUV⟩ := SeparatedNhds.of_isCompact_isCompact hH hT hHT
  let L (i : Fin (a+1)) := if i = Fin.last a then (U ∩ F i) ∪ N else (U ∩ F i) \ closure N
  let R (j : Fin (b+1)) := if j = 0 then (V ∩ C j) ∪ N else (V ∩ C j) \ closure N
  have lsub (i) : L i ⊆ F i := by
    by_cases e : i = Fin.last a
    · subst i
      simp only [L,if_pos rfl]
      exact union_subset inter_subset_right (fun _ hx => (hNZ (subset_closure hx)).1.1)
    · simp only [L,if_neg e]
      exact fun _ hx => hx.1.2
  have rsub (j) : R j ⊆ C j := by
    by_cases e : j = 0
    · subst j
      simp only [R,if_pos rfl]
      exact union_subset inter_subset_right (fun _ hx => (hNZ (subset_closure hx)).1.2)
    · simp only [R,if_neg e]
      exact fun _ hx => hx.1.2
  have lmem (i) {x} (h : x ∈ U ∩ F i) (h' : x ∉ closure N) : x ∈ L i := by
    by_cases e : i = Fin.last a
    · simp only [L,if_pos e]
      exact Or.inl h
    · simp only [L,if_neg e]
      exact ⟨h,h'⟩
  have rmem (j) {x} (h : x ∈ V ∩ C j) (h' : x ∉ closure N) : x ∈ R j := by
    by_cases e : j = 0
    · simp only [R,if_pos e]
      exact Or.inl h
    · simp only [R,if_neg e]
      exact ⟨h,h'⟩
  apply pointed_chain_of_join hm hpM D L R
  · intro x hx
    by_cases h : x ∈ N
    · exact Or.inl (mem_iUnion.mpr ⟨Fin.last a,by simp [L,h]⟩)
    have hHTx : x ∈ H ∪ T := hcover.symm ▸ h
    by_cases hh : x ∈ closure N
    · rcases hHTx with hHx | hTx
      · exact Or.inl (mem_iUnion.mpr ⟨Fin.last a,by simpa [L] using
          (Or.inl ⟨hHU hHx,(hNZ hh).1.1⟩ : x ∈ (U ∩ F (Fin.last a)) ∪ N)⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨0,by simpa [R] using
          (Or.inl ⟨hTV hTx,(hNZ hh).1.2⟩ : x ∈ (V ∩ C 0) ∪ N)⟩)
    · rcases hHTx with hHx | hTx
      · obtain ⟨i,hi⟩ := mem_iUnion.mp (hHF hHx)
        exact Or.inl (mem_iUnion.mpr ⟨i,lmem i ⟨hHU hHx,hi⟩ hh⟩)
      · obtain ⟨j,hj⟩ := mem_iUnion.mp (cc hx)
        exact Or.inr (mem_iUnion.mpr ⟨j,rmem j ⟨hTV hTx,hj⟩ hh⟩)
  · intro i
    dsimp [L]
    split <;> first | exact ((hU.inter (fo i)).union hNo) | exact ((hU.inter (fo i)).sdiff isClosed_closure)
  · intro j
    dsimp [R]
    split <;> first | exact ((hV.inter (co j)).union hNo) | exact ((hV.inter (co j)).sdiff isClosed_closure)
  · intro i
    obtain ⟨k,hk⟩ := fr i
    exact ⟨k,(lsub i).trans hk⟩
  · intro j
    obtain ⟨k,hk⟩ := cr j
    exact ⟨k,(rsub j).trans hk⟩
  · intro i
    exact ⟨fun hi => (fm i).1 (lsub i hi),fun e => lmem i ⟨hHU hpH,(fm i).2 e⟩ hpout⟩
  · intro j hj
    have hpV : p ∉ V := fun h => disjoint_left.mp hUV (hHU hpH) h
    by_cases e : j = 0
    · simp only [R,if_pos e] at hj
      exact hj.elim (fun h => hpV h.1) (fun h => hpout (subset_closure h))
    · simp only [R,if_neg e] at hj
      exact hpV hj.1.1
  · exact fun i j h => (fs i j h).mono (lsub i) (lsub j)
  · exact fun i j h => (cs i j h).mono (rsub i) (rsub j)
  · intro i j hcross
    apply disjoint_left.mpr
    intro x hL hR
    by_cases e : i = Fin.last a <;> by_cases e' : j = 0
    · exact hcross.elim (fun h => h e) (fun h => h e')
    · simp only [L,if_pos e] at hL
      simp only [R,if_neg e'] at hR
      exact hL.elim (fun h => disjoint_left.mp hUV h.1 hR.1.1) (fun h => hR.2 (subset_closure h))
    · simp only [L,if_neg e] at hL
      simp only [R,if_pos e'] at hR
      exact hR.elim (fun h => disjoint_left.mp hUV hL.1.1 h.1) (fun h => hL.2 (subset_closure h))
    · simp only [L,if_neg e] at hL
      simp only [R,if_neg e'] at hR
      exact disjoint_left.mp hUV hL.1.1 hR.1.1

end OMA.S_mo_495605
end

/- Source module PushChain -/
section
open Set Topology
namespace OMA.S_mo_495605

def chainPush {X : Type*} {n m : ℕ} (F : Fin (n+1) → Set X)
    (h : Fin (n+1) → Fin (m+1)) (t : Fin (m+1)) : Set X :=
  ⋃ i : {k : Fin (n+1) // h k = t}, F i.val

theorem mem_chainPush {X : Type*} {n m : ℕ} {F : Fin (n+1) → Set X}
    {h : Fin (n+1) → Fin (m+1)} {t : Fin (m+1)} {x : X} :
    x ∈ chainPush F h t ↔ ∃ i, h i = t ∧ x ∈ F i := by
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact ⟨i.val,i.property,hi⟩
  · rintro ⟨i,hi,hx⟩
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hx⟩

theorem chainPush_cover {X : Type*} {n m : ℕ} {K : Set X}
    (F : Fin (n+1) → Set X) (h : Fin (n+1) → Fin (m+1))
    (cov : K ⊆ ⋃ i, F i) : K ⊆ ⋃ t, chainPush F h t := by
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (cov hx)
  exact mem_iUnion.mpr ⟨h i,mem_chainPush.mpr ⟨i,rfl,hi⟩⟩

theorem chainPush_open {X : Type*} [TopologicalSpace X] {n m : ℕ}
    (F : Fin (n+1) → Set X) (h : Fin (n+1) → Fin (m+1))
    (ho : ∀ i, IsOpen (F i)) (t) : IsOpen (chainPush F h t) :=
  isOpen_iUnion fun i => ho i.val

theorem chainPush_pointed {X : Type*} {p : X} {n m : ℕ}
    (F : Fin (n+1) → Set X) (h : Fin (n+1) → Fin (m+1))
    (hzero : h 0 = 0) (hmark : ∀ i, p ∈ F i ↔ i = 0) (t) :
    p ∈ chainPush F h t ↔ t = 0 := by
  constructor
  · intro ht
    obtain ⟨i,hi,hp⟩ := mem_chainPush.mp ht
    simpa [(hmark i).mp hp,hzero] using hi.symm
  · rintro rfl
    exact mem_chainPush.mpr ⟨0,hzero,(hmark 0).mpr rfl⟩

theorem chainPush_refines {X ι : Type*} {n m : ℕ}
    (F : Fin (n+1) → Set X) (h : Fin (n+1) → Fin (m+1))
    (D : ι → Set X) (label : Fin (m+1) → ι)
    (refines : ∀ i, F i ⊆ D (label (h i))) (t) :
    chainPush F h t ⊆ D (label t) := by
  intro x hx
  obtain ⟨i,rfl,hi⟩ := mem_chainPush.mp hx
  exact refines i hi

theorem chainPush_separated {X : Type*} {n m : ℕ}
    (F : Fin (n+1) → Set X) (h : Fin (n+1) → Fin (m+1))
    (step : ∀ i j : Fin (n+1), j.val = i.val+1 →
      (h j).val ≤ (h i).val+1 ∧ (h i).val ≤ (h j).val+1)
    (sep : ∀ i j : Fin (n+1), i.val+1 < j.val → Disjoint (F i) (F j))
    (a b : Fin (m+1)) (hab : a.val+1 < b.val) :
    Disjoint (chainPush F h a) (chainPush F h b) := by
  apply disjoint_left.mpr
  intro x hxa hxb
  obtain ⟨i,rfl,hi⟩ := mem_chainPush.mp hxa
  obtain ⟨j,rfl,hj⟩ := mem_chainPush.mp hxb
  have hl : ¬i.val+1 < j.val := fun hlt => disjoint_left.mp (sep i j hlt) hi hj
  have hr : ¬j.val+1 < i.val := fun hlt => disjoint_left.mp (sep j i hlt) hj hi
  rcases lt_trichotomy i.val j.val with hlt|he|hgt
  · have hd := (step i j (by omega)).1
    omega
  · obtain rfl := Fin.ext he
    omega
  · have hd := (step j i (by omega)).2
    omega

theorem pointed_chain_pushforward {X ι : Type*} [TopologicalSpace X] {p : X}
    {K : Set X} (cK : IsPreconnected K) {n m : ℕ}
    (F : Fin (n+1) → Set X) (h : Fin (n+1) → Fin (m+1))
    (surj : Function.Surjective h) (hzero : h 0 = 0)
    (step : ∀ i j : Fin (n+1), j.val = i.val+1 →
      (h j).val ≤ (h i).val+1 ∧ (h i).val ≤ (h j).val+1)
    (cov : K ⊆ ⋃ i, F i) (ho : ∀ i, IsOpen (F i))
    (mark : ∀ i, p ∈ F i ↔ i = 0)
    (sep : ∀ i j : Fin (n+1), i.val+1 < j.val → Disjoint (F i) (F j))
    (hit : ∀ i, (K ∩ F i).Nonempty)
    (D : ι → Set X) (label : Fin (m+1) → ι) (refines : ∀ i, F i ⊆ D (label (h i))) :
    K ⊆ ⋃ t, chainPush F h t ∧ (∀ t, IsOpen (chainPush F h t)) ∧
    (∀ t, chainPush F h t ⊆ D (label t)) ∧ (∀ t, p ∈ chainPush F h t ↔ t=0) ∧
    (∀ a b : Fin (m+1), a.val≤b.val+1 → b.val≤a.val+1 →
       (K ∩ (chainPush F h a ∩ chainPush F h b)).Nonempty) ∧
    (∀ a b : Fin (m+1), a.val+1<b.val → Disjoint (chainPush F h a) (chainPush F h b)) := by
  have hcov := chainPush_cover F h cov
  have hopen := chainPush_open F h ho
  have hsep := chainPush_separated F h step sep
  have hhit (t : Fin (m+1)) : (K ∩ chainPush F h t).Nonempty := by
    obtain ⟨i,hi⟩ := surj t
    obtain ⟨x,hx,hxi⟩ := hit i
    exact ⟨x,hx,mem_chainPush.mpr ⟨i,hi,hxi⟩⟩
  exact ⟨hcov,hopen,chainPush_refines F h D label refines,chainPush_pointed F h hzero mark,
    chain_incidences_between_ends cK _ hopen hcov hsep (hhit 0) (hhit _),hsep⟩

theorem bing_splice_of_refold {X ι : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (nested : ∀ A B : Set X, IsCompact A → IsCompact B → IsConnected A → IsConnected B →
      (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A)
    {p : X} {K M : Set X} (hk : IsCompact K) (hkc : IsConnected K) (hpK : p ∈ K)
    (hm : IsConnected M) (hpM : p ∈ M) (D : ι → Set X)
    {a b m : ℕ} (F : Fin (a+1) → Set X) (C : Fin (b+1) → Set X)
    (h : Fin (a+1) → Fin (m+1)) (hzero : h 0 = 0)
    (step : ∀ i j : Fin (a+1), j.val = i.val+1 →
      (h j).val ≤ (h i).val+1 ∧ (h i).val ≤ (h j).val+1)
    (fc : K ⊆ ⋃ i, F i) (cc : M ⊆ ⋃ i, C i)
    (fo : ∀ i, IsOpen (F i)) (co : ∀ i, IsOpen (C i))
    (label : Fin (m+1) → ι) (fr : ∀ i, F i ⊆ D (label (h i)))
    (cr : ∀ i, ∃ k, C i ⊆ D k) (fm : ∀ i, p ∈ F i ↔ i=0)
    (fs : ∀ i j, i.val+1 < j.val → Disjoint (F i) (F j))
    (cs : ∀ i j, i.val+1 < j.val → Disjoint (C i) (C j))
    {z : X} {j : Fin (a+1)} (hj : h j = Fin.last m)
    (hz : z ∈ K) (hf : z ∈ F j) (hc : z ∈ C 0) (hne : z ≠ p) :
    HasPointedChain p D M :=
  bing_terminal_splice nested hk hkc hpK hm hpM D (chainPush F h) C
    (chainPush_cover F h fc) cc (chainPush_open F h fo) co
    (fun t => ⟨label t,chainPush_refines F h D label fr t⟩) cr
    (chainPush_pointed F h hzero fm) (chainPush_separated F h step fs) cs hz
    (mem_chainPush.mpr ⟨j,hj,hf⟩) hc hne

end OMA.S_mo_495605
end

/- Source module BingFinal -/
section
open Set Topology
namespace OMA.S_mo_495605

theorem pointed_chain_of_first_coarse {X ι : Type*} [TopologicalSpace X] [T1Space X]
    {p : X} {M : Set X} (hm : IsConnected M) (hp : p ∈ M)
    (D : ι → Set X) {n : ℕ} (C : Fin (n+1) → Set X)
    (cov : M ⊆ ⋃ i, C i) (op : ∀ i, IsOpen (C i))
    (sub : ∀ i, ∃ j, C i ⊆ D j) (hpC : p ∈ C 0)
    (sep : ∀ i j, i.val+1 < j.val → Disjoint (C i) (C j)) : HasPointedChain p D M := by
  classical
  let F (i : Fin (n+1)) := if i=0 then C i else C i \ {p}
  have hsub (i) : F i ⊆ C i := by
    by_cases h : i=0
    · simp [F,h]
    · simp only [F,if_neg h]
      exact sdiff_subset
  apply pointed_chain_of_weak_cover hm hp D F
  · intro x hx
    by_cases h : x=p
    · exact mem_iUnion.mpr ⟨0,by simpa [F,h] using hpC⟩
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (cov hx)
      refine mem_iUnion.mpr ⟨i,?_⟩
      by_cases e : i=0
      · simpa only [F,if_pos e] using hi
      · simpa only [F,if_neg e] using (show x∈C i \ {p} from ⟨hi,h⟩)
  · intro i
    by_cases h : i=0
    · simpa only [F,if_pos h] using op i
    · simpa only [F,if_neg h] using (op i).sdiff (isClosed_singleton (X := X))
  · intro i
    obtain ⟨j,hj⟩ := sub i
    exact ⟨j,(hsub i).trans hj⟩
  · intro i
    by_cases h : i=0
    · subst i
      simp [F,hpC]
    · simp [F,h]
  · exact fun i j h => (sep i j h).mono (hsub i) (hsub j)

theorem proper_marked_continuum_visits_active {X : Type} [MetricSpace X]
    (nested : ∀ A B : Set X, IsCompact A → IsCompact B → IsConnected A → IsConnected B →
      (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A)
    {M : Set X} (hc : IsCompact M) (hm : IsConnected M) (hn : M.Nontrivial)
    {p : X} (hp : p ∈ M) {ι : Type*} [Fintype ι] (D : ι → Set X) (op : ∀ i, IsOpen (D i)) :
    ∃ L : Set X, IsCompact L ∧ IsConnected L ∧ p ∈ L ∧ L ⊂ M ∧
      ∀ i, (M ∩ D i).Nonempty → (L ∩ D i).Nonempty := by
  classical
  let : CompactSpace M := isCompact_iff_compactSpace.mp hc
  let : ConnectedSpace M := isConnected_iff_connectedSpace.mp hm
  let : Nontrivial M := hn.coe_sort
  let W (i : ι) := (Subtype.val : M → X) ⁻¹' D i
  let s := Finset.univ.filter fun i : ι => (W i).Nonempty
  have mems (i : ι) : i ∈ s ↔ (W i).Nonempty := by simp [s]
  have nt (A B : Set M) (a : IsCompact A) (b : IsCompact B) (a' : IsConnected A)
      (b' : IsConnected B) (ab : (A ∩ B).Nonempty) : A ⊆ B ∨ B ⊆ A := by
    obtain ⟨x,hx,hy⟩ := ab
    have h := nested _ _ (a.image continuous_subtype_val) (b.image continuous_subtype_val)
      (a'.image _ continuous_subtype_val.continuousOn) (b'.image _ continuous_subtype_val.continuousOn)
      ⟨x.val,mem_image_of_mem _ hx,mem_image_of_mem _ hy⟩
    exact h.imp (image_subset_image_iff Subtype.val_injective).mp
      (image_subset_image_iff Subtype.val_injective).mp
  obtain ⟨L,hL,hLc,hproper,hpL,hvisit⟩ := proper_marked_continuum_visits_finite_family nt
    (⟨p,hp⟩ : M) W s (fun i _ => (op i).preimage continuous_subtype_val)
      (fun i hi => (mems i).mp hi)
  refine ⟨Subtype.val '' L,hL.image continuous_subtype_val,hLc.image _ continuous_subtype_val.continuousOn,
    ⟨⟨p,hp⟩,hpL,rfl⟩,⟨?_,?_⟩,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  · intro hall
    apply hproper
    apply eq_univ_of_forall
    intro x
    obtain ⟨y,hy,he⟩ := hall x.property
    exact (Subtype.ext he : y=x) ▸ hy
  · rintro i ⟨x,hx,hi⟩
    obtain ⟨y,hy,hj⟩ := hvisit i ((mems i).mpr ⟨⟨x,hx⟩,hi⟩)
    exact ⟨y.val,mem_image_of_mem _ hy,hj⟩

theorem bing_pointed_of_finite_extension {X : Type} [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
    (nested : ∀ A B : Set X, IsCompact A → IsCompact B → IsConnected A → IsConnected B →
      (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A)
    {n : ℕ} (D : Fin (n+1) → Set X) (op : ∀ i, IsOpen (D i))
    (cover : (univ : Set X) ⊆ ⋃ i, D i) (p : X)
    (extend : ∀ M L : Set X, IsCompact M → IsConnected M → p ∈ M →
      IsCompact L → IsConnected L → p ∈ L → L ⊂ M →
      (∀ i, (M ∩ D i).Nonempty → (L ∩ D i).Nonempty) →
      HasPointedChain p D L → HasPointedChain p D M) : HasPointedChain p D univ := by
  classical
  by_contra hbad
  obtain ⟨M,hM,hMc,hpM,hfail,hmin⟩ := least_pointed_chain_obstruction nested p D hbad
  have hnt : M.Nontrivial := by
    by_contra h
    have hsub := Set.not_nontrivial_iff.mp h
    obtain ⟨i,hi⟩ := mem_iUnion.mp (cover (mem_univ p))
    apply hfail
    let F := fun _ : Fin 1 => D i
    apply pointed_chain_of_weak_cover hMc hpM D F
    · intro x hx
      exact mem_iUnion.mpr ⟨0,(hsub hx hpM).symm ▸ hi⟩
    · exact fun _ => op i
    · exact fun _ => ⟨i,Subset.rfl⟩
    · exact fun j => ⟨fun _ => Fin.eq_zero j,fun _ => hi⟩
    · intro j k h
      have h' := k.isLt
      omega
  obtain ⟨L,hL,hLc,hpL,hLM,hvisit⟩ := proper_marked_continuum_visits_active nested hM hMc hnt hpM D op
  exact hfail (extend M L hM hMc hpM hL hLc hpL hLM hvisit (hmin L hL hLc hpL hLM))

theorem bing_pointed_chain_refinement {X : Type} [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
    (nested : ∀ A B : Set X, IsCompact A → IsCompact B → IsConnected A → IsConnected B →
      (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A)
    {n : ℕ} (D : Fin (n+1) → Set X) (op : ∀ i, IsOpen (D i))
    (cover : (univ : Set X) ⊆ ⋃ i, D i)
    (sep : ∀ i j, i.val+1 < j.val → Disjoint (D i) (D j)) (p : X) :
    HasPointedChain p D univ := by
  classical
  apply bing_pointed_of_finite_extension nested D op cover p
  rintro M L _ hm hpM hL hl hpL hLM visit ⟨r,F,fc,fo,fr,fm,fmeet,fs⟩
  choose w fw using fr
  have cc : M ⊆ ⋃ i, D i := (subset_univ M).trans cover
  obtain ⟨a,b,hab,ha,hb,bounds⟩ := active_coarse_bounds hm.nonempty D cc
  have dadj (i j : Fin (n+1)) (t : (D i ∩ D j).Nonempty) : i.val ≤ j.val+1 := by
    by_contra! h
    obtain ⟨x,hx,hy⟩ := t
    exact disjoint_left.mp (sep j i h) hy hx
  have fvisit (k : Fin (r+1)) : (L ∩ F k).Nonempty := by
    obtain ⟨x,hx,hy,_⟩ := fmeet k k (by omega) (by omega)
    exact ⟨x,hx,hy⟩
  have active (k : Fin (r+1)) : a ≤ w k ∧ w k ≤ b := by
    obtain ⟨x,hx,hy⟩ := fvisit k
    exact bounds _ ⟨x,hLM.1 hx,fw k hy⟩
  obtain ⟨u,v,exts,lo,hi⟩ := extremal_coarse_contacts D F L w a b active dadj fw fvisit fc
    (visit a ha) (visit b hb)
  let labels (k : Fin (r+1)) : ℤ := (w k).val
  have steps : UnitLabelWalk labels := by
    intro k l e
    obtain ⟨x,_,hx,hy⟩ := fmeet k l (by omega) (by omega)
    have upper := dadj _ _ ⟨x,fw l hy,fw k hx⟩
    have lower := dadj _ _ ⟨x,fw k hx,fw l hy⟩
    dsimp [labels]
    omega
  have direct (rev : Bool) (i j : Fin (r+1)) (order : i ≤ j)
      (orient : (∀ k, labels i ≤ labels k ∧ labels k ≤ labels j) ∨
                (∀ k, labels j ≤ labels k ∧ labels k ≤ labels i))
      (contact : (L ∩ F j ∩ D (if rev then b else a)).Nonempty) : HasPointedChain p D M := by
    obtain ⟨C,first,cc',co,cr,cs⟩ := coarse_segment_from_end D a b hab cc op sep bounds rev
    obtain ⟨z,⟨hz,hf⟩,hd⟩ := contact
    have hfirst : z ∈ C 0 := first.symm ▸ hd
    by_cases eqp : z=p
    · exact pointed_chain_of_first_coarse hm hpM D C cc' co cr (eqp ▸ hfirst) cs
    let R := refold_at_extrema labels steps i j order orient
    let lift (t : Fin (R.length+1)) := (R.onto t).choose
    let label (t : Fin (R.length+1)) := w (lift t)
    have lc (k : Fin (r+1)) : label (R.indexMap k) = w k := by
      have h := R.label_eq (lift (R.indexMap k))
      have pre : R.indexMap (lift (R.indexMap k)) = R.indexMap k := (R.onto _).choose_spec
      rw [pre,R.label_eq] at h
      apply Fin.ext
      change (w (lift (R.indexMap k))).val = (w k).val
      dsimp [labels] at h
      omega
    have fsub (k : Fin (r+1)) : F k ⊆ D (label (R.indexMap k)) := by
      rw [lc]
      exact fw k
    exact bing_splice_of_refold nested hL hl hpL hm hpM D F C R.indexMap R.start R.steps
      fc cc' fo co label fsub cr fm fs cs R.marked hz hf hfirst eqp
  have orient (k : Fin (r+1)) : labels u ≤ labels k ∧ labels k ≤ labels v := by
    have low : (w u).val ≤ (w k).val := (exts k).1
    have high : (w k).val ≤ (w v).val := (exts k).2
    dsimp [labels]
    omega
  rcases le_total u v with h | h
  · exact direct true u v h (.inl orient) hi
  · exact direct false v u h (.inr orient) lo

end OMA.S_mo_495605
end

/- Source module PointedTower -/
section
open Set Topology Metric
namespace OMA.S_mo_495605

structure PointedOpenChain (X : Type) [TopologicalSpace X] (p : X) where
  last : ℕ
  link : Fin (last+1) → Set X
  cover : (univ : Set X) ⊆ ⋃ j, link j
  isOpen : ∀ j, IsOpen (link j)
  mark : ∀ j, p ∈ link j ↔ j = 0
  incidences : ∀ i j, (link i ∩ link j).Nonempty ↔ i.val ≤ j.val+1 ∧ j.val ≤ i.val+1

def PointedOpenChain.MeshBelow {X : Type} [MetricSpace X] {p : X}
    (C : PointedOpenChain X p) (ε : ℝ) : Prop :=
  ∀ i, ∀ x ∈ C.link i, ∀ y ∈ C.link i, dist x y < ε

theorem pointed_open_chain_refines_cover {X : Type} [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
    (chainable : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (D : Fin n → Set X), (⋃ j, D j) = univ ∧
      (∀ i, IsOpen (D i) ∧ ∀ x ∈ D i, ∀ y ∈ D i, dist x y < ε) ∧
      ∀ i j, (D i ∩ D j).Nonempty ↔ i.val ≤ j.val+1 ∧ j.val ≤ i.val+1)
    (nested : ∀ A B : Set X, IsCompact A → IsCompact B → IsConnected A → IsConnected B →
      (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A)
    (p : X) {ι : Type*} (U : ι → Set X) (uo : ∀ i, IsOpen (U i)) (uc : (univ : Set X) ⊆ ⋃ i, U i)
    {ε : ℝ} (he : 0 < ε) :
    ∃ C : PointedOpenChain X p, C.MeshBelow ε ∧ ∀ j, ∃ i, closure (C.link j) ⊆ U i := by
  classical
  obtain ⟨δ,hd,hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ uo uc
  let η := min ε (δ/2)
  have hη : 0 < η := lt_min he (by positivity)
  obtain ⟨n,D,cov,op,inc⟩ := chainable η hη
  cases n with
  | zero =>
    obtain ⟨j,_⟩ := mem_iUnion.mp (cov.symm ▸ mem_univ p)
    exact Fin.elim0 j
  | succ n =>
    have sep (i j : Fin (n+1)) (h : i.val+1<j.val) : Disjoint (D i) (D j) := by
      apply disjoint_left.mpr
      intro x hx hy
      exact (not_le_of_gt h) ((inc i j).1 ⟨x,hx,hy⟩).2
    obtain ⟨m,F,hF,fo,fr,fp,meet,fs⟩ := bing_pointed_chain_refinement nested D
      (fun i => (op i).1) (cov ▸ Subset.rfl) sep p
    let C : PointedOpenChain X p := ⟨m,F,hF,fo,fp,fun i j => by
      constructor
      · rintro ⟨x,hx,hy⟩
        constructor <;> by_contra! h
        · exact disjoint_left.mp (fs j i h) hy hx
        · exact disjoint_left.mp (fs i j h) hx hy
      · rintro ⟨h₁,h₂⟩
        obtain ⟨x,_,hx,hy⟩ := meet i j h₁ h₂
        exact ⟨x,hx,hy⟩⟩
    have mesh : C.MeshBelow η := by
      intro i x hx y hy
      obtain ⟨j,hj⟩ := fr i
      exact (op j).2 x (hj hx) y (hj hy)
    refine ⟨C,fun i x hx y hy => (mesh i x hx y hy).trans_le (min_le_left _ _),?_⟩
    intro j
    obtain ⟨x,hx,_⟩ := (C.incidences j j).2 ⟨by omega,by omega⟩
    obtain ⟨i,hi⟩ := hball x (mem_univ x)
    refine ⟨i,(closure_minimal (t := closedBall x (δ/2)) ?_ isClosed_closedBall).trans ?_⟩
    · intro y hy
      exact (mesh j y hy x hx).le.trans (min_le_right _ _)
    · exact (closedBall_subset_ball (half_lt_self hd)).trans hi

theorem exists_refining_pointed_tower {X : Type} [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
    (chainable : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (D : Fin n → Set X), (⋃ j, D j) = univ ∧
      (∀ i, IsOpen (D i) ∧ ∀ x ∈ D i, ∀ y ∈ D i, dist x y < ε) ∧
      ∀ i j, (D i ∩ D j).Nonempty ↔ i.val ≤ j.val+1 ∧ j.val ≤ i.val+1)
    (nested : ∀ A B : Set X, IsCompact A → IsCompact B → IsConnected A → IsConnected B →
      (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A)
    (p : X) (ε : ℕ → ℝ) (he : ∀ n, 0 < ε n) :
    ∃ T : ℕ → PointedOpenChain X p, (∀ n, (T n).MeshBelow (ε n)) ∧
      ∀ n k, ∃ j, closure ((T (n+1)).link k) ⊆ (T n).link j := by
  classical
  let chooseNext (n : ℕ) (A : PointedOpenChain X p) :=
    pointed_open_chain_refines_cover chainable nested p A.link A.isOpen A.cover (he n)
  obtain ⟨base,hbase,_⟩ := pointed_open_chain_refines_cover chainable nested p
    (fun _ : Unit => (univ : Set X)) (fun _ => isOpen_univ) (fun x _ => mem_iUnion.mpr ⟨(),mem_univ x⟩) (he 0)
  let T (n : ℕ) : PointedOpenChain X p := Nat.rec base
    (fun n prev => (chooseNext (n+1) prev).choose) n
  refine ⟨T,?_,fun n => (chooseNext (n+1) (T n)).choose_spec.2⟩
  intro n
  cases n with
  | zero => exact hbase
  | succ n => exact (chooseNext (n+1) (T n)).choose_spec.1

end OMA.S_mo_495605
end

/- Source module BarycentricChain -/
section
open Set Topology
namespace OMA.S_mo_495605

theorem pointed_chain_coordinate {X : Type*} [MetricSpace X] {n : ℕ}
    (F : Fin (n+1) → Set X) (p : X) {η : ℝ}
    (cov : (univ : Set X) ⊆ ⋃ i, F i) (op : ∀ i, IsOpen (F i))
    (mesh : ∀ i x, x ∈ F i → ∀ y, y ∈ F i → dist x y < η)
    (mark : ∀ i, p ∈ F i ↔ i=0)
    (inc : ∀ i j : Fin (n+1), i.val ≤ j.val+1 → j.val ≤ i.val+1 → (F i ∩ F j).Nonempty)
    (sep : ∀ i j : Fin (n+1), i.val+1<j.val → Disjoint (F i) (F j)) :
    ∃ g : C(X,ℝ), g p = 0 ∧ (∀ x, 0 ≤ g x) ∧
      ∀ x y, |g x-g y| < 1 → dist x y < 3*η := by
  classical
  obtain ⟨f,hf⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ F op cov
  have positive_mem {x : X} {i : Fin (n+1)} (hne : f i x ≠ 0) : x ∈ F i :=
    hf i (subset_closure (show x ∈ Function.support (f i) from hne))
  let g (x : X) : ℝ := ∑ i, f i x * (i.val : ℝ)
  have hg : Continuous g := by
    dsimp [g]
    fun_prop
  have total (x : X) : ∑ i, f i x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using f.sum_eq_one (mem_univ x)
  have bounds {x : X} {i : Fin (n+1)} (hx : x ∈ F i) :
      (i.val : ℝ)-1 ≤ g x ∧ g x ≤ (i.val : ℝ)+1 := by
    have bound (j : Fin (n+1)) (hj : f j x ≠ 0) :
        (i.val : ℝ)-1 ≤ (j.val : ℝ) ∧ (j.val : ℝ) ≤ (i.val : ℝ)+1 := by
      have lo : i.val ≤ j.val+1 := by
        by_contra! h
        exact disjoint_left.mp (sep j i h) (positive_mem hj) hx
      have hi : j.val ≤ i.val+1 := by
        by_contra! h
        exact disjoint_left.mp (sep i j h) hx (positive_mem hj)
      have lo' : (i.val : ℝ) ≤ (j.val : ℝ) + 1 := by exact_mod_cast lo
      exact ⟨by linarith, by exact_mod_cast hi⟩
    constructor
    · calc
        (i.val : ℝ)-1 = (∑ j, f j x) * ((i.val : ℝ)-1) := by rw [total,one_mul]
        _ = _ := Finset.sum_mul _ _ _
        _ ≤ g x := by
          apply Finset.sum_le_sum
          intro j _
          by_cases e : f j x = 0
          · simp [e]
          exact mul_le_mul_of_nonneg_left (bound j e).1 (f.nonneg _ _)
    · calc
        g x ≤ ∑ j, f j x * ((i.val : ℝ)+1) := by
          apply Finset.sum_le_sum
          intro j _
          by_cases e : f j x = 0
          · simp [e]
          exact mul_le_mul_of_nonneg_left (bound j e).2 (f.nonneg _ _)
        _ = (∑ j, f j x) * ((i.val : ℝ)+1) := (Finset.sum_mul _ _ _).symm
        _ = _ := by rw [total,one_mul]
  refine ⟨⟨g,hg⟩,?_,?_,?_⟩
  · change (∑ i, f i p * (i.val : ℝ)) = 0
    apply Finset.sum_eq_zero
    intro i _
    by_cases e : f i p = 0
    · simp [e]
    · simp [(mark i).mp (positive_mem e)]
  · intro x
    change 0 ≤ ∑ i, f i x * (i.val : ℝ)
    exact Finset.sum_nonneg fun i _ => mul_nonneg (f.nonneg i x) (Nat.cast_nonneg _)
  · intro x y hxy
    change |g x-g y| < 1 at hxy
    obtain ⟨i,hx⟩ := mem_iUnion.mp (cov (mem_univ x))
    obtain ⟨j,hy⟩ := mem_iUnion.mp (cov (mem_univ y))
    obtain ⟨a,b⟩ := bounds hx
    obtain ⟨c,d⟩ := bounds hy
    obtain ⟨e,h⟩ := abs_lt.mp hxy
    have hij : i.val < j.val+3 := by exact_mod_cast (show (i.val : ℝ)<(j.val : ℝ)+3 by linarith)
    have hji : j.val < i.val+3 := by exact_mod_cast (show (j.val : ℝ)<(i.val : ℝ)+3 by linarith)
    let k : Fin (n+1) := ⟨(i.val+j.val)/2,by have := i.isLt; have := j.isLt; omega⟩
    obtain ⟨s,hs,ht⟩ := inc i k (by dsimp [k]; omega) (by dsimp [k]; omega)
    obtain ⟨t,hu,hv⟩ := inc k j (by dsimp [k]; omega) (by dsimp [k]; omega)
    have st := dist_triangle x s y
    have ty := dist_triangle s t y
    linarith [mesh i x hx s hs, mesh k s ht t hu, mesh j t hv y hy]

end OMA.S_mo_495605
end

/- Source module NormalizeCoordinate -/
section
open Set Topology
namespace OMA.S_mo_495605

theorem normalize_pointed_coordinate {X : Type*} [MetricSpace X] [CompactSpace X]
    [ConnectedSpace X] [Nontrivial X] (p : X) (g : C(X,ℝ)) (gp : g p = 0)
    (nn : ∀ x, 0 ≤ g x) {r : ℝ}
    (near : ∀ x y, |g x-g y|<1 → dist x y < r) :
    ∃ f : C(X,unitInterval), Function.Surjective f ∧ (∀ x, f x=0 ↔ x=p) ∧
      ∃ δ : ℝ, 0<δ ∧ ∀ x y, dist (f x) (f y)<δ → dist x y<r := by
  let bump (x : X) := min (1/4 : ℝ) (dist x p)
  have bnn (x : X) : 0 ≤ bump x := le_min (by norm_num) dist_nonneg
  have bsmall (x : X) : bump x ≤ 1/4 := min_le_left _ _
  let G (x : X) := g x + bump x
  have hG : Continuous G := by dsimp [G,bump]; fun_prop
  have hnn (x : X) : 0 ≤ G x := add_nonneg (nn x) (bnn x)
  have hzero : G p = 0 := by simp [G,bump,gp]
  have pos (x : X) (hne : x ≠ p) : 0 < G x :=
    add_pos_of_nonneg_of_pos (nn x) (lt_min (by norm_num) (dist_pos.mpr hne))
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty : (univ : Set X).Nonempty)
    hG.continuousOn
  have lemax (x : X) : G x ≤ G z := hz (mem_univ x)
  obtain ⟨q,hq⟩ := exists_ne p
  have hpos : 0 < G z := (pos q hq).trans_le (lemax q)
  let f : C(X,unitInterval) :=
    ⟨fun x => ⟨G x/G z,div_nonneg (hnn x) hpos.le,(div_le_one hpos).mpr (lemax x)⟩,
      (hG.div_const _).subtype_mk _⟩
  have f0 : f p=0 := Subtype.ext (by change G p/G z=0; rw [hzero,zero_div])
  have f1 : f z=1 := Subtype.ext (by change G z/G z=1; exact div_self hpos.ne')
  refine ⟨f,?_,?_,1/(2*G z),by positivity,?_⟩
  · intro t
    exact intermediate_value_univ p z f.continuous (show t ∈ Icc (f p) (f z) by
      rw [f0,f1]; exact ⟨unitInterval.nonneg t,unitInterval.le_one t⟩)
  · intro x
    refine ⟨?_,fun e => e ▸ f0⟩
    intro h
    by_contra ne
    have v := congrArg Subtype.val h
    change G x/G z=0 at v
    exact (div_pos (pos x ne) hpos).ne' v
  · intro x y hxy
    apply near x y
    change dist (G x/G z) (G y/G z) < 1/(2*G z) at hxy
    rw [Real.dist_eq,←sub_div,abs_div,abs_of_pos hpos] at hxy
    have hsmall : |G x-G y| < 1/2 := by
      have h' := (div_lt_iff₀ hpos).mp hxy
      have eqn : 1/(2*G z)*G z = 1/2 := by field_simp
      rwa [eqn] at h'
    obtain ⟨lo,hi⟩ := abs_lt.mp hsmall
    dsimp only [G] at lo hi
    exact abs_lt.mpr ⟨by linarith [bnn x,bsmall y,bsmall x,bnn y],
      by linarith [bnn x,bsmall y,bsmall x,bnn y]⟩

end OMA.S_mo_495605
end

/- Source module PointedMap -/
section
open Set Topology
namespace OMA.S_mo_495605

theorem pointed_epsilon_map {P : Type} [MetricSpace P] [CompactSpace P]
    [ConnectedSpace P] [Nontrivial P] (chain : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (U : Fin n → Set P),
      (⋃ i, U i) = univ ∧ (∀ i, IsOpen (U i) ∧ ∀ x ∈ U i, ∀ y ∈ U i, dist x y < ε) ∧
      ∀ i j, (U i ∩ U j).Nonempty ↔ i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1)
    (hi : ∀ A B : Set P, IsCompact A → IsCompact B → IsConnected A → IsConnected B →
      (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A)
    (p : P) {ε : ℝ} (he : 0<ε) :
    ∃ f : C(P,unitInterval), Function.Surjective f ∧ f p=0 ∧ (∀ x, f x=0 ↔ x=p) ∧
      (∀ t : unitInterval, Metric.diam (f ⁻¹' {t}) < ε) ∧
      ∃ δ : ℝ, 0<δ ∧ ∀ x y, dist (f x) (f y)<δ → dist x y<ε := by
  obtain ⟨C,mesh,_⟩ := pointed_open_chain_refines_cover chain hi p
    (fun _ : Unit => (univ : Set P)) (fun _ => isOpen_univ)
    (fun x _ => mem_iUnion.mpr ⟨(),mem_univ x⟩) (show 0<ε/6 by positivity)
  have hasInc (i j : Fin (C.last+1)) (a : i.val ≤ j.val+1) (b : j.val ≤ i.val+1) :=
    (C.incidences i j).mpr ⟨a,b⟩
  have sep (i j : Fin (C.last+1)) (s : i.val+1<j.val) : Disjoint (C.link i) (C.link j) :=
    disjoint_left.mpr fun _ a b => s.not_ge ((C.incidences i j).mp ⟨_,a,b⟩).2
  obtain ⟨g,gp,nn,near⟩ := pointed_chain_coordinate C.link p C.cover C.isOpen mesh C.mark hasInc sep
  obtain ⟨f,fs,zero,δ,hd,control⟩ := normalize_pointed_coordinate p g gp nn near
  refine ⟨f,fs,(zero p).mpr rfl,zero,?_,δ,hd,fun x y h => (control x y h).trans (by linarith)⟩
  intro t
  apply lt_of_le_of_lt (Metric.diam_le_of_forall_dist_le (show 0 ≤ 3*(ε/6) by positivity) ?_)
    (show 3*(ε/6)<ε by linarith)
  intro x hx y hy
  change f x=t at hx
  change f y=t at hy
  exact (control x y (by simpa [hx,hy] using hd)).le

end OMA.S_mo_495605
end

/- Source module IntervalSamples -/
section
open Set Topology
namespace OMA.S_mo_495605

theorem continuous_interval_samples (v : unitInterval → unitInterval) (J : Finset unitInterval)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ b : C(unitInterval,unitInterval), (∀ t ∈ J, b t = v t) ∧
      ∀ t a : unitInterval, ∀ η : ℝ, (∀ s, dist t s<δ → dist (v s) a ≤ η) → dist (b t) a ≤ η := by
  classical
  let U (t : unitInterval) := Metric.ball t δ \ ((J.erase t : Finset unitInterval) : Set unitInterval)
  have op (t) : IsOpen (U t) := Metric.isOpen_ball.sdiff (J.erase t).isClosed
  have covers : (univ : Set unitInterval) ⊆ ⋃ t, U t := by
    intro t _
    exact mem_iUnion.mpr ⟨t,Metric.mem_ball_self hd,Finset.notMem_erase _ _⟩
  obtain ⟨T,cov⟩ := isCompact_univ.elim_finite_subcover U op covers
  have cov' : (univ : Set unitInterval) ⊆ ⋃ i : T, U i.val := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (cov hx)
    obtain ⟨hT,hu⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i,hT⟩,hu⟩
  obtain ⟨f,hf⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ (fun i : T => U i.val)
    (fun i => op _) cov'
  have total (t : unitInterval) : ∑ i, f i t = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using f.sum_eq_one (mem_univ t)
  have memU {t : unitInterval} {i : T} (hne : f i t ≠ 0) : t ∈ U i.val :=
    hf i (subset_closure (show t ∈ Function.support (f i) from hne))
  let B (t : unitInterval) : ℝ := ∑ i, f i t * (v i.val : ℝ)
  have lims (t : unitInterval) {l u : ℝ}
      (bound : ∀ i : T, f i t ≠ 0 → l ≤ (v i.val : ℝ) ∧ (v i.val : ℝ) ≤ u) :
      l ≤ B t ∧ B t ≤ u := by
    constructor
    · calc
        l = (∑ i, f i t) * l := by rw [total,one_mul]
        _ = _ := Finset.sum_mul _ _ _
        _ ≤ B t := by
          apply Finset.sum_le_sum
          intro i _
          by_cases h : f i t=0
          · simp [h]
          exact mul_le_mul_of_nonneg_left (bound i h).1 (f.nonneg i t)
    · calc
        B t ≤ ∑ i, f i t * u := by
          apply Finset.sum_le_sum
          intro i _
          by_cases h : f i t=0
          · simp [h]
          exact mul_le_mul_of_nonneg_left (bound i h).2 (f.nonneg i t)
        _ = (∑ i, f i t) * u := (Finset.sum_mul _ _ _).symm
        _ = _ := by rw [total,one_mul]
  have cont : Continuous B := by dsimp [B]; fun_prop
  let b : C(unitInterval,unitInterval) := ⟨fun t => ⟨B t,lims t fun i _ => (v i.val).property⟩,
    cont.subtype_mk _⟩
  refine ⟨b,?_,?_⟩
  · intro t ht
    apply Subtype.ext
    have equal (i : T) (h : f i t ≠ 0) : i.val=t := by
      by_contra ne
      exact (memU h).2 (Finset.mem_erase.mpr ⟨Ne.symm ne,ht⟩)
    exact le_antisymm (lims t (l := (v t : ℝ)) (u := (v t : ℝ))
      (fun i h => by rw [equal i h]; exact ⟨le_rfl,le_rfl⟩)).2
      (lims t (l := (v t : ℝ)) (u := (v t : ℝ))
      (fun i h => by rw [equal i h]; exact ⟨le_rfl,le_rfl⟩)).1
  · intro t a η H
    have h := lims t (l := (a : ℝ)-η) (u := (a : ℝ)+η) (by
      intro i hi
      have hdist := H i.val (memU hi).1
      change dist (v i.val : ℝ) (a : ℝ) ≤ η at hdist
      obtain ⟨A,B⟩ := abs_le.mp (Real.dist_eq _ _ ▸ hdist)
      exact ⟨by linarith,by linarith⟩)
    change dist (B t) (a : ℝ) ≤ η
    rw [Real.dist_eq]
    exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩

end OMA.S_mo_495605
end

/- Source module PointedFactor -/
section
open Set Topology
namespace OMA.S_mo_495605

theorem factor_through_pointed_coordinate {P : Type*} [TopologicalSpace P]
    (a f : C(P,unitInterval)) (p q : P) (hp : a p=0) (hq : a q=1)
    (fs : Function.Surjective f) (fz : ∀ x, f x=0 ↔ x=p)
    {δ η : ℝ} (hd : 0<δ) (osc : ∀ x y, dist (f x) (f y)<δ → dist (a x) (a y) ≤ η) :
    ∃ b : C(unitInterval,unitInterval), b 0=0 ∧ b (f q)=1 ∧ Function.Surjective b ∧
      ∀ x t, dist (f x) t < δ/2 → dist (b t) (a x) ≤ η := by
  classical
  let pick (t : unitInterval) : P := if t=f q then q else (fs t).choose
  have section' (t : unitInterval) : f (pick t)=t := by
    dsimp only [pick]
    split_ifs with h
    · exact h.symm
    · exact (fs t).choose_spec
  have pzero : pick 0=p := (fz _).mp (section' 0)
  have qone : pick (f q)=q := by simp [pick]
  let J : Finset unitInterval := {0,f q}
  obtain ⟨b,marked,close⟩ := continuous_interval_samples (fun t => a (pick t)) J
    (show 0<δ/2 by positivity)
  have bzero : b 0=0 := (marked 0 (by simp [J])).trans (pzero ▸ hp)
  have bone : b (f q)=1 := (marked (f q) (by simp [J])).trans ((congrArg a qone).trans hq)
  refine ⟨b,bzero,bone,?_,?_⟩
  · intro t
    exact intermediate_value_univ 0 (f q) b.continuous (show t ∈ Icc (b 0) (b (f q)) by
      rw [bzero,bone]; exact ⟨unitInterval.nonneg _,unitInterval.le_one _⟩)
  · intro x t h
    apply close
    intro s hs
    apply osc
    rw [section',dist_comm]
    exact (dist_triangle (f x) t s).trans_lt (by linarith)

theorem pointed_approximate_factorization {P : Type} [MetricSpace P] [CompactSpace P]
    [ConnectedSpace P] [Nontrivial P]
    (chain : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (U : Fin n → Set P),
      (⋃ i, U i) = univ ∧ (∀ i, IsOpen (U i) ∧ ∀ x ∈ U i, ∀ y ∈ U i, dist x y < ε) ∧
      ∀ i j, (U i ∩ U j).Nonempty ↔ i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1)
    (hi : ∀ A B : Set P, IsCompact A → IsCompact B → IsConnected A → IsConnected B →
      (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A) (p : P) (a : C(P,unitInterval))
    (az : a p=0) (onto : Function.Surjective a) {ε θ : ℝ} (he : 0<ε) (hθ : 0<θ) :
    ∃ (f : C(P,unitInterval)) (b : C(unitInterval,unitInterval)) (δ : ℝ),
      Function.Surjective f ∧ (∀ x, f x=0 ↔ x=p) ∧ Function.Surjective b ∧ b 0=0 ∧
      (∀ t : unitInterval, Metric.diam (f ⁻¹' {t}) < θ) ∧
      (∀ x, dist (b (f x)) (a x)<ε) ∧ 0<δ ∧
      (∀ x y, dist (f x) (f y)<δ → dist x y<θ) ∧
      (∀ x t, dist (f x) t<δ → dist (b t) (a x)<ε) := by
  obtain ⟨τ,hτ,modulus⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous a.continuous)
    (ε/2) (by positivity)
  obtain ⟨f,fs,_,fz,diam,δ,hd,near⟩ := pointed_epsilon_map chain hi p (lt_min hθ hτ)
  obtain ⟨q,hq⟩ := onto 1
  have osc (x y : P) (h : dist (f x) (f y)<δ) : dist (a x) (a y) ≤ ε/2 :=
    (modulus ((near x y h).trans_le (min_le_right _ _))).le
  obtain ⟨b,b0,_,bs,control⟩ := factor_through_pointed_coordinate a f p q az hq fs fz hd osc
  have hδ : 0<δ/2 := by positivity
  refine ⟨f,b,δ/2,fs,fz,bs,b0,fun t => (diam t).trans_le (min_le_left _ _),?_,hδ,?_,?_⟩
  · intro x
    exact (control x (f x) (by simpa only [dist_self] using hδ)).trans_lt (half_lt_self he)
  · intro x y h
    exact (near x y (h.trans (half_lt_self hd))).trans_le (min_le_left _ _)
  · intro x t h
    exact (control x t h).trans_lt (half_lt_self he)

end OMA.S_mo_495605
end

/- Source module FineCrooked -/
section
open Set Topology Metric
namespace OMA.S_mo_495605
open CrookedLimits

theorem fine_approximate_factors_crooked {X : Type*} [MetricSpace X] [CompactSpace X]
    (hi : ∀ A B : Set X, IsCompact A → IsCompact B → IsConnected A → IsConnected B →
      (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A)
    (f : C(X,Interval)) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ (q : X → Interval) (g : Interval → Interval), Function.Surjective q →
      (∃ η > 0, ∀ x y, dist (q x) (q y) < η → dist x y < δ) →
      (∀ x, dist (g (q x)) (f x) < ε/16) → EpsilonCrooked g ε := by
  apply scalar_approximate_factor_crooked _ f
    (CompactSpace.uniformContinuous_of_continuous f.continuous) he
  intro ρ hρ
  obtain ⟨δ,hd,hh⟩ := fine_path_nesting hi ρ hρ
  exact ⟨δ,hd,fun {_} => hh _⟩

theorem pointed_crooked_approximate_factorization {P : Type} [MetricSpace P] [CompactSpace P]
    [ConnectedSpace P] [Nontrivial P]
    (chain : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (U : Fin n → Set P),
      (⋃ i, U i) = univ ∧ (∀ i, IsOpen (U i) ∧ ∀ x ∈ U i, ∀ y ∈ U i, dist x y < ε) ∧
      ∀ i j, (U i ∩ U j).Nonempty ↔ i.val ≤ j.val+1 ∧ j.val ≤ i.val+1)
    (hi : ∀ A B : Set P, IsCompact A → IsCompact B → IsConnected A → IsConnected B →
      (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A) (p : P) (a : C(P,Interval))
    (az : a p=0) (onto : Function.Surjective a) {ε θ κ : ℝ} (he : 0<ε) (ht : 0<θ) (hk : 0<κ) :
    ∃ (q : C(P,Interval)) (g : C(Interval,Interval)) (η : ℝ), Function.Surjective q ∧
      (∀ x, q x = 0 ↔ x = p) ∧ Function.Surjective g ∧ g 0=0 ∧ EpsilonCrooked g κ ∧
      (∀ x, dist (g (q x)) (a x) < ε) ∧ 0 < η ∧
      ∀ x y, dist (q x) (q y) < η → dist x y < θ := by
  obtain ⟨δ,hd,transfer⟩ := fine_approximate_factors_crooked hi a hk
  obtain ⟨q,g,η,sq,hq,sg,g0,_,err,hη,small,_⟩ := pointed_approximate_factorization
    chain hi p a az onto (lt_min he (by positivity : 0<κ/16)) (lt_min ht hd)
  refine ⟨q,g,η,sq,hq,sg,g0,?_,fun x => (err x).trans_le (min_le_left _ _),hη,
    fun x y h => (small x y h).trans_le (min_le_left _ _)⟩
  exact transfer q g sq ⟨η,hη,fun x y h => (small x y h).trans_le (min_le_right _ _)⟩
    (fun x => (err x).trans_le (min_le_right _ _))

end OMA.S_mo_495605
end

/- Source module IntervalCriterion -/
section
open Set Topology
namespace OMA.S_mo_495605
open CrookedLimits

def PointedIntervalFactorization : Prop :=
  ∀ s : C(Interval,Interval), Function.Surjective s → s 0 = 0 → ∀ ε > 0,
    ∃ κ > 0, ∀ t : C(Interval,Interval), Function.Surjective t → t 0=0 → EpsilonCrooked t κ →
      ∃ h : C(Interval,Interval), Function.Surjective h ∧ h 0=0 ∧
        ∀ z, dist (t z) (s (h z)) < ε

private def CrookedCoordinates {X : Type} [MetricSpace X] (p : X) : Prop :=
  ∀ a : C(X,Interval), a p=0 → Function.Surjective a → ∀ ε θ κ : ℝ, 0<ε → 0<θ → 0<κ →
    ∃ (q : C(X,Interval)) (g : C(Interval,Interval)) (η : ℝ), Function.Surjective q ∧
      (∀ x, q x=0 ↔ x=p) ∧ Function.Surjective g ∧ g 0=0 ∧ EpsilonCrooked g κ ∧
      (∀ x, dist (g (q x)) (a x)<ε) ∧ 0<η ∧ ∀ x y, dist (q x) (q y)<η → dist x y<θ

private theorem chart_extension_left {X Y : Type} [MetricSpace X] [MetricSpace Y] {p : X} {q : Y}
    (factor : PointedIntervalFactorization) (cx : CrookedCoordinates p) (cy : CrookedCoordinates q)
    (A : MatchedCharts Interval p q) {ε θ : ℝ} (he : 0 < ε) (ht : 0 < θ) :
    ∃ (B : MatchedCharts Interval p q) (s : C(Interval,Interval)) (ρ : ℝ), 0 < ρ ∧
      (∀ x, dist (A.a x) (s (B.a x)) ≤ ε) ∧ (∀ y, dist (A.b y) (s (B.b y)) ≤ ε) ∧
      ∀ x z, dist (B.a x) (B.a z) < ρ → dist x z ≤ θ := by
  obtain ⟨a,s,ρ,ontoA,a0,ontoS,s0,_,erras,hρ,fine⟩ :=
    cx A.a A.zeroA A.ontoA (ε/2) θ 1 (half_pos he) ht zero_lt_one
  obtain ⟨κ,hκ,divides⟩ := factor s ontoS s0 (ε/2) (half_pos he)
  obtain ⟨v,t,_,ontoV,v0,ontoT,t0,crook,errbt,_,_⟩ :=
    cy A.b A.zeroB A.ontoB (ε/2) 1 κ (half_pos he) zero_lt_one hκ
  obtain ⟨h,ontoH,h0,errt⟩ := divides t ontoT t0 crook
  let B : MatchedCharts Interval p q := ⟨a,h.comp v,ontoA,ontoH.comp ontoV,
    (a0 p).2 rfl,by change h (v q) = 0; rw [(v0 q).2 rfl,h0]⟩
  refine ⟨B,s,ρ,hρ,fun x => ?_,fun y => ?_,fun x z hx => (fine x z hx).le⟩
  · rw [dist_comm]
    exact (erras x).le.trans (half_le_self he.le)
  · change dist (A.b y) (s (h (v y))) ≤ ε
    have t₁ := dist_triangle (A.b y) (t (v y)) (s (h (v y)))
    have t₂ := errbt y
    have t₃ := errt (v y)
    rw [dist_comm (A.b y) (t (v y))] at t₁
    linarith

private def flipCharts {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p : X} {q : Y}
    (A : MatchedCharts Interval p q) : MatchedCharts Interval q p :=
  ⟨A.b,A.a,A.ontoB,A.ontoA,A.zeroB,A.zeroA⟩

theorem homogeneity_of_pointed_interval_factorization {P : Type} [MetricSpace P] [CompactSpace P]
    [ConnectedSpace P] [Nontrivial P]
    (factor : PointedIntervalFactorization)
    (chain : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (U : Fin n → Set P), (⋃ i, U i) = univ ∧
      (∀ i, IsOpen (U i) ∧ ∀ x ∈ U i, ∀ y ∈ U i, dist x y < ε) ∧
      ∀ i j, (U i ∩ U j).Nonempty ↔ i.val ≤ j.val+1 ∧ j.val ≤ i.val+1)
    (hi : ∀ A B : Set P, IsCompact A → IsCompact B → IsConnected A → IsConnected B →
      (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A)
    (p q : P) : ∃ h : P ≃ₜ P, h p = q := by
  have cp (x : P) : CrookedCoordinates x := fun a az surj _ _ _ he ht hk =>
    pointed_crooked_approximate_factorization chain hi x a az surj he ht hk
  obtain ⟨a,sa,az,_⟩ := pointed_epsilon_map chain hi p (show (0:ℝ)<1 by norm_num)
  obtain ⟨b,sb,bz,_⟩ := pointed_epsilon_map chain hi q (show (0:ℝ)<1 by norm_num)
  apply homeomorph_of_chart_extensions p q (⟨a,b,sa,sb,az,bz⟩ : MatchedCharts Interval p q)
  intro A left ε θ he ht
  cases left with
  | true => exact chart_extension_left factor (cp p) (cp q) A he ht
  | false =>
    obtain ⟨B,s,ρ,hρ,h₁,h₂,hfine⟩ := chart_extension_left factor (cp q) (cp p) (flipCharts A) he ht
    exact ⟨flipCharts B,s,ρ,hρ,h₂,h₁,hfine⟩

end OMA.S_mo_495605
end

/- Source module LocalizedContacts -/
section
open Set Topology
namespace OMA.S_mo_495605

private theorem not_preconnected_two_closed_sides {X : Type*} [TopologicalSpace X]
    {S A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hd : Disjoint A B)
    (hcover : S ⊆ A ∪ B) {x y : X} (hx : x ∈ S) (hxa : x ∈ A)
    (hy : y ∈ S) (hyb : y ∈ B) : ¬ IsPreconnected S := by
  intro h
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp h A B hA hB hcover
      (by rw [hd.inter_eq,inter_empty]) with h | h
  · exact disjoint_left.mp hd (h hy) hyb
  · exact disjoint_left.mp hd hxa (h hx)

theorem localized_disconnected_contacts {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {L F D V : Set X}
    (hLc : IsCompact L) (hL : IsPreconnected L) (hF : IsClosed F) (hD : IsClosed D)
    (hcover : L ⊆ F ∪ D) (hV : IsOpen V) (hVD : Disjoint V D)
    {a b : X} (haL : a ∈ L) (hbL : b ∈ L) (ha : a ∈ D) (hb : b ∈ D)
    (hab : b ∉ connectedComponentIn Vᶜ a) :
    ∃ K : Set X, IsCompact K ∧ IsConnected K ∧ K ⊆ L ∩ F ∧
      (K ∩ V).Nonempty ∧ ¬ IsPreconnected (K ∩ D) := by
  classical
  let E := Vᶜ
  have hE : IsClosed E := hV.isClosed_compl
  let : CompactSpace E := isCompact_iff_compactSpace.mp hE.isCompact
  have hDE : D ⊆ E := fun _ hz hv => disjoint_left.mp hVD hv hz
  let p : E := ⟨a,hDE ha⟩
  let q : E := ⟨b,hDE hb⟩
  have hdiff : q ∉ connectedComponent p := by
    intro h
    apply hab
    rw [connectedComponentIn_eq_image (hDE ha)]
    exact ⟨q,h,rfl⟩
  rw [connectedComponent_eq_iInter_isClopen] at hdiff
  obtain ⟨s,hs⟩ := not_forall.mp (fun h => hdiff (mem_iInter.mpr h))
  let A := Subtype.val '' s.val
  let B := Subtype.val '' s.valᶜ
  have hA : IsClosed A := (s.property.1.1.isCompact.image continuous_subtype_val).isClosed
  have hB : IsClosed B := (s.property.1.compl.1.isCompact.image continuous_subtype_val).isClosed
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
    exact hw ((Subtype.ext he : w = z).symm ▸ hz)
  have hEcover : E ⊆ A ∪ B := by
    intro x hx
    let z : E := ⟨x,hx⟩
    by_cases h : z ∈ s.val
    · exact Or.inl ⟨z,h,rfl⟩
    · exact Or.inr ⟨z,h,rfl⟩
  have haA : a ∈ A := ⟨p,s.property.2,rfl⟩
  have hbB : b ∈ B := ⟨q,hs,rfl⟩
  let T := L ∩ F
  have hT : IsCompact T := hLc.inter_right hF
  have hcov : L ⊆ T ∪ ((A ∩ D) ∪ (B ∩ D)) := by
    intro x hx
    rcases hcover hx with hf | hd'
    · exact Or.inl ⟨hx,hf⟩
    · rcases hEcover (hDE hd') with h | h
      · exact Or.inr (Or.inl ⟨h,hd'⟩)
      · exact Or.inr (Or.inr ⟨h,hd'⟩)
  obtain ⟨u,hu,v,hv,huT,hvK⟩ := compact_bridge_of_closed_cover hL hT (hA.inter hD)
    (hB.inter hD) (hd.mono inter_subset_left inter_subset_left) hcov
    ⟨a,haL,haA,ha⟩ ⟨b,hbL,hbB,hb⟩
  let K := connectedComponentIn T u
  have hKc : IsClosed K := by
    dsimp only [K]
    rw [connectedComponentIn_eq_image huT]
    exact hT.isClosed.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp
      isClosed_connectedComponent
  have hK : IsConnected K := isConnected_connectedComponentIn_iff.mpr huT
  have huK : u ∈ K := mem_connectedComponentIn huT
  refine ⟨K,hKc.isCompact,hK,connectedComponentIn_subset _ _,?_,?_⟩
  · by_contra h
    have hKE : K ⊆ E := fun x hx hv => h ⟨x,hx,hv⟩
    exact not_preconnected_two_closed_sides hA hB hd (hKE.trans hEcover)
      huK hu.1 hvK hv.1 hK.2
  · exact not_preconnected_two_closed_sides hA hB hd (inter_subset_right.trans (hDE.trans hEcover))
      ⟨huK,hu.2⟩ hu.1 ⟨hvK,hv.2⟩ hv.1

end OMA.S_mo_495605
end

/- Source module ComposantContacts -/
section
open Set Topology
namespace OMA.S_mo_495605

private theorem membership_symmetric {P : Type*} [TopologicalSpace P] {p q : P}
    (h : p ∈ composantOf q) : q ∈ composantOf p := by
  obtain ⟨L,h₁,h₂,h₃,a,b⟩ := h
  exact ⟨L,h₁,h₂,h₃,b,a⟩

theorem contact_witness_in_each_composant {P : Type} [MetricSpace P] [CompactSpace P]
    [ConnectedSpace P] [Nontrivial P]
    (hcomp : ∀ A B : Set P, IsCompact A → IsCompact B → IsConnected A → IsConnected B →
      (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A)
    {V D F : Set P} (hV : IsOpen V) (hVne : V.Nonempty) (hVD : Disjoint V D)
    (hD : IsClosed D) (hDne : (interior D).Nonempty) (hF : IsClosed F) (hcov : F ∪ D = univ)
    (p : P) : ∃ K : Set P, IsCompact K ∧ IsConnected K ∧ K ⊆ composantOf p ∩ F ∧
      (K ∩ V).Nonempty ∧ ¬ IsPreconnected (K ∩ D) := by
  have bump (F : Set P) (x : P) (hc : IsClosed F) (hp : F ≠ univ) (hx : x ∈ F) :=
    boundary_bumping hc hp hx
  have hdense := composant_dense_of_boundary bump p
  obtain ⟨a,haP,haI⟩ := hdense.exists_mem_open isOpen_interior hDne
  have ha := interior_subset haI
  let T := closure (connectedComponentIn Vᶜ a)
  have hTE : T ⊆ Vᶜ := closure_minimal (connectedComponentIn_subset _ _) hV.isClosed_compl
  have hTproper : T ≠ univ := by
    obtain ⟨v,hv⟩ := hVne
    intro h
    exact hTE (h ▸ mem_univ v) hv
  have haE : a ∈ Vᶜ := fun h => disjoint_left.mp hVD h ha
  have hTcon : IsConnected T := (isConnected_connectedComponentIn_iff.mpr haE).closure
  have hTnd := proper_nowhereDense_of_comparable bump hcomp T isClosed_closure.isCompact hTcon hTproper
  have hne : (interior D ∩ Tᶜ).Nonempty := by
    by_contra hn
    have hiT : interior D ⊆ T := fun x hx => by
      by_contra h
      exact hn ⟨x,hx,h⟩
    obtain ⟨x,hx⟩ := hDne
    have hxT := interior_maximal hiT isOpen_interior hx
    exact Set.notMem_empty x ((isClosed_closure.isNowhereDense_iff.mp hTnd) ▸ hxT)
  obtain ⟨b,hbP,hbI,hbT⟩ := hdense.exists_mem_open (isOpen_interior.inter isClosed_closure.isOpen_compl) hne
  have hb := interior_subset hbI
  obtain ⟨L,hLc,hL,hLpr,haL,hbL⟩ :=
    composant_trans_of_comparable hcomp (membership_symmetric haP) hbP
  have hLP : L ⊆ composantOf p := fun x hx =>
    composant_trans_of_comparable hcomp haP ⟨L,hLc,hL,hLpr,haL,hx⟩
  obtain ⟨K,hKc,hK,hKLF,hKV,hKD⟩ := localized_disconnected_contacts hLc hL.2 hF hD
    (hcov.symm ▸ subset_univ L) hV hVD haL hbL ha hb (fun h => hbT (subset_closure h))
  exact ⟨K,hKc,hK,fun x hx => ⟨hLP (hKLF hx).1,(hKLF hx).2⟩,hKV,hKD⟩

end OMA.S_mo_495605
end

/- Source module PlanarLocalization -/
section
namespace OMA.S_mo_495605
open Set Topology TopologicalSpace Metric

def componentShadow {P : Type*} [TopologicalSpace P] (F T : Set P) : Set P :=
  {x | ∃ y ∈ T, x ∈ connectedComponentIn F y}

theorem isClosed_componentShadow {P : Type*} [TopologicalSpace P] [CompactSpace P]
    [T2Space P] {F T : Set P} (hF : IsClosed F) (hT : IsClosed T) :
    IsClosed (componentShadow F T) := by
  let : CompactSpace F := isCompact_iff_compactSpace.mp hF.isCompact
  let D : Set F := Subtype.val ⁻¹' T
  let π : F → ConnectedComponents F := ConnectedComponents.mk
  have hd : IsCompact D := (hT.preimage continuous_subtype_val).isCompact
  have hS : IsClosed (π ⁻¹' (π '' D)) :=
    (hd.image ConnectedComponents.continuous_coe).isClosed.preimage ConnectedComponents.continuous_coe
  have he : componentShadow F T = Subtype.val '' (π ⁻¹' (π '' D)) := by
    ext x
    constructor
    · rintro ⟨y, hyT, hxy⟩
      have hyF := connectedComponentIn_nonempty_iff.mp ⟨x, hxy⟩
      rw [connectedComponentIn_eq_image hyF] at hxy
      obtain ⟨z, hz, rfl⟩ := hxy
      exact ⟨z, ⟨⟨y, hyF⟩, hyT, (ConnectedComponents.coe_eq_coe'.mpr hz).symm⟩, rfl⟩
    · rintro ⟨z, ⟨w, hw, he⟩, rfl⟩
      refine ⟨w, hw, ?_⟩
      rw [connectedComponentIn_eq_image w.property]
      exact ⟨z, ConnectedComponents.coe_eq_coe'.mp he.symm, rfl⟩
  rw [he]
  exact hF.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp hS

noncomputable def radiusAt (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)

noncomputable def exteriorRegion {P : Type} [MetricSpace P] (f : PlanarEmbeddings P)
    (c : Plane) (r : ℝ) (k : ℕ) : Set Plane :=
  connectedComponentIn (range f.val ∪ closedBall c r)ᶜ (denseSeq Plane k)

noncomputable def ballShadow {P : Type} [MetricSpace P] (f : PlanarEmbeddings P)
    (c : Plane) (r : ℝ) (k : ℕ) : Set P :=
  componentShadow (f.val ⁻¹' (ball c r)ᶜ) (f.val ⁻¹' frontier (exteriorRegion f c r k))

theorem isClosed_ballShadow {P : Type} [MetricSpace P] [CompactSpace P] (f : PlanarEmbeddings P)
    (c : Plane) (r : ℝ) (k : ℕ) : IsClosed (ballShadow f c r k) :=
  isClosed_componentShadow (isOpen_ball.isClosed_compl.preimage f.val.continuous)
    (isClosed_frontier.preimage f.val.continuous)

private theorem access_frontier_of_hole {P : Type} [MetricSpace P] [CompactSpace P]
    (f : PlanarEmbeddings P) (c : Plane) (r : ℝ) (q : P)
    (γ : C(ArcTime, Plane)) (hzero : γ arcStart = f.val q)
    (haway : ∀ t : ArcTime, 0 < t.val → γ t ∉ range f.val)
    (hclear : ∀ t, γ t ∉ closedBall c r) :
    ∃ k, f.val q ∈ frontier (exteriorRegion f c r k) := by
  let Ω := (range f.val ∪ closedBall c r)ᶜ
  have hΩ : IsOpen Ω :=
    ((isCompact_range f.val.continuous).isClosed.union isClosed_closedBall).isOpen_compl
  let T := Ioi arcStart
  let L := γ '' T
  let t1 : ArcTime := ⟨1, zero_le_one, le_rfl⟩
  have ht1 : t1 ∈ T := (zero_lt_one : (0:ℝ) < 1)
  have hL : IsPreconnected L := isPreconnected_Ioi.image γ γ.continuous.continuousOn
  have hLΩ : L ⊆ Ω := by
    rintro w ⟨t, ht, rfl⟩
    exact not_or.mpr ⟨haway t ht, hclear t⟩
  have h1 : γ t1 ∈ L := mem_image_of_mem _ ht1
  have hin := hL.subset_connectedComponentIn h1 hLΩ
  have ho : IsOpen (connectedComponentIn Ω (γ t1)) := hΩ.connectedComponentIn
  obtain ⟨k, hk⟩ := (denseRange_denseSeq Plane).exists_mem_open ho ⟨_, hin h1⟩
  have he : connectedComponentIn Ω (γ t1) = exteriorRegion f c r k := connectedComponentIn_eq hk
  refine ⟨k, ?_⟩
  have hstart : arcStart ∈ closure T := by
    rw [show T = Ioi arcStart from rfl, closure_Ioi' ⟨t1, ht1⟩]
    exact (show arcStart ≤ arcStart from le_rfl)
  have hq : f.val q ∈ closure L := hzero ▸ mem_closure_image γ.continuous.continuousAt hstart
  refine ⟨closure_mono (he ▸ hin) hq, ?_⟩
  intro h
  have hb := connectedComponentIn_subset (range f.val ∪ closedBall c r)ᶜ (denseSeq Plane k)
    (interior_subset h)
  exact hb (Or.inl ⟨q, rfl⟩)

theorem accessible_composants_subset_ballShadows {P : Type} [MetricSpace P]
    [CompactSpace P] [Nonempty P] (f : PlanarEmbeddings P) :
    {x | ∃ q ∈ composantOf x, AccessibleFromOutside (range f.val) (f.val q)} ⊆
      ⋃ n : ℕ, ⋃ m : ℕ, ⋃ k : ℕ, ballShadow f (f.val (denseSeq P n)) (radiusAt m) k := by
  rintro x ⟨q, ⟨D, hDc, hDk, hDp, hxD, hqD⟩, _, γ, _, hzero, haway⟩
  let W := f.val '' D ∪ range γ
  have hW : IsClosed W :=
    ((hDc.image f.val.continuous).union (isCompact_range γ.continuous)).isClosed
  have ht : ∀ t : ArcTime, γ t ∈ range f.val → t = arcStart := by
    intro t ht
    apply Subtype.ext
    exact le_antisymm (le_of_not_gt (fun h => haway t h ht)) t.property.1
  obtain ⟨y, hy⟩ := (ne_univ_iff_exists_notMem D).mp hDp
  have hyW : f.val y ∉ W := by
    rintro (⟨z, hz, hyz⟩ | ⟨t, hty⟩)
    · exact hy (f.property.injective hyz ▸ hz)
    · have ht0 := ht t ⟨y, hty.symm⟩
      exact hy (f.property.injective (hzero.symm.trans (ht0 ▸ hty)) ▸ hqD)
  obtain ⟨n, hn⟩ := (denseRange_denseSeq P).exists_mem_open
    (hW.isOpen_compl.preimage f.val.continuous) ⟨y, hyW⟩
  let c := f.val (denseSeq P n)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hW.isOpen_compl.mem_nhds (show c ∈ Wᶜ from hn))
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  have hdis : ∀ z ∈ W, z ∉ closedBall c (radiusAt m) := by
    intro z hz hin
    exact hball (show z ∈ ball c ε from lt_of_le_of_lt hin hm) hz
  obtain ⟨k, hk⟩ := access_frontier_of_hole f c (radiusAt m) q γ hzero haway
    (fun t => hdis _ (Or.inr (mem_range_self t)))
  refine mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨k, q, hk, ?_⟩⟩⟩
  apply hDk.isPreconnected.subset_connectedComponentIn hqD _ hxD
  intro w hw hball'
  exact hdis _ (Or.inl ⟨w, hw, rfl⟩) (ball_subset_closedBall hball')

theorem accessible_composants_meagre_of_shadow_empty_interior {P : Type} [MetricSpace P]
    [CompactSpace P] [Nonempty P] (f : PlanarEmbeddings P)
    (h : ∀ n m k : ℕ, interior (ballShadow f (f.val (denseSeq P n)) (radiusAt m) k) = ∅) :
    IsMeagre {x | ∃ q ∈ composantOf x, AccessibleFromOutside (range f.val) (f.val q)} := by
  have hall (n m k : ℕ) : IsMeagre (ballShadow f (f.val (denseSeq P n)) (radiusAt m) k) :=
    ((isClosed_ballShadow f _ _ k).isNowhereDense_iff.mpr (h n m k)).isMeagre
  exact (isMeagre_iUnion fun n => isMeagre_iUnion fun m => isMeagre_iUnion (hall n m)).mono
    (accessible_composants_subset_ballShadows f)

end OMA.S_mo_495605
end

/- Source module RegionalSeparation -/
section
namespace OMA.S_mo_495605
open Set Topology Metric

theorem frontier_exclusion_of_separator {X : Type*} [TopologicalSpace X]
    {W G A B : Set X} (hG : IsPreconnected G) (hGW : G ⊆ W)
    (hA : IsPreconnected A) (hAW : A ⊆ W) (hB : IsPreconnected B) (hBW : B ⊆ W)
    {x y : X} (hx : x ∈ A) (hy : y ∈ B) (hsep : y ∉ connectedComponentIn W x) :
    Disjoint A (closure G) ∨ Disjoint B (closure G) := by
  by_contra! h
  rcases not_disjoint_iff_nonempty_inter.mp h.1 with ⟨p, hpA, hpG⟩
  rcases not_disjoint_iff_nonempty_inter.mp h.2 with ⟨q, hqB, hqG⟩
  let M := closure G ∩ W
  have hM : IsPreconnected M :=
    hG.subset_closure (fun _ hg => ⟨subset_closure hg, hGW hg⟩) inter_subset_left
  have hM' : IsPreconnected (A ∪ M) :=
    hA.union' ⟨p, hpA, hpG, hAW hpA⟩ hM
  have htotal : IsPreconnected ((A ∪ M) ∪ B) :=
    hM'.union' ⟨q, Or.inr ⟨hqG, hBW hqB⟩, hqB⟩ hB
  exact hsep (htotal.subset_connectedComponentIn (Or.inl (Or.inl hx))
    (union_subset (union_subset hAW inter_subset_right) hBW) (Or.inr hy))

theorem point_component_meets_of_mem_shadow {X : Type*} [TopologicalSpace X] {F T : Set X}
    {x : X} (h : x ∈ componentShadow F T) : (connectedComponentIn F x ∩ T).Nonempty := by
  obtain ⟨y, hyT, hxy⟩ := h
  have hyF := connectedComponentIn_nonempty_iff.mp ⟨x, hxy⟩
  exact ⟨y, connectedComponentIn_eq hxy ▸ mem_connectedComponentIn hyF, hyT⟩

theorem one_component_avoids_shadow {P : Type} [MetricSpace P] (f : PlanarEmbeddings P)
    (c : Plane) (r : ℝ) (k : ℕ) (W : Set Plane)
    (hGW : exteriorRegion f c r k ⊆ W)
    {x y : P} (hx : f.val x ∉ ball c r) (hy : f.val y ∉ ball c r)
    (hX : f.val '' connectedComponentIn (f.val ⁻¹' (ball c r)ᶜ) x ⊆ W)
    (hY : f.val '' connectedComponentIn (f.val ⁻¹' (ball c r)ᶜ) y ⊆ W)
    (hsep : f.val y ∉ connectedComponentIn W (f.val x)) :
    x ∉ ballShadow f c r k ∨ y ∉ ballShadow f c r k := by
  let F := f.val ⁻¹' (ball c r)ᶜ
  have hconn (p : P) : IsPreconnected (f.val '' connectedComponentIn F p) :=
    isPreconnected_connectedComponentIn.image _ f.val.continuous.continuousOn
  have halts {p : P} (h : Disjoint (f.val '' connectedComponentIn F p)
      (closure (exteriorRegion f c r k))) : p ∉ ballShadow f c r k := by
    intro hs
    obtain ⟨q, hqC, hqT⟩ := point_component_meets_of_mem_shadow hs
    exact Set.disjoint_left.mp h (mem_image_of_mem _ hqC) (frontier_subset_closure hqT)
  rcases frontier_exclusion_of_separator isPreconnected_connectedComponentIn hGW (hconn x) hX
    (hconn y) hY (mem_image_of_mem _ (mem_connectedComponentIn (show x ∈ F from hx)))
    (mem_image_of_mem _ (mem_connectedComponentIn (show y ∈ F from hy))) hsep with h | h
  · exact Or.inl (halts h)
  · exact Or.inr (halts h)

theorem nowhereDense_shadow_of_local_separators {P : Type} [MetricSpace P] [CompactSpace P]
    (f : PlanarEmbeddings P) (c : Plane) (r : ℝ) (k : ℕ)
    (hlocal : ∀ U : Set P, IsOpen U → U.Nonempty → U ⊆ f.val ⁻¹' (ball c r)ᶜ →
      ∃ x ∈ U, ∃ y ∈ U, ∃ W : Set Plane, exteriorRegion f c r k ⊆ W ∧
        f.val '' connectedComponentIn (f.val ⁻¹' (ball c r)ᶜ) x ⊆ W ∧
        f.val '' connectedComponentIn (f.val ⁻¹' (ball c r)ᶜ) y ⊆ W ∧
        f.val y ∉ connectedComponentIn W (f.val x)) :
    IsNowhereDense (ballShadow f c r k) := by
  apply (isClosed_ballShadow f c r k).isNowhereDense_iff.mpr
  apply not_nonempty_iff_eq_empty.mp
  intro hi
  have hsub : interior (ballShadow f c r k) ⊆ f.val ⁻¹' (ball c r)ᶜ := by
    intro z hz
    obtain ⟨w, _, hw⟩ := (show z ∈ componentShadow _ _ from interior_subset hz)
    exact connectedComponentIn_subset _ _ hw
  obtain ⟨x, hx, y, hy, W, hG, hX, hY, hsep⟩ := hlocal _ isOpen_interior hi hsub
  rcases one_component_avoids_shadow f c r k W hG (hsub hx) (hsub hy) hX hY hsep with h | h
  · exact h (interior_subset hx)
  · exact h (interior_subset hy)

end OMA.S_mo_495605
end

/- Source module SeparatedShadows -/
section
open Set Metric Topology

namespace OMA.S_mo_495605

noncomputable def truncatedImageComponent {P : Type} [MetricSpace P] (f : PlanarEmbeddings P)
    (c : Plane) (r : ℝ) (x : P) : Set Plane :=
  f.val '' connectedComponentIn (f.val ⁻¹' (ball c r)ᶜ) x

theorem nowhereDense_shadow_of_contact_witnesses {P : Type} [MetricSpace P] [CompactSpace P]
    (f : PlanarEmbeddings P) (c : Plane) (r : ℝ) (hr : 0 < r) (k : ℕ)
    (hfamily : ∀ U : Set P, IsOpen U → U.Nonempty → U ⊆ f.val ⁻¹' (ball c r)ᶜ →
      ∃ S : Set P, S ⊆ U ∧ ¬ S.Countable ∧
        S.Pairwise (fun x y => Disjoint (truncatedImageComponent f c r x)
          (truncatedImageComponent f c r y)) ∧
        ∀ x ∈ S, ∃ K : Set Plane, IsClosed K ∧ IsConnected K ∧
          K ⊆ truncatedImageComponent f c r x ∧ ¬ IsPreconnected (K ∩ closedBall c r)) :
    IsNowhereDense (ballShadow f c r k) := by
  apply nowhereDense_shadow_of_local_separators f c r k
  intro U hU hne hUF
  obtain ⟨S,hSU,hSc,hpair,hw⟩ := hfamily U hU hne hUF
  let E := ((ball c r)ᶜ : Set Plane)
  let : ConnectedSpace E := (closedExterior_topology c hr).1
  let : LocallyConnectedSpace E := (closedExterior_topology c hr).2
  let : Uncountable S := not_countable_iff.mp hSc
  let C (i : S) := truncatedImageComponent f c r i
  choose K hKc hKconn hKC hKcontact using fun i : S => hw i i.property
  have hCE (i : S) : C i ⊆ E := by
    rintro _ ⟨z,hz,rfl⟩
    exact connectedComponentIn_subset (f.val ⁻¹' (ball c r)ᶜ) (i : P) hz
  have hCconn (i : S) : IsPreconnected (C i) :=
    isPreconnected_connectedComponentIn.image _ f.val.continuous.continuousOn
  have hCmem (i : S) : f.val i ∈ C i :=
    mem_image_of_mem _ (mem_connectedComponentIn (hUF (hSU i.property)))
  have hCdis {i j : S} (h : i ≠ j) : Disjoint (C i) (C j) :=
    hpair i.property j.property (fun h' => h (Subtype.ext h'))
  let V (i : S) : Set E := Subtype.val ⁻¹' K i
  have hVclosed (i : S) : IsClosed (V i) := (hKc i).preimage continuous_subtype_val
  have hVconn (i : S) : IsConnected (V i) := by
    obtain ⟨z,hz⟩ := (hKconn i).nonempty
    refine ⟨⟨⟨z, hCE i (hKC i hz)⟩, hz⟩, IsInducing.subtypeVal.isPreconnected_image.mp ?_⟩
    change IsPreconnected (Subtype.val '' (Subtype.val ⁻¹' K i : Set E))
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr ((hKC i).trans (hCE i))]
    exact (hKconn i).isPreconnected
  have hVdis : Pairwise fun i j => Disjoint (V i) (V j) := by
    intro i j hij
    exact disjoint_left.mpr fun _ ha hb => disjoint_left.mp (hCdis hij) (hKC i ha) (hKC j hb)
  have hVsep (i : S) : ¬ IsPreconnected (V i)ᶜ :=
    closed_exterior_separation_of_disconnected_contacts hr (hKc i) (hKconn i).2
      ((hKC i).trans (hCE i)) (hKcontact i)
  obtain ⟨i,j,l,hij,hil,_,hsep⟩ := three_ordered_separators V hVclosed hVconn hVdis hVsep
  obtain ⟨u,hu⟩ := (hVconn j).nonempty
  obtain ⟨v,hv⟩ := (hVconn l).nonempty
  have hJK : Disjoint (C j) (K i) := (hCdis hij.symm).mono_right (hKC i)
  have hLK : Disjoint (C l) (K i) := (hCdis hil.symm).mono_right (hKC i)
  have hW (s : S) (hs : Disjoint (C s) (K i)) : C s ⊆ E \ K i :=
    fun _ hz => ⟨hCE s hz, disjoint_left.mp hs hz⟩
  refine ⟨j, hSU j.property, l, hSU l.property, E \ K i, ?_, hW j hJK, hW l hLK, ?_⟩
  · intro z hz
    have hzclear := connectedComponentIn_subset _ _ (show z ∈ connectedComponentIn _ _ from hz)
    have hzr : z ∉ range f.val := fun h => hzclear (Or.inl h)
    have hzb : z ∉ closedBall c r := fun h => hzclear (Or.inr h)
    refine ⟨fun h => hzb (ball_subset_closedBall h), ?_⟩
    intro h
    obtain ⟨w,_,rfl⟩ := hKC i h
    exact hzr ⟨w,rfl⟩
  · exact separatesPair_of_subcontinua (E := E) (K := K i) (hCconn j) (hCconn l)
      (hCE j) (hCE l) hJK hLK (hCmem j) (hCmem l) (hKC j hu) (hKC l hv)
      (hsep u hu v hv)

end OMA.S_mo_495605
end

/- Source module ContactFamily -/
section
open Set Topology Metric
namespace OMA.S_mo_495605

private theorem composant_eq_at {P : Type*} [TopologicalSpace P]
    (hcomp : ∀ A B : Set P, IsCompact A → IsCompact B → IsConnected A → IsConnected B →
      (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A)
    {x y : P} (h : y ∈ composantOf x) : composantOf x = composantOf y := by
  have h' : x ∈ composantOf y := by
    obtain ⟨K,hc,hk,hp,hx,hy⟩ := h
    exact ⟨K,hc,hk,hp,hy,hx⟩
  exact Subset.antisymm (fun _ hz => composant_trans_of_comparable hcomp h' hz)
    (fun _ hz => composant_trans_of_comparable hcomp h hz)

theorem planar_contact_family {P : Type} [MetricSpace P] [CompactSpace P]
    [ConnectedSpace P] [Nontrivial P]
    (hcomp : ∀ A B : Set P, IsCompact A → IsCompact B → IsConnected A → IsConnected B →
      (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A)
    (f : PlanarEmbeddings P) (c : Plane) (r : ℝ)
    (hhole : (f.val ⁻¹' ball c r).Nonempty)
    {V : Set P} (hV : IsOpen V) (hne : V.Nonempty) (hVD : Disjoint V (f.val ⁻¹' closedBall c r)) :
    ∃ S : Set P, S ⊆ V ∧ ¬S.Countable ∧
      S.Pairwise (fun x y => Disjoint (truncatedImageComponent f c r x) (truncatedImageComponent f c r y)) ∧
      ∀ x ∈ S, ∃ K : Set Plane, IsClosed K ∧ IsConnected K ∧ K ⊆ truncatedImageComponent f c r x ∧
        ¬ IsPreconnected (K ∩ closedBall c r) := by
  classical
  let D := f.val ⁻¹' closedBall c r
  let F := f.val ⁻¹' (ball c r)ᶜ
  have hD : IsClosed D := isClosed_closedBall.preimage f.val.continuous
  have hF : IsClosed F := isOpen_ball.isClosed_compl.preimage f.val.continuous
  have hDne : (interior D).Nonempty := hhole.mono <|
    interior_maximal (fun _ h => ball_subset_closedBall h) (isOpen_ball.preimage f.val.continuous)
  have hcov : F ∪ D = univ := eq_univ_of_forall fun x => by
    by_cases h : f.val x ∈ ball c r
    · exact Or.inr (ball_subset_closedBall h)
    · exact Or.inl h
  let J := range (composantOf (P := P))
  let : Uncountable J := not_countable_iff.mp (structure_of_composants hcomp).2.2
  choose p hp using fun j : J => j.property
  choose K hKc hK hKCF hKV hKD using fun j : J =>
    contact_witness_in_each_composant hcomp hV hne hVD hD hDne hF hcov (p j)
  choose x hxK hxV using fun j : J => hKV j
  have hxF (j : J) : x j ∈ F := (hKCF j (hxK j)).2
  have hcx (j : J) : composantOf (x j) = j.val := by
    rw [← hp j]
    exact (composant_eq_at hcomp (hKCF j (hxK j)).1).symm
  have hxinj : Function.Injective x := fun i j h => Subtype.ext <|
    (hcx i).symm.trans ((congrArg composantOf h).trans (hcx j))
  have hCsub (j : J) : connectedComponentIn F (x j) ⊆ j.val := by
    let M := closure (connectedComponentIn F (x j))
    have hMF : M ⊆ F := closure_minimal (connectedComponentIn_subset _ _) hF
    have hProp : M ≠ univ := by
      obtain ⟨z,hz⟩ := hhole
      intro h
      exact hMF (h ▸ mem_univ z) hz
    have hMc : IsConnected M := (isConnected_connectedComponentIn_iff.mpr (hxF j)).closure
    rw [← hcx j]
    exact fun y hy => ⟨M,isClosed_closure.isCompact,hMc,hProp,
      subset_closure (mem_connectedComponentIn (hxF j)),subset_closure hy⟩
  refine ⟨range x,(by rintro _ ⟨j,rfl⟩; exact hxV j),?_,?_,?_⟩
  · intro h
    let : Countable (range x) := h
    exact not_countable (α := J) ((Equiv.ofInjective x hxinj).injective.countable)
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hne'
    apply disjoint_left.mpr
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,hvu⟩
    have hvu' := f.property.injective hvu
    have hui : u ∈ composantOf (p i) := (hp i).symm ▸ hCsub i hu
    have huj : u ∈ composantOf (p j) := (hp j).symm ▸ hCsub j (hvu' ▸ hv)
    have hij : i = j := Subtype.ext ((hp i).symm.trans ((composant_eq_at hcomp hui).trans
      ((composant_eq_at hcomp huj).symm.trans (hp j))))
    exact hne' (congrArg x hij)
  · rintro _ ⟨j,rfl⟩
    refine ⟨f.val '' K j,((hKc j).image f.val.continuous).isClosed,
      (hK j).image _ f.val.continuous.continuousOn,?_,?_⟩
    · exact image_mono ((hK j).2.subset_connectedComponentIn (hxK j) (fun y hy => (hKCF j hy).2))
    · intro h
      apply hKD j
      apply f.property.isInducing.isPreconnected_image.mp
      rwa [image_inter_preimage]

end OMA.S_mo_495605
end

/- Source module AccessibleComposants -/
section
open Set Metric Topology

namespace OMA.S_mo_495605

theorem regional_shadow_nowhere_dense {P : Type} [MetricSpace P] [CompactSpace P]
    [ConnectedSpace P] [Nontrivial P]
    (hcomp : ∀ A B : Set P, IsCompact A → IsCompact B → IsConnected A → IsConnected B →
      (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A)
    (f : PlanarEmbeddings P) (p : P) {r : ℝ} (hr : 0 < r) (k : ℕ)
    (hs : interior (f.val ⁻¹' sphere (f.val p) r) = ∅) :
    IsNowhereDense (ballShadow f (f.val p) r k) := by
  let c := f.val p
  have hD : IsClosed (f.val ⁻¹' closedBall c r) := isClosed_closedBall.preimage f.val.continuous
  apply nowhereDense_shadow_of_contact_witnesses f c r hr k
  intro U hU hne hUF
  let V := U ∩ (f.val ⁻¹' closedBall c r)ᶜ
  have hVne : V.Nonempty := by
    by_contra h
    have hsub : U ⊆ f.val ⁻¹' sphere c r := by
      intro x hx
      change dist (f.val x) c = r
      apply le_antisymm _ (not_lt.mp (show ¬dist (f.val x) c < r from hUF hx))
      by_contra hn
      exact h ⟨x,hx,hn⟩
    obtain ⟨x,hx⟩ := hne
    exact Set.notMem_empty x (hs ▸ interior_maximal hsub hU hx)
  obtain ⟨S,hS,hunc,hd,hK⟩ := planar_contact_family hcomp f c r ⟨p,mem_ball_self hr⟩
    (hU.inter hD.isOpen_compl) hVne (disjoint_left.mpr (fun _ hx h => hx.2 h))
  exact ⟨S,hS.trans inter_subset_left,hunc,hd,hK⟩

theorem accessible_composants_meagre_of_square_boundaries {P : Type} [MetricSpace P] [CompactSpace P]
    [ConnectedSpace P] [Nontrivial P]
    (hcomp : ∀ A B : Set P, IsCompact A → IsCompact B → IsConnected A → IsConnected B →
      (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A)
    (f : PlanarEmbeddings P)
    (hs : ∀ p : P, ∀ r : ℝ, 0 < r → interior (f.val ⁻¹' sphere (f.val p) r) = ∅) :
    IsMeagre {x | ∃ q ∈ composantOf x, AccessibleFromOutside (range f.val) (f.val q)} := by
  apply accessible_composants_meagre_of_shadow_empty_interior
  intro n m k
  have hr : 0 < radiusAt m := by unfold radiusAt; positivity
  exact (isClosed_ballShadow f _ _ _).isNowhereDense_iff.mp
    (regional_shadow_nowhere_dense hcomp f _ hr k (hs _ _ hr))

end OMA.S_mo_495605
end

/- Source module BoundaryThin -/
section
open Set Topology Metric
namespace OMA.S_mo_495605

private theorem continuum_inside_open {P : Type} [MetricSpace P] [CompactSpace P]
    [ConnectedSpace P] [Nontrivial P] {U : Set P} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ K : Set P, IsCompact K ∧ IsConnected K ∧ K.Nontrivial ∧ K ⊆ U := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨y,hy⟩ := exists_ne x
  let W : Set P := U ∩ ({y} : Set P)ᶜ
  have hW : IsOpen W := hU.inter isClosed_singleton.isOpen_compl
  have hxW : x ∈ W := ⟨hx, Ne.symm hy⟩
  obtain ⟨V,hV,hxV,hVW⟩ := (isCompact_singleton (x := x)).exists_isOpen_closure_subset
    (hW.mem_nhdsSet.mpr (singleton_subset_iff.mpr hxW))
  have hxV' := hxV (mem_singleton x)
  have hproper : closure V ≠ univ := fun h => (hVW (h ▸ mem_univ y)).2 rfl
  obtain ⟨z,hz,hfront⟩ := boundary_bumping isClosed_closure hproper (subset_closure hxV')
  let K := closure (connectedComponentIn (closure V) x)
  have hxK : x ∈ K := subset_closure (mem_connectedComponentIn (subset_closure hxV'))
  have hxint : x ∈ interior (closure V) := interior_maximal subset_closure hV hxV'
  have hne' : x ≠ z := fun h => disjoint_left.mp disjoint_interior_frontier (h ▸ hxint) hfront
  exact ⟨K,isClosed_closure.isCompact,
    (isConnected_connectedComponentIn_iff.mpr (subset_closure hxV')).closure,
    ⟨x,hxK,z,subset_closure hz,hne'⟩,
    (closure_minimal (connectedComponentIn_subset _ _) isClosed_closure).trans
      (hVW.trans inter_subset_left)⟩

private theorem no_real_embedding_of_subcontinuum {P : Type} [MetricSpace P]
    (hcomp : ∀ A B : Set P, IsCompact A → IsCompact B → IsConnected A → IsConnected B →
      (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A)
    {K : Set P} (hc : IsCompact K) (hk : IsConnected K)
    {g : K → ℝ} (hg : Continuous g) (hinj : Function.Injective g)
    (a b : K) (hab : g a < g b) : False := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let : ConnectedSpace K := isConnected_iff_connectedSpace.mp hk
  let m := (g a + g b)/2
  have ham : g a < m := by dsimp [m]; linarith
  have hmb : m < g b := by dsimp [m]; linarith
  have hcut : Icc (g a) (g b) ⊆ range g :=
    (isConnected_range hg).2.Icc_subset (mem_range_self a) (mem_range_self b)
  obtain ⟨d,hd⟩ := hcut ⟨ham.le,hmb.le⟩
  let A (s : Set ℝ) := Subtype.val '' (g ⁻¹' s)
  have hp {u v : ℝ} (huv : u ≤ v) (hr : Icc u v ⊆ range g) :
      IsCompact (A (Icc u v)) ∧ IsConnected (A (Icc u v)) := by
    have hconn : IsPreconnected (g ⁻¹' Icc u v) :=
      (hg.isClosedEmbedding hinj).isEmbedding.isInducing.isPreconnected_image.mp
        ((image_preimage_eq_of_subset hr).symm ▸ isPreconnected_Icc)
    obtain ⟨x,hx⟩ := hr (left_mem_Icc.mpr huv)
    have hx' : x ∈ g ⁻¹' Icc u v := by
      change g x ∈ Icc u v
      rw [hx]
      exact left_mem_Icc.mpr huv
    exact ⟨((isClosed_Icc.preimage hg).isCompact.image continuous_subtype_val),
      (show IsConnected (g ⁻¹' Icc u v) from ⟨⟨x,hx'⟩,hconn⟩).image _ continuous_subtype_val.continuousOn⟩
  have h₁ := hp ham.le ((Icc_subset_Icc le_rfl hmb.le).trans hcut)
  have h₂ := hp hmb.le ((Icc_subset_Icc ham.le le_rfl).trans hcut)
  have hd₁ : (d:P) ∈ A (Icc (g a) m) := ⟨d,by change g d ∈ Icc (g a) m; rw [hd]; exact right_mem_Icc.mpr ham.le,rfl⟩
  have hd₂ : (d:P) ∈ A (Icc m (g b)) := ⟨d,by change g d ∈ Icc m (g b); rw [hd]; exact left_mem_Icc.mpr hmb.le,rfl⟩
  rcases hcomp _ _ h₁.1 h₂.1 h₁.2 h₂.2 ⟨d,hd₁,hd₂⟩ with h | h
  · obtain ⟨z,hz,hz'⟩ := h (show (a:P) ∈ A (Icc (g a) m) from ⟨a,left_mem_Icc.mpr ham.le,rfl⟩)
    have he : z = a := Subtype.ext hz'
    exact ham.not_ge (he ▸ hz.1)
  · obtain ⟨z,hz,hz'⟩ := h (show (b:P) ∈ A (Icc m (g b)) from ⟨b,right_mem_Icc.mpr hmb.le,rfl⟩)
    have he : z = b := Subtype.ext hz'
    exact hmb.not_ge (he ▸ hz.2)

private theorem nowhereDense_of_real_coordinate {P : Type} [MetricSpace P] [CompactSpace P]
    [ConnectedSpace P] [Nontrivial P]
    (hcomp : ∀ A B : Set P, IsCompact A → IsCompact B → IsConnected A → IsConnected B →
      (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A)
    {F : Set P} (hF : IsClosed F) (g : P → ℝ) (hg : Continuous g) (hinj : InjOn g F) :
    IsNowhereDense F := by
  apply hF.isNowhereDense_iff.mpr
  apply not_nonempty_iff_eq_empty.mp
  intro h
  obtain ⟨K,hc,hk,⟨x,hx,y,hy,hxy⟩,hsub⟩ := continuum_inside_open isOpen_interior h
  have hKF := hsub.trans interior_subset
  let t : K → ℝ := fun z => g z
  have ht : Continuous t := hg.comp continuous_subtype_val
  have hi : Function.Injective t :=
    fun u v huv => Subtype.ext (hinj (hKF u.property) (hKF v.property) huv)
  let a : K := ⟨x,hx⟩
  let b : K := ⟨y,hy⟩
  have hab : t a ≠ t b := fun he => hxy (congrArg Subtype.val (hi he))
  rcases lt_or_gt_of_ne hab with hl | hl
  · exact no_real_embedding_of_subcontinuum hcomp hc hk ht hi _ _ hl
  · exact no_real_embedding_of_subcontinuum hcomp hc hk ht hi _ _ hl

theorem nowhereDense_preimage_square_boundary {P : Type} [MetricSpace P] [CompactSpace P]
    [ConnectedSpace P] [Nontrivial P]
    (hcomp : ∀ A B : Set P, IsCompact A → IsCompact B → IsConnected A → IsConnected B →
      (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A)
    (f : PlanarEmbeddings P) (c : ℝ × ℝ) (r : ℝ) :
    IsNowhereDense (f.val ⁻¹' sphere c r) := by
  let X (t : ℝ) : Set P := {p | (f.val p).1 = t}
  let Y (t : ℝ) : Set P := {p | (f.val p).2 = t}
  have hx (t : ℝ) : IsMeagre (X t) := by
    apply IsNowhereDense.isMeagre
    apply nowhereDense_of_real_coordinate hcomp (isClosed_eq (continuous_fst.comp f.val.continuous)
      continuous_const) (fun p => (f.val p).2) (continuous_snd.comp f.val.continuous)
    intro u hu v hv huv
    exact f.property.injective (Prod.ext (hu.trans hv.symm) huv)
  have hy (t : ℝ) : IsMeagre (Y t) := by
    apply IsNowhereDense.isMeagre
    apply nowhereDense_of_real_coordinate hcomp (isClosed_eq (continuous_snd.comp f.val.continuous)
      continuous_const) (fun p => (f.val p).1) (continuous_fst.comp f.val.continuous)
    intro u hu v hv huv
    exact f.property.injective (Prod.ext huv (hu.trans hv.symm))
  have hm := ((hx (c.1+r)).union (hx (c.1-r))).union ((hy (c.2+r)).union (hy (c.2-r)))
  have hcoords {u v : ℝ} (e : dist u v = r) : u = v + r ∨ u = v - r := by
    rw [Real.dist_eq] at e
    rcases le_total 0 (u-v) with h | h
    · rw [abs_of_nonneg h] at e
      exact Or.inl (by linarith)
    · rw [abs_of_nonpos h] at e
      exact Or.inr (by linarith)
  have hcov : (f.val ⁻¹' sphere c r) ⊆
      (X (c.1+r) ∪ X (c.1-r)) ∪ (Y (c.2+r) ∪ Y (c.2-r)) := by
    intro p hp
    change dist (f.val p) c = r at hp
    rw [Prod.dist_eq] at hp
    rcases le_total (dist (f.val p).1 c.1) (dist (f.val p).2 c.2) with h | h
    · rw [max_eq_right h] at hp
      exact Or.inr (hcoords hp)
    · rw [max_eq_left h] at hp
      exact Or.inl (hcoords hp)
  apply (isClosed_sphere.preimage f.val.continuous).isNowhereDense_iff.mpr
  apply not_nonempty_iff_eq_empty.mp
  intro hn
  exact not_isMeagre_of_isOpen isOpen_interior hn (hm.mono (interior_subset.trans hcov))

theorem open_refinement_outside_closed_square {P : Type} [MetricSpace P] [CompactSpace P]
    [ConnectedSpace P] [Nontrivial P]
    (hcomp : ∀ A B : Set P, IsCompact A → IsCompact B → IsConnected A → IsConnected B →
      (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A)
    (f : PlanarEmbeddings P) (c : ℝ × ℝ) (r : ℝ) {U : Set P} (hU : IsOpen U)
    (hne : U.Nonempty) (hout : U ⊆ f.val ⁻¹' (ball c r)ᶜ) :
    ∃ V : Set P, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ Disjoint V (f.val ⁻¹' closedBall c r) := by
  let T := f.val ⁻¹' closedBall c r
  have hTc : IsClosed T := isClosed_closedBall.preimage f.val.continuous
  refine ⟨U ∩ Tᶜ,hU.inter hTc.isOpen_compl,?_,inter_subset_left,?_⟩
  · by_contra h
    have hsub : U ⊆ f.val ⁻¹' sphere c r := by
      intro x hx
      have hclosed : x ∈ T := by
        by_contra hn
        exact h ⟨x,hx,hn⟩
      exact le_antisymm (show dist (f.val x) c ≤ r from hclosed)
        (not_lt.mp (show ¬ dist (f.val x) c < r from hout hx))
    exact not_isMeagre_of_isOpen hU hne
      ((nowhereDense_preimage_square_boundary hcomp f c r).isMeagre.mono hsub)
  · exact disjoint_left.mpr (fun _ hx hy => hx.2 hy)

end OMA.S_mo_495605
end

/- Source module PlanarAccessibilityEstimate -/
section
open Set Metric Topology

namespace OMA.S_mo_495605

theorem accessible_composants_meagre {P : Type} [MetricSpace P] [CompactSpace P]
    [ConnectedSpace P] [Nontrivial P]
    (hcomp : ∀ A B : Set P, IsCompact A → IsCompact B → IsConnected A → IsConnected B →
      (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A)
    (f : PlanarEmbeddings P) :
    IsMeagre {x | ∃ q ∈ composantOf x, AccessibleFromOutside (range f.val) (f.val q)} := by
  apply accessible_composants_meagre_of_square_boundaries hcomp f
  intro p r _
  exact (isClosed_sphere.preimage f.val.continuous).isNowhereDense_iff.mp
    (nowhereDense_preimage_square_boundary hcomp f (f.val p) r)

theorem accessible_image_meagre {P : Type} [MetricSpace P] [CompactSpace P]
    [ConnectedSpace P] [Nontrivial P]
    (hcomp : ∀ A B : Set P, IsCompact A → IsCompact B → IsConnected A → IsConnected B →
      (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A)
    (f : PlanarEmbeddings P) :
    IsMeagre {z : range f.val | AccessibleFromOutside (range f.val) z.val} := by
  have hsmall : IsMeagre {x : P | AccessibleFromOutside (range f.val) (f.val x)} := by
    apply (accessible_composants_meagre hcomp f).mono
    intro x hx
    exact ⟨x,mem_own_composant x,hx⟩
  let e := f.property.toHomeomorph
  have h := IsMeagre.preimage_of_isOpenMap e.symm.continuous e.symm.isOpenMap hsmall
  convert h using 1
  ext z
  change AccessibleFromOutside _ z.val ↔ AccessibleFromOutside _ (f.val (e.symm z))
  have he : f.val (e.symm z) = z.val := congrArg Subtype.val (e.apply_symm_apply z)
  rw [he]

end OMA.S_mo_495605
end

/- Source module WalkRounding -/
section
namespace OMA.S_mo_495605.CrookedLimits

private theorem integer_crossing (h : ℕ → ℤ) (L : ℕ)
    (hs : ∀ i < L, |h (i+1) - h i| ≤ 1) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ L) {k : ℤ} (hki : h i ≤ k) (hkj : k ≤ h j) :
    ∃ a, i ≤ a ∧ a ≤ j ∧ h a = k := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨i,le_rfl,le_rfl,le_antisymm hki hkj⟩
  | succ j hij ih =>
    by_cases hjk : k ≤ h j
    · obtain ⟨a,hia,haj,ha⟩ := ih (by omega) hjk
      exact ⟨a,hia,by omega,ha⟩
    · have hstep := (abs_le.mp (hs j (by omega))).2
      exact ⟨j+1,by omega,le_rfl,by omega⟩

private theorem rounded_up (h : ℕ → ℤ) (L : ℕ)
    (hs : ∀ i < L, |h (i+1) - h i| ≤ 1) {i j r s : ℕ}
    (hir : i ≤ r) (hrs : r ≤ s) (hsj : s ≤ j) (hj : j ≤ L)
    (hup : h i ≤ h j) (hhi : h j ≤ h r + 1) (hlo : h s ≤ h i + 1) :
    ∃ a b, i ≤ a ∧ a ≤ b ∧ b ≤ j ∧ |h a - h j| ≤ 1 ∧ |h b - h i| ≤ 1 := by
  have left : ∃ a, i ≤ a ∧ a ≤ r ∧ |h a - h j| ≤ 1 := by
    by_cases hreach : h j ≤ h r
    · obtain ⟨a,hia,har,ha⟩ := integer_crossing h L hs hir (by omega) hup hreach
      exact ⟨a,hia,har,by simp [ha]⟩
    · exact ⟨r,hir,le_rfl,abs_le.mpr ⟨by omega,by omega⟩⟩
  have right : ∃ b, s ≤ b ∧ b ≤ j ∧ |h b - h i| ≤ 1 := by
    by_cases hreach : h s ≤ h i
    · obtain ⟨b,hsb,hbj,hb⟩ := integer_crossing h L hs hsj hj hreach hup
      exact ⟨b,hsb,hbj,by simp [hb]⟩
    · exact ⟨s,le_rfl,hsj,abs_le.mpr ⟨by omega,by omega⟩⟩
  obtain ⟨a,hia,har,ha⟩ := left
  obtain ⟨b,hsb,hbj,hb⟩ := right
  exact ⟨a,b,hia,by omega,hbj,ha,hb⟩

theorem round_crooked_walk (h : ℕ → ℤ) (L : ℕ)
    (hs : ∀ i < L, |h (i+1) - h i| ≤ 1)
    (up : ∀ i j, i ≤ j → j ≤ L → ∃ r s, i ≤ r ∧ r ≤ s ∧ s ≤ j ∧
      h j ≤ h r + 1 ∧ h s ≤ h i + 1)
    (down : ∀ i j, i ≤ j → j ≤ L → ∃ r s, i ≤ r ∧ r ≤ s ∧ s ≤ j ∧
      h r ≤ h j + 1 ∧ h i ≤ h s + 1)
    (i j : ℕ) (hij : i ≤ j) (hj : j ≤ L) :
    ∃ a b, i ≤ a ∧ a ≤ b ∧ b ≤ j ∧ |h a - h j| ≤ 1 ∧ |h b - h i| ≤ 1 := by
  rcases le_total (h i) (h j) with hor | hor
  · obtain ⟨r,s,hir,hrs,hsj,hi,lo⟩ := up i j hij hj
    exact rounded_up h L hs hir hrs hsj hj hor hi lo
  · have step (k : ℕ) (hk : k < L) : |(-h (k+1)) - (-h k)| ≤ 1 := by
      simpa only [neg_sub_neg,abs_sub_comm (h k)] using hs k hk
    obtain ⟨r,s,hir,hrs,hsj,hi,lo⟩ := down i j hij hj
    obtain ⟨a,b,hia,hab,hbj,ha,hb⟩ := rounded_up (fun k => -h k) L step hir hrs hsj hj
      (by omega) (by omega) (by omega)
    refine ⟨a,b,hia,hab,hbj,?_,?_⟩
    · simpa only [neg_sub_neg,abs_sub_comm (h j)] using ha
    · simpa only [neg_sub_neg,abs_sub_comm (h i)] using hb

end OMA.S_mo_495605.CrookedLimits
end

/- Source module CrookedTower -/
section
namespace OMA.S_mo_495605.CrookedLimits

theorem epsilonCrooked_comp {a b : C(Interval,Interval)} {δ ε : ℝ}
    (hb : EpsilonCrooked b δ)
    (hm : ∀ x y : Interval, dist x y < δ → dist (a x) (a y) < ε) :
    EpsilonCrooked (a.comp b) ε := by
  intro s t hst
  obtain ⟨u,v,hs,hu,hv,hut,hvs⟩ := hb s t hst
  exact ⟨u,v,hs,hu,hv,hm _ _ hut,hm _ _ hvs⟩

private theorem joint_modulus (F : ℕ → C(Interval,Interval)) (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i ≤ n, ∀ x y, dist x y < δ → dist (F i x) (F i y) < ε := by
  have single (i : ℕ) := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (F i).continuous) ε hε
  induction n with
  | zero =>
    obtain ⟨δ,hδ,hm⟩ := single 0
    exact ⟨δ,hδ,fun i hi => Nat.le_zero.mp hi ▸ fun x y h => hm h⟩
  | succ n ih =>
    obtain ⟨δ,hδ,hm⟩ := ih
    obtain ⟨η,hη,hn⟩ := single (n+1)
    refine ⟨min δ η,lt_min hδ hη,fun i hi x y h => ?_⟩
    rcases Nat.lt_or_eq_of_le hi with hlt | rfl
    · exact hm i (Nat.le_of_lt_succ hlt) x y (h.trans_le (min_le_left _ _))
    · exact hn (h.trans_le (min_le_right _ _))

private theorem bondBlock_congr (a b : ℕ → C(Interval,Interval)) (n k : ℕ)
    (hab : ∀ j, n ≤ j → j < n+k → a j = b j) :
    bondBlock a n k = bondBlock b n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bondBlock,bondBlock,
      ih (fun j hj hjk => hab j hj (Nat.lt_trans hjk (Nat.lt_succ_self _))),
      hab (n+k) (Nat.le_add_right _ _) (Nat.lt_succ_self _)]

private theorem step_exists (P : C(Interval,Interval) → Prop)
    (one : ∀ δ : ℝ, 0 < δ → ∃ b : C(Interval,Interval), P b ∧ Function.Surjective b ∧ EpsilonCrooked b δ)
    (s : ℕ → C(Interval,Interval)) (m : ℕ) :
    ∃ b : C(Interval,Interval), P b ∧ Function.Surjective b ∧ ∀ n ≤ m,
      EpsilonCrooked ((bondBlock s n (m-n)).comp b) (1 / ((m : ℝ) + 1)) := by
  obtain ⟨δ,hδ,hm⟩ := joint_modulus (fun n => bondBlock s n (m-n)) m (1 / ((m : ℝ) + 1))
    (by positivity)
  obtain ⟨b,hP,hs,hb⟩ := one δ hδ
  exact ⟨b,hP,hs,fun n hn => epsilonCrooked_comp hb (hm n hn)⟩

theorem exists_crooked_sequence_with_property (P : C(Interval,Interval) → Prop)
    (one : ∀ δ : ℝ, 0 < δ → ∃ b : C(Interval,Interval), P b ∧ Function.Surjective b ∧ EpsilonCrooked b δ) :
    ∃ f : ℕ → C(Interval,Interval), (∀ n, P (f n)) ∧ (∀ n, Function.Surjective (f n)) ∧
      ∀ n (ε : ℝ), 0 < ε → ∃ k, EpsilonCrooked (bondBlock f n k) ε := by
  classical
  let next (m : ℕ) (s : ℕ → C(Interval,Interval)) := Classical.choose (step_exists P one s m)
  let stage : ℕ → (ℕ → C(Interval,Interval)) :=
    Nat.rec (fun _ => ContinuousMap.id _) (fun m s => Function.update s m (next m s))
  let f (m : ℕ) := next m (stage m)
  have chosen (m : ℕ) := Classical.choose_spec (step_exists P one (stage m) m)
  have frozen (i m : ℕ) (hi : i + 1 ≤ m) : stage m i = f i := by
    induction m, hi using Nat.le_induction with
    | base => exact Function.update_self _ _ _
    | succ m hi ih =>
      change Function.update (stage m) m (f m) i = _
      simpa only [Function.update_of_ne (Nat.ne_of_lt hi)] using ih
  refine ⟨f,fun i => (chosen i).1,fun i => (chosen i).2.1,fun n ε hε => ?_⟩
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt hε
  let m := max n j
  have hnm : n ≤ m := le_max_left _ _
  have hjm : j ≤ m := le_max_right _ _
  have hsum : n + (m-n) = m := Nat.add_sub_of_le hnm
  have hbound : 1 / ((m : ℝ) + 1) < ε :=
    lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity : 0 < (j : ℝ) + 1)
      (add_le_add_left (Nat.cast_le.mpr hjm) 1)) hj
  have hprefix : bondBlock f n (m-n) = bondBlock (stage m) n (m-n) := by
    apply bondBlock_congr
    intro i _ hi
    rw [hsum] at hi
    exact (frozen i m hi).symm
  refine ⟨m-n+1,?_⟩
  rw [bondBlock,hprefix,hsum]
  intro s t hst
  obtain ⟨u,v,hs,hu,hv,hd,hd'⟩ := (chosen m).2.2 n hnm s t hst
  exact ⟨u,v,hs,hu,hv,hd.trans hbound,hd'.trans hbound⟩

theorem exists_crooked_sequence
    (one : ∀ δ : ℝ, 0 < δ → ∃ b : C(Interval,Interval), Function.Surjective b ∧ EpsilonCrooked b δ) :
    ∃ f : ℕ → C(Interval,Interval), (∀ n, Function.Surjective (f n)) ∧
      ∀ n (ε : ℝ), 0 < ε → ∃ k, EpsilonCrooked (bondBlock f n k) ε := by
  have chooseMap (δ : ℝ) (hδ : 0 < δ) : ∃ b : C(Interval,Interval),
      True ∧ Function.Surjective b ∧ EpsilonCrooked b δ := by
    obtain ⟨b,hs,hc⟩ := one δ hδ
    exact ⟨b,trivial,hs,hc⟩
  obtain ⟨f,_,hs,hc⟩ := exists_crooked_sequence_with_property (fun _ => True) chooseMap
  exact ⟨f,hs,hc⟩

end OMA.S_mo_495605.CrookedLimits
end

/- Source module CrookedBonds -/
section
namespace OMA.S_mo_495605.CrookedLimits
open Set

theorem crooked_bond_from_integer_walk (N L : ℕ) (h : ℕ → ℤ)
    (hN : 0 < N) (hzero : h 0 = 0) (hend : h L = (N : ℤ))
    (hb : ∀ i ≤ L, 0 ≤ h i ∧ h i ≤ N) (hstep : ∀ i < L, |h (i+1) - h i| ≤ 1)
    (up : ∀ i j, i ≤ j → j ≤ L → ∃ r s, i ≤ r ∧ r ≤ s ∧ s ≤ j ∧
      h j ≤ h r + 1 ∧ h s ≤ h i + 1)
    (down : ∀ i j, i ≤ j → j ≤ L → ∃ r s, i ≤ r ∧ r ≤ s ∧ s ≤ j ∧
      h r ≤ h j + 1 ∧ h i ≤ h s + 1) :
    ∃ b : C(Interval,Interval), Function.Surjective b ∧
      ∀ ε : ℝ, 3 < (N : ℝ) * ε → EpsilonCrooked b ε := by
  have hL : 0 < L := by
    by_contra! hn
    obtain rfl : L = 0 := Nat.le_zero.mp hn
    omega
  let H (k : ℕ) : ℝ := h k
  rw [show (3 : ℝ) = 1 + 2 by norm_num]
  apply exists_crooked_surjection_of_walk H L (N : ℝ) 1 hL (by exact_mod_cast hN)
  · change (h 0 : ℝ) = 0
    exact_mod_cast hzero
  · change (h L : ℝ) = (N : ℝ)
    exact_mod_cast hend
  · intro i hi
    change 0 ≤ (h i : ℝ) ∧ (h i : ℝ) ≤ (N : ℝ)
    exact_mod_cast hb i hi
  · intro i hi
    change |(h (i+1) : ℝ) - (h i : ℝ)| ≤ 1
    exact_mod_cast hstep i hi
  · intro i j hij hj
    obtain ⟨u,v,hu,huv,hv,hl,hr⟩ := round_crooked_walk h L hstep up down i j hij hj
    refine ⟨u,v,hu,huv,hv,?_,?_⟩
    · change |(h u : ℝ) - (h j : ℝ)| ≤ 1
      exact_mod_cast hl
    · change |(h v : ℝ) - (h i : ℝ)| ≤ 1
      exact_mod_cast hr

theorem exists_epsilon_crooked_surjection (ε : ℝ) (hε : 0 < ε) :
    ∃ b : C(Interval,Interval), Function.Surjective b ∧ EpsilonCrooked b ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt (3 / ε)
  have hnpos : 0 < N := Nat.cast_pos.mp (lt_trans (div_pos (by norm_num) hε) hN)
  let W := bendWalk N
  have down (i j : ℕ) (hij : i ≤ j) (hj : j ≤ W.length) :
      ∃ r s, i ≤ r ∧ r ≤ s ∧ s ≤ j ∧ W.height r ≤ W.height j + 1 ∧
        W.height i ≤ W.height s + 1 := by
    obtain ⟨r,s,hir,hrs,hsj,hi,lo⟩ := W.down i j (Nat.zero_le _) hij hj
    change -W.height j ≤ -W.height r + 1 at hi
    change -W.height s ≤ -W.height i + 1 at lo
    exact ⟨r,s,hir,hrs,hsj,by omega,by omega⟩
  obtain ⟨b,hs,hb⟩ := crooked_bond_from_integer_walk N W.length W.height hnpos W.start W.finish
    W.bounds W.step (fun i j => W.up i j (Nat.zero_le _)) down
  exact ⟨b,hs,hb ε ((div_lt_iff₀ hε).mp hN)⟩

theorem crooked_sequence_exists :
    ∃ f : ℕ → C(Interval,Interval), (∀ n, Function.Surjective (f n)) ∧
      ∀ n (ε : ℝ), 0 < ε → ∃ k, EpsilonCrooked (bondBlock f n k) ε :=
  exists_crooked_sequence exists_epsilon_crooked_surjection

end OMA.S_mo_495605.CrookedLimits
end

/- Source module CoordinateMesh -/
section
namespace OMA.S_mo_495605.CrookedLimits
open Set Topology

theorem exists_projection_mesh {X : Type} [MetricSpace X] [CompactSpace X]
    (p : ℕ → C(X,Interval))
    (hsep : ∀ x y, (∀ n, p n x = p n y) → x = y)
    (hdesc : ∀ n m, n ≤ m → ∀ x y, p m x = p m y → p n x = p n y)
    (ε : ℝ) (hε : 0 < ε) : ∃ (n : ℕ) (δ : ℝ), 0 < δ ∧
      ∀ x y : X, dist (p n x) (p n y) < δ → dist x y < ε := by
  let K : Set (X × X) := {z | ε ≤ dist z.1 z.2}
  have hK : IsCompact K := (isClosed_le continuous_const (continuous_fst.dist continuous_snd)).isCompact
  let F (n : ℕ) : Set (X × X) := {z | p n z.1 = p n z.2}
  have hc (n : ℕ) : IsClosed (F n) :=
    isClosed_eq ((p n).continuous.comp continuous_fst) ((p n).continuous.comp continuous_snd)
  have hanti {n m : ℕ} (h : n ≤ m) : F m ⊆ F n := fun z hz => hdesc n m h z.1 z.2 hz
  have hempty : K ∩ ⋂ n, F n = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨x,y⟩ ⟨hfar,hmatch⟩
    obtain rfl := hsep x y (mem_iInter.mp hmatch)
    exact hε.not_ge (by simpa [K] using hfar)
  obtain ⟨n,hn⟩ := hK.elim_directed_family_closed F hc hempty
    (fun i j => ⟨max i j,hanti (le_max_left i j),hanti (le_max_right i j)⟩)
  let d (z : X × X) := dist (p n z.1) (p n z.2)
  have hd : Continuous d := ((p n).continuous.comp continuous_fst).dist ((p n).continuous.comp continuous_snd)
  have hzero : (0 : ℝ) ∉ d '' K := by
    rintro ⟨z,hz,h0⟩
    have hpair : z ∈ K ∩ F n := ⟨hz,dist_eq_zero.mp h0⟩
    rw [hn] at hpair
    exact hpair
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp ((hK.image hd).isClosed.isOpen_compl.mem_nhds hzero)
  refine ⟨n,δ,hδ,fun x y hxy => ?_⟩
  by_contra! hfar
  have hnear : d (x,y) ∈ Metric.ball 0 δ := by
    simpa only [d,Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg] using hxy
  exact hball hnear ⟨(x,y),hfar,rfl⟩

end OMA.S_mo_495605.CrookedLimits
end

/- Source module IntervalChains -/
section
namespace OMA.S_mo_495605.CrookedLimits
open Set Topology

theorem interval_chain_cover (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (U : Fin n → Set Interval), (⋃ i, U i) = univ ∧
      (∀ i, IsOpen (U i) ∧ ∀ x ∈ U i, ∀ y ∈ U i, dist x y < ε) ∧
      ∀ i j, (U i ∩ U j).Nonempty ↔ (i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2 / ε)
  have hpos : (0 : ℝ) < N := lt_trans (div_pos (by norm_num) hε) hN
  have hmesh : 2 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
  let U (i : Fin (N+1)) : Set Interval :=
    {x | (i.val : ℝ) - 1 < (N : ℝ) * x.val ∧ (N : ℝ) * x.val < (i.val : ℝ) + 1}
  refine ⟨N+1,U,?_,?_,?_⟩
  · apply eq_univ_of_forall
    intro x
    let t := (N : ℝ) * x.val
    have ht0 : 0 ≤ t := mul_nonneg hpos.le x.property.1
    have ht1 : t ≤ (N : ℝ) := by simpa [t] using mul_le_mul_of_nonneg_left x.property.2 hpos.le
    have hk : ⌊t⌋₊ ≤ N := Nat.floor_le_of_le ht1
    refine mem_iUnion.mpr ⟨⟨⌊t⌋₊,by omega⟩,?_⟩
    change (⌊t⌋₊ : ℝ) - 1 < t ∧ t < (⌊t⌋₊ : ℝ) + 1
    exact ⟨by linarith [Nat.floor_le ht0],Nat.lt_floor_add_one t⟩
  · intro i
    refine ⟨(isOpen_lt continuous_const (continuous_const.mul continuous_subtype_val)).inter
      (isOpen_lt (continuous_const.mul continuous_subtype_val) continuous_const),?_⟩
    intro x hx y hy
    change (i.val : ℝ) - 1 < (N : ℝ) * x.val ∧ (N : ℝ) * x.val < (i.val : ℝ) + 1 at hx
    change (i.val : ℝ) - 1 < (N : ℝ) * y.val ∧ (N : ℝ) * y.val < (i.val : ℝ) + 1 at hy
    change |x.val - y.val| < ε
    rw [abs_lt]
    constructor <;> apply lt_of_mul_lt_mul_left _ hpos.le <;> nlinarith [hx.1,hx.2,hy.1,hy.2]
  · intro i j
    constructor
    · rintro ⟨x,hx,hy⟩
      change (i.val : ℝ) - 1 < (N : ℝ) * x.val ∧ (N : ℝ) * x.val < (i.val : ℝ) + 1 at hx
      change (j.val : ℝ) - 1 < (N : ℝ) * x.val ∧ (N : ℝ) * x.val < (j.val : ℝ) + 1 at hy
      have h : (i.val : ℝ) < (j.val : ℝ) + 2 := by linarith [hx.1,hy.2]
      have h' : (j.val : ℝ) < (i.val : ℝ) + 2 := by linarith [hy.1,hx.2]
      have hnat : i.val < j.val + 2 := by exact_mod_cast h
      have hnat' : j.val < i.val + 2 := by exact_mod_cast h'
      omega
    · rintro ⟨hij,hji⟩
      have hi : (i.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
      have hj : (j.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
      have hi' : (i.val : ℝ) ≤ (j.val : ℝ) + 1 := by exact_mod_cast hij
      have hj' : (j.val : ℝ) ≤ (i.val : ℝ) + 1 := by exact_mod_cast hji
      let t := ((i.val : ℝ) + j.val) / (2 * N)
      have h2N : (0 : ℝ) < 2 * N := by positivity
      have ht0 : 0 ≤ t := div_nonneg (by positivity) h2N.le
      have ht1 : t ≤ 1 := (div_le_iff₀ h2N).mpr (by linarith)
      have hscaled : (N : ℝ) * t = ((i.val : ℝ) + j.val) / 2 := by
        dsimp [t]
        field_simp
      refine ⟨⟨t,ht0,ht1⟩,?_,?_⟩ <;> change _ - 1 < (N : ℝ) * t ∧ (N : ℝ) * t < _ + 1
      all_goals rw [hscaled]; constructor <;> linarith
end OMA.S_mo_495605.CrookedLimits
end

/- Source module Chainability -/
section
namespace OMA.S_mo_495605.CrookedLimits
open Set Topology

theorem chainable_of_interval_coordinates {X : Type} [MetricSpace X] [CompactSpace X]
    (p : ℕ → C(X,Interval)) (honto : ∀ n, Function.Surjective (p n))
    (hsep : ∀ x y, (∀ n, p n x = p n y) → x = y)
    (hdesc : ∀ n m, n ≤ m → ∀ x y, p m x = p m y → p n x = p n y) :
    OMA.S_mo_495605.Chainable X := by
  intro ε hε
  obtain ⟨n,δ,hδ,hmesh⟩ := exists_projection_mesh p hsep hdesc ε hε
  obtain ⟨N,V,hcover,hfine,hinter⟩ := interval_chain_cover δ hδ
  refine ⟨N,fun i => p n ⁻¹' V i, ?_, ?_, ?_⟩
  · rw [← preimage_iUnion,hcover,preimage_univ]
  · intro i
    refine ⟨(hfine i).1.preimage (p n).continuous,fun x hx y hy => ?_⟩
    exact hmesh x y ((hfine i).2 _ hx _ hy)
  · intro i j
    constructor
    · rintro ⟨x,hi,hj⟩
      exact (hinter i j).mp ⟨p n x,hi,hj⟩
    · intro hij
      obtain ⟨z,hi,hj⟩ := (hinter i j).mpr hij
      obtain ⟨x,rfl⟩ := honto n z
      exact ⟨x,hi,hj⟩

noncomputable abbrev inverseLimitMetric (f : ℕ → C(Interval,Interval)) :
    MetricSpace (InverseLimit f) := TopologicalSpace.metrizableSpaceMetric (InverseLimit f)

theorem inverseLimit_chainable (f : ℕ → C(Interval,Interval)) (honto : ∀ n, Function.Surjective (f n)) :
    @OMA.S_mo_495605.Chainable (InverseLimit f) (inverseLimitMetric f) := by
  let : MetricSpace (InverseLimit f) := inverseLimitMetric f
  have : CompactSpace (InverseLimit f) := inverseLimit_compact f
  let p (n : ℕ) : C(InverseLimit f,Interval) :=
    ⟨fun x => x.val n,(continuous_apply n).comp continuous_subtype_val⟩
  apply chainable_of_interval_coordinates p (coordinate_surjective f honto)
  · exact fun x y h => Subtype.ext (funext h)
  · intro n m h x y hxy
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    exact (bondBlock_coord f x n k).symm.trans
      ((congrArg (bondBlock f n k) hxy).trans (bondBlock_coord f y n k))

theorem inverseLimit_project_hypotheses (f : ℕ → C(Interval,Interval))
    (honto : ∀ n, Function.Surjective (f n))
    (hcrooked : ∀ n (ε : ℝ), 0 < ε → ∃ k, EpsilonCrooked (bondBlock f n k) ε) :
    letI := inverseLimitMetric f
    CompactSpace (InverseLimit f) ∧ ConnectedSpace (InverseLimit f) ∧
    Nontrivial (InverseLimit f) ∧ OMA.S_mo_495605.Chainable (InverseLimit f) ∧
    OMA.S_mo_495605.HereditarilyIndecomposable (InverseLimit f) := by
  exact ⟨inverseLimit_compact f,inverseLimit_connected f honto,inverseLimit_nontrivial f honto,
    inverseLimit_chainable f honto,inverseLimit_hereditarily_indecomposable f hcrooked⟩

end OMA.S_mo_495605.CrookedLimits
end

/- Source module PseudoArcConstruction -/
section
namespace OMA.S_mo_495605.CrookedLimits

theorem exists_project_pseudoArc_inverse_limit :
    ∃ (f : ℕ → C(Interval,Interval)), (∀ n, Function.Surjective (f n)) ∧
    (letI := inverseLimitMetric f
     CompactSpace (InverseLimit f) ∧ ConnectedSpace (InverseLimit f) ∧
     Nontrivial (InverseLimit f) ∧ OMA.S_mo_495605.Chainable (InverseLimit f) ∧
     OMA.S_mo_495605.HereditarilyIndecomposable (InverseLimit f)) := by
  obtain ⟨f,hs,hc⟩ := crooked_sequence_exists
  exact ⟨f,hs,inverseLimit_project_hypotheses f hs hc⟩

theorem exists_project_pseudoArc :
    ∃ (P : Type) (metric : MetricSpace P),
      (letI := metric
       CompactSpace P ∧ ConnectedSpace P ∧ Nontrivial P ∧
       OMA.S_mo_495605.Chainable P ∧ OMA.S_mo_495605.HereditarilyIndecomposable P) := by
  obtain ⟨f,_,hw⟩ := exists_project_pseudoArc_inverse_limit
  exact ⟨InverseLimit f,inverseLimitMetric f,hw⟩

end OMA.S_mo_495605.CrookedLimits
end

/- Source module ShortGuard -/
section
open Set Topology Filter
namespace OMA.S_mo_495605
open CrookedLimits

theorem direct_exact_disproof : ¬ type_of% @OMA.S_mo_495605.main := by
  intro proposal
  obtain ⟨f, _, model⟩ := exists_project_pseudoArc_inverse_limit
  letI : MetricSpace (InverseLimit f) := inverseLimitMetric f
  obtain ⟨compact, connected, nontrivial, chain, hi⟩ := model
  letI : CompactSpace (InverseLimit f) := compact
  letI : ConnectedSpace (InverseLimit f) := connected
  letI : Nontrivial (InverseLimit f) := nontrivial
  obtain ⟨e, orbit⟩ := proposal (InverseLimit f) chain hi
  have hom := homogeneity_of_pointed_interval_factorization
    PointedDiscretization.pointed_interval_factorization chain hi
  have small := accessible_composants_meagre hi e
  apply not_isMeagre_of_mem_residual (X := InverseLimit f) univ_mem
  apply small.mono
  intro x _
  exact ⟨x, mem_own_composant x, all_accessible_of_comeager_orbit hom e orbit x⟩

end OMA.S_mo_495605
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495605.main) := OMA.S_mo_495605.direct_exact_disproof
