import OMAStatements.S_mo_127213
import Mathlib

/-!
# Counting affine classes using a short frame

We work directly with the standard translation lattice description. Choose
a determinant-maximizing frame among short vectors in a ball large enough
to span. Its integral span may have index greater than one. We retain this
index by counting cosets instead of assuming that the frame is a lattice
basis. In frame coordinates all linear parts have bounded entries. A
barycentric change of origin controls the translational parts. Finally
each extra generator at least doubles the number of cosets reached.

The geometric observation is that the lattice points in twice the Voronoi
cell span the space. Compare the half-space description in the proof of
MO 370086 on this board. The finite matrix grid adapts my MO 392733 proof
(PR #265576) to lattice coordinates.
-/

open OMA.S_mo_127213 Module
namespace CrystalCount

noncomputable section
variable {d : ℕ}

private lemma shift (v x : V d) : tr v x = v + x := rfl
private lemma shift_add (v w : V d) : tr (v+w) = tr v * tr w := by
  apply AffineEquiv.ext
  intro x
  change v + w + x = v + (w + x)
  exact add_assoc ..
private lemma shift_zero : tr (0 : V d) = 1 := by
  apply AffineEquiv.ext
  intro x
  exact zero_add x
private lemma shift_neg (v : V d) : tr (-v) = (tr v)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [←shift_add, neg_add_cancel,shift_zero]

private def L (G : SG d) : AddSubgroup (V d) where
  carrier := lattice G
  zero_mem' := show tr 0 ∈ G from shift_zero.symm ▸ G.one_mem
  add_mem' := by
    intro a b ha hb
    change tr (a+b) ∈ G
    rw [shift_add]
    exact G.mul_mem ha hb
  neg_mem' := by
    intro a ha
    change tr (-a) ∈ G
    rw [shift_neg]
    exact G.inv_mem ha

private lemma affine (g : A d) (x y : V d) : g (x+y) = g.linear x + g y :=
  g.map_vadd y x

private lemma parts (g : A d) (x : V d) : g x = g.linear x + g 0 := by
  simpa using affine g x 0

private lemma conjugate (g : A d) (v : V d) : g * tr v * g⁻¹ = tr (g.linear v) := by
  apply AffineEquiv.ext
  intro x
  change g (v + g.symm x) = g.linear v + x
  rw [affine,g.apply_symm_apply]

private lemma stable {G : SG d} {g : A d} (hg : g ∈ G) {v : V d} (hv : v ∈ L G) :
    g.linear v ∈ L G := by
  change tr (g.linear v) ∈ G
  rw [←conjugate]
  exact G.mul_mem (G.mul_mem hg hv) (G.inv_mem hg)

private lemma diff_point {G : SG d} {g h : A d} (hg : g ∈ G) (hh : h ∈ G)
    (he : g.linear = h.linear) : g 0 - h 0 ∈ L G := by
  have e : tr (g 0 - h 0) * h = g := by
    apply AffineEquiv.ext
    intro x
    change g 0 - h 0 + h x = g x
    rw [parts g x,parts h x,he]
    abel
  change tr (g 0 - h 0) ∈ G
  rw [eq_mul_inv_of_mul_eq e]
  exact G.mul_mem hg (G.inv_mem hh)

private def len (x : V d) := dotProduct x x
private lemma lenNN (x : V d) : 0 ≤ len x :=
  by unfold len dotProduct; exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
private lemma lenPos {x : V d} (hx : x ≠ 0) : 0 < len x :=
  lt_of_le_of_ne (lenNN x) (Ne.symm (mt dotProduct_self_eq_zero.mp hx))

private def Short (G : SG d) (x : V d) : Prop :=
  x ∈ L G ∧ ∀ y ∈ L G, |dotProduct x y| ≤ len y

private lemma short_span {G : SG d} (h : crystal G) :
    Submodule.span ℝ {x | Short G x} = ⊤ := by
  let W := Submodule.span ℝ {x | Short G x}
  suffices hh : lattice G ⊆ W by
    apply top_unique
    rw [←h.2.2.1]
    exact Submodule.span_le.mpr hh
  by_contra hn
  obtain ⟨x,hx,hw⟩ := Set.not_subset.mp hn
  let s := {z ∈ lattice G | len z ≤ len x ∧ z ∉ W}
  have fs : s.Finite := (h.2.2.2 (len x)).subset fun _ hz => ⟨hz.1,hz.2.1⟩
  obtain ⟨v,hv,least⟩ := fs.toFinset.exists_min_image len
    ⟨x,fs.mem_toFinset.mpr ⟨hx,le_rfl,hw⟩⟩
  have mem := fs.mem_toFinset.mp hv
  have vl : v ∈ L G := mem.1
  have minimal (y : V d) (hy : y ∈ L G) (hlt : len y < len v) : y ∈ W := by
    by_contra ey
    exact (not_lt.mpr (least y (fs.mem_toFinset.mpr ⟨hy,hlt.le.trans mem.2.1,ey⟩))) hlt
  apply mem.2.2
  apply Submodule.subset_span
  refine ⟨vl,?_⟩
  have half (y : V d) (hy : y ∈ L G) : dotProduct v y ≤ len y := by
    by_contra! big
    have lt : len (v-y) < len v := by
      unfold len at big ⊢
      rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm y v]
      linarith [show 0 ≤ dotProduct y y from lenNN y]
    have yl : len y < len v := by
      have z := lenNN (v-y)
      unfold len at z big ⊢
      rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm y v] at z
      linarith
    have a := minimal _ ((L G).sub_mem vl hy) lt
    have b := minimal y hy yl
    exact mem.2.2 (by simpa using W.add_mem a b)
  intro y hy
  have n := half (-y) ((L G).neg_mem hy)
  simp only [dotProduct_neg,len,neg_dotProduct,neg_neg] at n
  exact abs_le.mpr ⟨neg_le.mp n,half y hy⟩

private abbrev Frame (d : ℕ) := Basis (Fin d) ℝ (V d)

/-- A real basis chosen entirely from twice the Voronoi cell. -/
private lemma initial_frame {G : SG d} (h : crystal G) :
    ∃ b : Frame d, ∀ i, Short G (b i) := by
  classical
  obtain ⟨s,hs,span,ind⟩ := exists_linearIndependent ℝ {x | Short G x}
  have top : ⊤ ≤ Submodule.span ℝ (Set.range (Subtype.val : s → V d)) := by
    rw [Subtype.range_val,span,short_span h]
  let b := Basis.mk ind top
  have : Finite s := Module.Finite.finite_basis b
  let _ := Fintype.ofFinite s
  have card : Fintype.card s = d := by
    rw [← Module.finrank_eq_card_basis b,finrank_pi,Fintype.card_fin]
  let e := Fintype.equivFinOfCardEq card
  refine ⟨b.reindex e,fun i => ?_⟩
  rw [Basis.reindex_apply]
  simp only [b,Basis.coe_mk]
  exact hs (e.symm i).property

private lemma short_move {G : SG d} (h : crystal G) {g : A d} (hg : g ∈ G)
    {x : V d} (hx : Short G x) : Short G (g.linear x) := by
  refine ⟨stable hg hx.1,?_⟩
  intro y hy
  have t := hx.2 (g.linear.symm y) (stable (G.inv_mem hg) hy)
  have e := h.1 g hg x (g.linear.symm y)
  have f := h.1 g hg (g.linear.symm y) (g.linear.symm y)
  rw [LinearEquiv.apply_symm_apply] at e f
  unfold len at *
  rwa [e,f]

/-- Maximize the determinant in a finite rotation-invariant family. In
these coordinates each column of each point group element is in the unit
cube by the single-column determinant formula. -/
private lemma frame {G : SG d} (h : crystal G) :
    ∃ b : Frame d, (∀ i, Short G (b i)) ∧
    ∀ g ∈ G, ∀ i j, |b.equivFun (g.linear (b i)) j| ≤ 1 := by
  classical
  obtain ⟨c,hc⟩ := initial_frame h
  let R := ∑ i, len (c i)
  let s := {x : V d | Short G x ∧ len x ≤ R}
  have hs : s.Finite := (h.2.2.2 R).subset fun _ hx => ⟨hx.1.1,hx.2⟩
  have hv : {v : Fin d → V d | ∀ i, v i ∈ s}.Finite := Set.Finite.pi' fun _ => hs
  have hci (i : Fin d) : c i ∈ s := ⟨hc i,Finset.single_le_sum
    (f := fun j => len (c j)) (fun j _ => lenNN _) (Finset.mem_univ i)⟩
  obtain ⟨v,hv',hm⟩ := hv.toFinset.exists_max_image (fun v => |c.det v|)
    ⟨c,hv.mem_toFinset.mpr hci⟩
  have all := hv.mem_toFinset.mp hv'
  have pos : 0 < |c.det v| := (abs_pos.mpr (c.isUnit_det c).ne_zero).trans_le
    (hm c (hv.mem_toFinset.mpr hci))
  obtain ⟨hi,ht⟩ := c.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr (abs_pos.mp pos))
  let b := Basis.mk hi ht.ge
  have mem (i : Fin d) : b i ∈ s := by simp only [b,Basis.coe_mk]; exact all i
  refine ⟨b,fun i => (mem i).1,?_⟩
  intro g hg i j
  let x := g.linear (b i)
  have mx : x ∈ s := ⟨short_move h hg (mem i).1,by
    change dotProduct (g.linear (b i)) (g.linear (b i)) ≤ R
    rw [h.1 g hg]; exact (mem i).2⟩
  have t : Function.update v j x ∈ hv.toFinset := by
    apply hv.mem_toFinset.mpr
    intro k
    by_cases e : k = j
    · simpa [e] using mx
    · rw [Function.update_of_ne e]; exact all k
  have e : c.det v * b.equivFun x j = c.det (Function.update v j x) := by
    exact DFunLike.congr_fun (c.det_smul_mk_coord_eq_det_update hi ht.ge j) x
  apply le_of_mul_le_mul_left _ pos
  rw [mul_one,←abs_mul,e]
  exact hm _ t

private def axis (i : Fin d) : V d := (Pi.basisFun ℝ (Fin d)) i
private def ints (z : Fin d → ℤ) : V d := fun i => (z i : ℝ)
private def unitBox (x : V d) : Prop := ∀ i, |x i| ≤ 1

private def Normal (G : SG d) : Prop :=
  (∀ z, ints z ∈ L G) ∧
  (∀ x ∈ L G, (∀ i, |x i| ≤ 1/((d:ℝ)+1)) → x = 0) ∧
  (∀ g ∈ G, ∀ i, unitBox (g.linear (axis i))) ∧ (rotations G).Finite

private def move (u : A d) (G : SG d) : SG d := G.map (MulAut.conj u).toMonoidHom

private lemma moved {u : A d} {G : SG d} {x : A d} :
    x ∈ move u G ↔ ∃ g ∈ G, u*g*u⁻¹ = x := Subgroup.mem_map

private lemma equiv_move (u : A d) (G : SG d) : equivalent G (move u G) := by
  refine ⟨u,fun g => ⟨fun h => moved.mpr ⟨g,h,rfl⟩,?_⟩⟩
  intro h
  obtain ⟨a,ha,e⟩ := moved.mp h
  exact (mul_left_cancel (mul_right_cancel e) : a=g) ▸ ha

private lemma move_lat {u : A d} {G : SG d} (x : V d) :
    x ∈ L G ↔ u.linear x ∈ L (move u G) := by
  change tr x ∈ G ↔ tr (u.linear x) ∈ move u G
  rw [←conjugate]
  constructor
  · exact fun h => moved.mpr ⟨tr x,h,rfl⟩
  · intro h
    obtain ⟨a,ha,e⟩ := moved.mp h
    exact (mul_left_cancel (mul_right_cancel e) : a=tr x) ▸ ha

private lemma linear_conj (u g : A d) :
    (u*g*u⁻¹).linear = u.linear * g.linear * u.linear⁻¹ := rfl

private lemma move_fin {G : SG d} (hf : (rotations G).Finite) (u : A d) :
    (rotations (move u G)).Finite := by
  apply (hf.image (fun a => u.linear * a * u.linear⁻¹)).subset
  rintro _ ⟨g,hg,rfl⟩
  obtain ⟨a,ha,rfl⟩ := moved.mp hg
  exact ⟨a.linear,⟨a,ha,rfl⟩,rfl⟩

private lemma sparse {G : SG d} {b : Frame d} (hb : ∀ i, Short G (b i))
    (x : V d) (hx : x ∈ L G) (small : ∀ i, |b.equivFun x i| ≤ 1/((d:ℝ)+1)) :
    x = 0 := by
  by_contra hne
  have p := lenPos hne
  have low : len x ≤ (d:ℝ) * (1/((d:ℝ)+1) * len x) := by
    calc
      _ = |dotProduct (∑ i, b.equivFun x i • b i) x| := by
        rw [b.sum_equivFun]; exact (abs_of_pos p).symm
      _ ≤ ∑ i, |dotProduct (b.equivFun x i • b i) x| := by
        rw [sum_dotProduct]
        exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, 1/((d:ℝ)+1) * len x := by
        apply Finset.sum_le_sum
        intro i _
        rw [smul_dotProduct,smul_eq_mul,abs_mul]
        exact mul_le_mul (small i) ((hb i).2 x hx) (abs_nonneg _) (by positivity)
      _ = _ := by simp
  rw [←mul_assoc,←mul_div_assoc,mul_one,div_mul_eq_mul_div] at low
  have t := (le_div_iff₀ (by positivity : (0:ℝ) < d+1)).mp low
  nlinarith

private lemma normalize {G : SG d} (h : crystal G) : ∃ u : A d, Normal (move u G) := by
  obtain ⟨b,hb,bd⟩ := frame h
  let u := b.equivFun.toAffineEquiv
  have e (x : V d) : u.linear x = b.equivFun x := rfl
  have axis_b (i : Fin d) : u.linear (b i) = axis i := by
    rw [e,Basis.equivFun_apply,Basis.repr_self]
    ext j
    simp [axis,Pi.basisFun_apply,Finsupp.single_apply,Pi.single_apply,eq_comm]
  refine ⟨u,?_,?_,?_,move_fin h.2.1 u⟩
  · intro z
    have v : b.equivFun.symm (ints z) ∈ L G := by
      rw [Basis.equivFun_symm_apply]
      apply AddSubgroup.sum_mem
      intro i _
      rw [show ints z i = (z i : ℝ) from rfl,Int.cast_smul_eq_zsmul]
      exact (L G).zsmul_mem (hb i).1 _
    simpa only [e,LinearEquiv.apply_symm_apply] using (move_lat (u := u) _).mp v
  · intro x hx sm
    have hy : u.linear.symm x ∈ L G := (move_lat (u := u) _).mpr (by simpa)
    apply u.linear.symm.injective
    rw [map_zero]
    apply sparse hb _ hy
    intro i
    rw [←e,LinearEquiv.apply_symm_apply]
    exact sm i
  · intro f hf i
    obtain ⟨g,hg,rfl⟩ := moved.mp hf
    intro j
    rw [linear_conj,←axis_b]
    change |u.linear (g.linear (u.linear.symm (u.linear (b i)))) j| ≤ 1
    rw [LinearEquiv.symm_apply_apply,e]
    exact bd g hg i j

-- Adapted from the entry quantizer in #265576.
private lemma quant (x y r : ℝ) (hr : 0 < r) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (n : ℕ) (hn : (n : ℝ) = 2*r)
    (he : min ⌊(x+1)*r⌋₊ n = min ⌊(y+1)*r⌋₊ n) : |x-y| ≤ 1/r := by
  have ax := abs_le.mp hx
  have ay := abs_le.mp hy
  have ux := Nat.floor_le (show 0 ≤ (x+1)*r from mul_nonneg (by linarith) hr.le)
  have uy := Nat.floor_le (show 0 ≤ (y+1)*r from mul_nonneg (by linarith) hr.le)
  have bx : ⌊(x+1)*r⌋₊ ≤ n := by
    apply Nat.cast_le (α := ℝ) |>.mp
    nlinarith
  have by' : ⌊(y+1)*r⌋₊ ≤ n := by
    apply Nat.cast_le (α := ℝ) |>.mp
    nlinarith
  rw [min_eq_left bx,min_eq_left by'] at he
  have lx := Nat.lt_floor_add_one ((x+1)*r)
  have ly := Nat.lt_floor_add_one ((y+1)*r)
  rw [he] at lx ux
  rw [abs_le]
  constructor
  · rw [← neg_div,div_le_iff₀ hr]
    linarith
  · rw [le_div_iff₀ hr]
    linarith


private abbrev Tile (d : ℕ) := Fin d → Fin (2*(d+1)+1)
private def tile (x : V d) : Tile d := fun i =>
  ⟨min ⌊(x i + 1)*((d:ℝ)+1)⌋₊ (2*(d+1)),Nat.lt_succ_of_le (min_le_right ..)⟩

private lemma tile_card (d : ℕ) : Fintype.card (Tile d) = gridSize d := by
  simp [Tile,gridSize]

private lemma tile_eq {G : SG d} (h : Normal G) {x y : V d}
    (hx : unitBox x) (hy : unitBox y) (e : tile x = tile y) (mem : x-y ∈ L G) : x=y := by
  apply sub_eq_zero.mp
  apply h.2.1 _ mem
  intro i
  exact quant (x i) (y i) _ (by positivity) (hx i) (hy i)
    (2*(d+1)) (by push_cast; rfl) (congrArg Fin.val (congrFun e i))

private def frac (x : V d) : V d := fun i => Int.fract (x i)
private def whole (x : V d) : Fin d → ℤ := fun i => ⌊x i⌋

private lemma frac_eq (x : V d) : frac x = x - ints (whole x) := rfl

private lemma inBox (x : V d) : unitBox (frac x) := by
  intro i
  exact (abs_of_nonneg (Int.fract_nonneg _)).trans_le (Int.fract_lt_one _).le

private lemma col_mem {G : SG d} (h : Normal G) {g : A d} (hg : g ∈ G) (i : Fin d) :
    g.linear (axis i) ∈ L G := by
  apply stable hg
  have e : axis i = ints (Pi.single i 1) := by
    ext j
    simp [axis,Pi.basisFun_apply,Pi.single_apply,ints,apply_ite]
  exact e.symm ▸ h.1 _

private def key (a : Lin d) : Fin d → Tile d := fun i => tile (a (axis i))

private lemma same_key {G : SG d} (h : Normal G) {a b : Lin d}
    (ha : a ∈ rotations G) (hb : b ∈ rotations G) (e : key a = key b) : a=b := by
  obtain ⟨x,hx,rfl⟩ := ha
  obtain ⟨y,hy,rfl⟩ := hb
  have eq (i : Fin d) : x.linear (axis i) = y.linear (axis i) :=
    tile_eq h (h.2.2.1 x hx i) (h.2.2.1 y hy i) (congrFun e i)
      ((L G).sub_mem (col_mem h hx i) (col_mem h hy i))
  exact LinearEquiv.toLinearMap_injective ((Pi.basisFun ℝ (Fin d)).ext eq)

private lemma rot_bound {G : SG d} (h : Normal G) :
    Nat.card (rotations G) ≤ gridSize d ^ d := by
  have e : Nat.card (Fin d → Tile d) = gridSize d ^ d := by
    rw [Nat.card_eq_fintype_card,Fintype.card_fun,tile_card,Fintype.card_fin]
  rw [←e]
  apply Nat.card_le_card_of_injective (fun a : rotations G => key a.val)
  exact fun x y he => Subtype.ext (same_key h x.property y.property he)

/-- Bounded denominators follow without computing the index. Place the
fractional parts of 0,x,...,Lx in L tiles, where L is the grid size.
Two lie in the same tile and their difference is a lattice vector. -/
private lemma denominator {G : SG d} (h : Normal G) {x : V d} (hx : x ∈ L G) :
    ∃ k : ℕ, 0 < k ∧ k ≤ gridSize d ∧ ∃ z, (k:ℝ) • x = ints z := by
  let f := fun i : Fin (gridSize d + 1) => (i.val:ℝ) • x
  have mem (i) : frac (f i) ∈ L G := by
    rw [frac_eq]
    have v : f i ∈ L G := by
      unfold f
      rw [Nat.cast_smul_eq_nsmul]
      exact (L G).nsmul_mem hx _
    exact (L G).sub_mem v (h.1 _)
  obtain ⟨a,b,ne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => tile (frac (f i)))
    (by rw [tile_card,Fintype.card_fin]; omega)
  obtain ⟨i,j,lt,eq⟩ : ∃ i j : Fin (gridSize d + 1), i.val < j.val ∧
      tile (frac (f i)) = tile (frac (f j)) := by
    rcases lt_or_gt_of_ne ne with l|l
    · exact ⟨a,b,l,he⟩
    · exact ⟨b,a,l,he.symm⟩
  have same := tile_eq h (inBox _) (inBox _) eq ((L G).sub_mem (mem i) (mem j))
  rw [frac_eq,frac_eq] at same
  refine ⟨j.val-i.val,by omega,by omega,whole (f j)-whole (f i),?_⟩
  rw [Nat.cast_sub lt.le,sub_smul]
  show f j - f i = _
  have z : ints (whole (f j) - whole (f i)) = ints (whole (f j)) - ints (whole (f i)) := by
    ext k; simp [ints]
  rw [z]
  calc
    _ = (f j - ints (whole (f j))) - (f i - ints (whole (f i))) +
        (ints (whole (f j)) - ints (whole (f i))) := by abel
    _ = _ := by rw [same]; abel

private def point (G : SG d) : Subgroup (Lin d) := G.map AffineEquiv.linearHom

private lemma point_mem (G : SG d) (a : Lin d) :
    a ∈ point G ↔ ∃ g ∈ G, g.linear = a := Subgroup.mem_map

/-- Average a choice of lifts of the point group. Different lifts with
the same linear part differ by lattice translations. -/
private lemma center {G : SG d} (h : Normal G) :
    ∃ v : V d, ∃ m : ℕ, 0 < m ∧ m ≤ gridSize d ^ d ∧
      ∀ g ∈ G, (m:ℝ) • (g v - v) ∈ L G := by
  classical
  let P := point G
  have ep : (P : Set (Lin d)) = rotations G := by
    ext a; exact point_mem G a
  have fp : Finite P := by
    change Finite ↥(P : Set (Lin d))
    rw [ep]
    exact Set.finite_coe_iff.mpr h.2.2.2
  let _ := Fintype.ofFinite P
  have lift (a : P) : ∃ g ∈ G, g.linear = a.val := (point_mem G _).mp a.property
  choose f hf he using lift
  let m := Fintype.card P
  let t : V d := ∑ a : P, f a 0
  let v : V d := (m:ℝ)⁻¹ • t
  have mp : 0 < m := Fintype.card_pos
  have mv : (m:ℝ) • v = t := smul_inv_smul₀ (by positivity) _
  refine ⟨v,m,mp,?_,?_⟩
  · have bd := rot_bound h
    rw [←ep] at bd
    change Nat.card P ≤ _ at bd
    rwa [Nat.card_eq_fintype_card] at bd
  intro g hg
  let a : P := ⟨g.linear,(point_mem G _).mpr ⟨g,hg,rfl⟩⟩
  have hh (b : P) : g (f b 0) - f (a*b) 0 ∈ L G := by
    refine diff_point (G.mul_mem hg (hf b)) (hf (a*b)) ?_
    change g.linear * (f b).linear = _
    rw [he,he]; rfl
  have u := AddSubgroup.sum_mem (L G) (t := Finset.univ) (f := fun b : P => g (f b 0) - f (a*b) 0) (fun b _ => hh b)
  have z : ∑ b : P, f (a*b) 0 = t := Equiv.sum_comp (Equiv.mulLeft a) (fun b : P => f b 0)
  have acts : ∑ b : P, g (f b 0) = g.linear t + (m:ℝ) • g 0 := by
    simp only [parts g (f _ 0),Finset.sum_add_distrib,←map_sum,
      Finset.sum_const,Finset.card_univ,t,m,Nat.cast_smul_eq_nsmul]
  rw [Finset.sum_sub_distrib,z,acts] at u
  rw [parts g v,smul_sub,smul_add,←map_smul,mv]
  exact u

private lemma translate {G : SG d} (h : Normal G) :
    ∃ u : A d, Normal (move u G) ∧
    ∃ m : ℕ, 0 < m ∧ m ≤ gridSize d ^ d ∧
      ∀ g ∈ move u G, (m:ℝ) • g 0 ∈ L (move u G) := by
  obtain ⟨v,m,mp,mb,w⟩ := center h
  let u := tr (-v)
  have la (x : V d) : x ∈ L G ↔ x ∈ L (move u G) := move_lat (u := u) x
  refine ⟨u,⟨fun z => (la _).mp (h.1 z),fun x hx => h.2.1 _ ((la _).mpr hx),?_,
    move_fin h.2.2.2 u⟩,m,mp,mb,?_⟩
  · intro a ha i
    obtain ⟨g,hg,rfl⟩ := moved.mp ha
    exact h.2.2.1 g hg i
  · intro a ha
    obtain ⟨g,hg,rfl⟩ := moved.mp ha
    have t : (u*g*u⁻¹) 0 = g v - v := by
      have e : u⁻¹ = tr v := by simp [u,shift_neg]
      rw [e]
      change -v + g (v + 0) = g v - v
      rw [add_zero,sub_eq_neg_add]
    rw [t]
    exact (la _).mp (w g hg)

/-! ### A finite alphabet for affine maps -/

private abbrev Digit (m : ℕ) := Fin (m+1) × Fin (2*m+1)
private def readD {m : ℕ} (v : Digit m) : ℝ :=
  (v.2.val:ℝ) / (v.1.val:ℝ) - 1

private lemma digit_of_scaled {m k : ℕ} (hk : 0 < k) (hm : k ≤ m)
    {x : ℝ} (h : |x| ≤ 1) {z : ℤ} (e : (k:ℝ)*x = (z:ℝ)) :
    ∃ v : Digit m, readD v = x := by
  have pk : (0:ℝ) < k := by positivity
  have a : 0 ≤ z + (k:ℤ) := by
    have t : (0:ℝ) ≤ (z:ℝ) + k := by nlinarith [(abs_le.mp h).1]
    exact_mod_cast t
  have b : z + (k:ℤ) ≤ 2*m := by
    have le : (k:ℝ) ≤ m := by exact_mod_cast hm
    have t : (z:ℝ) + k ≤ 2*m := by nlinarith [(abs_le.mp h).2]
    exact_mod_cast t
  have c : (z+(k:ℤ)).toNat ≤ 2*m := by omega
  refine ⟨(⟨k,by omega⟩,⟨(z+(k:ℤ)).toNat,by omega⟩),?_⟩
  change ((z+(k:ℤ)).toNat:ℝ) / k - 1 = x
  have hc : ((z+(k:ℤ)).toNat:ℝ) = (z:ℝ)+k := by
    exact_mod_cast Int.toNat_of_nonneg a
  rw [hc,sub_eq_iff_eq_add,div_eq_iff pk.ne']
  linarith

private lemma encode_vec {G : SG d} (h : Normal G) {x : V d} (hx : unitBox x)
    {r D : ℕ} (hr : 0 < r) (b : gridSize d * r ≤ D)
    (hxL : (r:ℝ) • x ∈ L G) :
    ∃ v : Fin d → Digit D, ∀ i, readD (v i) = x i := by
  obtain ⟨k,hk,km,z,hz⟩ := denominator h hxL
  have pointwise (i : Fin d) : ∃ v : Digit D, readD v = x i := by
    apply digit_of_scaled (Nat.mul_pos hk hr) ((Nat.mul_le_mul_right r km).trans b) (hx i) (z := z i)
    rw [Nat.cast_mul,mul_assoc]
    exact congrFun hz i
  exact Classical.axiomOfChoice pointwise

private abbrev Code (d : ℕ) :=
  (Fin d → Fin d → Digit (gridSize d)) × (Fin d → Digit (cosetBound d))

private lemma code_card (d : ℕ) : Fintype.card (Code d) = alphabet d := by
  simp [Code,Digit,alphabet,scalarCount,pow_mul]

private def represents (c : Code d) (g : A d) : Prop :=
  (∀ i j, readD (c.1 i j) = g.linear (axis i) j) ∧
  ∀ j, readD (c.2 j) = g 0 j

private lemma represents_unique {c : Code d} {g h : A d} (hg : represents c g)
    (hh : represents c h) : g=h := by
  have l : g.linear = h.linear := by
    apply LinearEquiv.toLinearMap_injective
    apply (Pi.basisFun ℝ (Fin d)).ext
    intro i
    exact funext fun j => (hg.1 i j).symm.trans (hh.1 i j)
  have t : g 0 = h 0 := funext fun j => (hg.2 j).symm.trans (hh.2 j)
  apply AffineEquiv.ext
  intro x
  rw [parts g x,parts h x,l,t]

private def decode (c : Code d) : A d := by
  classical
  exact if h : ∃ g, represents c g then h.choose else 1

private lemma code_of_small {G : SG d} (h : Normal G)
    {m : ℕ} (mp : 0 < m) (mb : m ≤ gridSize d ^ d)
    (w : ∀ g ∈ G, (m:ℝ) • g 0 ∈ L G)
    {g : A d} (hg : g ∈ G) (box : unitBox (g 0)) :
    ∃ c : Code d, decode c = g := by
  have col (i : Fin d) : ∃ v : Fin d → Digit (gridSize d),
      ∀ j, readD (v j) = g.linear (axis i) j :=
    encode_vec h (h.2.2.1 g hg i) (r := 1) (by decide) (by simp)
      (by simpa using col_mem h hg i)
  choose B hB using col
  have mL : gridSize d * m ≤ cosetBound d := by
    unfold cosetBound
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ mb
  obtain ⟨b,hb⟩ := encode_vec h box mp mL (w g hg)
  let c : Code d := (B,b)
  have hc : represents c g := ⟨hB,hb⟩
  refine ⟨c,?_⟩
  have ex : ∃ y, represents c y := ⟨_,hc⟩
  rw [decode,dif_pos ex]
  exact represents_unique ex.choose_spec hc

private def base (d : ℕ) : Set (A d) := Set.range fun z => tr (ints z)

private def reduce (g : A d) := (tr (ints (whole (g 0))))⁻¹ * g

private lemma reduce_linear (g : A d) : (reduce g).linear = g.linear := rfl
private lemma reduce_zero (g : A d) : reduce g 0 = frac (g 0) := by
  rw [reduce,←shift_neg,frac_eq]
  exact (sub_eq_neg_add (g 0) _).symm

private lemma reduce_mem {G : SG d} (h : Normal G) {g : A d} (hg : g ∈ G) :
    reduce g ∈ G := G.mul_mem (G.inv_mem (h.1 _)) hg

private lemma restore {g : A d} {K : SG d} (b : base d ⊆ (K : Set (A d)))
    (hr : reduce g ∈ K) : g ∈ K := by
  have h := K.mul_mem (b (show tr (ints (whole (g 0))) ∈ base d from ⟨_,rfl⟩)) hr
  simpa only [reduce,mul_inv_cancel_left] using h

private lemma in_base {G : SG d} (h : Normal G) : base d ⊆ (G : Set (A d)) := by
  rintro _ ⟨z,rfl⟩
  exact h.1 z

private abbrev Tag (d : ℕ) := (Fin d → Tile d) × Tile d
private def tag (g : A d) : Tag d := (key g.linear,tile (frac (g 0)))

private lemma tag_card (d : ℕ) : Fintype.card (Tag d) = cosetBound d := by
  simp only [Tag,Tile,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,cosetBound,gridSize,pow_succ]

private lemma reduce_same {G : SG d} (h : Normal G) {g a : A d} (hg : g ∈ G) (ha : a ∈ G)
    (e : tag g = tag a) : reduce g = reduce a := by
  have l : (reduce g).linear = (reduce a).linear :=
    same_key h ⟨g,hg,rfl⟩ ⟨a,ha,rfl⟩ (congrArg Prod.fst e)
  have t : reduce g 0 = reduce a 0 := by
    apply tile_eq h _ _ _ (diff_point (reduce_mem h hg) (reduce_mem h ha) l)
    · rw [reduce_zero]; exact inBox _
    · rw [reduce_zero]; exact inBox _
    · rw [reduce_zero,reduce_zero]; exact congrArg Prod.snd e
  apply AffineEquiv.ext
  intro x
  rw [parts (reduce g) x,parts (reduce a) x,l,t]

/-! ### Counting by a short sequence of extra generators -/

private def N (d : ℕ) : SG d := Subgroup.closure (base d)

private lemma same_coset {G : SG d} (h : Normal G) {g a : A d} (hg : g ∈ G) (ha : a ∈ G)
    (e : tag g = tag a) : g*a⁻¹ ∈ N d := by
  let r := fun f : A d => tr (ints (whole (f 0)))
  have hr (f : A d) : r f ∈ N d := Subgroup.subset_closure (show r f ∈ base d from ⟨_,rfl⟩)
  have eq : (r g)⁻¹ * g = (r a)⁻¹ * a := reduce_same h hg ha e
  have e' : g*a⁻¹ = r g * (r a)⁻¹ := by
    calc _ = r g * ((r g)⁻¹ * g) * a⁻¹ := by group
         _ = _ := by rw [eq]; group
  rw [e']
  exact (N d).mul_mem (hr g) ((N d).inv_mem (hr a))

private def Separated (s : Finset (A d)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x*y⁻¹ ∈ N d → x=y

private lemma sep_bound {s : Finset (A d)} {G : SG d} (h : Normal G)
    (inG : ∀ x ∈ s, x ∈ G) (hs : Separated s) : s.card ≤ cosetBound d := by
  classical
  rw [← tag_card,←Finset.card_univ]
  apply Finset.card_le_card_of_injOn tag (fun _ _ => Finset.mem_univ _)
  exact fun _ hx _ hy he => hs _ hx _ hy (same_coset h (inG _ hx) (inG _ hy) he)

private lemma twice {s : Finset (A d)} {K J : SG d} {a : A d}
    (hk : N d ≤ K) (hj : K ≤ J) (ha : a ∈ J) (out : a ∉ K)
    (inside : ∀ x ∈ s, x ∈ K) (sep : Separated s) :
    ∃ t : Finset (A d), (∀ x ∈ t, x ∈ J) ∧ Separated t ∧ t.card = s.card * 2 := by
  classical
  let b := s.image (fun x => x*a)
  have outside (y : A d) (hy : y ∈ b) : y ∉ K := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    intro hm
    exact out (by simpa using K.mul_mem (K.inv_mem (inside x hx)) hm)
  have mixed {x y : A d} (hx : x ∈ s) (hy : y ∈ b) (e : x*y⁻¹ ∈ N d) : False :=
    outside y hy (by simpa using K.mul_mem (K.inv_mem (hk e)) (inside x hx))
  refine ⟨s ∪ b,?_,?_,?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · exact hj (inside x h)
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    exact J.mul_mem (hj (inside y hy)) ha
  · intro x hx y hy e
    rcases Finset.mem_union.mp hx with h₁|h₁ <;> rcases Finset.mem_union.mp hy with h₂|h₂
    · exact sep _ h₁ _ h₂ e
    · exact (mixed h₁ h₂ e).elim
    · exact (mixed h₂ h₁ (by simpa using (N d).inv_mem e)).elim
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h₂
      have eq : u*a*(v*a)⁻¹ = u*v⁻¹ := by group
      rw [eq] at e
      rw [sep _ hu _ hv e]
  · have dis : Disjoint s b := Finset.disjoint_left.mpr fun x hx hy => outside x hy (inside x hx)
    have card : b.card = s.card := Finset.card_image_of_injective _
      (fun _ _ h => mul_right_cancel h)
    rw [Finset.card_union_of_disjoint dis,card,mul_two]

private abbrev Word (d k : ℕ) := Fin k → Option (Code d)
private def letter (c : Option (Code d)) : A d := (c.map decode).getD 1
private def built {k : ℕ} (w : Word d k) : SG d :=
  Subgroup.closure (base d ∪ Set.range fun i => letter (w i))

private lemma from_base {k : ℕ} (w : Word d k) : N d ≤ built w :=
  Subgroup.closure_mono Set.subset_union_left

private lemma add_letter {k : ℕ} (w : Word d k) (c : Option (Code d)) :
    ∃ w' : Word d (k+1), built w ≤ built w' ∧ letter c ∈ built w' ∧
      ∀ G : SG d, built w ≤ G → letter c ∈ G → built w' ≤ G := by
  let w' : Word d (k+1) := Fin.cons c w
  refine ⟨w',Subgroup.closure_mono ?_,Subgroup.subset_closure (Or.inr ?_),?_⟩
  · rintro x (h|⟨i,rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i.succ,by simp [w']⟩
  · exact ⟨0,by simp [w']⟩
  · intro G prev now
    apply (Subgroup.closure_le _).mpr
    rintro x (h|⟨i,rfl⟩)
    · exact prev (Subgroup.subset_closure (Or.inl h))
    · induction i using Fin.cases with
      | zero => simpa [w'] using now
      | succ j =>
        have mem : letter (w j) ∈ built w :=
          Subgroup.subset_closure (Or.inr ⟨j,rfl⟩)
        simpa [w'] using prev mem

private lemma word_step {G : SG d} (h : Normal G) {m : ℕ} (mp : 0 < m)
    (mb : m ≤ gridSize d ^ d) (w : ∀ g ∈ G, (m:ℝ) • g 0 ∈ L G) (k : ℕ) :
    ∃ v : Word d k, built v ≤ G ∧ (built v = G ∨
      ∃ s : Finset (A d), (∀ x ∈ s, x ∈ built v) ∧ Separated s ∧ 2^k ≤ s.card) := by
  classical
  induction k with
  | zero =>
    let v : Word d 0 := Fin.elim0
    refine ⟨v,?_,Or.inr ⟨{1},?_,?_,by simp⟩⟩
    · apply (Subgroup.closure_le _).mpr
      rintro x (hx|⟨i,_⟩)
      · exact in_base h hx
      · exact i.elim0
    · simp
    · simp [Separated]
  | succ k ih =>
    obtain ⟨v,hv,ih⟩ := ih
    by_cases eq : built v = G
    · obtain ⟨v',he,_,keep⟩ := add_letter v none
      have le := keep G hv G.one_mem
      exact ⟨v',le,Or.inl (le_antisymm le (eq ▸ he))⟩
    obtain ⟨s,inside,sep,large⟩ := ih.resolve_left eq
    obtain ⟨x,hx,out⟩ : ∃ x ∈ G, x ∉ built v := by
      by_contra! e
      exact eq (le_antisymm hv e)
    have hr := reduce_mem h hx
    obtain ⟨c,hc⟩ := code_of_small h mp mb w hr (by rw [reduce_zero]; exact inBox _)
    have ne : reduce x ∉ built v :=
      fun a => out (restore (fun _ hb => from_base v (Subgroup.subset_closure hb)) a)
    obtain ⟨v',inc,now,keep⟩ := add_letter v (some c)
    have er : letter (some c) = reduce x := hc
    rw [er] at now keep
    obtain ⟨t,sub,ts,size⟩ := twice (from_base v) inc now ne inside sep
    exact ⟨v',keep G hv hr,Or.inr ⟨t,sub,ts,by rw [size,pow_succ]; omega⟩⟩

private def steps (d : ℕ) := Nat.log 2 (cosetBound d) + 1

private lemma word {G : SG d} (h : Normal G) {m : ℕ} (mp : 0 < m)
    (mb : m ≤ gridSize d ^ d) (w : ∀ g ∈ G, (m:ℝ) • g 0 ∈ L G) :
    ∃ v : Word d (steps d), built v = G := by
  obtain ⟨v,le,e⟩ := word_step h mp mb w (steps d)
  refine ⟨v,e.resolve_right ?_⟩
  rintro ⟨s,sub,sep,large⟩
  have t := sep_bound h (fun x hx => le (sub x hx)) sep
  have u : cosetBound d < 2 ^ steps d := Nat.lt_pow_succ_log_self (by decide) _
  exact (not_lt.mpr (large.trans t)) u

private lemma eq_trans {G H K : SG d} (h : equivalent G H) (r : equivalent H K) :
    equivalent G K := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := r
  refine ⟨v*u,fun g => ?_⟩
  rw [hu,hv,show v*(u*g*u⁻¹)*v⁻¹ = v*u*g*(v*u)⁻¹ by group]

private lemma eq_symm {G H : SG d} (h : equivalent G H) : equivalent H G := by
  obtain ⟨u,hu⟩ := h
  refine ⟨u⁻¹,fun g => ?_⟩
  rw [hu,show u*(u⁻¹*g*(u⁻¹)⁻¹)*u⁻¹ = g by group]

private theorem cover {G : SG d} (h : crystal G) :
    ∃ v : Word d (steps d), equivalent G (built v) := by
  obtain ⟨u,hu⟩ := normalize h
  obtain ⟨a,ha,m,mp,mb,centered⟩ := translate hu
  obtain ⟨v,e⟩ := word ha mp mb centered
  exact ⟨v,e.symm ▸ eq_trans (equiv_move u G) (equiv_move a (move u G))⟩

private lemma count (d : ℕ) : Fintype.card (Word d (steps d)) = upper d := by
  classical
  change Fintype.card (Fin (steps d) → Option (Code d)) = upper d
  rw [Fintype.card_fun,Fintype.card_option,Fintype.card_fin,code_card]
  rfl

end
end CrystalCount

open CrystalCount
theorem OMA.solution : type_of% @OMA.S_mo_127213.main := by
  classical
  intro d _ S hc hp
  have codes (G : S) : ∃ v : Word d (steps d), equivalent G.val (built v) :=
    cover (hc _ G.property)
  choose f h using codes
  have inj : Function.Injective f := by
    intro x y e
    apply Subtype.ext
    by_contra ne
    have he := h x
    rw [e] at he
    exact hp x.property y.property ne (eq_trans he (eq_symm (h y)))
  have fin : Finite S := Finite.of_injective f inj
  refine ⟨Set.finite_coe_iff.mp fin,?_⟩
  have b := Nat.card_le_card_of_injective f inj
  rwa [Nat.card_coe_set_eq,Nat.card_eq_fintype_card,count] at b
