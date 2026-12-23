import OMAStatements.S_mo_358484
import Mathlib

/-!
# No universal rate for a pair of Schottky orbits

Source: https://mathoverflow.net/questions/358484
Credit: @Cameron-Lyons

There is no rate in the index n. The group, the endpoints, the common
nonperiodic limit and thus the Hausdorff dimension can all be kept fixed.
The two endpoint images can be made to approach one another at any
prescribed rate up to fixed factors, with no repeated group elements
and no inverse pair. The result is for the sequence in the question,
without an extra parametrization by word length or displacement.

Our matrices A,B,C pair six disjoint isometric disks. The generator A
fixes 0 and 1. On I = [0,1] the other two maps have disjoint, contracting
images in the interior. For h built from B and C let J(h)=hI. The width
is 1/(d(c+d)) where c,d are the bottom row of h. A direct comparison of
these rows shows that each child interval has between 1/4096 and 1/2 of
the parent's width. At each stage choose one of the two children to
avoid the next fixed point on a countable list. Nested compactness gives
a limit ξ fixed by no nonidentity group element.

For any given scale use the first child whose width is at most that
scale. Since we can append as many copies of A on the right as desired
without changing either endpoint, we can always make the bottom right
entries of successive matrices positive and strictly decreasing. Their
images of I lie in its interior, so the set is primitive in the sense
of the question. All starting points of I converge to the same ξ.
For u > 0 in I even the separation of the images of 0 and u has the
prescribed scale up to constants depending on u. In particular taking
u = ξ gives pairwise distinct second orbit values, by orbit_injective.

For background on the disk definition and the purely loxodromic
property see B. Maskit, A characterization of Schottky groups.
-/

namespace OMA.S_mo_358484

open Filter Set Function
open scoped Topology BigOperators MatrixGroups Matrix

noncomputable section

/-! ## Fractional linear transformations -/

section

variable {g h : Mob} {x y : ℝ}

lemma entry_mul (g h : Mob) (i j : Fin 2) :
    (g*h) i j = g i 0 * h 0 j + g i 1 * h 1 j := by
  change ((g : Matrix (Fin 2) (Fin 2) ℝ) * (h : Matrix (Fin 2) (Fin 2) ℝ)) i j = _
  simp only [Matrix.mul_apply, Fin.sum_univ_two]

lemma entry_neg (g : Mob) (i j : Fin 2) : (-g) i j = -(g i j) := rfl

lemma ddet (g : Mob) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  simpa only [Matrix.det_fin_two] using g.property

lemma delta (g : Mob) (hx : den g x ≠ 0) (hy : den g y ≠ 0) :
    act g y - act g x = (y-x)/(den g y * den g x) := by
  rw [act,act]
  field_simp
  unfold den
  linear_combination (y-x) * ddet g

lemma den_comp (g : Mob) (hh : den h x ≠ 0) :
    den (g*h) x = den g (act h x) * den h x := by
  rw [den,entry_mul,entry_mul,den,act]
  field_simp
  unfold den
  ring

lemma act_comp (g : Mob) (hh : den h x ≠ 0) :
    act (g*h) x = act g (act h x) := by
  have hn : (g*h) 0 0*x + (g*h) 0 1 = (g 0 0 * act h x + g 0 1)*den h x := by
    rw [entry_mul,entry_mul,act]
    field_simp
    unfold den
    ring
  rw [act,hn,den_comp g hh,mul_div_mul_right _ _ hh]
  rfl

lemma scalar_zero (hg : scalar g) : act g 0 = 0 := by
  rcases hg with rfl|rfl <;> norm_num [act,den,entry_neg, Matrix.SpecialLinearGroup.coe_one]

lemma A_mem : A ∈ Gamma := Subgroup.subset_closure (mem_range.mpr ⟨0,rfl⟩)
lemma B_mem : B ∈ Gamma := Subgroup.subset_closure (mem_range.mpr ⟨1,rfl⟩)
lemma C_mem : C ∈ Gamma := Subgroup.subset_closure (mem_range.mpr ⟨2,rfl⟩)

lemma A_ends : fixes A 0 ∧ fixes A 1 := by norm_num [fixes,A,act,den]

lemma A_ns : ¬scalar A := by
  rintro (h|h) <;> have ha := congrArg (fun m : Mob => m 0 0) h <;>
    norm_num [entry_neg,Matrix.SpecialLinearGroup.coe_one,A] at ha

end

/-! ## Certification of the six disjoint disks -/

lemma gen_pos (i : Fin 3) : 0 < gen i 1 0 := by
  fin_cases i
  · change 0 < (99:ℝ)/10; norm_num
  · change (0:ℝ) < 8; norm_num
  · change (0:ℝ) < 8; norm_num

lemma disks_apart (i j : Fin 3 × Bool) (h : i ≠ j) :
    radius i + radius j < |center i - center j| := by
  rcases i with ⟨i,b⟩
  rcases j with ⟨j,d⟩
  fin_cases i <;> fin_cases j <;> cases b <;> cases d <;>
    simp [radius,center,gen] at h ⊢ <;> norm_num [A,B,C]

lemma mob_polar (g : Mob) (hc : 0 < g 1 0) (z : ℂ)
    (hz : z ≠ ((-g 1 1 / g 1 0 : ℝ) : ℂ)) :
    ‖complexAct g z - ((g 0 0/g 1 0 : ℝ) : ℂ)‖ *
      ‖z - ((-g 1 1 / g 1 0 : ℝ) : ℂ)‖ = ((g 1 0)⁻¹)^2 := by
  have hc' : (g 1 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  push_cast at hz
  have hd : (g 1 0 : ℂ)*z + g 1 1 ≠ 0 := by
    intro he
    apply hz
    rw [eq_div_iff hc']
    linear_combination he
  have he : (complexAct g z - ((g 0 0/g 1 0 : ℝ) : ℂ)) *
      (z - ((-g 1 1 / g 1 0 : ℝ) : ℂ)) = -((g 1 0 : ℂ)⁻¹)^2 := by
    have hdet := congrArg Complex.ofReal (ddet g)
    unfold complexAct
    push_cast at hdet ⊢
    have hf : z - -(g 1 1 : ℂ) / g 1 0 = ((g 1 0 : ℂ)*z + g 1 1)/g 1 0 := by
      field_simp; ring
    rw [hf,div_sub_div _ _ hd hc',div_mul_div_comm]
    rw [mul_assoc ((g 1 0 : ℂ)*z+g 1 1),mul_comm _ ((g 1 0 : ℂ)*z+g 1 1),
      mul_div_mul_left _ _ hd]
    field_simp
    linear_combination -hdet
  rw [← norm_mul,he,norm_neg,norm_pow,norm_inv,Complex.norm_of_nonneg hc.le]

lemma schottky_proof : schottky := ⟨gen_pos,disks_apart,fun i => mob_polar _ (gen_pos i)⟩

/-! ## Avoiding every fixed point in the group -/

section

variable {x y z : ℝ} {g : Mob}

def decode (l : List (Fin 3 × Bool)) : Mob :=
  (l.map (fun p => if p.2 then gen p.1 else (gen p.1)⁻¹)).prod

lemma Gamma_count : (Gamma : Set Mob).Countable := by
  apply (Set.countable_range decode).mono
  intro g hg
  induction hg using Subgroup.closure_induction_left with
  | one => exact ⟨[],rfl⟩
  | mul_left x hx y _ ih =>
    obtain ⟨i,rfl⟩ := hx
    obtain ⟨l,rfl⟩ := ih
    exact ⟨(i,true)::l,rfl⟩
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨i,rfl⟩ := hx
    obtain ⟨l,rfl⟩ := ih
    exact ⟨(i,false)::l,rfl⟩

lemma fixed_eq (hx : fixes g x) : g 0 0 * x + g 0 1 = x * (g 1 0*x + g 1 1) :=
  (div_eq_iff hx.1).mp hx.2

lemma fixed_pair (hx : fixes g x) (hy : fixes g y) (hne : x ≠ y) :
    g 0 0 - g 1 1 = g 1 0 * (x+y) := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  linear_combination fixed_eq hx - fixed_eq hy

lemma fixed_three (hx : fixes g x) (hy : fixes g y) (hz : fixes g z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : scalar g := by
  have hx' := fixed_pair hx hy hxy
  have hc : g 1 0 = 0 := by
    have he : (z-y)*g 1 0 = 0 := by linear_combination hx' - fixed_pair hx hz hxz
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hyz.symm)
  have ha : g 0 0 = g 1 1 := by rw [hc,zero_mul] at hx'; exact sub_eq_zero.mp hx'
  have hb : g 0 1 = 0 := by
    have he := fixed_eq hx
    rw [ha,hc] at he
    linarith
  have hd : g 1 1 ^ 2 = 1 := by
    have he := ddet g
    rw [ha,hc] at he; linarith
  rcases sq_eq_one_iff.mp hd with hp|hp
  · left
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [ha,hb,hc,hp,Matrix.SpecialLinearGroup.coe_one]
  · right
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [ha,hb,hc,hp,entry_neg,Matrix.SpecialLinearGroup.coe_one]

lemma fixed_count (g : Mob) : {z | ¬ scalar g ∧ fixes g z}.Countable := by
  let D := {z | ¬ scalar g ∧ fixes g z}
  by_cases hd : D.Subsingleton
  · exact hd.countable
  obtain ⟨x,hx,y,hy,hne⟩ := not_subsingleton_iff.mp hd
  apply ((finite_singleton y).insert x).countable.mono
  intro z hz
  simp only [mem_insert_iff,mem_singleton_iff]
  by_contra! hn
  exact hz.1 (fixed_three hx.2 hy.2 hz.2 hne hn.1.symm hn.2.symm)

lemma list_fixed :
    ∃ r : ℕ → ℝ, ∀ g ∈ Gamma, ¬ scalar g → ∀ z, fixes g z → z ∈ range r := by
  let S := ⋃ g ∈ (Gamma : Set Mob), {z | ¬ scalar g ∧ fixes g z}
  have hc : S.Countable := Gamma_count.biUnion (fun g _ => fixed_count g)
  have he (g : Mob) (hg : g ∈ Gamma) (hs : ¬ scalar g) (z : ℝ) (hz : fixes g z) :
      z ∈ S := mem_iUnion₂.mpr ⟨g,hg,hs,hz⟩
  obtain ⟨r,hr⟩ := hc.exists_eq_range ⟨0,he A A_mem A_ns 0 A_ends.1⟩
  exact ⟨r,fun g hg hs z hz => hr ▸ he g hg hs z hz⟩

end

/-! ## Widths of positive real images -/

section

def J (g : Mob) := Icc (act g 0) (act g 1)
def width (g : Mob) := act g 1 - act g 0

structure Good (g : Mob) : Prop where
  mem : g ∈ Gamma
  ac : 0 ≤ g 0 0
  cc : 0 ≤ g 1 0
  dc : 0 < g 1 1
  left : 0 ≤ act g 0
  right : act g 1 ≤ 1

structure Slim (g : Mob) : Prop extends Good g where
  thin : g 1 0 ≤ g 1 1

structure Inside (g : Mob) : Prop extends Good g where
  lo : 0 < act g 0
  hi : act g 1 < 1

variable {g h : Mob} {x y : ℝ}

lemma Good.pos (hg : Good g) (hx : 0 ≤ x) : 0 < den g x :=
  add_pos_of_nonneg_of_pos (mul_nonneg hg.cc hx) hg.dc

lemma Good.mono (hg : Good g) (hx : 0 ≤ x) (hy : x < y) : act g x < act g y := by
  rw [← sub_pos,delta g (hg.pos hx).ne' (hg.pos (hx.trans hy.le)).ne']
  exact div_pos (sub_pos.mpr hy) (mul_pos (hg.pos (hx.trans hy.le)) (hg.pos hx))

lemma Good.img (hg : Good g) (hx : x ∈ Icc (0:ℝ) 1) : act g x ∈ J g := by
  constructor
  · rcases hx.1.eq_or_lt with he|hl
    · exact he ▸ le_rfl
    · exact (hg.mono le_rfl hl).le
  · rcases hx.2.eq_or_lt with he|hl
    · rw [he]
    · exact (hg.mono hx.1 hl).le

lemma Good.unit (hg : Good g) : J g ⊆ Icc 0 1 := Icc_subset_Icc hg.left hg.right

lemma Good.width_pos (hg : Good g) : 0 < width g := sub_pos.mpr (hg.mono le_rfl zero_lt_one)

lemma Good.width_eq (hg : Good g) : width g = 1 / ((g 1 0+g 1 1)*g 1 1) := by
  rw [width,delta g (hg.pos le_rfl).ne' (hg.pos zero_le_one).ne']
  simp only [den,mul_zero,mul_one,zero_add,sub_zero]

lemma Good.lower (hg : Good g) (hx : x ∈ Icc (0:ℝ) 1) :
    x * width g ≤ act g x - act g 0 := by
  rw [hg.width_eq,delta g (hg.pos le_rfl).ne' (hg.pos hx.1).ne',sub_zero,
    mul_one_div,show den g 0 = g 1 1 by simp [den]]
  exact div_le_div_of_nonneg_left hx.1 (mul_pos (hg.pos hx.1) hg.dc)
    (mul_le_mul_of_nonneg_right (add_le_add_left
      (mul_le_of_le_one_right hg.cc hx.2) _) hg.dc.le)

lemma Inside.sub (hg : Inside g) : J g ⊆ Ioo 0 1 :=
  fun _ hx => ⟨hg.lo.trans_le hx.1, hx.2.trans_lt hg.hi⟩

lemma Inside.ns (hg : Inside g) : ¬ scalar g :=
  fun he => hg.lo.ne' (scalar_zero he)

lemma Inside.prod_ns (hg : Inside g) (hh : Inside h) : ¬ scalar (g*h) := by
  intro he
  have hv := scalar_zero he
  rw [act_comp g (hh.pos le_rfl).ne'] at hv
  exact (hg.lo.trans (hg.mono le_rfl hh.lo)).ne' hv

end

/-! ## Composition and disjoint branches -/

section

variable {g h : Mob}

lemma Good.bc (hg : Good g) : 0 ≤ g 0 1 := by
  have hh := hg.left
  rw [act,den,mul_zero,mul_zero,zero_add,zero_add] at hh
  simpa only [zero_mul] using (le_div_iff₀ hg.dc).mp hh

lemma Good.prod (hg : Good g) (hh : Good h) : Good (g*h) := by
  have hl := hg.img (show act h 0 ∈ Icc (0:ℝ) 1 from hh.unit
    ⟨le_rfl,(hh.mono le_rfl zero_lt_one).le⟩)
  have hr := hg.img (show act h 1 ∈ Icc (0:ℝ) 1 from hh.unit
    ⟨(hh.mono le_rfl zero_lt_one).le,le_rfl⟩)
  refine ⟨Gamma.mul_mem hg.mem hh.mem,?_,?_,?_,?_,?_⟩
  · rw [entry_mul]
    exact add_nonneg (mul_nonneg hg.ac hh.ac) (mul_nonneg hg.bc hh.cc)
  · rw [entry_mul]
    exact add_nonneg (mul_nonneg hg.cc hh.ac) (mul_nonneg hg.dc.le hh.cc)
  · rw [entry_mul]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hg.cc hh.bc) (mul_pos hg.dc hh.dc)
  · rw [act_comp g (hh.pos le_rfl).ne']
    exact hg.left.trans hl.1
  · rw [act_comp g (hh.pos zero_le_one).ne']
    exact hr.2.trans hg.right

lemma Good.prod_inside (hg : Good g) (hh : Inside h) : Inside (g*h) := by
  refine ⟨hg.prod hh.toGood,?_,?_⟩
  · rw [act_comp g (hh.pos le_rfl).ne']
    exact hg.left.trans_lt (hg.mono le_rfl hh.lo)
  · rw [act_comp g (hh.pos zero_le_one).ne']
    exact (hg.mono (hh.left.trans (hh.mono le_rfl zero_lt_one).le) hh.hi).trans_le hg.right

lemma Good.prod_sub (hg : Good g) (hh : Good h) : J (g*h) ⊆ J g := by
  unfold J
  rw [act_comp g (hh.pos le_rfl).ne',act_comp g (hh.pos zero_le_one).ne']
  exact Icc_subset_Icc (hg.img (hh.unit ⟨le_rfl,(hh.mono le_rfl zero_lt_one).le⟩)).1
    (hg.img (hh.unit ⟨(hh.mono le_rfl zero_lt_one).le,le_rfl⟩)).2

lemma one_slim : Slim 1 := by
  refine ⟨⟨Gamma.one_mem,?_,?_,?_,?_,?_⟩,?_⟩ <;>
    norm_num [act,den,Matrix.SpecialLinearGroup.coe_one]

lemma A_good : Good A := by
  refine ⟨A_mem,?_,?_,?_,A_ends.1.2.ge,A_ends.2.2.le⟩ <;> norm_num [A]

lemma B_inside : Inside B := by
  refine ⟨⟨B_mem,?_,?_,?_,?_,?_⟩,?_,?_⟩ <;> norm_num [act,den,B]

lemma C_inside : Inside C := by
  refine ⟨⟨C_mem,?_,?_,?_,?_,?_⟩,?_,?_⟩ <;> norm_num [act,den,C]

lemma apart (hg : Good g) (z : ℝ) : ¬(z ∈ J (g*B) ∧ z ∈ J (g*C)) := by
  rintro ⟨hb,hc⟩
  have hv := hc.1.trans hb.2
  rw [act_comp g (C_inside.pos le_rfl).ne',act_comp g (B_inside.pos zero_le_one).ne'] at hv
  exact (hg.mono (by norm_num [act,den,B]) (by norm_num [act,den,B,C])).not_ge hv

end

/-! ## Two-sided control of each change in scale -/

section

variable {g h : Mob}

lemma width_control (hg : Slim g) (hh : Good h)
    (hl : 16*g 1 1 ≤ h 1 1) (hu : h 1 1 ≤ 42*g 1 1) (hv : h 1 0 ≤ h 1 1) :
    width g / 4096 ≤ width h ∧ width h ≤ width g / 2 := by
  have hd := hg.dc
  have hc := hg.cc
  have hd' := hh.dc
  have hc' := hh.cc
  have he : (g 1 0+g 1 1)*g 1 1 ≤ 2*(g 1 1)^2 := by nlinarith [hg.thin]
  have hf : (h 1 0+h 1 1)*h 1 1 ≤ 2*(h 1 1)^2 := by nlinarith
  have hx : (g 1 1)^2 ≤ (g 1 0+g 1 1)*g 1 1 := by nlinarith
  have hy : (h 1 1)^2 ≤ (h 1 0+h 1 1)*h 1 1 := by nlinarith
  rw [hg.width_eq,hh.width_eq]
  constructor
  · field_simp
    nlinarith [sq_le_sq₀ hd'.le (by positivity : 0 ≤ 42 * g 1 1) |>.mpr hu]
  · field_simp
    nlinarith [sq_le_sq₀ (by positivity : 0 ≤ 16 * g 1 1) hd'.le |>.mpr hl]

lemma next_bounds (hg : Slim g) (hh : h = B ∨ h = C) :
    Slim (g*h) ∧ Inside (g*h) ∧ J (g*h) ⊆ J g ∧
    width g / 4096 ≤ width (g*h) ∧ width (g*h) ≤ width g / 2 := by
  have hi : Inside h := by rcases hh with rfl|rfl; exact B_inside; exact C_inside
  have hi' := hg.prod_inside hi
  have hc := hg.cc
  have hd := hg.dc
  have hl := hg.thin
  have hw : 16*g 1 1 ≤ (g*h) 1 1 ∧ (g*h) 1 1 ≤ 42*g 1 1 ∧ (g*h) 1 0 ≤ (g*h) 1 1 := by
    rcases hh with rfl|rfl <;> rw [entry_mul,entry_mul] <;>
      norm_num [B,C] <;> refine ⟨?_,?_,?_⟩ <;> linarith
  exact ⟨⟨hi'.toGood,hw.2.2⟩,hi',hg.prod_sub hi.toGood,
    width_control hg hi'.toGood hw.1 hw.2.1 hw.2.2⟩

def branch (g : Mob) (z : ℝ) : Mob := by
  classical
  exact if z ∈ J (g*B) then g*C else g*B

lemma branch_spec (hg : Slim g) (z : ℝ) :
    Slim (branch g z) ∧ Inside (branch g z) ∧ J (branch g z) ⊆ J g ∧
    width g / 4096 ≤ width (branch g z) ∧ width (branch g z) ≤ width g / 2 ∧
    z ∉ J (branch g z) := by
  unfold branch
  split
  next he =>
    obtain ⟨hs,hi,hj,h1,h2⟩ := next_bounds (h := C) hg (Or.inr rfl)
    exact ⟨hs,hi,hj,h1,h2,fun hc => apart hg.toGood z ⟨he,hc⟩⟩
  next he =>
    obtain ⟨hs,hi,hj,h1,h2⟩ := next_bounds (h := B) hg (Or.inl rfl)
    exact ⟨hs,hi,hj,h1,h2,he⟩

end

/-! ## A common limit and all prescribed scales -/

def chain (r : ℕ → ℝ) : ℕ → Mob
  | 0 => 1
  | n+1 => branch (chain r n) (r n)

lemma slim_chain (r : ℕ → ℝ) (n : ℕ) : Slim (chain r n) := by
  induction n with
  | zero => exact one_slim
  | succ n ih => exact (branch_spec ih (r n)).1

lemma chain_spec (r : ℕ → ℝ) (n : ℕ) :
    Inside (chain r (n+1)) ∧ J (chain r (n+1)) ⊆ J (chain r n) ∧
    width (chain r n) / 4096 ≤ width (chain r (n+1)) ∧
    width (chain r (n+1)) ≤ width (chain r n) / 2 ∧ r n ∉ J (chain r (n+1)) :=
  (branch_spec (slim_chain r n) (r n)).2

lemma width_one (r : ℕ → ℝ) : width (chain r 0) = 1 := by
  rw [chain,one_slim.width_eq]
  norm_num [Matrix.SpecialLinearGroup.coe_one]

lemma upper_chain (r : ℕ → ℝ) (n : ℕ) : width (chain r n) ≤ (1/2:ℝ)^n := by
  induction n with
  | zero => rw [width_one,pow_zero]
  | succ n ih =>
    rw [pow_succ]
    linarith [(chain_spec r n).2.2.2.1]

lemma chain_limit (r : ℕ → ℝ) : ∃ ξ, ∀ n, ξ ∈ J (chain r n) := by
  obtain ⟨ξ,h⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => J (chain r n)) (fun n => (chain_spec r n).2.1)
    (fun n => nonempty_Icc.mpr ((slim_chain r n).mono le_rfl zero_lt_one).le)
    isCompact_Icc (fun _ => isClosed_Icc)
  exact ⟨ξ,mem_iInter.mp h⟩

def fits (ξ ε : ℝ) (g : Mob) :=
  Inside g ∧ ξ ∈ J g ∧ ε / 4096 ≤ width g ∧ width g ≤ ε

lemma scale_chain {r : ℕ → ℝ} {ξ ε : ℝ} (hξ : ∀ n, ξ ∈ J (chain r n))
    (he : 0 < ε) (hu : ε ≤ 1) : ∃ g, fits ξ ε g := by
  classical
  have hl := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num)
  have hx : ∃ n, width (chain r (n+1)) ≤ ε := by
    obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds he)).exists
    refine ⟨n,(chain_spec r n).2.2.2.1.trans ?_⟩
    linarith [upper_chain r n]
  let n := Nat.find hx
  have ha : ε ≤ width (chain r n) := by
    rcases Nat.eq_zero_or_pos n with h|h
    · rw [h,width_one]; exact hu
    · have hv := Nat.find_min hx (m := n-1) (show n-1 < n by omega)
      rw [Nat.sub_add_cancel h] at hv
      exact (lt_of_not_ge hv).le
  refine ⟨chain r (n+1),(chain_spec r n).1,hξ _,?_,Nat.find_spec hx⟩
  exact (div_le_div_of_nonneg_right ha (by norm_num)).trans (chain_spec r n).2.2.1

lemma target_exists : ∃ ξ : ℝ, ξ ∈ Ioo (0:ℝ) 1 ∧
    (∀ g ∈ Gamma, ¬ scalar g → ¬ fixes g ξ) ∧
    ∀ e : ℝ, 0 < e → e ≤ 1 → ∃ g, fits ξ e g := by
  obtain ⟨r,hr⟩ := list_fixed
  obtain ⟨ξ,hξ⟩ := chain_limit r
  refine ⟨ξ,(chain_spec r 0).1.sub (hξ 1),?_,fun _ => scale_chain hξ⟩
  intro g hg hs hf
  obtain ⟨n,hn⟩ := hr g hg hs ξ hf
  exact (chain_spec r n).2.2.2.2 (hn.symm ▸ hξ (n+1))

/-! ## An injective sequence with no inverse pair -/

section

variable {ξ e : ℝ} {g : Mob}

lemma fits.pad (hg : fits ξ e g) : fits ξ e (g*A) := by
  obtain ⟨hi,hξ,hl,hu⟩ := hg
  have h0 := act_comp g A_ends.1.1
  have h1 := act_comp g A_ends.2.1
  rw [A_ends.1.2] at h0
  rw [A_ends.2.2] at h1
  refine ⟨⟨hi.prod A_good,h0.symm ▸ hi.lo,h1.symm ▸ hi.hi⟩,?_⟩
  simpa only [J,width,h0,h1] using (show ξ ∈ J g ∧ e/4096 ≤ width g ∧ width g ≤ e from
    ⟨hξ,hl,hu⟩)

lemma fits.pad_many (hg : fits ξ e g) (n : ℕ) :
    fits ξ e (g * A^n) ∧ (g * A^n) 1 1 = g 1 1 * (1/10:ℝ)^n := by
  induction n with
  | zero => simpa using hg
  | succ n ih =>
    rw [pow_succ,← mul_assoc]
    refine ⟨ih.1.pad,?_⟩
    rw [entry_mul,ih.2,pow_succ]
    norm_num [A]
    ring

lemma fits.smaller (hg : fits ξ e g) (δ : ℝ) :
    ∃ h, fits ξ e h ∧ (0 < δ → h 1 1 < δ) := by
  by_cases hd : 0 < δ
  · have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/10 by norm_num)
      (by norm_num)).const_mul (g 1 1)
    rw [mul_zero] at ht
    obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hd)).exists
    exact ⟨_,(hg.pad_many n).1,fun _ => (hg.pad_many n).2.trans_lt hn⟩
  · exact ⟨g,hg,fun h => (hd h).elim⟩

lemma fit_sequence (ε : ℕ → ℝ) (hs : ∀ n, ∃ g, fits ξ (ε n) g) :
    ∃ g : ℕ → Mob, primitive g ∧ ∀ n, fits ξ (ε n) (g n) := by
  have hb (n : ℕ) (δ : ℝ) : ∃ h, fits ξ (ε n) h ∧ (0 < δ → h 1 1 < δ) := by
    obtain ⟨g,hg⟩ := hs n
    exact hg.smaller δ
  choose H hH using hb
  let g : ℕ → Mob := Nat.rec (H 0 1) (fun n h => H (n+1) (h 1 1))
  have hg (n : ℕ) : fits ξ (ε n) (g n) := by
    cases n with
    | zero => exact (hH 0 1).1
    | succ n => exact (hH (n+1) ((g n) 1 1)).1
  have hm : StrictAnti (fun n => (g n) 1 1) := strictAnti_nat_of_succ_lt (fun n =>
    (hH (n+1) ((g n) 1 1)).2 (hg n).1.dc)
  refine ⟨g,⟨fun n => ⟨(hg n).1.mem,(hg n).1.ns⟩,?_,fun n m =>
    (hg n).1.prod_ns (hg m).1⟩,hg⟩
  intro n m hne
  refine ⟨fun he => hne (hm.injective (congrArg (fun h : Mob => h 1 1) he)),?_⟩
  intro he
  have hl := (hg n).1.dc
  rw [he,entry_neg] at hl
  linarith [(hg m).1.dc]

end

/-! ## Membership in the limit set and convergence of the two orbits -/

section

variable {ξ e u : ℝ} {g : Mob}

lemma Good.has_fixed (hg : Good g) : ∃ z ∈ J g, fixes g z := by
  have hc : ContinuousOn (act g) (Icc (0:ℝ) 1) := by
    unfold act
    apply ContinuousOn.div (by fun_prop) (by unfold den; fun_prop)
    exact fun z hz => (hg.pos hz.1).ne'
  obtain ⟨z,hz,he⟩ := exists_mem_Icc_isFixedPt_of_mapsTo hc zero_le_one
    (fun _ hu => hg.unit (hg.img hu))
  exact ⟨z,he ▸ hg.img hz,(hg.pos hz.1).ne',he⟩

lemma fits.dist_le (hg : fits ξ e g) (hu : u ∈ J g) : dist ξ u ≤ e := by
  rw [Real.dist_eq,abs_sub_le_iff]
  have hj := hg.2.1
  have hw := hg.2.2.2
  unfold width at hw
  constructor <;> linarith [hj.1,hj.2,hu.1,hu.2]

lemma fits_mem (hs : ∀ e : ℝ, 0 < e → e ≤ 1 → ∃ g, fits ξ e g) : ξ ∈ limitSet := by
  apply Metric.mem_closure_iff.mpr
  intro δ hδ
  obtain ⟨g,hg⟩ := hs (min 1 (δ/2)) (by positivity) (min_le_left _ _)
  obtain ⟨z,hz,hf⟩ := hg.1.has_fixed
  exact ⟨z,⟨g,hg.1.mem,hg.1.ns,hf⟩,(hg.dist_le hz).trans_lt
    ((min_le_right _ _).trans_lt (half_lt_self hδ))⟩

lemma fits.limit {h : ℕ → Mob} {ε : ℕ → ℝ}
    (hg : ∀ n, fits ξ (ε n) (h n)) (he : Tendsto ε atTop (𝓝 0)) (hu : u ∈ Icc (0:ℝ) 1) :
    Tendsto (fun n => act (h n) u) atTop (𝓝 ξ) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun _ => dist_nonneg) _ he
  intro n
  rw [dist_comm]
  exact (hg n).dist_le ((hg n).1.img hu)

lemma fits.two_sided (hg : fits ξ e g) : e / 4096 ≤ |act g 1 - act g 0| ∧
    |act g 1 - act g 0| ≤ e := by
  rw [← width,abs_of_pos hg.1.width_pos]
  exact hg.2.2

lemma fits.full (hg : fits ξ e g) (hu : u ∈ Icc (0:ℝ) 1) : 0 < den g u ∧
    u * e / 4096 ≤ act g u - act g 0 ∧ act g u - act g 0 ≤ e := by
  rw [mul_div_assoc]
  exact ⟨hg.1.pos hu.1,(mul_le_mul_of_nonneg_left hg.2.2.1 hu.1).trans (hg.1.lower hu),
    (sub_le_sub (hg.1.img hu).2 (le_refl (act g 0))).trans hg.2.2.2⟩

end

/-! ## Distinct values in the second orbit -/

/-- If we start the second orbit at the target, even the orbit values
are pairwise distinct. This is stronger than distinctness of the maps. -/
lemma orbit_injective {ξ : ℝ} {g : ℕ → Mob}
    (hf : ∀ h ∈ Gamma, ¬ scalar h → ¬ fixes h ξ) (hp : primitive g)
    (hd : ∀ i, den (g i) ξ ≠ 0) : Injective (fun i => act (g i) ξ) := by
  intro i j he
  change act (g i) ξ = act (g j) ξ at he
  by_contra hij
  have hmem := Gamma.mul_mem (Gamma.inv_mem (hp.1 j).1) (hp.1 i).1
  have hs : ¬ scalar ((g j)⁻¹ * g i) := by
    rintro (h|h)
    · exact (hp.2.1 i j hij).1 (by simpa using (inv_mul_eq_iff_eq_mul.mp h))
    · exact (hp.2.1 i j hij).2 (by simpa using (inv_mul_eq_iff_eq_mul.mp h))
  have h1 : den (1 : Mob) ξ = 1 := by simp [den,Matrix.SpecialLinearGroup.coe_one]
  have h2 : act (1 : Mob) ξ = ξ := by simp [act,h1,Matrix.SpecialLinearGroup.coe_one]
  have h3 : den (g j)⁻¹ (act (g j) ξ) * den (g j) ξ = 1 := by
    rw [← den_comp _ (hd j),inv_mul_cancel,h1]
  apply hf _ hmem hs
  constructor
  · rw [den_comp _ (hd i),he]
    exact mul_ne_zero (left_ne_zero_of_mul (h3.trans_ne one_ne_zero)) (hd i)
  · rw [act_comp _ (hd i),he,← act_comp _ (hd j),inv_mul_cancel,h2]

end

end OMA.S_mo_358484

open OMA.S_mo_358484

theorem OMA.solution : type_of% @OMA.S_mo_358484.main := by
  obtain ⟨ξ,hξ,hne,hs⟩ := target_exists
  refine ⟨schottky_proof,A_mem,A_ends.1,A_ends.2,subset_closure ⟨A,A_mem,A_ns,A_ends.1⟩,
    subset_closure ⟨A,A_mem,A_ns,A_ends.2⟩,ξ,fits_mem hs,hξ.1,hξ.2,hne,?_⟩
  intro ε hb he
  obtain ⟨g,hg,hf⟩ := fit_sequence ε (fun n => hs _ (hb n).1 (hb n).2)
  exact ⟨g,hg,fun _ hu => fits.limit hf he hu,fun n => (hf n).two_sided,
    fun n _ hu => (hf n).full hu⟩
