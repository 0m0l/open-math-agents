import OMAStatements.S_mo_503885

/-!
# Stability of an almost idempotent probability measure

Source: https://mathoverflow.net/questions/503885
Credit: @tharunekam

A fractional level set at mass two thirds determines a clipped density.
Its translation overlap has a gap, giving a subgroup on which the
probability measure is nearly uniform. The weighted estimates give a
total-variation bound of 233/51 times the convolution defect.
-/

noncomputable section

namespace MO503885

open Finset OMA.S_mo_503885

def tv {G : Type} [Fintype G] (μ ν : G → ℝ) : ℝ := l1 (fun x ↦ μ x - ν x) / 2

def mass {G : Type*} [Fintype G] (μ : G → ℝ) : ℝ := ∑ x, μ x

def pair {G : Type*} [Fintype G] (μ f : G → ℝ) : ℝ := ∑ x, μ x * f x

/-- A clipped density whose heavy-level excess is supported where the density equals one. -/
structure Clipping {G : Type} [Group G] [Fintype G] (μ : G → ℝ) where
  h : ℝ
  f : G → ℝ
  r : G → ℝ
  hpos : 0 < h
  f0 : ∀ x, 0 ≤ f x
  f1 : ∀ x, f x ≤ 1
  r0 : ∀ x, 0 ≤ r x
  split : ∀ x, μ x = h * f x + r x
  onexcess : ∀ x, r x * f x = r x
  a_eq : h * mass f = 1 - mass r
  beta_le : mass r ≤ 3/20
  budget : (1/3 : ℝ) * mass r + (2/3 - mass r) * (h * ∑ x, f x*(1-f x)) ≤
      tv μ (convo μ μ)

end MO503885

namespace MO503885

open Finset

/-- Split a tied mass level to obtain a weighted upper set containing exactly p. -/
theorem exists_weighted_quantile {ι : Type*} [Fintype ι] (μ : ι → ℝ)
    (hpos : ∀ i, 0 ≤ μ i) (hm : ∑ i, μ i = 1) (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) :
    ∃ (h : ℝ) (W : ι → ℝ), 0 < h ∧ (∀ i, 0 ≤ W i ∧ W i ≤ 1) ∧
      (∀ i, h < μ i → W i = 1) ∧ (∀ i, μ i < h → W i = 0) ∧
      ∑ i, W i * μ i = p := by
  classical
  let support := univ.filter (fun i ↦ 0 < μ i)
  have hs : support.Nonempty := by
    by_contra! he
    have hzero : ∀ i, μ i = 0 := by
      intro i
      by_contra hn
      have his : i ∈ support := mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne (hpos i) (Ne.symm hn)⟩
      simp [he] at his
    simp [hzero] at hm
  let mass (t : ℝ) := ∑ i ∈ univ.filter (fun i ↦ t ≤ μ i), μ i
  let good := support.filter (fun i ↦ p ≤ mass (μ i))
  have hgood : good.Nonempty := by
    obtain ⟨i,hi,hmin⟩ := support.exists_min_image μ hs
    refine ⟨i,mem_filter.mpr ⟨hi,?_⟩⟩
    have hfull : mass (μ i) = ∑ j, μ j := by
      apply Finset.sum_subset_zero_on_sdiff (filter_subset _ _) _ (fun _ _ ↦ rfl)
      intro j h
      have hji : ¬ μ i ≤ μ j := fun hc ↦ (mem_sdiff.mp h).2 (mem_filter.mpr ⟨mem_univ _,hc⟩)
      apply le_antisymm _ (hpos _)
      by_contra! hposj
      exact hji (hmin j (mem_filter.mpr ⟨mem_univ _,hposj⟩))
    simpa [hfull,hm] using hp1
  obtain ⟨u,hu,humax⟩ := good.exists_max_image μ hgood
  let h := μ u
  have h0 : 0 < h := (mem_filter.mp (mem_filter.mp hu).1).2
  let A := univ.filter (fun i ↦ h < μ i)
  let B := univ.filter (fun i ↦ h = μ i)
  let a := ∑ i ∈ A, μ i
  let b := ∑ i ∈ B, μ i
  have ha : a ≤ p := by
    by_cases hn : A.Nonempty
    · obtain ⟨i,hi,hmn⟩ := A.exists_min_image μ hn
      have hh : univ.filter (fun j ↦ μ i ≤ μ j) = A := by
        ext j
        simp only [A,mem_filter,mem_univ,true_and]
        exact ⟨fun hx ↦ lt_of_lt_of_le (mem_filter.mp hi).2 hx,
          fun hx ↦ hmn j (mem_filter.mpr ⟨mem_univ _,hx⟩)⟩
      have hnot : i ∉ good := fun hgi ↦ (mem_filter.mp hi).2.not_ge (humax i hgi)
      have hn' : ¬ p ≤ mass (μ i) := fun hc ↦ hnot (mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,h0.trans (mem_filter.mp hi).2⟩,hc⟩)
      rw [show mass (μ i)=a by simp [mass,a,hh]] at hn'
      exact le_of_lt (lt_of_not_ge hn')
    · simp [a,not_nonempty_iff_eq_empty.mp hn,hp.le]
  have hsplit : A ∪ B = univ.filter (fun i ↦ h ≤ μ i) := by
    ext i
    simp only [A,B,mem_union,mem_filter,mem_univ,true_and]
    exact ⟨fun hx ↦ hx.elim le_of_lt le_of_eq, fun hx ↦ hx.lt_or_eq⟩
  have hdis : Disjoint A B := by
    apply disjoint_left.mpr
    intro i hi hj
    exact (mem_filter.mp hi).2.ne (mem_filter.mp hj).2
  have hb : 0 < b := by
    apply Finset.sum_pos' (fun i _ ↦ hpos i)
    exact ⟨u,mem_filter.mpr ⟨mem_univ _,rfl⟩,h0⟩
  have hab : p ≤ a+b := by
    have hhu := (mem_filter.mp hu).2
    change p ≤ ∑ i ∈ univ.filter (fun j ↦ h ≤ μ j), μ i at hhu
    rwa [← hsplit,sum_union hdis] at hhu
  let t := (p-a)/b
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) hb.le
  have ht' : t ≤ 1 := (div_le_one hb).mpr (by linarith)
  let W := fun i ↦ if i ∈ A then (1:ℝ) else if i ∈ B then t else 0
  refine ⟨h,W,h0,?_,?_,?_,?_⟩
  · intro i
    by_cases hi : i∈A <;> by_cases hj : i∈B <;> simp [W,hi,hj,ht,ht']
  · intro i hi
    simp [W,A,hi]
  · intro i hi
    simp [W,A,B,hi.not_gt,hi.ne']
  · have hsum (i : ι) : W i*μ i = (if i∈A then μ i else 0) +
        t*(if i∈B then μ i else 0) := by
      by_cases hi : i∈A
      · have hj := disjoint_left.mp hdis hi
        simp [W,hi,hj]
      · by_cases hj : i∈B <;> simp [W,hi,hj]
    simp_rw [hsum,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    change a+t*b=p
    dsimp [t]
    field_simp
    ring

end MO503885

namespace MO503885

open Finset OMA.S_mo_503885

variable {G : Type} [Group G] [Fintype G]

theorem pair_convo (μ ν f : G → ℝ) :
    pair (convo μ ν) f = ∑ x, ∑ y, μ x * ν y * f (x*y) := by
  simp only [pair,convo,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simpa using (Equiv.sum_comp (Equiv.mulLeft x) (fun z ↦ μ x * ν (x⁻¹*z) * f z)).symm

theorem mass_convo (μ ν : G → ℝ) : mass (convo μ ν) = mass μ * mass ν := by
  have h := pair_convo μ ν (fun _ ↦ 1)
  simpa only [pair,mul_one, ← Finset.mul_sum, ← Finset.sum_mul, mass] using h

theorem convo_nonneg {μ ν : G → ℝ} (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ x, 0 ≤ ν x) :
    ∀ z, 0 ≤ convo μ ν z :=
  fun _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hμ _) (hν _)

omit [Group G] in
theorem pair_sub_le_tv {μ ν f : G → ℝ}
    (hm : mass μ = mass ν) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    pair μ f - pair ν f ≤ tv μ ν := by
  have hh (x : G) : 2 * (μ x-ν x)*f x ≤ |μ x-ν x| + (μ x-ν x) := by
    rcases le_total (μ x) (ν x) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (hf0 x)]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hf1 x))]
  have h := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ hh x
  simp only [mul_sub,sub_mul, mul_assoc, Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum] at h
  change (∑ i, μ i) = (∑ i, ν i) at hm
  rw [hm,sub_self,add_zero] at h
  dsimp [pair,tv,l1]
  linarith

omit [Group G] in
theorem tv_nonneg (μ ν : G → ℝ) : 0 ≤ tv μ ν := by
  unfold tv l1
  positivity

omit [Group G] in
theorem tv_comm (μ ν : G → ℝ) : tv μ ν = tv ν μ := by
  simp only [tv,l1,abs_sub_comm (μ _) (ν _)]

omit [Group G] in
theorem tv_triangle (μ ν η : G → ℝ) : tv μ η ≤ tv μ ν + tv ν η := by
  have h := Finset.sum_le_sum fun x (_:x ∈ Finset.univ) ↦ abs_sub_le (μ x) (ν x) (η x)
  rw [Finset.sum_add_distrib] at h
  unfold tv l1
  linarith

end MO503885

namespace MO503885

open Finset OMA.S_mo_503885

variable {G : Type} [Group G] [Fintype G]

def tri (u v W : G → ℝ) := ∑ x, ∑ y, u x*v y*W (x*y)

theorem tri_add_left (u v z W : G → ℝ) :
    tri (fun x ↦ u x+v x) z W = tri u z W + tri v z W := by
  simp [tri,add_mul,Finset.sum_add_distrib]

theorem tri_add_right (u v z W : G → ℝ) :
    tri u (fun x ↦ v x+z x) W = tri u v W + tri u z W := by
  simp [tri,mul_add,add_mul,Finset.sum_add_distrib]

theorem tri_le {u v u' v' W : G → ℝ}
    (hu : ∀ x, 0 ≤ u x) (hv0 : ∀ x, 0 ≤ v x)
    (hW : ∀ x, 0 ≤ W x) (hu' : ∀ x, u x ≤ u' x) (hv : ∀ x, v x ≤ v' x) :
    tri u v W ≤ tri u' v' W := by
  apply Finset.sum_le_sum
  intro x _
  apply Finset.sum_le_sum
  intro y _
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hu' x) (hv y) (hv0 y) ((hu x).trans (hu' x))) (hW _)

theorem row_sum (W : G → ℝ) (x : G) : ∑ y, W (x*y) = mass W :=
  Equiv.sum_comp (Equiv.mulLeft x) W

theorem col_sum (W : G → ℝ) (y : G) : ∑ x, W (x*y) = mass W :=
  Equiv.sum_comp (Equiv.mulRight y) W

theorem tri_const_right (r W : G → ℝ) (h : ℝ) :
    tri r (fun _ ↦ h) W = mass r * (h * mass W) := by
  simp only [tri,← Finset.mul_sum,row_sum,← Finset.sum_mul]
  simp only [mass]
  ring

theorem tri_const_left (r W : G → ℝ) (h : ℝ) :
    tri (fun _ ↦ h) r W = mass r * (h * mass W) := by
  unfold tri
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,col_sum,← Finset.sum_mul,← Finset.mul_sum]
  unfold mass
  ring

theorem tri_square (c W : G → ℝ) (hW : ∀ x, 0 ≤ W x) :
    tri c c W ≤ mass W * (∑ x, c x^2) := by
  have h2 := Finset.sum_le_sum fun x (_:x ∈ Finset.univ) ↦
    Finset.sum_le_sum fun y (_:y ∈ Finset.univ) ↦ mul_le_mul_of_nonneg_right
      (show 2*(c x*c y) ≤ c x^2+c y^2 by nlinarith [sq_nonneg (c x-c y)]) (hW (x*y))
  simp only [add_mul,Finset.sum_add_distrib] at h2
  have hleft : (∑ x, ∑ y, c x^2 * W (x*y)) = (∑ x, c x^2) * mass W := by
    simp only [← Finset.mul_sum, row_sum,Finset.sum_mul]
  have hright : (∑ x, ∑ y, c y^2 * W (x*y)) = (∑ x, c x^2) * mass W := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,col_sum,Finset.sum_mul]
  rw [hleft,hright] at h2
  have hscale : (∑ x, ∑ y, 2*(c x*c y)*W (x*y)) = 2*tri c c W := by
    simp only [tri, Finset.mul_sum, mul_assoc]
  rw [hscale] at h2
  nlinarith

theorem tri_unital (r W : G → ℝ) (hr : ∀ x, 0 ≤ r x) (hW : ∀ x, W x ≤ 1) :
    tri r r W ≤ mass r ^ 2 := by
  calc
    _ ≤ ∑ x, ∑ y, r x*r y*1 := Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
      mul_le_mul_of_nonneg_left (hW (x*y)) (mul_nonneg (hr x) (hr y))
    _ = _ := by simp only [mul_one, ← Finset.mul_sum, ← Finset.sum_mul, mass, pow_two]

end MO503885

namespace MO503885

open Finset OMA.S_mo_503885

/-- An exactly interpolated two-thirds quantile controls both excess and fractional spread. -/
theorem exists_clipping {G : Type} [Group G] [Fintype G] (μ : G → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (h1 : mass μ = 1)
    (hε : tv μ (convo μ μ) ≤ 1/20) : Nonempty (Clipping μ) := by
  classical
  obtain ⟨h,W,hh,hW,hgt,hlt,hp⟩ := exists_weighted_quantile μ hμ h1 (2/3) (by norm_num) (by norm_num)
  let c := fun x ↦ min (μ x) h
  let r := fun x ↦ μ x - c x
  let f := fun x ↦ c x / h
  let β := mass r
  let γ := h * ∑ x, f x*(1-f x)
  let m := mass W
  have hc0 x : 0 ≤ c x := le_min (hμ x) hh.le
  have hch x : c x ≤ h := min_le_right _ _
  have hr x : 0 ≤ r x := sub_nonneg.mpr (min_le_left _ _)
  have hf0 x : 0 ≤ f x := div_nonneg (hc0 x) hh.le
  have hf1 x : f x ≤ 1 := (div_le_one hh).mpr (hch x)
  have hc x : h*f x=c x := by dsimp [f]; field_simp
  have hβ : 0 ≤ β := Finset.sum_nonneg fun x _ ↦ hr x
  have hm : 0 ≤ m := Finset.sum_nonneg fun x _ ↦ (hW x).1
  have hγ : 0 ≤ γ := mul_nonneg hh.le (Finset.sum_nonneg fun x _ ↦ mul_nonneg (hf0 _) (sub_nonneg.mpr (hf1 _)))
  have hsplit : μ = fun x ↦ c x+r x := by funext x; dsimp [r]; ring
  have hb : β + h*m = 2/3 := by
    have hid (x : G) : W x*μ x=r x+h*W x := by
      rcases lt_trichotomy (μ x) h with hx|hx|hx
      · simp [r,c,min_eq_left hx.le,hlt x hx]
      · simp [r,c,hx,mul_comm]
      · simp [r,c,min_eq_right hx.le,hgt x hx]
    simp_rw [hid] at hp
    simpa only [β, m, mass, Finset.sum_add_distrib,← Finset.mul_sum] using hp
  have ha : h * mass f = 1-β := by
    have he : mass μ = h*mass f+β := by
      rw [hsplit]
      change (∑ x, (c x+r x)) = h*(∑ x, f x) + ∑ x, r x
      rw [Finset.sum_add_distrib,Finset.mul_sum]
      simp only [hc]
    linarith
  have hsquared : (∑ x, c x^2) = h*(1-β-γ) := by
    rw [← ha]
    change (∑ x, c x^2) = h*(h*(∑ x, f x)-h*(∑ x, f x*(1-f x)))
    simp only [Finset.mul_sum,mul_sub, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [← hc x]
    ring
  have hmc (X Y : G → ℝ) (hX : ∀ x, 0 ≤ X x) (hY : ∀ x, 0 ≤ Y x)
      (hhY : ∀ x, Y x ≤ h) : tri X Y W ≤ mass X*(h*m) :=
    (tri_le hX hY (fun x ↦ (hW x).1) (fun _ ↦ le_rfl) hhY).trans_eq (tri_const_right X W h)
  have hcm : tri c r W ≤ β*(h*m) :=
    (tri_le hc0 hr (fun x ↦ (hW x).1) hch (fun _ ↦ le_rfl)).trans_eq (tri_const_left r W h)
  have hp2 : pair (convo μ μ) W ≤ β^2+2*β*(h*m)+(h*m)*(1-β-γ) := by
    rw [pair_convo]
    change tri μ μ W ≤ _
    rw [hsplit,tri_add_left,tri_add_right,tri_add_right]
    have hc2 := tri_square c W fun x ↦ (hW x).1
    rw [hsquared] at hc2
    have hrr := tri_unital r W hr fun x ↦ (hW x).2
    change tri r r W ≤ β^2 at hrr
    change tri c c W ≤ m*(h*(1-β-γ)) at hc2
    nlinarith [hmc r c hr hc0 hch,hcm,hrr,hc2]
  have htest := pair_sub_le_tv (μ:=μ) (ν:=convo μ μ) (f:=W) (by rw [mass_convo,h1,one_mul])
    (fun x ↦ (hW x).1) (fun x ↦ (hW x).2)
  have hWm : pair μ W = 2/3 := by simpa only [pair, mul_comm (μ _) (W _)] using hp
  rw [hWm] at htest
  have hm' : h*m = 2/3-β := by linarith
  rw [hm'] at hp2
  have hbudget : (1/3:ℝ)*β+(2/3-β)*γ ≤ tv μ (convo μ μ) := by nlinarith
  have hmb : 0 ≤ 2/3-β := hm' ▸ mul_nonneg hh.le hm
  have hb' : β ≤ 3/20 := by nlinarith [mul_nonneg hmb hγ]
  refine ⟨⟨h,f,r,hh,hf0,hf1,hr,?_,?_,ha,hb',hbudget⟩⟩
  · intro x
    rw [hc]
    dsimp [r]
    ring
  · intro x
    rcases le_total (μ x) h with hx|hx
    · simp [r,c,min_eq_left hx]
    · simp [r,f,c,min_eq_right hx,hh.ne']

end MO503885

namespace MO503885
open Finset

variable {G : Type} [Group G] [Fintype G]

def profileQ (f : G → ℝ) (x : G) : ℝ :=
  (∑ y, f y * f (x*y)) / mass f

def profileS (f : G → ℝ) (x : G) : ℝ := 1-profileQ f x

theorem sum_left_shift (t : G → ℝ) (x : G) : (∑ y, t (x*y)) = ∑ y, t y :=
  Equiv.sum_comp (Equiv.mulLeft x) t

theorem sum_right_shift (t : G → ℝ) (x : G) : (∑ y, t (y*x)) = ∑ y, t y :=
  Equiv.sum_comp (Equiv.mulRight x) t

theorem mass_q (f : G → ℝ) (hp : 0 < mass f) (x : G) :
    mass f * profileQ f x = ∑ y, f y*f (x*y) := by
  unfold profileQ
  field_simp

theorem mass_s (f : G → ℝ) (hp : 0 < mass f) (x : G) :
    mass f * profileS f x = ∑ y, f y*(1-f (x*y)) := by
  rw [profileS, mul_sub, mul_one, mass_q f hp]
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, mass]

theorem q_nonneg (f : G → ℝ) (h0 : ∀ x, 0 ≤ f x) (hp : 0 < mass f) (x : G) :
    0 ≤ profileQ f x := div_nonneg (Finset.sum_nonneg fun y _ ↦ mul_nonneg (h0 y) (h0 _)) hp.le

theorem s_nonneg (f : G → ℝ) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1)
    (hp : 0 < mass f) (x : G) : 0 ≤ profileS f x := by
  apply nonneg_of_mul_nonneg_right (a := mass f) _ hp
  rw [mass_s f hp]
  exact Finset.sum_nonneg fun y _ ↦ mul_nonneg (h0 y) (sub_nonneg.mpr (h1 _))

theorem s_min (f : G → ℝ) (hp : 0 < mass f) (x : G) :
    profileS f 1 ≤ profileS f x := by
  apply (mul_le_mul_iff_right₀ hp).mp
  simp only [profileS, mul_sub, mul_one, mass_q f hp, one_mul]
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset G)) (fun y _ ↦
      show 2*(f y*f (x*y)) ≤ f y^2 + f (x*y)^2 by nlinarith [sq_nonneg (f y-f (x*y))])
  rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_left_shift (fun y ↦ f y^2) x] at h
  simpa only [← sq] using (show (mass f - ∑ y, f y^2) ≤ mass f - ∑ y, f y*f (x*y) by linarith)

theorem s_inv (f : G → ℝ) (x : G) : profileS f x⁻¹ = profileS f x := by
  have h := sum_left_shift (fun y ↦ f y*f (x⁻¹*y)) x
  simp only [inv_mul_cancel_left] at h
  unfold profileS profileQ
  rw [← h]
  simp only [mul_comm]

theorem s_triangle (f : G → ℝ) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1)
    (hp : 0 < mass f) (x z : G) : profileS f (x*z) ≤ profileS f x + profileS f z := by
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [mul_add, mass_s f hp, mass_s f hp, mass_s f hp]
  rw [← sum_left_shift (fun y ↦ f y*(1-f (x*y))) z, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro y _
  rw [mul_assoc]
  have hA := mul_nonneg (mul_nonneg (h0 (z*y)) (sub_nonneg.mpr (h1 y))) (sub_nonneg.mpr (h1 (x*(z*y))))
  have hB := mul_nonneg (mul_nonneg (h0 y) (h0 (x*(z*y)))) (sub_nonneg.mpr (h1 (z*y)))
  linarith only [show 0 ≤ f (z*y)*(1-f (x*(z*y)))+f y*(1-f (z*y))-f y*(1-f (x*(z*y))) by nlinarith only [hA,hB]]

theorem sum_q (f : G → ℝ) (hp : 0 < mass f) : (∑ x, profileQ f x) = mass f := by
  apply (mul_right_inj' hp.ne').mp
  rw [Finset.mul_sum]
  simp only [mass_q f hp]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_right_shift f]
  rw [← Finset.sum_mul]
  rfl

theorem sum_complement_q (f : G → ℝ) (hp : 0 < mass f) :
    (∑ x, (1-f x)*profileQ f x) = pair f (profileS f) := by
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib, pair, profileS, mul_sub, mul_one,
    sum_q f hp, mass]

end MO503885

namespace MO503885
open Finset
variable {G : Type} [Group G] [Fintype G]

theorem profile_middle (f : G → ℝ) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1)
    (hp : 0 < mass f) (x : G) :
    2*(mass f)*(profileS f x)*(profileQ f x) ≤ 3*pair f (profileS f) := by
  have hr (y : G) : profileS f x ≤ profileS f y + profileS f (x*y) := by
    have h := s_triangle f h0 h1 hp (x*y) y⁻¹
    simpa only [mul_inv_cancel_right, s_inv, add_comm] using h
  have hl (y : G) : profileQ f x ≤ profileS f y + profileQ f (x*y) := by
    have h := s_triangle f h0 h1 hp x y
    unfold profileS at h ⊢
    linarith
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset G)) (fun y _ ↦
    show (f y*f (x*y))*profileS f x+(f y*(1-f (x*y)))*profileQ f x ≤
      f y*profileS f y+(f (x*y)*profileS f (x*y)+(1-f (x*y))*profileQ f (x*y)) by
      have hA := mul_le_mul_of_nonneg_left (hr y) (mul_nonneg (h0 y) (h0 (x*y)))
      have hB := mul_le_mul_of_nonneg_left (hl y) (mul_nonneg (h0 y) (sub_nonneg.mpr (h1 (x*y))))
      have hC := mul_nonneg (sub_nonneg.mpr (h1 y)) (add_nonneg
        (mul_nonneg (h0 (x*y)) (s_nonneg f h0 h1 hp (x*y)))
        (mul_nonneg (sub_nonneg.mpr (h1 (x*y))) (q_nonneg f h0 hp (x*y))))
      nlinarith only [hA,hB,hC])
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    ← mass_q f hp, ← mass_s f hp, Finset.sum_add_distrib,
    sum_left_shift (fun v ↦ f v*profileS f v+(1-f v)*profileQ f v) x,
    Finset.sum_add_distrib, sum_complement_q f hp] at h
  unfold pair at h ⊢
  linarith only [h]

theorem profile_gap (f : G → ℝ) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1)
    (hp : 0 < mass f) (ht : pair f (profileS f) ≤ mass f/8) (x : G) :
    profileS f x ≤ 1/4 ∨ 3/4 ≤ profileS f x := by
  have h := profile_middle f h0 h1 hp x
  have hq : profileQ f x = 1-profileS f x := by unfold profileS; ring
  rw [hq] at h
  by_contra! hn
  have hbad := mul_pos hp (mul_pos (sub_pos.mpr hn.1) (sub_pos.mpr hn.2))
  nlinarith only [hbad,h,ht]

open Classical in
theorem profile_subgroup_weighted (f : G → ℝ) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1)
    (hp : 0 < mass f) (ht : pair f (profileS f) ≤ mass f/8) :
    ∃ H : Subgroup G,
      (∑ x, if x ∈ H then 0 else f x) ≤ (4/3)*pair f (profileS f) ∧
      (∑ x, if x ∈ H then 1-f x else 0) ≤ (4/3)*pair f (profileS f) := by
  classical
  have he : profileS f 1 ≤ 1/4 := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset G))
      (fun y _ ↦ mul_le_mul_of_nonneg_left (s_min f hp y) (h0 y))
    rw [← Finset.sum_mul] at h
    change mass f * profileS f 1 ≤ pair f (profileS f) at h
    by_contra! hn
    nlinarith only [mul_pos hp (sub_pos.mpr hn),h,ht,hp]
  let H : Subgroup G :=
    { carrier := {x | profileS f x ≤ 1/4}
      one_mem' := he
      mul_mem' := by
        intro x y hx hy
        rcases profile_gap f h0 h1 hp ht (x*y) with h | h
        · exact h
        · have t := s_triangle f h0 h1 hp x y
          change profileS f x ≤ 1/4 at hx
          change profileS f y ≤ 1/4 at hy
          change profileS f (x*y) ≤ 1/4
          linarith
      inv_mem' := by
        intro x hx
        change profileS f x⁻¹ ≤ 1/4
        rwa [s_inv] }
  refine ⟨H, ?_, ?_⟩
  · have h := Finset.sum_le_sum (s := (Finset.univ : Finset G)) (fun y _ ↦
      show (3/4 : ℝ)*(if y∈H then 0 else f y) ≤ f y*profileS f y by
        split_ifs with hy
        · simpa using mul_nonneg (h0 y) (s_nonneg f h0 h1 hp y)
        · have ht' := (profile_gap f h0 h1 hp ht y).resolve_left hy
          simpa only [mul_comm] using mul_le_mul_of_nonneg_left ht' (h0 y))
    rw [← Finset.mul_sum] at h
    unfold pair
    linarith only [h]
  · have h := Finset.sum_le_sum (s := (Finset.univ : Finset G)) (fun y _ ↦
      show (3/4 : ℝ)*(if y∈H then 1-f y else 0) ≤ (1-f y)*profileQ f y by
        split_ifs with hy
        · change profileS f y ≤ 1/4 at hy
          unfold profileS at hy
          have hq : 3/4 ≤ profileQ f y := by linarith
          simpa only [mul_comm] using mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr (h1 y))
        · simpa using mul_nonneg (sub_nonneg.mpr (h1 y)) (q_nonneg f h0 hp y))
    rw [← Finset.mul_sum, sum_complement_q f hp] at h
    linarith only [h]

end MO503885

namespace MO503885
open Finset OMA.S_mo_503885

variable {G : Type} [Group G] [Fintype G]

theorem clipping_mass_pos {μ : G → ℝ} (C : Clipping μ) : 0 < mass C.f := by
  by_contra! hh
  have h := mul_nonpos_of_nonneg_of_nonpos C.hpos.le hh
  linarith only [h,C.a_eq,C.beta_le]

theorem profile_delta_identity (f : G → ℝ) (hp : 0 < mass f) (x : G) :
    mass f*(profileS f x-profileS f 1) = ∑ y, f y*(f y-f (x*y)) := by
  simp only [profileS, sub_sub_sub_cancel_left, mul_sub, mass_q f hp, one_mul,
    Finset.sum_sub_distrib]

theorem clipping_delta {μ : G → ℝ} (C : Clipping μ) (x : G) :
    (C.h*mass C.f)*(profileS C.f x-profileS C.f 1) ≤
      ∑ y, μ y*(C.f y-C.f (x*y)) := by
  rw [mul_assoc,profile_delta_identity C.f (clipping_mass_pos C),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  have hr : 0 ≤ C.r y*(1-C.f (x*y)) := mul_nonneg (C.r0 _) (sub_nonneg.mpr (C.f1 _))
  rw [C.split y]
  nlinarith only [hr,C.onexcess y]

theorem clipping_energy {μ : G → ℝ} (C : Clipping μ) (hm : mass μ = 1) (h0 : ∀ x, 0 ≤ μ x) :
    (C.h*mass C.f)^2*(pair C.f (profileS C.f)/mass C.f-profileS C.f 1) ≤
      tv μ (convo μ μ) := by
  have hp := clipping_mass_pos C
  let S := profileS C.f
  have hd (x : G) : 0 ≤ S x-S 1 := sub_nonneg.mpr (s_min C.f hp x)
  have hdom (x : G) : (C.h*mass C.f)*C.h*(C.f x*(S x-S 1)) ≤
      μ x*∑ y, μ y*(C.f y-C.f (x*y)) := by
    have hd' := mul_le_mul_of_nonneg_left (clipping_delta C x) (h0 x)
    change μ x*((C.h*mass C.f)*(S x-S 1)) ≤ _ at hd'
    apply le_trans _ hd'
    have hr := mul_nonneg (mul_nonneg (C.r0 x) (mul_nonneg C.hpos.le hp.le)) (hd x)
    rw [C.split x]
    nlinarith only [hr]
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset G)) (fun x _ ↦ hdom x)
  rw [← Finset.mul_sum] at h
  have hx : (∑ x, C.f x*(S x-S 1)) = pair C.f S - mass C.f*S 1 := by
    simp only [pair,mass,mul_sub,Finset.sum_sub_distrib,Finset.sum_mul]
  have hy : (∑ x,μ x*∑ y,μ y*(C.f y-C.f (x*y))) =
      pair μ C.f - pair (convo μ μ) C.f := by
    calc
      _ = (∑ x,μ x)*(∑ y,μ y*C.f y) - ∑ x,∑ y,μ x*μ y*C.f (x*y) := by
        simp only [mul_sub,Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_mul,mul_assoc]
        rw [Finset.sum_comm (f := fun x y : G ↦ μ x*(μ y*C.f y))]
      _ = _ := by rw [show (∑ x,μ x) = 1 from hm,one_mul,pair_convo]; rfl
  rw [hx,hy] at h
  have htest := pair_sub_le_tv (μ:=μ) (ν:=convo μ μ) (f:=C.f)
      (by rw [mass_convo,hm,one_mul]) C.f0 C.f1
  have hform : (C.h*mass C.f)^2*(pair C.f S/mass C.f-S 1) =
      C.h*mass C.f*C.h*(pair C.f S-mass C.f*S 1) := by field_simp
  rw [hform]
  exact h.trans htest

theorem clipped_number_bound (b γ t : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 3/20)
    (hγ : (1/3)*b+(2/3-b)*γ ≤ 1/20)
    (ht : (1-b)^2*(t-γ/(1-b)) ≤ 1/20) : t ≤ 1/8 := by
  have ha : 0 < 1-b := by linarith
  have hc : 0 < 2/3-b := by linarith
  have hid : (1-b)^2 * (t-γ/(1-b)) = (1-b)^2*t-(1-b)*γ := by
    field_simp
  rw [hid] at ht
  have hh := mul_le_mul_of_nonneg_left ht hc.le
  have hg := mul_le_mul_of_nonneg_left hγ ha.le
  have hbb : b^2 ≤ (3/20:ℝ)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hb1) (by linarith : 0 ≤ 3/20+b)]
  have hr := mul_nonneg hb0 (by nlinarith only [hbb] : 0 ≤ 17-15*b^2)
  by_contra! bad
  have hbad := mul_pos (mul_pos hc (sq_pos_of_pos ha)) (sub_pos.mpr bad)
  nlinarith only [hbad,hh,hg,hr]

theorem clipping_profile_bound {μ : G → ℝ} (C : Clipping μ) (hm : mass μ = 1)
    (h0 : ∀ x, 0 ≤ μ x) (he : tv μ (convo μ μ) ≤ 1/20) :
    pair C.f (profileS C.f) ≤ mass C.f/8 := by
  have hp := clipping_mass_pos C
  have ha : 0 < 1-mass C.r := by linarith only [C.beta_le]
  have hi : profileS C.f 1 = (C.h*∑x,C.f x*(1-C.f x))/(1-mass C.r) := by
    apply (eq_div_iff ha.ne').mpr
    rw [← C.a_eq]
    have h := mass_s C.f hp (1:G)
    simp only [one_mul] at h
    nlinarith only [congrArg (fun v ↦ C.h*v) h]
  have h := clipped_number_bound (mass C.r) (C.h*∑x,C.f x*(1-C.f x))
      (pair C.f (profileS C.f)/mass C.f) (Finset.sum_nonneg fun x _ ↦ C.r0 x) C.beta_le
      (C.budget.trans he) (by
        have he' := (clipping_energy C hm h0).trans he
        rwa [C.a_eq,hi] at he')
  have h' := (div_le_iff₀ hp).mp h
  linarith

theorem clipping_direct_budget {μ : G → ℝ} (C : Clipping μ) (hm : mass μ = 1)
    (h0 : ∀ x, 0 ≤ μ x) :
    mass C.r+(4/3)*C.h*pair C.f (profileS C.f) ≤ (233/51)*tv μ (convo μ μ) := by
  let γ := C.h*∑ x,C.f x*(1-C.f x)
  let E := tv μ (convo μ μ)
  let P := pair C.f (profileS C.f)
  have hp := clipping_mass_pos C
  have hg : 0 ≤ γ := mul_nonneg C.hpos.le (Finset.sum_nonneg fun x _ ↦
    mul_nonneg (C.f0 x) (sub_nonneg.mpr (C.f1 x)))
  have hid : (C.h*mass C.f)*profileS C.f 1 = γ := by
    rw [mul_assoc,mass_s C.f hp]
    simp only [one_mul,γ]
  have he := clipping_energy C hm h0
  have heq : (C.h*mass C.f)^2*(P/mass C.f-profileS C.f 1) =
      (C.h*mass C.f)*(C.h*P-γ) := by
    rw [← hid]
    field_simp
  change (C.h*mass C.f)^2*(P/mass C.f-profileS C.f 1) ≤ E at he
  rw [heq] at he
  have ht : C.h*P-γ ≤ (20/17)*E := by
    rcases le_total (C.h*P) γ with h | h
    · have hE : 0 ≤ E := tv_nonneg _ _
      linarith only [h,hE]
    · have hA : 0 ≤ C.h*mass C.f-17/20 := by linarith only [C.a_eq,C.beta_le]
      nlinarith only [he,mul_nonneg hA (sub_nonneg.mpr h)]
  have hbudget := C.budget
  change 1/3*mass C.r+(2/3-mass C.r)*γ ≤ E at hbudget
  have hextra := mul_nonneg (show 0 ≤ 2/3-mass C.r-4/9 by linarith only [C.beta_le]) hg
  change mass C.r+(4/3)*C.h*P ≤ (233/51)*E
  nlinarith only [hextra,hbudget,ht]

end MO503885

namespace MO503885
namespace HaarDistance

open Finset Classical OMA.S_mo_503885
variable {G : Type} [Group G] [Fintype G]

omit [Fintype G] in
private theorem haar_nn (H : Subgroup G) (x : G) : 0 ≤ unifOn H x := by
  classical
  unfold unifOn
  split <;> positivity

private theorem card_positive (H : Subgroup G) : (0 : ℝ) < Nat.card H := by
  exact_mod_cast Nat.card_pos

private theorem card_sum (H : Subgroup G) :
    (∑ x : G, if x ∈ H then (1 : ℝ) else 0) = Nat.card H := by
  classical
  rw [← sum_filter]
  simp only [sum_const, nsmul_eq_mul, mul_one]
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem haar_mass (H : Subgroup G) : mass (unifOn H) = 1 := by
  classical
  unfold mass unifOn
  rw [← sum_filter]
  simp only [sum_const, nsmul_eq_mul]
  have hcard : (univ.filter (fun x : G ↦ x ∈ H)).card = Nat.card H := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard]
  have hp := card_positive H
  field_simp

omit [Group G] in
private theorem tv_overlap (μ ν : G → ℝ) (hm : mass μ = 1) (hn : mass ν = 1) :
    tv μ ν = 1 - ∑ x, min (μ x) (ν x) := by
  have hp (x : G) : |μ x - ν x| = μ x + ν x - 2 * min (μ x) (ν x) := by
    rcases le_total (μ x) (ν x) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  unfold tv l1
  simp_rw [hp]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum]
  change (mass μ + mass ν - 2 * _) / 2 = _
  rw [hm, hn]
  ring

theorem normalized_profile_near_haar (f : G → ℝ) (H : Subgroup G)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (hF : 0 < mass f)
    (t : ℝ) (ht : 0 ≤ t)
    (hout : (∑ x : G, if x ∈ H then 0 else f x) ≤ t * mass f)
    (hholes : (∑ x : G, if x ∈ H then 1 - f x else 0) ≤ t * mass f) :
    tv (fun x ↦ f x / mass f) (unifOn H) ≤ t := by
  classical
  let F := mass f
  let N : ℝ := Nat.card H
  let I : ℝ := ∑ x : G, if x ∈ H then f x else 0
  have hF0 : 0 < F := hF
  have hN0 : 0 < N := card_positive H
  have hsplit : I + (∑ x : G, if x ∈ H then 0 else f x) = F := by
    dsimp [I, F, mass]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    by_cases hx : x ∈ H <;> simp [hx]
  have hfill : I + (∑ x : G, if x ∈ H then 1 - f x else 0) = N := by
    dsimp [I, N]
    rw [← card_sum H, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    by_cases hx : x ∈ H <;> simp [hx]
  have hprob : mass (fun x ↦ f x / mass f) = 1 := by
    unfold mass
    dsimp
    rw [← sum_div]
    exact div_self (ne_of_gt hF)
  rw [tv_overlap _ _ hprob (haar_mass H)]
  suffices 1 - t ≤ ∑ x, min (f x / F) (unifOn H x) by
    change 1 - (∑ x, min (f x / F) (unifOn H x)) ≤ t
    linarith
  rcases le_total N F with hNF | hFN
  · have hp (x : G) : (if x ∈ H then f x else 0) / F ≤
        min (f x / F) (unifOn H x) := by
      by_cases hx : x ∈ H
      · simp only [if_pos hx, unifOn]
        apply le_min le_rfl
        calc f x / F ≤ 1 / F := div_le_div_of_nonneg_right (hf1 x) hF0.le
             _ ≤ 1 / N := one_div_le_one_div_of_le hN0 hNF
      · simp only [if_neg hx, zero_div, unifOn]
        exact le_min (div_nonneg (hf0 x) hF0.le) le_rfl
    have hs := sum_le_sum fun x (_ : x ∈ univ) ↦ hp x
    rw [← sum_div] at hs
    have hIF : 1 - t ≤ I / F := by
      apply (le_div_iff₀ hF0).2
      dsimp [F] at hsplit ⊢
      nlinarith
    exact hIF.trans hs
  · have hp (x : G) : (if x ∈ H then f x else 0) / N ≤
        min (f x / F) (unifOn H x) := by
      by_cases hx : x ∈ H
      · simp only [if_pos hx, unifOn]
        apply le_min
        · exact div_le_div_of_nonneg_left (hf0 x) hF0 hFN
        · exact div_le_div_of_nonneg_right (hf1 x) hN0.le
      · simp only [if_neg hx, zero_div, unifOn]
        exact le_min (div_nonneg (hf0 x) hF0.le) le_rfl
    have hs := sum_le_sum fun x (_ : x ∈ univ) ↦ hp x
    rw [← sum_div] at hs
    have hIN : 1 - t ≤ I / N := by
      apply (le_div_iff₀ hN0).2
      have hprod := mul_le_mul_of_nonneg_left hFN ht
      change t * mass f ≤ t * N at hprod
      nlinarith
    exact hIN.trans hs

theorem clipping_mixture_distance (μ : G → ℝ) (C : Clipping μ) (H : Subgroup G) :
    tv μ (unifOn H) ≤ mass C.r + (1 - mass C.r) *
      tv (fun x ↦ C.f x / mass C.f) (unifOn H) := by
  have hβ0 : 0 ≤ mass C.r := sum_nonneg fun x _ ↦ C.r0 x
  have ha0 : 0 ≤ 1 - mass C.r := by linarith [C.beta_le]
  have hF : 0 < mass C.f := by
    by_contra hn
    have hm := mul_nonpos_of_nonneg_of_nonpos C.hpos.le (le_of_not_gt hn)
    linarith [C.a_eq, C.beta_le]
  have hscale (x : G) : C.h * C.f x = (1 - mass C.r) * (C.f x / mass C.f) := by
    rw [← mul_div_assoc]
    apply (eq_div_iff (ne_of_gt hF)).2
    nlinarith [congrArg (fun z : ℝ ↦ z * C.f x) C.a_eq]
  have hp (x : G) : |μ x - unifOn H x| ≤
      (1 - mass C.r) * |C.f x / mass C.f - unifOn H x| +
        C.r x + mass C.r * unifOn H x := by
    have hi : μ x - unifOn H x =
        (1 - mass C.r) * (C.f x / mass C.f - unifOn H x) +
          (C.r x - mass C.r * unifOn H x) := by
      rw [C.split, hscale]
      ring
    rw [hi]
    have hrest := abs_sub (C.r x) (mass C.r * unifOn H x)
    rw [abs_of_nonneg (C.r0 x), abs_of_nonneg (mul_nonneg hβ0 (haar_nn H x))] at hrest
    calc
      _ ≤ |(1 - mass C.r) * (C.f x / mass C.f - unifOn H x)| +
          |C.r x - mass C.r * unifOn H x| := abs_add_le _ _
      _ ≤ _ := by rw [abs_mul, abs_of_nonneg ha0]; linarith
  have h := sum_le_sum fun x (_ : x ∈ univ) ↦ hp x
  simp only [sum_add_distrib, ← mul_sum] at h
  change l1 (fun x ↦ μ x - unifOn H x) ≤
    (1 - mass C.r) * l1 (fun x ↦ C.f x / mass C.f - unifOn H x) +
      mass C.r + mass C.r * mass (unifOn H) at h
  rw [haar_mass, mul_one] at h
  unfold tv
  linarith

end HaarDistance

open Finset Classical OMA.S_mo_503885

theorem clipping_haar_weighted_distance {G : Type} [Group G] [Fintype G]
    (μ : G → ℝ) (C : Clipping μ) (H : Subgroup G) (B : ℝ)
    (hout : (∑ x : G, if x ∈ H then 0 else C.f x) ≤ B)
    (hholes : (∑ x : G, if x ∈ H then 1 - C.f x else 0) ≤ B) :
    tv μ (unifOn H) ≤ mass C.r + C.h * B := by
  classical
  have hB0 : 0 ≤ B := le_trans (sum_nonneg fun x _ ↦ by
    by_cases hx : x ∈ H
    · simp [hx]
    · simpa [hx] using C.f0 x) hout
  have hF : 0 < mass C.f := by
    by_contra hn
    have hz := mul_nonpos_of_nonneg_of_nonpos C.hpos.le (le_of_not_gt hn)
    linarith [C.a_eq, C.beta_le]
  have heq : B / mass C.f * mass C.f = B := div_mul_cancel₀ B (ne_of_gt hF)
  have h1 := HaarDistance.normalized_profile_near_haar C.f H C.f0 C.f1 hF
    (B / mass C.f) (div_nonneg hB0 hF.le) (by simpa [heq] using hout)
      (by simpa [heq] using hholes)
  have h2 := HaarDistance.clipping_mixture_distance μ C H
  have ha : 0 ≤ 1 - mass C.r := by linarith [C.beta_le]
  have h3 := mul_le_mul_of_nonneg_left h1 ha
  have heq2 : (1 - mass C.r) * (B / mass C.f) = C.h * B := by
    rw [← C.a_eq]
    field_simp
  rw [heq2] at h3
  linarith

end MO503885

open MO503885 OMA.S_mo_503885

theorem OMA.solution : type_of% @OMA.S_mo_503885.main := by
  intro G _ _ μ h0 hm hL
  classical
  have he : tv μ (convo μ μ) ≤ 1/20 := by
    rw [tv_comm]
    unfold tv
    linarith only [hL]
  obtain ⟨C⟩ := exists_clipping μ h0 hm he
  have ht := clipping_profile_bound C hm h0 he
  obtain ⟨H,hout,hholes⟩ :=
    profile_subgroup_weighted C.f C.f0 C.f1 (clipping_mass_pos C) ht
  refine ⟨H, ?_⟩
  have hh := clipping_haar_weighted_distance μ C H ((4/3)*pair C.f (profileS C.f)) hout hholes
  have hb := clipping_direct_budget C hm h0
  have htv : tv μ (unifOn H) ≤ 5*tv μ (convo μ μ) := by
    nlinarith only [hh,hb,tv_nonneg μ (convo μ μ)]
  rw [tv_comm μ (convo μ μ)] at htv
  unfold tv at htv
  linarith only [htv]
