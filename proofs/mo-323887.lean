import OMAStatements.S_mo_323887

namespace OMA.P_mo_323887


/-- Since `10` is squarefree, `c ^ 2 ∣ 10 * m ^ 2` forces `c ∣ m`. -/
theorem dvd_of_sq_dvd_ten_mul_sq {c m : ℤ} (hc : c ≠ 0) (h : c ^ 2 ∣ 10 * m ^ 2) : c ∣ m := by
  have hpos : 0 < Int.gcd c m := Int.gcd_pos_of_ne_zero_left m hc
  obtain ⟨g, c', m', hg, hcop, rfl, rfl⟩ := Int.exists_gcd_one' hpos
  have hg0 : (g : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hg.ne')
  have h' : c' ^ 2 ∣ 10 * m' ^ 2 := by
    have : c' ^ 2 * (g : ℤ) ^ 2 ∣ 10 * m' ^ 2 * (g : ℤ) ^ 2 := by
      simpa [mul_pow, mul_assoc, mul_comm, mul_left_comm] using h
    exact (mul_dvd_mul_iff_right hg0).1 this
  have hco : IsCoprime (c' ^ 2) (m' ^ 2) :=
    (Int.isCoprime_iff_gcd_eq_one.2 hcop).pow
  have h10 : c' ^ 2 ∣ 10 := hco.dvd_of_dvd_mul_right h'
  have hle : c' ^ 2 ≤ 10 := Int.le_of_dvd (by norm_num) h10
  have hc' : c' ≠ 0 := by rintro rfl; simp at hc
  have h1 : c' ≤ 3 := by nlinarith
  have h2 : -3 ≤ c' := by nlinarith
  interval_cases c'
  · norm_num at h10
  · norm_num at h10
  · exact ⟨-m', by ring⟩
  · exact absurd rfl hc'
  · exact ⟨m', by ring⟩
  · norm_num at h10
  · norm_num at h10

/-- Integrality in `ℤ[√10]`: if `c ∣ 2p` and `c ^ 2 ∣ p ^ 2 - 10 q ^ 2`, then `c ∣ p` and
`c ∣ q`. -/
theorem dvd_of_trace_norm {c p q : ℤ} (hc : c ≠ 0) (htr : c ∣ 2 * p)
    (hn : c ^ 2 ∣ p ^ 2 - 10 * q ^ 2) : c ∣ p ∧ c ∣ q := by
  obtain ⟨A, hA⟩ := htr
  obtain ⟨k, hk⟩ := hn
  have hq2 : c ^ 2 ∣ 10 * (2 * q) ^ 2 :=
    ⟨A ^ 2 - 4 * k, by linear_combination (-4) * hk + (2 * p + c * A) * hA⟩
  obtain ⟨B, hB⟩ := dvd_of_sq_dvd_ten_mul_sq hc hq2
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hAB : A ^ 2 - 10 * B ^ 2 = 4 * k := by
    apply mul_left_cancel₀ hc2
    linear_combination (-(c * A) - 2 * p) * hA + (10 * c * B + 20 * q) * hB + 4 * hk
  rcases Int.even_or_odd A with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases Int.even_or_odd B with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · exact ⟨⟨a, by linarith⟩, ⟨b, by linarith⟩⟩
  · obtain ⟨t, ht⟩ : ∃ t : ℤ, 10 = 4 * t := ⟨a ^ 2 - 10 * b ^ 2 - 10 * b - k, by
      linear_combination -hAB⟩
    omega
  · obtain ⟨t, ht⟩ : ∃ t : ℤ, 1 = 4 * t := ⟨k - a ^ 2 - a + 10 * b ^ 2, by linear_combination hAB⟩
    omega
  · obtain ⟨t, ht⟩ : ∃ t : ℤ, 9 = 4 * t := ⟨a ^ 2 + a - 10 * b ^ 2 - 10 * b - k, by
      linear_combination -hAB⟩
    omega

theorem ten_nonsquare : ∀ n : ℤ, (10 : ℤ) ≠ n * n := by
  intro n h
  have h1 : n ≤ 3 := by nlinarith
  have h2 : -3 ≤ n := by nlinarith
  interval_cases n <;> omega

theorem eq_zero_of_intCast_mul {c : ℤ} (hc : c ≠ 0) {z : ℤ√10} (h : (c : ℤ√10) * z = 0) :
    z = 0 := by
  have hre := congrArg Zsqrtd.re h
  have him := congrArg Zsqrtd.im h
  simp only [Zsqrtd.re_smul, Zsqrtd.im_smul, Zsqrtd.re_zero, Zsqrtd.im_zero] at hre him
  ext <;> simp_all

/-- `ℤ[√10]` is a Prüfer domain: for all `x y`, `(y : x) + (x : y) = (1)`. -/
theorem prufer (x y : ℤ√10) :
    ∃ r s t t' : ℤ√10, r + s = 1 ∧ r * x = t * y ∧ s * y = t' * x := by
  by_cases hx : x = 0
  · exact ⟨1, 0, 0, 0, by simp, by simp [hx], by simp [hx]⟩
  obtain ⟨p, q, hγ⟩ : ∃ p q : ℤ, x * star y = ⟨p, q⟩ := ⟨_, _, rfl⟩
  set g1 : ℕ := Int.gcd y.norm (2 * p) with hg1
  set c : ℤ := (Int.gcd x.norm g1 : ℤ) with hcdef
  have hNx : x.norm ≠ 0 := fun h => hx ((Zsqrtd.norm_eq_zero ten_nonsquare x).1 h)
  have hc : c ≠ 0 := by
    intro h
    rw [hcdef] at h
    have : Int.gcd x.norm g1 = 0 := by exact_mod_cast h
    exact hNx (Int.gcd_eq_zero_iff.1 this).1
  have hcx : c ∣ x.norm := Int.gcd_dvd_left _ _
  have hcg : c ∣ (g1 : ℤ) := Int.gcd_dvd_right _ _
  have hcy : c ∣ y.norm := hcg.trans (Int.gcd_dvd_left _ _)
  have hcp : c ∣ 2 * p := hcg.trans (Int.gcd_dvd_right _ _)
  have hnorm : p ^ 2 - 10 * q ^ 2 = x.norm * y.norm := by
    have := Zsqrtd.norm_mul x (star y)
    rw [Zsqrtd.norm_conj, hγ, Zsqrtd.norm_def] at this
    rw [← this]
    ring
  obtain ⟨⟨p', hp'⟩, ⟨q', hq'⟩⟩ :=
    dvd_of_trace_norm hc hcp (by rw [hnorm, pow_two]; exact mul_dvd_mul hcx hcy)
  obtain ⟨nx, hnx⟩ := hcx
  obtain ⟨ny, hny⟩ := hcy
  have hbez1 : c = x.norm * Int.gcdA x.norm g1 + g1 * Int.gcdB x.norm g1 :=
    Int.gcd_eq_gcd_ab _ _
  have hbez2 : (g1 : ℤ) = y.norm * Int.gcdA y.norm (2 * p) + 2 * p * Int.gcdB y.norm (2 * p) :=
    Int.gcd_eq_gcd_ab _ _
  set a := Int.gcdA x.norm g1
  set b0 := Int.gcdB x.norm g1
  set a2 := Int.gcdA y.norm (2 * p)
  set b2 := Int.gcdB y.norm (2 * p)
  have hone : (1 : ℤ) = a * nx + b0 * a2 * ny + b0 * b2 * (2 * p') := by
    apply mul_left_cancel₀ hc
    linear_combination hbez1 + b0 * hbez2 + a * hnx + b0 * a2 * hny + 2 * b0 * b2 * hp'
  let δ : ℤ√10 := ⟨p', q'⟩
  have hδ : (c : ℤ√10) * δ = x * star y := by
    rw [hγ]
    ext
    · rw [Zsqrtd.re_smul]; exact hp'.symm
    · rw [Zsqrtd.im_smul]; exact hq'.symm
  have hδ' : (c : ℤ√10) * star δ = star x * y := by
    have := congrArg star hδ
    simpa [star_mul, mul_comm] using this
  have hnx' : (c : ℤ√10) * (nx : ℤ√10) = x * star x := by
    rw [← Zsqrtd.norm_eq_mul_conj, hnx]; push_cast; ring
  have hny' : (c : ℤ√10) * (ny : ℤ√10) = y * star y := by
    rw [← Zsqrtd.norm_eq_mul_conj, hny]; push_cast; ring
  have htr : δ + star δ = 2 * (p' : ℤ√10) := by
    ext <;> simp [δ]
    ring
  set d := b0 * b2
  set b := b0 * a2
  refine ⟨(b : ℤ√10) * ny + (d : ℤ√10) * star δ, (a : ℤ√10) * nx + (d : ℤ√10) * δ,
    (b : ℤ√10) * δ + (d : ℤ√10) * nx, (a : ℤ√10) * star δ + (d : ℤ√10) * ny, ?_, ?_, ?_⟩
  · have h1 : ((1 : ℤ) : ℤ√10) = ((a * nx + b * ny + d * (2 * p') : ℤ) : ℤ√10) := by
      rw [← hone]
    push_cast at h1
    linear_combination -h1 + (d : ℤ√10) * htr
  · rw [← sub_eq_zero]
    apply eq_zero_of_intCast_mul hc
    linear_combination (b : ℤ√10) * x * hny' + (d : ℤ√10) * x * hδ' - (b : ℤ√10) * y * hδ -
      (d : ℤ√10) * y * hnx'
  · rw [← sub_eq_zero]
    apply eq_zero_of_intCast_mul hc
    linear_combination (a : ℤ√10) * y * hnx' + (d : ℤ√10) * y * hδ - (a : ℤ√10) * x * hδ' -
      (d : ℤ√10) * x * hny'


/-! ### The counterexample

`R = ℤ[√10]` is the ring of integers of `ℚ(√10)`, and `I = (2, √10) = {x | 2 ∣ x.re}` is a
non-principal ideal. The unit `u = 3 + √10` generates `R` as a ring, so the subgroups of
`G = I ⋊ ⟨u⟩` containing `H = ⟨u⟩` correspond to the ideals of `R` contained in `I`. -/

/-- The ideal `(2, √10)` of `ℤ[√10]`. -/
def I : Ideal (ℤ√10) where
  carrier := {x | 2 ∣ x.re}
  add_mem' := by
    intro x y hx hy
    simpa [Zsqrtd.re_add] using dvd_add hx hy
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx
    show 2 ∣ (c * x).re
    rw [Zsqrtd.re_mul]
    exact dvd_add (dvd_mul_of_dvd_right hx _) ⟨5 * c.im * x.im, by ring⟩

theorem mem_I {x : ℤ√10} : x ∈ I ↔ 2 ∣ x.re := Iff.rfl

/-- The unit `3 + √10`, with inverse `-3 + √10`. -/
def u : (ℤ√10)ˣ where
  val := ⟨3, 1⟩
  inv := ⟨-3, 1⟩
  val_inv := by decide
  inv_val := by decide

/-- `ℤ` acts on `I` by `k ↦ (u ^ k • ·)`. -/
def φ : Multiplicative ℤ →* MulAut (Multiplicative I) where
  toFun k :=
    { toFun := fun x => Multiplicative.ofAdd (((u ^ k.toAdd : (ℤ√10)ˣ) : ℤ√10) • x.toAdd)
      invFun := fun x => Multiplicative.ofAdd (((u ^ k.toAdd)⁻¹ : (ℤ√10)ˣ) • x.toAdd)
      left_inv := fun x => by
        simp only [toAdd_ofAdd]
        rw [Units.smul_def, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
        rfl
      right_inv := fun x => by
        simp only [toAdd_ofAdd]
        rw [Units.smul_def, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
        rfl
      map_mul' := fun x y => by
        simp only [toAdd_mul, smul_add]
        rfl }
  map_one' := by
    ext x : 1
    apply Multiplicative.toAdd.injective
    simp
  map_mul' := by
    intro k l
    ext x : 1
    apply Multiplicative.toAdd.injective
    simp [toAdd_mul, zpow_add, mul_smul]

theorem φ_apply (k : Multiplicative ℤ) (x : Multiplicative I) :
    (φ k x).toAdd = ((u ^ k.toAdd : (ℤ√10)ˣ) : ℤ√10) • x.toAdd := rfl

abbrev G := Multiplicative I ⋊[φ] Multiplicative ℤ

/-- The subgroup `⟨u⟩`. -/
def H : Subgroup G := (SemidirectProduct.inr : Multiplicative ℤ →* G).range

open SemidirectProduct

theorem inr_mem_H (k : Multiplicative ℤ) : (inr k : G) ∈ H := ⟨k, rfl⟩

/-- The embedding `I → G`. -/
def ι (a : I) : G := inl (Multiplicative.ofAdd a)

theorem left_ι_inv_mul (b : I) (x : G) :
    ((ι b)⁻¹ * x).left.toAdd = -b + x.left.toAdd := by
  rw [ι, ← map_inv, mul_left, left_inl, right_inl, map_one, MulAut.one_apply, toAdd_mul, toAdd_inv,
    toAdd_ofAdd]

theorem mem_iff_left {K : Subgroup G} (hK : H ≤ K) (g : G) :
    g ∈ K ↔ ι g.left.toAdd ∈ K := by
  conv_lhs => rw [← inl_left_mul_inr_right g]
  exact Subgroup.mul_mem_cancel_right K (hK (inr_mem_H _))

theorem ι_add (a b : I) : ι (a + b) = ι a * ι b := by
  simp [ι, ← map_mul]

theorem ι_zsmul (z : ℤ) (a : I) : ι (z • a) = ι a ^ z := by
  simp [ι, ofAdd_zsmul, map_zpow]

theorem ι_u_smul (a : I) : ι ((u : ℤ√10) • a) = inr (Multiplicative.ofAdd 1) * ι a *
    inr (Multiplicative.ofAdd 1)⁻¹ := by
  simp only [ι]
  rw [← inl_aut]
  congr 1

theorem smul_mem {K : Subgroup G} (hK : H ≤ K) (r : ℤ√10) {a : I} (ha : ι a ∈ K) :
    ι (r • a) ∈ K := by
  have hu : ι ((u : ℤ√10) • a) ∈ K := by
    rw [ι_u_smul]
    exact K.mul_mem (K.mul_mem (hK (inr_mem_H _)) ha) (hK (inr_mem_H _))
  have hr : r • a = (r.re - 3 * r.im) • a + r.im • ((u : ℤ√10) • a) := by
    apply Subtype.ext
    simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, smul_eq_mul, zsmul_eq_mul]
    ext <;> simp [u, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring
  rw [hr, ι_add, ι_zsmul, ι_zsmul]
  exact K.mul_mem (K.zpow_mem ha _) (K.zpow_mem hu _)

/-- The `ℤ[√10]`-submodule of `I` corresponding to a subgroup `K ≥ H`. -/
def A (K : Subgroup G) (hK : H ≤ K) : Submodule (ℤ√10) I where
  carrier := {a | ι a ∈ K}
  add_mem' := by
    intro a b ha hb
    show ι (a + b) ∈ K
    rw [ι_add]; exact K.mul_mem ha hb
  zero_mem' := by
    show ι 0 ∈ K
    simp [ι]
  smul_mem' := fun r _ ha => smul_mem hK r ha

theorem mem_A {K : Subgroup G} {hK : H ≤ K} {a : I} : a ∈ A K hK ↔ ι a ∈ K := Iff.rfl

/-- The subgroup of `G` with first coordinate in a submodule `J` of `I`. -/
def S (J : Submodule (ℤ√10) I) : Subgroup G where
  carrier := {g | g.left.toAdd ∈ J}
  mul_mem' := by
    intro g h hg hh
    show (g.left * φ g.right h.left).toAdd ∈ J
    rw [toAdd_mul, φ_apply]
    exact J.add_mem hg (J.smul_mem _ hh)
  one_mem' := by
    show (1 : Multiplicative I).toAdd ∈ J
    simp
  inv_mem' := by
    intro g hg
    show (φ g.right⁻¹ g.left⁻¹).toAdd ∈ J
    rw [φ_apply, toAdd_inv]
    exact J.smul_mem _ (J.neg_mem hg)

theorem mem_S {J : Submodule (ℤ√10) I} {g : G} : g ∈ S J ↔ g.left.toAdd ∈ J := Iff.rfl

theorem H_le_S (J : Submodule (ℤ√10) I) : H ≤ S J := by
  rintro _ ⟨k, rfl⟩
  simp [mem_S]

theorem le_S {K : Subgroup G} (hK : H ≤ K) : K ≤ S (A K hK) := by
  intro g hg
  exact (mem_iff_left hK g).1 hg

theorem sup_le_S {B C : Subgroup G} (hB : H ≤ B) (hC : H ≤ C) :
    B ⊔ C ≤ S (A B hB ⊔ A C hC) :=
  sup_le ((le_S hB).trans fun _ hg => le_sup_left (a := A B hB) hg)
    ((le_S hC).trans fun _ hg => le_sup_right (b := A C hC) hg)

theorem distrib (A' B C : Subgroup G) (hA : H ≤ A') (hB : H ≤ B) (hC : H ≤ C) :
    A' ⊓ (B ⊔ C) = A' ⊓ B ⊔ A' ⊓ C := by
  refine le_antisymm ?_ (le_inf (sup_le inf_le_left inf_le_left)
    (sup_le_sup inf_le_right inf_le_right))
  intro g hg
  obtain ⟨hgA, hgBC⟩ := Subgroup.mem_inf.1 hg
  set a := g.left.toAdd
  have haA : ι a ∈ A' := (mem_iff_left hA g).1 hgA
  have haBC : a ∈ A B hB ⊔ A C hC := sup_le_S hB hC hgBC
  obtain ⟨b, hb, c, hc, hbc⟩ := Submodule.mem_sup.1 haBC
  obtain ⟨r, s, t, t', hrs, hrt, hst⟩ := prufer (b : ℤ√10) (c : ℤ√10)
  have hrb : r • b = t • c := Subtype.ext hrt
  have hsc : s • c = t' • b := Subtype.ext hst
  have hra : ι (r • a) ∈ A' ⊓ C := by
    refine Subgroup.mem_inf.2 ⟨smul_mem hA r haA, ?_⟩
    rw [← hbc, smul_add, hrb]
    exact (A C hC).add_mem ((A C hC).smul_mem t hc) ((A C hC).smul_mem r hc)
  have hsa : ι (s • a) ∈ A' ⊓ B := by
    refine Subgroup.mem_inf.2 ⟨smul_mem hA s haA, ?_⟩
    rw [← hbc, smul_add, hsc]
    exact (A B hB).add_mem ((A B hB).smul_mem s hb) ((A B hB).smul_mem t' hb)
  have ha : a = s • a + r • a := by
    rw [← add_smul, add_comm, hrs, one_smul]
  have hHle : H ≤ A' ⊓ B ⊔ A' ⊓ C := (le_inf hA hB).trans le_sup_left
  rw [← inl_left_mul_inr_right g]
  refine Subgroup.mul_mem _ ?_ (hHle (inr_mem_H _))
  have : inl g.left = ι (s • a) * ι (r • a) := by
    rw [← ι_add, ← ha]; rfl
  rw [this]
  exact Subgroup.mul_mem _ (le_sup_left (a := A' ⊓ B) hsa) (le_sup_right (b := A' ⊓ C) hra)

theorem not_cyclic (g : G) : H ⊔ Subgroup.zpowers g ≠ ⊤ := by
  intro htop
  set x := g.left.toAdd
  have hle : H ⊔ Subgroup.zpowers g ≤ S ((ℤ√10) ∙ x) :=
    sup_le (H_le_S _) ((Subgroup.zpowers_le).2 (Submodule.mem_span_singleton_self x))
  have hall : ∀ y : I, y ∈ (ℤ√10) ∙ x := by
    intro y
    have : ι y ∈ S ((ℤ√10) ∙ x) := hle (htop ▸ Subgroup.mem_top _)
    simpa [mem_S, ι] using this
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 (hall ⟨2, by simp [mem_I]⟩)
  obtain ⟨t', ht'⟩ := Submodule.mem_span_singleton.1
    (hall ⟨Zsqrtd.sqrtd, by simp [mem_I, Zsqrtd.re_sqrtd]⟩)
  have h2 : t * (x : ℤ√10) = 2 := congrArg Subtype.val ht
  have h3 : t' * (x : ℤ√10) = Zsqrtd.sqrtd := congrArg Subtype.val ht'
  have hn2 := congrArg Zsqrtd.norm h2
  have hn3 := congrArg Zsqrtd.norm h3
  rw [Zsqrtd.norm_mul] at hn2 hn3
  have h4 : (2 : ℤ√10).norm = 4 := by simp [Zsqrtd.norm_def]
  have h10 : (Zsqrtd.sqrtd : ℤ√10).norm = -10 := by simp [Zsqrtd.norm_def]
  have hd4 : (x : ℤ√10).norm ∣ 4 := ⟨t.norm, by rw [← h4, ← hn2, mul_comm]⟩
  have hd10 : (x : ℤ√10).norm ∣ 10 := by
    have : t'.norm * (x : ℤ√10).norm = -10 := by rw [hn3, h10]
    exact ⟨-t'.norm, by linear_combination this⟩
  have hd2 : (x : ℤ√10).norm ∣ 2 := by
    have := dvd_sub hd10 (dvd_mul_of_dvd_right hd4 2)
    norm_num at this
    exact this
  obtain ⟨α, hα⟩ := mem_I.1 x.2
  set β := (x : ℤ√10).im
  have hN : (x : ℤ√10).norm = 2 * (2 * α ^ 2 - 5 * β ^ 2) := by
    rw [Zsqrtd.norm_def, hα]; ring
  rw [hN] at hd2
  have hd1 : 2 * α ^ 2 - 5 * β ^ 2 ∣ 1 :=
    (mul_dvd_mul_iff_left (two_ne_zero : (2 : ℤ) ≠ 0)).1 (by simpa using hd2)
  have key : ∀ z w : ZMod 5, 2 * z ^ 2 - 5 * w ^ 2 ≠ 1 ∧ 2 * z ^ 2 - 5 * w ^ 2 ≠ -1 := by
    decide
  rcases Int.isUnit_iff.1 (isUnit_of_dvd_one hd1) with h | h
  · have := congrArg (Int.cast : ℤ → ZMod 5) h
    push_cast at this
    exact (key α β).1 this
  · have := congrArg (Int.cast : ℤ → ZMod 5) h
    push_cast at this
    exact (key α β).2 this

theorem finiteIndex (K : Subgroup G) (hK : H < K) : K.FiniteIndex := by
  have hK' : H ≤ K := hK.le
  obtain ⟨g, hgK, hgH⟩ := SetLike.exists_of_lt hK
  set a := g.left.toAdd
  have haK : ι a ∈ K := (mem_iff_left hK' g).1 hgK
  have ha0 : (a : ℤ√10) ≠ 0 := by
    intro h0
    apply hgH
    have : g.left = 1 := by
      have : a = 0 := Subtype.ext h0
      simpa [a] using congrArg Multiplicative.ofAdd this
    rw [← inl_left_mul_inr_right g, this, map_one, one_mul]
    exact inr_mem_H _
  set n := (a : ℤ√10).norm
  have hn : n ≠ 0 := fun h => ha0 ((Zsqrtd.norm_eq_zero ten_nonsquare _).1 h)
  have hnw : ∀ w : I, ι (n • w) ∈ K := by
    intro w
    have : n • w = (star (a : ℤ√10) * (w : ℤ√10)) • a := by
      apply Subtype.ext
      simp only [Submodule.coe_smul_of_tower, smul_eq_mul, zsmul_eq_mul]
      rw [show (n : ℤ√10) = (a : ℤ√10) * star (a : ℤ√10) from Zsqrtd.norm_eq_mul_conj _]
      ring
    rw [this]
    exact smul_mem hK' _ haK
  set m := n.natAbs
  have hm : 0 < m := Int.natAbs_pos.2 hn
  have hmdvd : ∀ z : ℤ, n ∣ z - z % (m : ℤ) := by
    intro z
    rw [← Int.natAbs_dvd]
    exact ⟨z / m, by rw [Int.emod_def]; ring⟩
  have hmod : ∀ z : ℤ, ((z % (m : ℤ)).toNat : ℤ) = z % (m : ℤ) :=
    fun z => Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hm.ne'))
  have hlt : ∀ z : ℤ, (z % (m : ℤ)).toNat < m := by
    intro z
    have := Int.emod_lt_of_pos z (by exact_mod_cast hm : (0 : ℤ) < m)
    omega
  let e : Fin m × Fin m → I := fun ij => ⟨⟨2 * (ij.1 : ℤ), ij.2⟩, by simp [mem_I]⟩
  let f : Fin m × Fin m → G ⧸ K := fun ij => (ι (e ij) : G ⧸ K)
  have hf : Function.Surjective f := by
    intro q
    obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective q
    set w := g'.left.toAdd
    obtain ⟨α, hα⟩ := mem_I.1 w.2
    set β := (w : ℤ√10).im
    refine ⟨(⟨(α % (m : ℤ)).toNat, hlt α⟩, ⟨(β % (m : ℤ)).toNat, hlt β⟩), ?_⟩
    show ((ι (e _) : G) : G ⧸ K) = (g' : G ⧸ K)
    rw [QuotientGroup.eq, mem_iff_left hK']
    obtain ⟨k1, hk1⟩ := hmdvd α
    obtain ⟨k2, hk2⟩ := hmdvd β
    have hv : (((ι (e (⟨(α % (m : ℤ)).toNat, hlt α⟩, ⟨(β % (m : ℤ)).toNat, hlt β⟩)))⁻¹ * g').left
        ).toAdd = n • (⟨⟨2 * k1, k2⟩, by simp [mem_I]⟩ : I) := by
      rw [left_ι_inv_mul]
      apply Subtype.ext
      simp only [Submodule.coe_add, Submodule.coe_neg, Submodule.coe_smul_of_tower, zsmul_eq_mul, e]
      ext
      · simp only [Zsqrtd.re_add, Zsqrtd.re_neg, Zsqrtd.re_smul, hmod]
        rw [hα]
        linarith [hk1]
      · simp only [Zsqrtd.im_add, Zsqrtd.im_neg, Zsqrtd.im_smul, hmod]
        linarith [hk2]
    rw [hv]
    exact hnw _
  have : Finite (G ⧸ K) := Finite.of_surjective f hf
  exact Subgroup.finiteIndex_of_finite_quotient

end OMA.P_mo_323887

open OMA.P_mo_323887 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323887.main) := by
  intro h
  obtain ⟨g, hg⟩ := h G H distrib finiteIndex
  exact not_cyclic g hg
