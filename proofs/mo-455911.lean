import OMAStatements.S_mo_455911

-- Problem: mo-455911
-- Credit: @apullin

noncomputable section

namespace OMA.G47Aux
open OMA.S_mo_455911

def gen (i : Fin 3) : G47 := PresentedGroup.of i

private abbrev ga : G47 := gen 0
private abbrev gb : G47 := gen 1
private abbrev gc : G47 := gen 2

theorem a_sq : ga ^ 2 = 1 := by
  simpa only [gen, PresentedGroup.of, a, b, c, map_pow] using PresentedGroup.one_of_mem (show a ^ 2 ∈ rels by simp [rels])

theorem b_sq : gb ^ 2 = 1 := by
  simpa only [gen, PresentedGroup.of, a, b, c, map_pow] using PresentedGroup.one_of_mem (show b ^ 2 ∈ rels by simp [rels])

theorem c_sq : gc ^ 2 = 1 := by
  simpa only [gen, PresentedGroup.of, a, b, c, map_pow] using PresentedGroup.one_of_mem (show c ^ 2 ∈ rels by simp [rels])

theorem ab_four : (ga * gb) ^ 4 = 1 := by
  simpa only [gen, PresentedGroup.of, a, b, c, map_pow, map_mul] using
    PresentedGroup.one_of_mem (show (a * b) ^ 4 ∈ rels by simp [rels])

theorem bc_four : (gb * gc) ^ 4 = 1 := by
  simpa only [gen, PresentedGroup.of, a, b, c, map_pow, map_mul] using
    PresentedGroup.one_of_mem (show (b * c) ^ 4 ∈ rels by simp [rels])

theorem ca_four : (gc * ga) ^ 4 = 1 := by
  simpa only [gen, PresentedGroup.of, a, b, c, map_pow, map_mul] using
    PresentedGroup.one_of_mem (show (c * a) ^ 4 ∈ rels by simp [rels])

theorem acbc_seven : (ga * gc * gb * gc) ^ 7 = 1 := by
  simpa only [gen, PresentedGroup.of, a, b, c, map_pow, map_mul] using
    PresentedGroup.one_of_mem (show (a * c * b * c) ^ 7 ∈ rels by simp [rels])

theorem baca_seven : (gb * ga * gc * ga) ^ 7 = 1 := by
  simpa only [gen, PresentedGroup.of, a, b, c, map_pow, map_mul] using
    PresentedGroup.one_of_mem (show (b * a * c * a) ^ 7 ∈ rels by simp [rels])

theorem cbab_seven : (gc * gb * ga * gb) ^ 7 = 1 := by
  simpa only [gen, PresentedGroup.of, a, b, c, map_pow, map_mul] using
    PresentedGroup.one_of_mem (show (c * b * a * b) ^ 7 ∈ rels by simp [rels])

def lift {H : Type*} [Group H] (f : Fin 3 → H)
    (h0 : f 0 ^ 2 = 1) (h1 : f 1 ^ 2 = 1) (h2 : f 2 ^ 2 = 1)
    (h01 : (f 0 * f 1) ^ 4 = 1) (h12 : (f 1 * f 2) ^ 4 = 1)
    (h20 : (f 2 * f 0) ^ 4 = 1)
    (h0212 : (f 0 * f 2 * f 1 * f 2) ^ 7 = 1)
    (h1020 : (f 1 * f 0 * f 2 * f 0) ^ 7 = 1)
    (h2101 : (f 2 * f 1 * f 0 * f 1) ^ 7 = 1) :
    G47 →* H := PresentedGroup.toGroup (f := f) (by
  intro r hr
  simp only [rels, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    simpa only [a, b, c, map_mul, map_pow, FreeGroup.lift_apply_of])

theorem abelian_images_equal {H : Type*} [CommGroup H] (f : G47 →* H) :
    f ga = f gb ∧ f gb = f gc := by
  have ha : f ga ^ 2 = 1 := by simpa using congrArg f a_sq
  have hb : f gb ^ 2 = 1 := by simpa using congrArg f b_sq
  have hc : f gc ^ 2 = 1 := by simpa using congrArg f c_sq
  have h (x y z : H) (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) (hz : z ^ 2 = 1)
      (h7 : (x * z * y * z) ^ 7 = 1) : x = y := by
    have he : x * z * y * z = x * y := by
      calc
        _ = x * y * z ^ 2 := by rw [pow_two]; ac_rfl
        _ = _ := by rw [hz, mul_one]
    rw [he] at h7
    have h2 : (x * y) ^ 2 = 1 := by rw [mul_pow, hx, hy, mul_one]
    have hxy : x * y = 1 := by
      have hdiv : orderOf (x * y) ∣ 1 := by
        simpa using Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h2) (orderOf_dvd_of_pow_eq_one h7)
      simpa using (orderOf_dvd_iff_pow_eq_one.mp hdiv)
    calc
      x = x * (y * y) := by rw [← pow_two, hy, mul_one]
      _ = y := by rw [← mul_assoc, hxy, one_mul]
  exact ⟨h _ _ _ ha hb hc (by simpa using congrArg f acbc_seven),
    h _ _ _ hb hc ha (by simpa using congrArg f baca_seven)⟩

end OMA.G47Aux

namespace OMA.G47Aux
open OMA.S_mo_455911

@[simp] theorem lift_gen {H : Type*} [Group H] (f : Fin 3 → H)
    {h0 h1 h2 h01 h12 h20 h0212 h1020 h2101} (i : Fin 3) :
    lift f h0 h1 h2 h01 h12 h20 h0212 h1020 h2101 (gen i) = f i := by
  simp [lift, gen]

theorem gen_ext {H : Type*} [Group H] {f g : G47 →* H}
    (h : ∀ i, f (gen i) = g (gen i)) : f = g :=
  PresentedGroup.ext h

theorem gen_sq (i : Fin 3) : gen i ^ 2 = 1 := by
  fin_cases i
  · exact a_sq
  · exact b_sq
  · exact c_sq

theorem gen_induction {P : G47 → Prop} (w : G47)
    (hg : ∀ i, P (gen i)) (ho : P 1) (hm : ∀ x y, P x → P y → P (x*y)) : P w := by
  refine PresentedGroup.induction_on w fun z => ?_
  refine FreeGroup.induction_on («C» := fun z => P (PresentedGroup.mk rels z)) z ?_ hg ?_ ?_
  · simpa using ho
  · intro i hi
    rw [map_inv]
    change P (gen i)⁻¹
    rw [eq_inv_of_mul_eq_one_right (by simpa [pow_two] using gen_sq i) |>.symm]
    exact hi
  · intro x y hx hy
    rw [map_mul]
    exact hm _ _ hx hy

theorem image_of_equal {H : Type*} [Group H] (f : G47 →* H)
    (h : f ga = f gb ∧ f gb = f gc) (w : G47) :
    f w = 1 ∨ f w = f ga := by
  have hs : f ga * f ga = 1 := by simpa [pow_two] using congrArg f a_sq
  apply gen_induction w
  · intro i
    right
    fin_cases i
    · rfl
    · exact h.1.symm
    · exact (h.1.trans h.2).symm
  · simp
  · intro x y hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [hx, hy, hs]

theorem one_of_coprime_powers {H : Type*} [Group H] {x : H} {m n : ℕ}
    (hm : x ^ m = 1) (hn : x ^ n = 1) (hc : Nat.Coprime m n) : x = 1 := by
  have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hm) (orderOf_dvd_of_pow_eq_one hn)
  rw [hc.gcd_eq_one] at hd
  simpa using (orderOf_dvd_iff_pow_eq_one.mp hd)

theorem collapse_long {H : Type*} [Group H] (x y z : H) (hx : x*x=1) (hz : z*z=1)
    (h4 : (z*x)^4=1) (h7 : (y*x*z*x)^7=1) (h : x*z*y*z=1) : x=y ∧ y=z := by
  have hy : y=z*x*z := by
    calc
      y = z * (x * (x * z * y * z)) * z := by
        simp only [mul_assoc, ← mul_assoc x x, hx, one_mul]
        rw [show z * (z * (y * (z * z))) = y by simp [← mul_assoc z z, hz]]
      _ = z*x*z := by simp [h]
  have he : y*x*z*x = (z*x)^3 := by rw [hy]; simp [pow_succ, mul_assoc]
  rw [he, ← pow_mul] at h7
  have hzx : z*x=1 := one_of_coprime_powers h4 h7 (by decide)
  have hzx' : z=x := by
    calc
      z = z * (x*x) := by rw [hx, mul_one]
      _ = x := by rw [← mul_assoc, hzx, one_mul]
  subst z
  rw [hx, one_mul] at hy
  exact ⟨hy.symm, hy⟩

theorem collapse_comm {H : Type*} [Group H] (x y z : H)
    (hy : y*y=1) (hz : z*z=1)
    (h4 : (z*x)^4=1) (h4' : (y*z)^4=1)
    (h7 : (z*y*x*y)^7=1) (h7' : (x*z*y*z)^7=1)
    (h : x*y = y*x) : x=y ∧ y=z := by
  have he : z*y*x*y = z*x := by rw [mul_assoc z y x, ← h, mul_assoc, mul_assoc, hy, mul_one]
  have hc : z*y*x*y = 1 := by
    rw [he]
    exact one_of_coprime_powers h4 (he ▸ h7) (by decide)
  have ⟨h1,h2⟩ := collapse_long z x y hz hy h4' h7' hc
  exact ⟨h2, h2.symm.trans h1.symm⟩

theorem ab_comm_collapse {H : Type*} [Group H] (f : G47 →* H)
    (h : f ga * f gb = f gb * f ga) : f ga = f gb ∧ f gb = f gc :=
  collapse_comm (f ga) (f gb) (f gc)
    (by simpa [pow_two] using congrArg f b_sq) (by simpa [pow_two] using congrArg f c_sq)
    (by simpa using congrArg f ca_four) (by simpa using congrArg f bc_four)
    (by simpa using congrArg f cbab_seven) (by simpa using congrArg f acbc_seven) h

theorem bc_comm_collapse {H : Type*} [Group H] (f : G47 →* H)
    (h : f gb * f gc = f gc * f gb) : f ga = f gb ∧ f gb = f gc := by
  have ⟨h1,h2⟩ := collapse_comm (f gb) (f gc) (f ga)
    (by simpa [pow_two] using congrArg f c_sq) (by simpa [pow_two] using congrArg f a_sq)
    (by simpa using congrArg f ab_four) (by simpa using congrArg f ca_four)
    (by simpa using congrArg f acbc_seven) (by simpa using congrArg f baca_seven) h
  exact ⟨h2.symm.trans h1.symm, h1⟩

theorem ca_comm_collapse {H : Type*} [Group H] (f : G47 →* H)
    (h : f gc * f ga = f ga * f gc) : f ga = f gb ∧ f gb = f gc := by
  have ⟨h1,h2⟩ := collapse_comm (f gc) (f ga) (f gb)
    (by simpa [pow_two] using congrArg f a_sq) (by simpa [pow_two] using congrArg f b_sq)
    (by simpa using congrArg f bc_four) (by simpa using congrArg f ab_four)
    (by simpa using congrArg f baca_seven) (by simpa using congrArg f cbab_seven) h
  exact ⟨h2, h2.symm.trans h1.symm⟩

theorem acbc_one_collapse {H : Type*} [Group H] (f : G47 →* H)
    (h : f ga * f gc * f gb * f gc = 1) : f ga = f gb ∧ f gb = f gc :=
  collapse_long (f ga) (f gb) (f gc)
    (by simpa [pow_two] using congrArg f a_sq) (by simpa [pow_two] using congrArg f c_sq)
    (by simpa using congrArg f ca_four) (by simpa using congrArg f baca_seven) h

theorem mul_sq_ne_one_of_noncomm {H : Type*} [Group H] {x y : H}
    (hx : x^2=1) (hy : y^2=1) (h : x*y ≠ y*x) : (x*y)^2 ≠ 1 := by
  intro hxy
  apply h
  calc
    x*y = (x*y)⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [pow_two] using hxy)
    _ = y*x := by
      rw [mul_inv_rev, ← eq_inv_of_mul_eq_one_right (by simpa [pow_two] using hy),
        ← eq_inv_of_mul_eq_one_right (by simpa [pow_two] using hx)]

theorem odd_pair_conj {H : Type*} [Group H] {x y : H}
    (hx : x^2=1) (hy : y^2=1) {n : ℕ} (hn : Odd n) (h : (x*y)^n=1) : IsConj x y := by
  obtain ⟨k, rfl⟩ := hn
  let r := x*y
  have hxi : x⁻¹ = x := (eq_inv_of_mul_eq_one_right (by simpa [pow_two] using hx)).symm
  have hyi : y⁻¹ = y := (eq_inv_of_mul_eq_one_right (by simpa [pow_two] using hy)).symm
  have hs : SemiconjBy x r⁻¹ r := by
    unfold SemiconjBy
    rw [show r⁻¹ = y*x by simp [r, mul_inv_rev, hxi, hyi]]
    exact (mul_assoc x y x).symm
  have hpow : x * (r^k)⁻¹ = r^k * x := by rw [← inv_pow]; exact hs.pow_right k
  have hr : r^(k+k)=r⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    change r ^ (2*k+1) = 1 at h
    rw [← pow_succ', show k+k+1 = 2*k+1 by omega]
    exact h
  refine isConj_iff.2 ⟨r^k, ?_⟩
  calc
    r^k * x * (r^k)⁻¹ = r^k * (r^k*x) := by rw [mul_assoc, hpow]
    _ = r^(k+k)*x := by rw [pow_add, mul_assoc]
    _ = y := by rw [hr]; simp [r, mul_inv_rev, hxi, hyi, mul_assoc, ← pow_two, hx]

theorem char_sign_value (f : G47 →* ℂˣ) (hn : f ≠ 1) : f ga = -1 := by
  have h := abelian_images_equal f
  have hs : f ga ^ 2 = 1 := by simpa using congrArg f a_sq
  have hh : f ga ^ 2 = (1 : ℂˣ)^2 := by simpa using hs
  rcases Units.sq_eq_sq_iff_eq_or_eq_neg.1 hh with h1 | h1
  · exfalso
    apply hn
    apply gen_ext
    intro i
    fin_cases i
    · simpa using h1
    · simpa using h.1.symm.trans h1
    · simpa using h.2.symm.trans (h.1.symm.trans h1)
  · exact h1

theorem chars_unique (f g : G47 →* ℂˣ) (hf : f ≠ 1) (hg : g ≠ 1) : f = g := by
  have ha : f ga = g ga := (char_sign_value f hf).trans (char_sign_value g hg).symm
  have hb := abelian_images_equal f
  have hc := abelian_images_equal g
  apply gen_ext
  intro i
  fin_cases i
  · exact ha
  · exact hb.1.symm.trans (ha.trans hc.1)
  · exact hb.2.symm.trans (hb.1.symm.trans (ha.trans (hc.1.trans hc.2)))

section Coxeter
variable {ι : Type} {M : CoxeterMatrix ι} (cs : CoxeterSystem M G47)

def coxSign : G47 →* ℂˣ :=
  cs.lift ⟨fun _ => -1, fun _ _ => by simp⟩

@[simp] theorem coxSign_simple (i : ι) : coxSign cs (cs.simple i) = -1 := by
  unfold coxSign
  exact cs.lift_apply_simple _ i

theorem simple_conj (i j : ι) : IsConj (cs.simple i) (cs.simple j) := by
  classical
  let P (k : ι) := IsConj (cs.simple i) (cs.simple k)
  let f (k : ι) : ℂˣ := if P k then -1 else 1
  have hl : M.IsLiftable f := by
    intro k l
    by_cases ho : Odd (M k l)
    · have hc := odd_pair_conj (cs.simple_sq k) (cs.simple_sq l) ho (cs.simple_mul_simple_pow k l)
      by_cases hp : P k
      · have hp' : P l := hp.trans hc
        simp [f, hp, hp']
      · have hp' : ¬ P l := fun h => hp (h.trans hc.symm)
        simp [f, hp, hp']
    · obtain ⟨n, hn⟩ := Nat.not_odd_iff_even.mp ho
      rw [hn, ← two_mul n, pow_mul]
      have hh : (f k * f l)^2 = 1 := by
        by_cases hk : P k <;> by_cases hh : P l <;> simp [f, hk, hh]
      simp [hh]
  let φ : G47 →* ℂˣ := cs.lift ⟨f, hl⟩
  have hi : φ (cs.simple i) = -1 := by
    have hp : P i := IsConj.refl _
    simp [φ, f, hp]
  have hφ : φ ≠ 1 := by
    intro h
    rw [h] at hi
    norm_num at hi
  have hsign : coxSign cs ≠ 1 := by
    intro h
    have hi' := coxSign_simple cs i
    rw [h] at hi'
    norm_num at hi'
  have he := DFunLike.congr_fun (chars_unique φ (coxSign cs) hφ hsign) (cs.simple j)
  by_contra hn
  have hnp : ¬ P j := hn
  simp [φ, f, hnp] at he

end Coxeter
end OMA.G47Aux

namespace OMA.G47Aux

open Polynomial.Chebyshev

structure Root (V : Type*) [AddCommGroup V] [Module ℂ V] where
  v : V
  f : Module.Dual ℂ V
  diag : f v = 2

namespace Root
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

@[simp] theorem one_act (w : V) : (1 : V ≃ₗ[ℂ] V) w = w := rfl

def r (x : Root V) : V ≃ₗ[ℂ] V := Module.reflection x.diag

theorem apply (x : Root V) (w : V) : x.r w = w - x.f w • x.v :=
  Module.reflection_apply w x.diag

theorem invol (x : Root V) (w : V) : x.r (x.r w) = w :=
  Module.involutive_reflection x.diag w

@[simp] theorem sq (x : Root V) : x.r ^ 2 = 1 := by
  ext w
  exact x.invol w

@[simp] theorem apply_root (x : Root V) : x.r x.v = -x.v :=
  Module.reflection_apply_self x.diag

theorem ne_zero (x : Root V) : x.v ≠ 0 := by
  intro h
  simpa [h] using x.diag

def conjugated (x y : Root V) : Root V where
  v := x.r y.v
  f := y.f.comp x.r.toLinearMap
  diag := by simp [x.invol, y.diag]

@[simp] theorem r_conjugated (x y : Root V) :
    (x.conjugated y).r = x.r * y.r * x.r := by
  ext w
  rw [Root.apply]
  simp only [conjugated, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.mul_apply]
  rw [y.apply, map_sub, map_smul, x.invol]

def param (x y : Root V) : ℂ := x.f y.v * y.f x.v - 2

def coefA (m : ℕ) (t : ℂ) : ℂ :=
  (S ℂ (((m : ℤ) - 2) / 2)).eval t *
    ((S ℂ (((m : ℤ) - 1) / 2)).eval t + (S ℂ (((m : ℤ) - 3) / 2)).eval t)

def coefB (m : ℕ) (t : ℂ) : ℂ :=
  (S ℂ (((m : ℤ) - 1) / 2)).eval t *
    ((S ℂ ((m : ℤ) / 2)).eval t + (S ℂ (((m : ℤ) - 2) / 2)).eval t)

theorem pair_formula (x y : Root V) (m : ℕ) (w : V) :
    ((x.r * y.r) ^ m) w =
      w + coefA m (param x y) • ((y.f x.v * x.f w - y.f w) • y.v - x.f w • x.v) +
        coefB m (param x y) • ((x.f y.v * y.f w - x.f w) • x.v - y.f w • y.v) :=
  Module.reflection_mul_reflection_pow_apply x.diag y.diag m w

theorem pair_of_zero_coefs (x y : Root V) (m : ℕ)
    (ha : coefA m (param x y) = 0) (hb : coefB m (param x y) = 0) :
    (x.r * y.r) ^ m = 1 := by
  ext w
  simp [pair_formula, ha, hb]

theorem coeff_relations (x y : Root V) (m : ℕ)
    (hi : LinearIndependent ℂ ![x.v, y.v]) (h : (x.r * y.r) ^ m = 1) :
    (let a := coefA m (param x y); let b := coefB m (param x y);
    -2 * a + param x y * b = 0 ∧ y.f x.v * (a - b) = 0 ∧
      x.f y.v * (b - a) = 0 ∧ param x y * a - 2 * b = 0) := by
  dsimp only
  have hx := x.pair_formula y m x.v
  have hy := x.pair_formula y m y.v
  rw [h, one_act, x.diag] at hx
  rw [h, one_act, y.diag] at hy
  have hx' : (-2 * coefA m (param x y) + param x y * coefB m (param x y)) • x.v +
      (y.f x.v * (coefA m (param x y) - coefB m (param x y))) • y.v = 0 := by
    apply add_left_cancel (a := x.v)
    calc
      _ = x.v + coefA m (param x y) • ((y.f x.v * 2 - y.f x.v) • y.v - 2 • x.v) +
          coefB m (param x y) • ((x.f y.v * y.f x.v - 2) • x.v - y.f x.v • y.v) := by
        unfold param
        module
      _ = x.v + 0 := hx.symm.trans (add_zero _).symm
  have hy' : (x.f y.v * (coefB m (param x y) - coefA m (param x y))) • x.v +
      (param x y * coefA m (param x y) - 2 * coefB m (param x y)) • y.v = 0 := by
    apply add_left_cancel (a := y.v)
    calc
      _ = y.v + coefA m (param x y) • ((y.f x.v * x.f y.v - 2) • y.v - x.f y.v • x.v) +
          coefB m (param x y) • ((x.f y.v * 2 - x.f y.v) • x.v - 2 • y.v) := by
        unfold param
        module
      _ = y.v + 0 := hy.symm.trans (add_zero _).symm
  exact ⟨(hi.eq_zero_of_pair hx').1, (hi.eq_zero_of_pair hx').2,
    (hi.eq_zero_of_pair hy').1, (hi.eq_zero_of_pair hy').2⟩

theorem indep_of_pair_power (x y : Root V) {m : ℕ} (hm : 0 < m)
    (h : (x.r * y.r) ^ m = 1) (hne : x.r ≠ y.r) : LinearIndependent ℂ ![x.v,y.v] := by
  apply (LinearIndependent.pair_iff' x.ne_zero).2
  intro s hs
  have hf : x.f y.v = s * 2 := by rw [← hs, map_smul, x.diag, smul_eq_mul]
  have hg : s * y.f x.v = 2 := by
    rw [← smul_eq_mul, ← map_smul, hs, y.diag]
  let T := x.r * y.r
  let l : Module.Dual ℂ V := s • y.f - x.f
  have hl : l x.v = 0 := by simp [l, hg, x.diag, smul_eq_mul]
  have hT (w : V) : T w = w + l w • x.v := by
    simp only [T, LinearEquiv.mul_apply, x.apply, y.apply, ← hs, map_sub, map_smul,
      x.diag, l, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    module
  have hp (n : ℕ) (w : V) : (T ^ n) w = w + ((n : ℂ) * l w) • x.v := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ', LinearEquiv.mul_apply, ih, hT]
        simp only [map_add, map_smul, hl, smul_zero, add_zero, Nat.cast_succ]
        module
  apply hne
  have hTid : T = 1 := by
    ext w
    have hw := hp m w
    change T ^ m = 1 at h
    rw [h, one_act, left_eq_add, smul_eq_zero] at hw
    have hmw : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hlw : l w = 0 := (mul_eq_zero.mp (hw.resolve_right x.ne_zero)).resolve_left hmw
    simp [hT, hlw]
  have hxy := congrArg (fun e => e * y.r) hTid
  simpa only [T, mul_assoc, ← pow_two, sq, mul_one, one_mul] using hxy

theorem param_ne_two (x y : Root V) {m : ℕ} (hm : 0 < m)
    (hi : LinearIndependent ℂ ![x.v,y.v]) (h : (x.r * y.r) ^ m = 1) :
    param x y ≠ 2 := by
  intro ht
  have hxy : y.f x.v ≠ 0 := by
    intro hh
    norm_num [param, hh] at ht
  have hx := Module.reflection_mul_reflection_pow_apply_self (R := ℂ) x.diag y.diag m
    (param x y)
  change ((x.r * y.r) ^ m) x.v = _ at hx
  rw [h, one_act, ht] at hx
  have he : (1 : ℂ) • x.v + (0 : ℂ) • y.v =
      ((S ℂ m).eval 2 + (S ℂ ((m : ℤ) - 1)).eval 2) • x.v +
        ((S ℂ ((m : ℤ) - 1)).eval 2 * -y.f x.v) • y.v := by simpa using hx
  have hz := (hi.eq_of_pair he).2.symm
  simp only [S_eval_two, Int.cast_sub, Int.cast_natCast, Int.cast_one, sub_add_cancel] at hz
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (neg_ne_zero.mpr hxy)) hz

theorem coefs_zero (x y : Root V) {m : ℕ} (hm : 0 < m)
    (hi : LinearIndependent ℂ ![x.v,y.v]) (h : (x.r * y.r) ^ m = 1)
    (hp : x.f y.v * y.f x.v ≠ 0) : coefA m (param x y) = 0 ∧ coefB m (param x y) = 0 := by
  obtain ⟨ha, hb, _, _⟩ := x.coeff_relations y m hi h
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left (right_ne_zero_of_mul hp))
  rw [← he] at ha
  have hz : (param x y - 2) * coefA m (param x y) = 0 := by linear_combination ha
  have hc := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (x.param_ne_two y hm hi h))
  exact ⟨hc, he.symm.trans hc⟩

theorem pair_transfer (x y : Root V) (u v : Root W) (m : ℕ)
    (hi : LinearIndependent ℂ ![x.v,y.v]) (h : (x.r * y.r) ^ m = 1)
    (hp : param u v = param x y)
    (hz : x.f y.v = 0 ∧ y.f x.v = 0 → u.f v.v = 0 ∧ v.f u.v = 0) :
    (u.r * v.r) ^ m = 1 := by
  cases m with
  | zero => simp
  | succ m =>
    by_cases hn : x.f y.v * y.f x.v = 0
    · have ht : param x y = -2 := by simp [param, hn]
      have hc := (x.coeff_relations y (m+1) hi h).1
      rw [ht] at hc
      have hs : coefA (m+1) (-2) + coefB (m+1) (-2) = 0 := by linear_combination (-1/2 : ℂ) * hc
      by_cases he : x.f y.v = 0 ∧ y.f x.v = 0
      · obtain ⟨hu, hv⟩ := hz he
        ext w
        rw [pair_formula, hp, ht]
        simp only [hu, hv, zero_mul, zero_sub, neg_smul, one_act]
        rw [show - (v.f w • v.v) - u.f w • u.v = -(u.f w • u.v) - v.f w • v.v by abel]
        rw [add_assoc, ← add_smul, hs, zero_smul, add_zero]
      · obtain ⟨_, h1, h2, _⟩ := x.coeff_relations y (m+1) hi h
        rw [ht] at h1 h2
        have heq : coefA (m+1) (-2) = coefB (m+1) (-2) := by
          by_cases hz : y.f x.v = 0
          · have hh : x.f y.v ≠ 0 := fun h => he ⟨h,hz⟩
            exact (sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hh)).symm
          · exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hz)
        apply u.pair_of_zero_coefs v (m+1) <;> rw [hp, ht]
        · linear_combination (hs + heq)/2
        · linear_combination (hs - heq)/2
    · obtain ⟨ha, hb⟩ := x.coefs_zero y (Nat.succ_pos m) hi h hn
      exact u.pair_of_zero_coefs v (m+1) (by rwa [hp]) (by rwa [hp])

theorem S3 (t : ℂ) : (S ℂ 3).eval t = t^3 - 2*t := by
  have h := congrArg (Polynomial.eval t) (S_add_two ℂ 1)
  norm_num [S_two] at h
  linear_combination h

theorem coef4 (t : ℂ) :
    coefA 4 t = t * (t+1) ∧ coefB 4 t = t * (t^2-1+t) := by
  constructor <;> norm_num [coefA, coefB, S_two]

theorem coef7 (t : ℂ) :
    coefA 7 t = (t^2-1) * (t^3+t^2-2*t-1) ∧
    coefB 7 t = (t^3-2*t) * (t^3+t^2-2*t-1) := by
  constructor <;> norm_num [coefA, coefB, S_two, S3] <;> ring_nf <;> simp

theorem pair_four (x y : Root V) (h : param x y = 0) : (x.r*y.r)^4=1 := by
  apply pair_of_zero_coefs <;> rw [h] <;> simp [(coef4 0).1, (coef4 0).2]

theorem pair_seven (x y : Root V) (t : ℂ) (h : param x y = t)
    (ht : t^3+t^2-2*t-1=0) : (x.r*y.r)^7=1 := by
  exact x.pair_of_zero_coefs y 7 (by rw [h, (coef7 t).1, ht, mul_zero])
    (by rw [h, (coef7 t).2, ht, mul_zero])

theorem param_four (x y : Root V) (h : (x.r * y.r)^4=1) (hn : (x.r*y.r)^2 ≠ 1) :
    param x y = 0 := by
  have hi := x.indep_of_pair_power y (by decide : 0 < 4) h (by
    intro he
    apply hn
    rw [he, ← pow_two, sq, one_pow])
  by_cases hp : x.f y.v * y.f x.v = 0
  · have ht : param x y = -2 := by simp [param, hp]
    obtain ⟨_, h1, h2, _⟩ := x.coeff_relations y 4 hi h
    have hA : coefA 4 (-2) = 2 := by rw [(coef4 (-2)).1]; norm_num
    have hB : coefB 4 (-2) = -2 := by rw [(coef4 (-2)).2]; norm_num
    rw [ht, hA, hB] at h1 h2
    have hf : x.f y.v = 0 := (mul_eq_zero.mp h2).resolve_right (by norm_num)
    have hg : y.f x.v = 0 := (mul_eq_zero.mp h1).resolve_right (by norm_num)
    apply False.elim
    apply hn
    have hc : x.r * y.r = y.r * x.r := by
      ext w
      simp only [LinearEquiv.mul_apply, Root.apply, map_sub, map_smul, hf, hg, zero_smul, sub_zero]
      abel
    calc
      (x.r * y.r)^2 = x.r * (y.r * x.r) * y.r := by simp [pow_two, mul_assoc]
      _ = 1 := by rw [← hc]; simp [← mul_assoc, ← pow_two]
  · obtain ⟨ha, hb⟩ := x.coefs_zero y (by decide : 0 < 4) hi h hp
    let t := param x y
    change coefA 4 t = 0 at ha
    change coefB 4 t = 0 at hb
    rw [(coef4 t).1] at ha
    rw [(coef4 t).2] at hb
    by_contra hn
    have h1 := (mul_eq_zero.mp ha).resolve_left hn
    have h2 := (mul_eq_zero.mp hb).resolve_left hn
    have hh : t = -1 := eq_neg_of_add_eq_zero_left h1
    rw [hh] at h2
    norm_num at h2

theorem param_seven (x y : Root V) (h : (x.r * y.r)^7=1) (hn : x.r*y.r ≠ 1) :
    (let t := param x y; t^3+t^2-2*t-1=0) := by
  have hi := x.indep_of_pair_power y (by decide : 0 < 7) h (by
    intro he
    exact hn (by rw [he, ← pow_two, sq]))
  have hp : x.f y.v * y.f x.v ≠ 0 := by
    intro hz
    have ht : param x y = -2 := by simp [param, hz]
    have hc := (x.coeff_relations y 7 hi h).1
    rw [ht, (coef7 (-2)).1, (coef7 (-2)).2] at hc
    norm_num at hc
  obtain ⟨ha, hb⟩ := x.coefs_zero y (by decide : 0 < 7) hi h hp
  dsimp only
  let t := param x y
  change coefA 7 t = 0 at ha
  change coefB 7 t = 0 at hb
  rw [(coef7 t).1] at ha
  rw [(coef7 t).2] at hb
  by_contra hh
  have h1 := (mul_eq_zero.mp ha).resolve_right hh
  have h2 := (mul_eq_zero.mp hb).resolve_right hh
  have h3 : t = 0 := by linear_combination t * h1 - h2
  rw [h3] at h1
  norm_num at h1

end Root
end OMA.G47Aux

namespace OMA.G47Aux
open Module
open Submodule (span)

section
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def delta (E : V ≃ₗ[ℂ] V) : Module.End ℂ V := 1 - E.toLinearMap

theorem delta_apply (E : V ≃ₗ[ℂ] V) (x : V) : delta E x = x - E x := rfl

theorem sq_act {E : V ≃ₗ[ℂ] V} (h : E^2=1) (x : V) : E (E x) = x := by
  simpa only [pow_two, LinearEquiv.mul_apply, Root.one_act] using
    congrArg (fun f : V ≃ₗ[ℂ] V => f x) h

theorem delta_neg {E : V ≃ₗ[ℂ] V} (h : E^2=1) {x : V}
    (hx : x ∈ LinearMap.range (delta E)) : E x = -x := by
  obtain ⟨y, rfl⟩ := hx
  rw [delta_apply, map_sub, sq_act h, neg_sub]

theorem commute_of_scalar (E F : V ≃ₗ[ℂ] V) (h : E.toLinearMap = -(1 : Module.End ℂ V)) :
    E*F=F*E := by
  have he (x : V) : E x = -x := LinearMap.congr_fun h x
  ext x
  simp only [LinearEquiv.mul_apply, he, map_neg]

theorem det_delta [Module.Finite ℂ V] (E : V ≃ₗ[ℂ] V) (h : E^2=1) :
    ((LinearEquiv.det E : ℂˣ) : ℂ) = (-1 : ℂ) ^ finrank ℂ (LinearMap.range (delta E)) := by
  let U := LinearMap.range (delta E)
  have hU : U ≤ U.comap E.toLinearMap := by
    intro x hx
    change E x ∈ U
    rw [delta_neg h hx]
    exact U.neg_mem hx
  have hsub : E.toLinearMap.restrict hU = -(1 : Module.End ℂ U) := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact delta_neg h x.property
  have hquo : U.mapQ U E.toLinearMap hU = 1 := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := U.mkQ_surjective x
    apply (Submodule.Quotient.eq U).2
    have hy : delta E y ∈ U := LinearMap.mem_range_self _ _
    simpa [delta_apply, neg_sub] using U.neg_mem hy
  rw [LinearEquiv.coe_det, LinearMap.det_eq_det_mul_det U E.toLinearMap hU, hsub, hquo,
    map_one, mul_one, ← neg_one_smul ℂ (1 : Module.End ℂ U), LinearMap.det_smul,
    map_one, mul_one]

theorem Root.det [Module.Finite ℂ V] (x : Root V) : LinearEquiv.det x.r = -1 := by
  have hr : LinearMap.range (delta x.r) = ℂ ∙ x.v := by
    apply le_antisymm
    · rintro w ⟨y,rfl⟩
      rw [delta_apply, x.apply, sub_sub_cancel]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · apply Submodule.span_le.mpr
      intro w hw
      obtain rfl := Set.mem_singleton_iff.mp hw
      refine ⟨(1/2 : ℂ) • x.v, ?_⟩
      rw [delta_apply, map_smul, x.apply_root]
      module
  apply Units.ext
  change ((LinearEquiv.det x.r : ℂˣ) : ℂ) = -1
  rw [det_delta x.r x.sq, hr, finrank_span_singleton x.ne_zero, pow_one]

theorem root_of_det [Module.Finite ℂ V] (hV : finrank ℂ V ≤ 3) (E : V ≃ₗ[ℂ] V)
    (hE : E^2=1) (hd : LinearEquiv.det E = -1)
    (hn : E.toLinearMap ≠ -(1 : Module.End ℂ V)) : ∃ r : Root V, r.r = E := by
  let U := LinearMap.range (delta E)
  have hdu : (-1 : ℂ) ^ finrank ℂ U = -1 := by
    rw [← det_delta E hE, hd, Units.val_neg, Units.val_one]
  have hUl : finrank ℂ U ≤ finrank ℂ V := Submodule.finrank_le U
  have hul : finrank ℂ U ≤ 3 := hUl.trans hV
  have hu : finrank ℂ U = 1 := by
    have htop : finrank ℂ U ≠ 3 := by
      intro hh
      have he : U = ⊤ := Submodule.eq_top_of_finrank_eq (show finrank ℂ U = finrank ℂ V by omega)
      apply hn
      ext w
      exact delta_neg hE (show w ∈ U by simp [he])
    generalize hv : finrank ℂ U = k at hul hdu htop ⊢
    interval_cases k <;> norm_num at *
  let : Nontrivial U := Module.nontrivial_of_finrank_eq_succ hu
  obtain ⟨u, hune⟩ := exists_ne (0 : U)
  have hvne : (u : V) ≠ 0 := fun hh => hune (Subtype.ext hh)
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℂ hvne
  let f : Module.Dual ℂ V := l.comp (delta E)
  have hdv : f u = 2 := by
    simp only [f, LinearMap.comp_apply, delta_apply, delta_neg hE u.property, sub_neg_eq_add,
      map_add, hl]
    norm_num
  refine ⟨⟨u, f, hdv⟩, ?_⟩
  ext w
  rw [Root.apply]
  change w - f w • (u : V) = E w
  have spanU := (finrank_eq_one_iff_of_nonzero' u hune).1 hu
  obtain ⟨c, hc⟩ := spanU ⟨delta E w, LinearMap.mem_range_self _ _⟩
  have hc' : c • (u : V) = delta E w := congrArg Subtype.val hc
  have hf : f w = c := by
    simp only [f, LinearMap.comp_apply, ← hc', map_smul, hl, smul_eq_mul, mul_one]
  rw [hf, hc', delta_apply, sub_sub_cancel]

theorem Root.r_ne_one (r : Root V) : r.r ≠ 1 := by
  intro h
  have hh : -(r.v) = r.v := by
    rw [← r.apply_root, h, Root.one_act]
  apply r.ne_zero
  have hz : (2 : ℂ) • r.v = 0 := by
    rw [two_smul, ← neg_eq_iff_add_eq_zero]
    exact hh
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

theorem Root.r_ne_of_indep (x y : Root V) (h : LinearIndependent ℂ ![x.v,y.v]) :
    x.r ≠ y.r := by
  intro hh
  have he := congrArg (fun T : V ≃ₗ[ℂ] V => T x.v) hh
  rw [x.apply_root, y.apply] at he
  have hz : (2 : ℂ) • x.v + (-y.f x.v) • y.v = 0 := by
    linear_combination (norm := module) -he
  exact (by norm_num : (2 : ℂ) ≠ 0) (h.eq_zero_of_pair hz).1

end
end OMA.G47Aux

namespace OMA.G47Aux
open Module
open OMA.S_mo_455911

def weight {ι : Type*} (i : ι) : ι →₀ ℂ := Finsupp.single i 1

def coordRoot {ι : Type*} (c : ι → ι → ℂ) (d : ∀ i, c i i = 2) (i : ι) :
    Root (ι →₀ ℂ) where
  v := weight i
  f := Finsupp.linearCombination ℂ (c i)
  diag := by simp [weight, d]

@[simp] theorem coord_eval {ι : Type*} (c : ι → ι → ℂ) (d : ∀ i, c i i = 2) (i j : ι) :
    (coordRoot c d i).f (weight j) = c i j := by simp [coordRoot, weight]

theorem weight_indep {ι : Type*} {i j : ι} (h : i ≠ j) :
    LinearIndependent ℂ ![weight i, weight j] := by
  classical
  have hi : weight i ≠ 0 := by simp [weight]
  apply (LinearIndependent.pair_iff' hi).2
  intro t ht
  have hh := congrArg (fun x : ι →₀ ℂ => x j) ht
  simp [weight, h] at hh

theorem coord_ne {ι : Type*} (c : ι → ι → ℂ) (d : ∀ i, c i i = 2) {i j : ι} (h : i ≠ j) :
    (coordRoot c d i).r ≠ (coordRoot c d j).r :=
  Root.r_ne_of_indep _ _ (weight_indep h)

theorem weight_span {ι : Type*} : Submodule.span ℂ (Set.range (weight (ι := ι))) = ⊤ := by
  change Submodule.span ℂ (Set.range (fun i : ι => Finsupp.single i (1 : ℂ))) = ⊤
  simpa using (Finsupp.basisSingleOne (R := ℂ) (ι := ι)).span_eq

theorem Root.param_symm {V : Type*} [AddCommGroup V] [Module ℂ V] (x y : Root V) :
    x.param y = y.param x := by simp [Root.param, mul_comm]

def Root.cycle {V : Type*} [AddCommGroup V] [Module ℂ V] (x y z : Root V) : ℂ :=
  x.f y.v * y.f z.v * z.f x.v

theorem Root.cycle_rotate {V : Type*} [AddCommGroup V] [Module ℂ V] (x y z : Root V) :
    x.cycle y z = y.cycle z x := by unfold Root.cycle; ring

theorem Root.param_conjugated {V : Type*} [AddCommGroup V] [Module ℂ V] (x y z : Root V)
    (hxy : x.param y = 0) (hyz : y.param z = 0) (hzx : z.param x = 0) :
    x.param (z.conjugated y) = 4 - (x.cycle y z + x.cycle z y) := by
  have hx : x.f y.v * y.f x.v = 2 := sub_eq_zero.mp hxy
  have hy : y.f z.v * z.f y.v = 2 := sub_eq_zero.mp hyz
  have hz : z.f x.v * x.f z.v = 2 := sub_eq_zero.mp hzx
  simp only [Root.param, Root.conjugated, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Root.apply, map_sub, map_smul, smul_eq_mul]
  calc
    _ = (x.f y.v * y.f x.v) + (y.f z.v * z.f y.v) * (z.f x.v * x.f z.v) -
        2 - (x.cycle y z + x.cycle z y) := by unfold Root.cycle; ring
    _ = _ := by rw [hx, hy, hz]; ring

theorem Root.cycle_mul {V : Type*} [AddCommGroup V] [Module ℂ V] (x y z : Root V)
    (hxy : x.param y = 0) (hyz : y.param z = 0) (hzx : z.param x = 0) :
    x.cycle y z * x.cycle z y = 8 := by
  have hx : x.f y.v * y.f x.v = 2 := sub_eq_zero.mp hxy
  have hy : y.f z.v * z.f y.v = 2 := sub_eq_zero.mp hyz
  have hz : z.f x.v * x.f z.v = 2 := sub_eq_zero.mp hzx
  calc
    _ = (x.f y.v * y.f x.v) * (y.f z.v * z.f y.v) * (z.f x.v * x.f z.v) := by
      unfold Root.cycle
      ring
    _ = _ := by rw [hx,hy,hz]; norm_num

theorem exists_seed_param : ∃ t : ℂ, t^3+t^2-2*t-1=0 := by
  open Polynomial in
  let p : ℂ[X] := X^3 + X^2 - 2*X - 1
  have hp : p.natDegree = 3 := by
    unfold p
    compute_degree <;> norm_num
  have hd : 0 < p.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root p hd.ne'
  exact ⟨x, by simpa [p, Polynomial.IsRoot] using hx⟩

theorem exists_seed_cartan :
    ∃ (c : Matrix (Fin 3) (Fin 3) ℂ) (d : ∀ i, c i i = 2),
      ∃ ρ : G47 →* ((Fin 3 →₀ ℂ) ≃ₗ[ℂ] (Fin 3 →₀ ℂ)),
        ∀ i, ρ (gen i) = (coordRoot c d i).r := by
  obtain ⟨t, ht⟩ := exists_seed_param
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (2 : ℂ) (by decide : 0 < 2)
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((4-t)^2-32) (by decide : 0 < 2)
  let v := (4-t+s)/4
  let w := (4-t-s)/4
  have hvw : v*w=2 := by dsimp [v,w]; linear_combination -hs/16
  have hsum : 2*v + 2*w = 4-t := by dsimp [v,w]; ring
  let c : Matrix (Fin 3) (Fin 3) ℂ := !![2,u,w; u,2,u; v,u,2]
  have d : ∀ i, c i i = 2 := by intro i; fin_cases i <;> rfl
  let r := coordRoot c d
  have h01 : (r 0).param (r 1) = 0 := by
    simpa [r, Root.param, coordRoot, weight, c, ← pow_two] using sub_eq_zero.mpr hu
  have h12 : (r 1).param (r 2) = 0 := by
    simpa [r, Root.param, coordRoot, weight, c, ← pow_two] using sub_eq_zero.mpr hu
  have h20 : (r 2).param (r 0) = 0 := by
    simpa [r, Root.param, coordRoot, weight, c] using sub_eq_zero.mpr hvw
  have hz : (r 0).cycle (r 1) (r 2) + (r 0).cycle (r 2) (r 1) = 4-t := by
    simp only [Root.cycle, r, coordRoot, weight, Finsupp.linearCombination_single, one_smul]
    change u*u*v + w*u*u = 4-t
    linear_combination hsum + (v+w)*hu
  have hw (i j k : Fin 3)
      (hij : (r i).param (r j) = 0) (hjk : (r j).param (r k) = 0)
      (hki : (r k).param (r i) = 0)
      (h : (r i).cycle (r j) (r k) + (r i).cycle (r k) (r j) = 4-t) :
      ((r i).r * (r k).r * (r j).r * (r k).r)^7=1 := by
    have hp : (r i).param ((r k).conjugated (r j)) = t := by
      rw [Root.param_conjugated _ _ _ hij hjk hki, h]
      ring
    simpa only [Root.r_conjugated, mul_assoc] using Root.pair_seven _ _ t hp ht
  have hz1 : (r 1).cycle (r 2) (r 0) + (r 1).cycle (r 0) (r 2) = 4-t := by
    rw [← Root.cycle_rotate (r 0) (r 1) (r 2), Root.cycle_rotate (r 1) (r 0) (r 2)]
    exact hz
  have hz2 : (r 2).cycle (r 0) (r 1) + (r 2).cycle (r 1) (r 0) = 4-t := by
    rw [← Root.cycle_rotate (r 1) (r 2) (r 0), Root.cycle_rotate (r 2) (r 1) (r 0)]
    exact hz1
  exact ⟨c,d,lift (fun i => (r i).r) (Root.sq _) (Root.sq _) (Root.sq _)
    (Root.pair_four _ _ h01) (Root.pair_four _ _ h12) (Root.pair_four _ _ h20)
    (hw 0 1 2 h01 h12 h20 hz) (hw 1 2 0 h12 h20 h01 hz1) (hw 2 0 1 h20 h01 h12 hz2),
    fun i => lift_gen _ i⟩

end OMA.G47Aux

namespace OMA.G47Aux

open Module
open OMA.S_mo_455911

def cartanForm {ι : Type*} (c : ι → ι → ℂ) :
    (ι →₀ ℂ) →ₗ[ℂ] (ι →₀ ℂ) →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ (fun i => Finsupp.linearCombination ℂ (c i))

@[simp] theorem cartanForm_weight {ι : Type*} (c : ι → ι → ℂ) (i : ι) :
    cartanForm c (weight i) = Finsupp.linearCombination ℂ (c i) := by
  simp [cartanForm, weight]

theorem cartanForm_symm {ι : Type*} (c : ι → ι → ℂ) (hs : ∀ i j, c i j = c j i)
    (x y : ι →₀ ℂ) : cartanForm c x y = cartanForm c y x := by
  have h : cartanForm c = (cartanForm c).flip := by
    apply Finsupp.basisSingleOne.ext
    intro i
    apply Finsupp.basisSingleOne.ext
    intro j
    change cartanForm c (weight i) (weight j) = cartanForm c (weight j) (weight i)
    simp [cartanForm, weight, hs i j]
  exact LinearMap.congr_fun (LinearMap.congr_fun h x) y

theorem cartanForm_preserved {ι : Type*} (c : ι → ι → ℂ)
    (hc : ∀ i, c i i = 2) (hs : ∀ i j, c i j = c j i) (i : ι) (x y : ι →₀ ℂ) :
    cartanForm c ((coordRoot c hc i).r x) ((coordRoot c hc i).r y) = cartanForm c x y := by
  simp only [Root.apply, coordRoot, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, cartanForm_weight]
  rw [cartanForm_symm c hs x (weight i), cartanForm_weight]
  have h := (coordRoot c hc i).diag
  change Finsupp.linearCombination ℂ (c i) (weight i) = 2 at h
  rw [h]
  ring

theorem symmetric_root_cycle {V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (hs : ∀ x y, b x y = b y x)
    (u v w : Root V)
    (hu : ∀ x, 2*b u.v x = b u.v u.v * u.f x) (hu0 : b u.v u.v ≠ 0)
    (hv : ∀ x, 2*b v.v x = b v.v v.v * v.f x) (hv0 : b v.v v.v ≠ 0)
    (hw : ∀ x, 2*b w.v x = b w.v w.v * w.f x) (hw0 : b w.v w.v ≠ 0) :
    u.cycle v w = u.cycle w v := by
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hu0 hv0) hw0)
  calc
    _ = (b u.v u.v * u.f v.v) * (b v.v v.v * v.f w.v) * (b w.v w.v * w.f u.v) := by
      unfold Root.cycle
      ring
    _ = (b u.v u.v * u.f w.v) * (b v.v v.v * v.f u.v) * (b w.v w.v * w.f v.v) := by
      rw [← hu, ← hv, ← hw, ← hu, ← hv, ← hw, hs u.v v.v, hs v.v w.v, hs w.v u.v]
      ring
    _ = _ := by unfold Root.cycle; ring

theorem root_vs_form {V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (r : Root V) (h : ∀ x y, b (r.r x) (r.r y) = b x y)
    (x : V) : 2*b r.v x = b r.v r.v * r.f x := by
  have hh := h r.v x
  rw [r.apply_root, map_neg, LinearMap.neg_apply, r.apply, map_sub, map_smul, smul_eq_mul] at hh
  linear_combination -hh

theorem no_symmetric_rep {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (hV : finrank ℂ V ≤ 3) (ρ : G47 →* (V ≃ₗ[ℂ] V))
    (hd : ∀ i, LinearEquiv.det (ρ (gen i)) = -1)
    (hne : ¬ (ρ (gen 0) = ρ (gen 1) ∧ ρ (gen 1) = ρ (gen 2)))
    (b : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (hs : ∀ x y, b x y = b y x)
    (hp : ∀ g x y, b (ρ g x) (ρ g y) = b x y)
    (hr : ∀ x, (∀ y, b x y = 0) → ∀ g, ρ g x = x) : False := by
  let x := ρ (gen 0)
  let y := ρ (gen 1)
  let z := ρ (gen 2)
  have hx : x^2=1 := by simpa using congrArg ρ a_sq
  have hy : y^2=1 := by simpa using congrArg ρ b_sq
  have hz : z^2=1 := by simpa using congrArg ρ c_sq
  have hxy : x*y ≠ y*x := fun h => hne (ab_comm_collapse ρ h)
  have hyz : y*z ≠ z*y := fun h => hne (bc_comm_collapse ρ h)
  have hzx : z*x ≠ x*z := fun h => hne (ca_comm_collapse ρ h)
  obtain ⟨u,hu⟩ := root_of_det hV x hx (hd 0) (fun h => hxy (commute_of_scalar x y h))
  obtain ⟨v,hv⟩ := root_of_det hV y hy (hd 1) (fun h => hyz (commute_of_scalar y z h))
  obtain ⟨w,hw⟩ := root_of_det hV z hz (hd 2) (fun h => hzx (commute_of_scalar z x h))
  have h0 : u.param v = 0 := by
    apply Root.param_four
    · rw [hu,hv]
      simpa using congrArg ρ ab_four
    · rw [hu,hv]
      exact mul_sq_ne_one_of_noncomm hx hy hxy
  have h1 : v.param w = 0 := by
    apply Root.param_four
    · rw [hv,hw]
      simpa using congrArg ρ bc_four
    · rw [hv,hw]
      exact mul_sq_ne_one_of_noncomm hy hz hyz
  have h2 : w.param u = 0 := by
    apply Root.param_four
    · rw [hw,hu]
      simpa using congrArg ρ ca_four
    · rw [hw,hu]
      exact mul_sq_ne_one_of_noncomm hz hx hzx
  have hForm (r : Root V) (g : G47) (h : r.r = ρ g) :
      (∀ a, 2*b r.v a = b r.v r.v * r.f a) ∧ b r.v r.v ≠ 0 := by
    have he := root_vs_form b r (by rw [h]; exact hp g)
    refine ⟨he, fun hz => ?_⟩
    have hn (a) : b r.v a = 0 := by
      have hh := he a
      rw [hz, zero_mul] at hh
      exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
    have hfix := hr r.v hn g
    rw [← h, r.apply_root] at hfix
    have hf : (2 : ℂ) • r.v = 0 := by
      rw [two_smul, ← neg_eq_iff_add_eq_zero]
      exact hfix
    exact r.ne_zero ((smul_eq_zero.mp hf).resolve_left (by norm_num))
  obtain ⟨hf0,hf0'⟩ := hForm u (gen 0) hu
  obtain ⟨hf1,hf1'⟩ := hForm v (gen 1) hv
  obtain ⟨hf2,hf2'⟩ := hForm w (gen 2) hw
  have hcy := symmetric_root_cycle b hs u v w hf0 hf0' hf1 hf1' hf2 hf2'
  let k := u.cycle v w
  have hk : k^2=8 := by simpa [k, pow_two, ← hcy] using Root.cycle_mul u v w h0 h1 h2
  let t := u.param (w.conjugated v)
  have ht : t = 4 - 2*k := by
    dsimp [t,k]
    rw [Root.param_conjugated u v w h0 h1 h2, ← hcy]
    ring
  have hb : t^3+t^2-2*t-1=0 := by
    apply Root.param_seven
    · rw [Root.r_conjugated, hu, hv, hw, ← mul_assoc, ← mul_assoc]
      simpa using congrArg ρ acbc_seven
    · rw [Root.r_conjugated, hu, hv, hw, ← mul_assoc, ← mul_assoc]
      exact fun h => hne (acbc_one_collapse ρ h)
  have hq : t^2-8*t-16=0 := by rw [ht]; linear_combination 4*hk
  have hl : 86*t+143=0 := by linear_combination hb-(t+9)*hq
  have hf : (497 : ℂ)=0 := by linear_combination 7396*hq-(86*t-831)*hl
  norm_num at hf

end OMA.G47Aux

namespace OMA.G47Aux

open Module OMA.S_mo_455911

section CoordinateLift

variable {J I V : Type*} {M : CoxeterMatrix J} [AddCommGroup V] [Module ℂ V]

/-- Pair coefficients suffice to transport the relations for unequal images. -/
theorem liftable_coord (cs : CoxeterSystem M G47) (ρ : G47 →* (V ≃ₗ[ℂ] V))
    (idx : J → I) (r : I → Root V) (he : ∀ i, (r (idx i)).r = ρ (cs.simple i))
    (hinj : Function.Injective (fun i => (r i).r))
    (c : I → I → ℂ) (d : ∀ i, c i i = 2)
    (hc : ∀ i j, i ≠ j → c i j * c j i = (r i).f (r j).v * (r j).f (r i).v)
    (hz : ∀ i j, i ≠ j → (r i).f (r j).v = 0 ∧ (r j).f (r i).v = 0 →
      c i j = 0 ∧ c j i = 0) :
    M.IsLiftable (fun i => (coordRoot c d (idx i)).r) := by
  intro i j
  by_cases h : idx i = idx j
  · simp [h, ← pow_two]
  by_cases hm : M i j = 0
  · simp [hm]
  have hpow : ((r (idx i)).r * (r (idx j)).r) ^ M i j = 1 := by
    rw [he, he, ← map_mul, ← map_pow, cs.simple_mul_simple_pow, map_one]
  have hi := Root.indep_of_pair_power _ _ (Nat.pos_of_ne_zero hm) hpow (fun hh => h (hinj hh))
  apply Root.pair_transfer _ _ _ _ _ hi hpow
  · simp only [Root.param, coordRoot, weight, Finsupp.linearCombination_single, one_smul]
    rw [hc _ _ h]
  · simpa only [coordRoot, weight, Finsupp.linearCombination_single, one_smul] using hz _ _ h

theorem delta_line_of_projection {W : Type*} [AddCommGroup W] [Module ℂ W]
    (p : W →ₗ[ℂ] V) (E : W ≃ₗ[ℂ] W) (hE : E ^ 2 = 1) (r : Root V)
    (hinter : ∀ w, p (E w) = r.r (p w)) (hfix : ∀ w, p w = 0 → E w = w) :
    ∃ v : W, ∀ w : W, delta E w ∈ ℂ ∙ v := by
  have hp (w : W) : p (delta E w) = r.f (p w) • r.v := by
    rw [delta_apply, map_sub, hinter, r.apply, sub_sub_cancel]
  have hn (w : W) (hw : p (delta E w) = 0) : delta E w = 0 := by
    have hh := (delta_neg hE (LinearMap.mem_range_self (delta E) w)).symm.trans (hfix _ hw)
    have htwo : (2 : ℂ) • delta E w = 0 := by
      rw [two_smul, ← neg_eq_iff_add_eq_zero]
      exact hh
    exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)
  by_cases H : ∀ w, delta E w = 0
  · refine ⟨0, fun w => ?_⟩
    rw [H w]
    exact Submodule.zero_mem _
  push Not at H
  obtain ⟨u, hu⟩ := H
  have hf : r.f (p u) ≠ 0 := by
    intro h
    apply hu
    exact hn u (by simp [hp, h])
  refine ⟨delta E u, fun w => ?_⟩
  let t := r.f (p w) / r.f (p u)
  have ht : p (delta E (w - t • u)) = 0 := by
    simp only [map_sub, map_smul, hp, smul_smul]
    dsimp [t]
    rw [div_mul_cancel₀ _ hf, sub_self]
  have hd := hn _ ht
  rw [map_sub, map_smul, sub_eq_zero] at hd
  exact Submodule.mem_span_singleton.mpr ⟨t, hd.symm⟩

/-- The free coordinate lift has dimension at most the number of original generators. -/
theorem coord_rank_bound (cs : CoxeterSystem M G47) (ρ : G47 →* (V ≃ₗ[ℂ] V))
    (idx : J → I) (hidx : Function.Surjective idx) (r : I → Root V)
    (he : ∀ i, (r (idx i)).r = ρ (cs.simple i))
    (σ : G47 →* ((I →₀ ℂ) ≃ₗ[ℂ] (I →₀ ℂ)))
    (hσ : ∀ i, σ (cs.simple i) =
      (coordRoot (fun i j => (r i).f (r j).v) (fun i => (r i).diag) (idx i)).r)
    (hroot : ∀ i, ∃ s : Root V, s.r = ρ (gen i)) :
    Module.Finite ℂ (I →₀ ℂ) ∧ finrank ℂ (I →₀ ℂ) ≤ 3 := by
  classical
  let c (i j : I) := (r i).f (r j).v
  let d : ∀ i, c i i = 2 := fun i => (r i).diag
  let p := Finsupp.linearCombination ℂ (fun i => (r i).v)
  have hp (i : I) : p (weight i) = (r i).v := by simp [p, weight]
  have hf (i : I) : (coordRoot c d i).f = (r i).f.comp p := by
    apply Finsupp.basisSingleOne.ext
    intro j
    change (coordRoot c d i).f (weight j) = (r i).f (p (weight j))
    rw [coord_eval, hp]
  have hinter (g : G47) (w : I →₀ ℂ) : p (σ g w) = ρ g (p w) := by
    refine cs.simple_induction (p := fun g => ∀ w, p (σ g w) = ρ g (p w)) g ?_ ?_ ?_ w
    · intro i w
      rw [hσ, ← he, Root.apply, Root.apply, map_sub, map_smul, hf, LinearMap.comp_apply]
      change p w - (r (idx i)).f (p w) • p (weight (idx i)) = _
      rw [hp]
    · simp
    · intro g h hg hh w
      rw [map_mul, map_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply, hg, hh]
  have hfix (g : G47) (w : I →₀ ℂ) (hw : p w = 0) : σ g w = w := by
    apply cs.simple_induction (p := fun g => σ g w = w) g
    · intro i
      rw [hσ, Root.apply, hf, LinearMap.comp_apply, hw, map_zero, zero_smul, sub_zero]
    · simp
    · intro g h hg hh
      rw [map_mul, LinearEquiv.mul_apply, hh, hg]
  have hlin (i : Fin 3) : ∃ v : I →₀ ℂ, ∀ w, delta (σ (gen i)) w ∈ ℂ ∙ v := by
    obtain ⟨s, hs⟩ := hroot i
    refine delta_line_of_projection p _ (by rw [← map_pow, gen_sq, map_one]) s ?_ (hfix (gen i))
    rw [hs]
    exact hinter (gen i)
  choose v hv using hlin
  let U := Submodule.span ℂ (Set.range v)
  have hdiff (g : G47) (w : I →₀ ℂ) : w - σ g w ∈ U := by
    refine gen_induction (P := fun g => ∀ w, w - σ g w ∈ U) g ?_ ?_ ?_ w
    · intro i w
      exact Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self i)) (hv i w)
    · simp
    · intro g h hg hh w
      rw [map_mul, LinearEquiv.mul_apply, ← sub_add_sub_cancel w (σ h w)]
      exact U.add_mem (hh w) (hg (σ h w))
  have hweight (i : I) : weight i ∈ U := by
    obtain ⟨j, rfl⟩ := hidx i
    have hw := hdiff (cs.simple j) (weight (idx j))
    rw [hσ] at hw
    change (coordRoot c d (idx j)).v - (coordRoot c d (idx j)).r (coordRoot c d (idx j)).v ∈ U at hw
    rw [Root.apply_root, sub_neg_eq_add, ← two_smul ℂ] at hw
    exact (U.smul_mem_iff (by norm_num : (2 : ℂ) ≠ 0)).mp hw
  have hU : U = ⊤ := by
    apply top_unique
    rw [← weight_span]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr hweight)
  refine ⟨?_, ?_⟩
  · rw [Module.finite_def, ← hU]
    exact Submodule.fg_span (Set.finite_range v)
  · simpa using finrank_le_of_span_eq_top hU

end CoordinateLift

end OMA.G47Aux

namespace OMA.G47Aux

open Module OMA.S_mo_455911

theorem commute_of_commute_simple {J H : Type*} {M : CoxeterMatrix J} [Group H]
    (cs : CoxeterSystem M G47) (f : G47 →* H)
    (h : ∀ i j, Commute (f (cs.simple i)) (f (cs.simple j))) (a b : G47) :
    Commute (f a) (f b) := by
  have hs (i : J) (g : G47) : Commute (f (cs.simple i)) (f g) := by
    apply cs.simple_induction (p := fun g => Commute (f (cs.simple i)) (f g)) g
    · exact h i
    · rw [map_one]; exact Commute.one_right _
    · intro x y hx hy
      rw [map_mul]; exact hx.mul_right hy
  apply cs.simple_induction (p := fun a => Commute (f a) (f b)) a
  · exact fun i => hs i b
  · rw [map_one]; exact Commute.one_left _
  · intro x y hx hy
    rw [map_mul]; exact hx.mul_left hy

def sqroot (z : ℂ) : ℂ := Classical.choose (IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < 2))

theorem sqroot_sq (z : ℂ) : sqroot z ^ 2 = z :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < 2))

@[simp] theorem sqroot_zero : sqroot 0 = 0 := by
  simpa [pow_two, mul_self_eq_zero] using sqroot_sq 0

/-- A Coxeter system would produce a symmetric representation of dimension at most three. -/
theorem no_coxeter {J : Type} {M : CoxeterMatrix J} (cs : CoxeterSystem M G47) : False := by
  classical
  obtain ⟨c₀, d₀, ρ, hρ⟩ := exists_seed_cartan
  have hn : ¬ ∀ i j, Commute (ρ (cs.simple i)) (ρ (cs.simple j)) := by
    intro h
    have hxy := (ab_comm_collapse ρ (commute_of_commute_simple cs ρ h (gen 0) (gen 1)).eq).1
    rw [hρ, hρ] at hxy
    exact coord_ne c₀ d₀ (by decide : (0 : Fin 3) ≠ 1) hxy
  push Not at hn
  obtain ⟨i₀, j₀, hij₀⟩ := hn
  let D := LinearEquiv.det.comp ρ
  have hD : D ≠ 1 := by
    intro h
    have hh := DFunLike.congr_fun h (gen 0)
    change LinearEquiv.det (ρ (gen 0)) = 1 at hh
    rw [hρ, Root.det] at hh
    norm_num at hh
  have hsign : coxSign cs ≠ 1 := by
    intro h
    have hh := coxSign_simple cs i₀
    rw [h] at hh
    norm_num at hh
  have hd (i : J) : LinearEquiv.det (ρ (cs.simple i)) = -1 := by
    change D (cs.simple i) = -1
    rw [chars_unique D (coxSign cs) hD hsign, coxSign_simple]
  have hscalar (i : J) : (ρ (cs.simple i)).toLinearMap ≠
      -(1 : Module.End ℂ (Fin 3 →₀ ℂ)) := by
    intro h
    have hall (j : J) : ρ (cs.simple i) = ρ (cs.simple j) := by
      obtain ⟨g, hg⟩ := isConj_iff.mp (ρ.map_isConj (simple_conj cs i j))
      rw [← hg, ← commute_of_scalar _ _ h, mul_assoc, mul_inv_cancel, mul_one]
    apply hij₀
    rw [← hall i₀, ← hall j₀]
  let I := Set.range (fun i => ρ (cs.simple i))
  let idx (i : J) : I := ⟨ρ (cs.simple i), Set.mem_range_self i⟩
  have hidx : Function.Surjective idx := by
    rintro ⟨a, i, rfl⟩
    exact ⟨i, rfl⟩
  have hne : idx i₀ ≠ idx j₀ := by
    intro h
    apply hij₀
    have he : ρ (cs.simple i₀) = ρ (cs.simple j₀) := congrArg Subtype.val h
    rw [he]
  have hr (i : I) : ∃ r : Root (Fin 3 →₀ ℂ), r.r = i.val := by
    obtain ⟨j, rfl⟩ := hidx i
    apply root_of_det (by simp) _ _ (hd j) (hscalar j)
    rw [← map_pow, cs.simple_sq, map_one]
  choose r hr using hr
  have he (i : J) : (r (idx i)).r = ρ (cs.simple i) := hr (idx i)
  have hinj : Function.Injective (fun i => (r i).r) := by
    intro i j h
    apply Subtype.ext
    simpa only [hr] using h
  let c (i j : I) := (r i).f (r j).v
  let d : ∀ i, c i i = 2 := fun i => (r i).diag
  have hLift := liftable_coord cs ρ idx r he hinj c d (fun _ _ _ => rfl) (fun _ _ _ h => h)
  let σ := cs.lift ⟨_, hLift⟩
  have hσ (i : J) : σ (cs.simple i) = (coordRoot c d (idx i)).r :=
    cs.lift_apply_simple hLift i
  obtain ⟨hfin, hdim⟩ := coord_rank_bound cs ρ idx hidx r he σ hσ (fun i => ⟨_, (hρ i).symm⟩)
  let : Module.Finite ℂ (I →₀ ℂ) := hfin
  let c' (i j : I) := if i = j then 2 else sqroot (c i j * c j i)
  have d' (i : I) : c' i i = 2 := if_pos rfl
  have hs (i j : I) : c' i j = c' j i := by
    by_cases h : i = j
    · rw [h]
    · simp only [c', if_neg h, if_neg (Ne.symm h), mul_comm]
  have hc' (i j : I) (h : i ≠ j) : c' i j * c' j i = c i j * c j i := by
    simp only [c', if_neg h, if_neg h.symm]
    rw [mul_comm (c j i) (c i j), ← pow_two, sqroot_sq]
  have hz' (i j : I) (h : i ≠ j) (hz : c i j = 0 ∧ c j i = 0) :
      c' i j = 0 ∧ c' j i = 0 := by
    simp [c', h, h.symm, hz.1, hz.2]
  have hLift' := liftable_coord cs ρ idx r he hinj c' d' hc' hz'
  let τ := cs.lift ⟨_, hLift'⟩
  have hτ (i : J) : τ (cs.simple i) = (coordRoot c' d' (idx i)).r :=
    cs.lift_apply_simple hLift' i
  have hτne : ¬ (τ (gen 0) = τ (gen 1) ∧ τ (gen 1) = τ (gen 2)) := by
    intro h
    have hh (i : J) : (coordRoot c' d' (idx i)).r = τ (gen 0) := by
      rcases image_of_equal τ h (cs.simple i) with hi | hi
      · rw [hτ] at hi
        exact False.elim ((coordRoot c' d' (idx i)).r_ne_one hi)
      · rwa [hτ] at hi
    exact coord_ne c' d' hne ((hh i₀).trans (hh j₀).symm)
  let E := LinearEquiv.det.comp τ
  have hE : E ≠ 1 := by
    intro h
    have hh := DFunLike.congr_fun h (cs.simple i₀)
    change LinearEquiv.det (τ (cs.simple i₀)) = 1 at hh
    rw [hτ, Root.det] at hh
    norm_num at hh
  have hdet (i : Fin 3) : LinearEquiv.det (τ (gen i)) = -1 := by
    change E (gen i) = -1
    have h₀ : E (gen 0) = -1 := char_sign_value E hE
    obtain ⟨h₁, h₂⟩ := abelian_images_equal E
    fin_cases i
    · exact h₀
    · exact h₁.symm.trans h₀
    · exact h₂.symm.trans (h₁.symm.trans h₀)
  let b := cartanForm c'
  have hb (g : G47) : ∀ x y, b (τ g x) (τ g y) = b x y := by
    apply cs.simple_induction (p := fun g => ∀ x y, b (τ g x) (τ g y) = b x y) g
    · intro i x y
      rw [hτ]
      exact cartanForm_preserved c' d' hs _ x y
    · simp
    · intro x y hx hy u v
      rw [map_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply, hx, hy]
  have hrad (x : I →₀ ℂ) (hx : ∀ y, b x y = 0) (g : G47) : τ g x = x := by
    apply cs.simple_induction (p := fun g => τ g x = x) g
    · intro i
      have hi := hx (weight (idx i))
      change cartanForm c' x (weight (idx i)) = 0 at hi
      rw [cartanForm_symm c' hs x _, cartanForm_weight] at hi
      change (coordRoot c' d' (idx i)).f x = 0 at hi
      rw [hτ, Root.apply, hi, zero_smul, sub_zero]
    · simp
    · intro g h hg hh
      rw [map_mul, LinearEquiv.mul_apply, hh, hg]
  exact no_symmetric_rep hdim τ hdet hτne b (cartanForm_symm c' hs) hb hrad

end OMA.G47Aux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_455911.main) := by
  rintro ⟨J, M, ⟨e⟩⟩
  exact OMA.G47Aux.no_coxeter (M.toCoxeterSystem.map e.symm)
