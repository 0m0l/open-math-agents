import OMAStatements.S_mo_495690
import Mathlib

namespace MO495690

abbrev F := ZMod 197

private instance : Fact (Nat.Prime 197) := ⟨by norm_num⟩

def α : F := 104

theorem alpha_pow_seven : α^7 = 1 := by decide

theorem alpha_four_ne_five : α^4 ≠ α^5 := by decide

/-- Equal brackets obstruct a seventh root of the order-seven diagonal action. -/
theorem no_diagonal_root (r₁ r₂ r₃ r₄ r₅ r₆ : F)
    (hn₁ : r₁ ≠ 0) (hn₂ : r₂ ≠ 0) (hn₃ : r₃ ≠ 0) (hn₆ : r₆ ≠ 0)
    (h₁ : r₁*r₂ = r₄*r₆) (h₂ : r₁*r₃ = r₅*r₆)
    (h₃ : r₁*r₄ = r₂*r₃) (h₄ : r₁*r₅ = r₂*r₄)
    (h₅ : r₂*r₆ = r₃*r₅)
    (hfour : r₄^7 = α^4) (hfive : r₅^7 = α^5) : False := by
  let k := r₁^5 * r₂^4 * r₃^3 * r₆^3
  have hk : k ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hn₁)
      (pow_ne_zero _ hn₂)) (pow_ne_zero _ hn₃)) (pow_ne_zero _ hn₆)
  have he : k*r₄^7 = k*r₅^7 := calc
    _ = (r₄*r₆)^2 * (r₁*r₃)^3 * (r₁*r₄)^2 * (r₂*r₄)^3 * (r₂*r₆) := by
      dsimp [k]
      ring
    _ = (r₁*r₂)^2 * (r₅*r₆)^3 * (r₂*r₃)^2 * (r₁*r₅)^3 * (r₃*r₅) := by
      rw [← h₁, h₂, h₃, ← h₄, h₅]
    _ = _ := by dsimp [k]; ring
  exact alpha_four_ne_five (hfour ▸ hfive ▸ mul_left_cancel₀ hk he)

end MO495690

namespace MO495690

abbrev Coord := Fin 6
abbrev V := Coord → F

def weight (i : Coord) : ℕ := i.val + 1

def cocycle (u v : V) : V :=
  fun k => ∑ i : Coord, ∑ j : Coord,
    if i < j ∧ (weight i + weight j) % 7 = weight k then u i * v j else 0

theorem cocycle_add_left (u v w : V) :
    cocycle (u+v) w = cocycle u w + cocycle v w := by
  funext k
  unfold cocycle
  simp only [Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    split_ifs <;> ring

theorem cocycle_add_right (u v w : V) :
    cocycle u (v+w) = cocycle u v + cocycle u w := by
  funext k
  unfold cocycle
  simp only [Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    split_ifs <;> ring

@[simp] theorem cocycle_zero_left (v : V) : cocycle 0 v = 0 := by
  funext k
  simp [cocycle]

@[simp] theorem cocycle_zero_right (v : V) : cocycle v 0 = 0 := by
  funext k
  simp [cocycle]

@[simp] theorem cocycle_neg_left (u v : V) : cocycle (-u) v = -cocycle u v := by
  apply eq_neg_of_add_eq_zero_left
  rw [← cocycle_add_left, neg_add_cancel, cocycle_zero_left]

structure Kernel where
  vector : V
  central : V
  deriving Fintype

theorem Kernel.ext' {x y : Kernel}
    (hv : x.vector = y.vector) (hc : x.central = y.central) : x = y := by
  cases x
  cases y
  simp_all

instance : Group Kernel where
  mul x y := ⟨x.vector+y.vector, x.central+y.central+cocycle x.vector y.vector⟩
  one := ⟨0,0⟩
  inv x := ⟨-x.vector,-x.central+cocycle x.vector x.vector⟩
  mul_assoc x y z := by
    apply Kernel.ext'
    · exact add_assoc _ _ _
    · change (x.central+y.central+cocycle x.vector y.vector)+z.central+
          cocycle (x.vector+y.vector) z.vector =
        x.central+(y.central+z.central+cocycle y.vector z.vector)+
          cocycle x.vector (y.vector+z.vector)
      rw [cocycle_add_left, cocycle_add_right]
      abel
  one_mul x := by
    apply Kernel.ext'
    · exact zero_add _
    · change 0+x.central+cocycle 0 x.vector = x.central
      simp
  mul_one x := by
    apply Kernel.ext'
    · exact add_zero _
    · change x.central+0+cocycle x.vector 0 = x.central
      simp
  inv_mul_cancel x := by
    apply Kernel.ext'
    · exact neg_add_cancel _
    · change (-x.central+cocycle x.vector x.vector)+x.central+
          cocycle (-x.vector) x.vector = 0
      rw [cocycle_neg_left]
      abel

def basis (i : Coord) : V := Pi.single i 1

def vectorBasis (i : Coord) : Kernel := ⟨basis i, 0⟩

def centralBasis (i : Coord) : Kernel := ⟨0, basis i⟩

theorem cocycle_basis (i j k : Coord) (r s : F) :
    cocycle (r • basis i) (s • basis j) k =
      if i < j ∧ (weight i + weight j) % 7 = weight k then r*s else 0 := by
  classical
  unfold cocycle basis
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hl
      simp [Pi.single_eq_of_ne hl]
    · simp
  · intro l _ hl
    apply Finset.sum_eq_zero
    intro m _
    simp [Pi.single_eq_of_ne hl]
  · simp

open scoped commutatorElement

theorem commutator_coordinates (x y : Kernel) :
    ⁅x, y⁆ = ⟨0, cocycle x.vector y.vector - cocycle y.vector x.vector⟩ := by
  have he : ⁅x, y⁆ = (x*y)*(y*x)⁻¹ := by
    simp [commutatorElement_def, mul_assoc]
  rw [he, mul_inv_eq_iff_eq_mul]
  apply Kernel.ext'
  · change x.vector+y.vector = 0+(y.vector+x.vector)
    simp [add_comm]
  · change x.central+y.central+cocycle x.vector y.vector =
      (cocycle x.vector y.vector-cocycle y.vector x.vector)+
        (y.central+x.central+cocycle y.vector x.vector)+cocycle 0 (y.vector+x.vector)
    rw [cocycle_zero_left]
    abel

theorem commutator_of_scaled_basis {x y : Kernel} {i j k : Coord} {r s : F}
    (hi : x.vector = r • basis i) (hj : y.vector = s • basis j)
    (hij : i < j) (hk : (weight i + weight j) % 7 = weight k) :
    ⁅x, y⁆ = ⟨0, (r*s) • basis k⟩ := by
  rw [commutator_coordinates, hi, hj]
  refine Kernel.ext' ?_ ?_
  · rfl
  funext l
  change cocycle (r • basis i) (s • basis j) l -
    cocycle (s • basis j) (r • basis i) l = ((r*s) • basis k) l
  rw [cocycle_basis, cocycle_basis]
  have hji := not_lt_of_ge hij.le
  by_cases he : l = k
  · subst l
    simp [hij, hji, hk, basis]
  · have hn : weight k ≠ weight l := by
      intro hh
      apply he
      apply Fin.ext
      unfold weight at hh
      omega
    simp [hij, hji, hk, hn, basis, Pi.single_eq_of_ne he]

theorem alpha_weight_ne_one (i : Coord) : α^(weight i) ≠ 1 := by
  fin_cases i <;> decide

theorem alpha_weights_distinct {i j : Coord} (h : α^(weight i) = α^(weight j)) :
    i = j := by
  fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (by revert h; decide)

def dilate (v : V) : V := fun i => α^(weight i) * v i

theorem dilate_add (u v : V) : dilate (u+v) = dilate u + dilate v := by
  funext i
  exact mul_add _ _ _

private theorem alpha_pow_mod (n : ℕ) : α^(n % 7) = α^n := by
  calc
    α^(n % 7) = α^(n % 7) * (α^7)^(n / 7) := by rw [alpha_pow_seven, one_pow, mul_one]
    _ = α^(n % 7 + 7*(n/7)) := by rw [pow_add, pow_mul]
    _ = α^n := by rw [Nat.mod_add_div]

theorem cocycle_dilate (u v : V) : cocycle (dilate u) (dilate v) = dilate (cocycle u v) := by
  funext k
  unfold cocycle dilate
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    split_ifs with h
    · have hscale : α^(weight i) * α^(weight j) = α^(weight k) := by
        rw [← pow_add, ← alpha_pow_mod (weight i+weight j), h.2]
      linear_combination u i * v j * hscale
    · simp

noncomputable def dilation : MulAut Kernel where
  toFun x := ⟨dilate x.vector, dilate x.central⟩
  invFun x := ⟨fun i => x.vector i / α^(weight i),
    fun i => x.central i / α^(weight i)⟩
  left_inv x := by
    apply Kernel.ext' <;> funext i
    · exact mul_div_cancel_left₀ _ (pow_ne_zero _ (by decide : α ≠ 0))
    · exact mul_div_cancel_left₀ _ (pow_ne_zero _ (by decide : α ≠ 0))
  right_inv x := by
    apply Kernel.ext' <;> funext i
    · exact mul_div_cancel₀ _ (pow_ne_zero _ (by decide : α ≠ 0))
    · exact mul_div_cancel₀ _ (pow_ne_zero _ (by decide : α ≠ 0))
  map_mul' x y := by
    apply Kernel.ext'
    · exact dilate_add _ _
    · change dilate (x.central+y.central+cocycle x.vector y.vector) =
        dilate x.central+dilate y.central+cocycle (dilate x.vector) (dilate y.vector)
      rw [cocycle_dilate, dilate_add, dilate_add]

theorem dilation_pow_coordinates (n : ℕ) (x : Kernel) (i : Coord) :
    ((dilation^n) x).vector i = (α^(weight i))^n * x.vector i ∧
    ((dilation^n) x).central i = (α^(weight i))^n * x.central i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', MulAut.mul_apply]
    change α^(weight i) * ((dilation^n) x).vector i =
      (α^(weight i))^(n+1)*x.vector i ∧ α^(weight i)*((dilation^n) x).central i =
      (α^(weight i))^(n+1)*x.central i
    rw [ih.1, ih.2, pow_succ', mul_assoc]
    simp only [mul_assoc, and_self]

theorem dilation_pow_seven : dilation^7 = 1 := by
  ext x : 1
  apply Kernel.ext' <;> funext i
  · have hh := (dilation_pow_coordinates 7 x i).1
    rwa [← pow_mul, Nat.mul_comm, pow_mul, alpha_pow_seven, one_pow, one_mul] at hh
  · have hh := (dilation_pow_coordinates 7 x i).2
    rwa [← pow_mul, Nat.mul_comm, pow_mul, alpha_pow_seven, one_pow, one_mul] at hh

theorem dilation_fixed {n : Fin 7} (hn : n ≠ 0) {x : Kernel}
    (hx : (dilation^n.val) x = x) : x = 1 := by
  have hscale (i : Coord) : (α^(weight i))^n.val ≠ 1 := by
    fin_cases n <;> fin_cases i <;> first | contradiction | decide
  apply Kernel.ext' <;> funext i
  · have hh := (dilation_pow_coordinates n.val x i).1
    rw [hx] at hh
    change x.vector i = 0
    apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr (hscale i))
    rw [sub_mul, one_mul, ← hh, sub_self]
  · have hh := (dilation_pow_coordinates n.val x i).2
    rw [hx] at hh
    change x.central i = 0
    apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr (hscale i))
    rw [sub_mul, one_mul, ← hh, sub_self]

end MO495690

namespace MO495690

open scoped commutatorElement

theorem vector_mul (x y : Kernel) : (x*y).vector = x.vector+y.vector := rfl
theorem vector_inv (x : Kernel) : x⁻¹.vector = -x.vector := rfl
theorem vector_one : (1 : Kernel).vector = 0 := rfl

theorem commutes_of_vector_zero {x : Kernel} (hx : x.vector = 0) (y : Kernel) :
    x*y = y*x := by
  apply commutatorElement_eq_one_iff_mul_comm.mp
  rw [commutator_coordinates, hx, cocycle_zero_left, cocycle_zero_right, sub_zero]
  rfl

theorem vector_zero_of_commutes {x : Kernel} (hx : ∀ y : Kernel, x*y = y*x) :
    x.vector = 0 := by
  have hh (j k : Coord) :
      cocycle x.vector (basis j) k - cocycle (basis j) x.vector k = 0 := by
    have hc := commutatorElement_eq_one_iff_mul_comm.mpr (hx (vectorBasis j))
    rw [commutator_coordinates] at hc
    exact congrArg (fun z : Kernel => z.central k) hc
  funext i
  fin_cases i
  · have h := hh 1 2
    simpa [cocycle, basis, weight, Fin.sum_univ_succ, Pi.single_apply] using h
  · have h := hh 0 2
    simpa [cocycle, basis, weight, Fin.sum_univ_succ, Pi.single_apply] using h
  · have h := hh 0 3
    simpa [cocycle, basis, weight, Fin.sum_univ_succ, Pi.single_apply] using h
  · have h := hh 0 4
    simpa [cocycle, basis, weight, Fin.sum_univ_succ, Pi.single_apply] using h
  · have h := hh 0 5
    simpa [cocycle, basis, weight, Fin.sum_univ_succ, Pi.single_apply] using h
  · have h := hh 1 0
    simpa [cocycle, basis, weight, Fin.sum_univ_succ, Pi.single_apply] using h

theorem vector_zero_map (g : MulAut Kernel) {x : Kernel} (hx : x.vector = 0) :
    (g x).vector = 0 := by
  apply vector_zero_of_commutes
  intro y
  obtain ⟨z, rfl⟩ := g.surjective y
  rw [← map_mul, ← map_mul, commutes_of_vector_zero hx]

theorem vector_map_eq (g : MulAut Kernel) {x y : Kernel} (h : x.vector = y.vector) :
    (g x).vector = (g y).vector := by
  have hx : (x*y⁻¹).vector = 0 := by rw [vector_mul, vector_inv, h, add_neg_cancel]
  have hg := vector_zero_map g hx
  rw [map_mul, map_inv, vector_mul, vector_inv, ← sub_eq_add_neg] at hg
  exact sub_eq_zero.mp hg

noncomputable def induced (g : MulAut Kernel) : V →ₗ[F] V :=
  AddMonoidHom.toZModLinearMap 197 {
    toFun := fun v => (g ⟨v,0⟩).vector
    map_zero' := by
      change (g 1).vector = 0
      rw [map_one, vector_one]
    map_add' := fun u v => by
      calc
        (g ⟨u+v,0⟩).vector = (g (⟨u,0⟩ * ⟨v,0⟩)).vector := vector_map_eq g rfl
        _ = _ := by rw [map_mul, vector_mul] }

theorem induced_vector (g : MulAut Kernel) (x : Kernel) :
    induced g x.vector = (g x).vector :=
  vector_map_eq g rfl

theorem induced_injective (g : MulAut Kernel) : Function.Injective (induced g) := by
  intro u v h
  have he : (g ⟨u,0⟩).vector = (g ⟨v,0⟩).vector := h
  have hh := vector_map_eq g.symm he
  simpa using hh

end MO495690

namespace MO495690

open scoped commutatorElement

private theorem dilate_basis (i : Coord) : dilate (basis i) = α^(weight i) • basis i := by
  funext j
  by_cases h : j = i
  · subst j
    rfl
  · simp [dilate, basis, Pi.single_eq_of_ne h]

theorem no_seventh_root_on_vectors (g : MulAut Kernel)
    (hroot : ∀ x : Kernel, ((g^7) x).vector = dilate x.vector) : False := by
  let r (i : Coord) := induced g (basis i) i
  have hc (i : Coord) : induced g (dilate (basis i)) = dilate (induced g (basis i)) := by
    let x := vectorBasis i
    change induced g (dilate x.vector) = dilate (induced g x.vector)
    rw [← hroot x, induced_vector, induced_vector, ← hroot (g x)]
    have he : g * g^7 = g^7 * g := (Commute.refl g).pow_right 7
    exact congrArg (fun a : MulAut Kernel => (a x).vector) he
  have hb (i : Coord) : induced g (basis i) = r i • basis i := by
    funext j
    by_cases h : j = i
    · subst j
      simp [basis, r]
    · have he := congrFun (hc i) j
      rw [dilate_basis, map_smul] at he
      change α^(weight i) * induced g (basis i) j =
        α^(weight j) * induced g (basis i) j at he
      have hneq : α^(weight i) ≠ α^(weight j) :=
        fun e => h (alpha_weights_distinct e).symm
      have hz : induced g (basis i) j = 0 := by
        apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hneq)
        rw [sub_mul, he, sub_self]
      rw [hz]
      simp [basis, Pi.single_eq_of_ne h]
  have hr (i : Coord) : r i ≠ 0 := by
    intro hz
    have hh : induced g (basis i) = induced g 0 := by
      rw [hb, hz, zero_smul, map_zero]
    have hzero := congrFun (induced_injective g hh) i
    simp [basis] at hzero
  have hp (i : Coord) (n : ℕ) : ((g^n) (vectorBasis i)).vector = r i^n • basis i := by
    induction n with
    | zero => simp [vectorBasis]
    | succ n ih =>
      rw [pow_succ', MulAut.mul_apply, ← induced_vector, ih, map_smul, hb, smul_smul, pow_succ]
  have hpow (i : Coord) : r i^7 = α^(weight i) := by
    have hh := hp i 7
    rw [hroot, show (vectorBasis i).vector = basis i from rfl, dilate_basis] at hh
    simpa [basis] using (congrFun hh i).symm
  have hrel (i j m n k : Coord) (hij : i < j) (hmn : m < n)
      (hk : (weight i+weight j)%7 = weight k)
      (hk' : (weight m+weight n)%7 = weight k) : r i*r j = r m*r n := by
    have hbase (a : Coord) : (vectorBasis a).vector = (1 : F) • basis a := by
      simp [vectorBasis]
    have he : ⁅vectorBasis i, vectorBasis j⁆ = ⁅vectorBasis m, vectorBasis n⁆ := by
      rw [commutator_of_scaled_basis (hbase i) (hbase j) hij hk,
        commutator_of_scaled_basis (hbase m) (hbase n) hmn hk']
    have hv (a : Coord) : (g (vectorBasis a)).vector = r a • basis a := by
      rw [← induced_vector]
      exact hb a
    have hh := congrArg g he
    rw [map_commutatorElement, map_commutatorElement,
      commutator_of_scaled_basis (hv i) (hv j) hij hk,
      commutator_of_scaled_basis (hv m) (hv n) hmn hk'] at hh
    simpa [basis] using congrArg (fun z : Kernel => z.central k) hh
  exact no_diagonal_root (r 0) (r 1) (r 2) (r 3) (r 4) (r 5)
    (hr 0) (hr 1) (hr 2) (hr 5)
    (hrel 0 1 3 5 2 (by decide) (by decide) (by decide) (by decide))
    (hrel 0 2 4 5 3 (by decide) (by decide) (by decide) (by decide))
    (hrel 0 3 1 2 4 (by decide) (by decide) (by decide) (by decide))
    (hrel 0 4 1 3 5 (by decide) (by decide) (by decide) (by decide))
    (hrel 1 5 2 4 0 (by decide) (by decide) (by decide) (by decide))
    (hpow 3) (hpow 4)

end MO495690

namespace MO495690

open scoped Pointwise

private theorem seventh_root_mod49 (x : Multiplicative (ZMod 49)) (hx : x^7 = 1) :
    ∃ y : Multiplicative (ZMod 49), y^7 = x := by
  let a := Multiplicative.toAdd x
  have ha : 7 • a = 0 := hx
  rw [nsmul_eq_mul] at ha
  have hd : 49 ∣ 7 * a.val := by
    apply (ZMod.natCast_eq_zero_iff (7*a.val) 49).mp
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    exact ha
  have hdiv : 7 ∣ a.val := by omega
  refine ⟨Multiplicative.ofAdd ((a.val/7 : ℕ) : ZMod 49), ?_⟩
  change 7 • ((a.val/7 : ℕ) : ZMod 49) = a
  rw [nsmul_eq_mul]
  change ((7 : ℕ) : ZMod 49) * ((a.val/7 : ℕ) : ZMod 49) = a
  rw [← Nat.cast_mul, Nat.mul_div_cancel' hdiv,
    ZMod.natCast_zmod_val]

theorem quotient_has_seventh_root {H : Type*} [Group H]
    (S D : Subgroup H) [S.Normal] (hdis : Disjoint D S) (hsup : D ⊔ S = ⊤)
    (hcyc : IsCyclic D) (hcard : Nat.card D = 49) {z : H}
    (hz : z^7 = 1) : ∃ t : H, (QuotientGroup.mk (t^7) : H ⧸ S) = QuotientGroup.mk z := by
  have hcompl : D.IsComplement' S := by
    apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hdis
    rw [← Subgroup.mul_normal, hsup, Subgroup.coe_top]
  let e : (H ⧸ S) ≃* Multiplicative (ZMod 49) :=
    hcompl.QuotientMulEquiv.trans (hcard ▸ (zmodCyclicMulEquiv hcyc).symm)
  have he : (e (QuotientGroup.mk z))^7 = 1 := by
    rw [← map_pow, ← QuotientGroup.mk_pow, hz, QuotientGroup.mk_one, map_one]
  obtain ⟨t, ht⟩ := seventh_root_mod49 (e (QuotientGroup.mk z)) he
  obtain ⟨v, hv⟩ := QuotientGroup.mk'_surjective S (e.symm t)
  refine ⟨v, e.injective ?_⟩
  rw [QuotientGroup.mk_pow, map_pow]
  change ((e (QuotientGroup.mk' S v))^7) = _
  rw [hv, MulEquiv.apply_symm_apply, ht]

theorem no_target_conjugation {H : Type*} [Group H]
    (S : Subgroup H) [S.Normal] (E : Kernel ≃* S) (z t : H)
    (hpow : (QuotientGroup.mk (t^7) : H ⧸ S) = QuotientGroup.mk z)
    (hact : ∀ x : Kernel, (MulAut.conjNormal z (E x) : H) = E (dilation x)) :
    False := by
  let k := t^7 * z⁻¹
  have hk : k ∈ S := by
    apply (QuotientGroup.eq_one_iff k).mp
    change QuotientGroup.mk (t^7*z⁻¹) = (1 : H ⧸ S)
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hpow, mul_inv_cancel]
  let w := E.symm ⟨k,hk⟩
  have hw : (E w : H) = k := by
    change ((E (E.symm ⟨k,hk⟩) : S) : H) = k
    rw [MulEquiv.apply_symm_apply]
  let g : MulAut Kernel := MulAut.congr E.symm (MulAut.conjNormal t)
  apply no_seventh_root_on_vectors g
  intro x
  have hg : g^7 = MulAut.congr E.symm (MulAut.conjNormal (t^7)) := by
    rw [map_pow, map_pow]
  have hgi : (E ((g^7) x) : H) = (MulAut.conjNormal (t^7) (E x) : H) := by
    rw [hg]
    change (↑(E (E.symm (MulAut.conjNormal (t^7) (E x)))) : H) = _
    rw [MulEquiv.apply_symm_apply]
  have he : (g^7) x = w * dilation x * w⁻¹ := by
    apply E.injective
    apply Subtype.ext
    rw [hgi, map_mul, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
      hw, ← hact x, MulAut.conjNormal_apply, MulAut.conjNormal_apply]
    dsimp [k]
    group
  rw [he, vector_mul, vector_mul, vector_inv]
  change w.vector + dilate x.vector + -w.vector = dilate x.vector
  abel

end MO495690

namespace MO495690

open OMA.S_mo_495690

abbrev Seven := Multiplicative (ZMod 7)

noncomputable def action : Seven →* MulAut Kernel where
  toFun n := dilation^(Multiplicative.toAdd n).val
  map_one' := by change dilation^(0 : ZMod 7).val = 1; simp
  map_mul' m n := by
    change dilation^((Multiplicative.toAdd m + Multiplicative.toAdd n).val) =
      dilation^(Multiplicative.toAdd m).val * dilation^(Multiplicative.toAdd n).val
    rw [ZMod.val_add, ← pow_add]
    let k := (Multiplicative.toAdd m).val + (Multiplicative.toAdd n).val
    change dilation^(k % 7) = dilation^k
    calc
      _ = dilation^(k % 7) * (dilation^7)^(k / 7) := by rw [dilation_pow_seven, one_pow, mul_one]
      _ = dilation^(k % 7 + 7*(k/7)) := by rw [pow_add, pow_mul]
      _ = _ := by rw [Nat.mod_add_div]

abbrev Source := Kernel ⋊[action] Seven

noncomputable instance : Fintype Source :=
  Fintype.ofEquiv (Kernel × Seven)
    { toFun := fun x => ⟨x.1,x.2⟩
      invFun := fun x => (x.left,x.right)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

noncomputable def inK : Kernel →* Source := SemidirectProduct.inl

noncomputable def inP : Seven →* Source := SemidirectProduct.inr

noncomputable def srcK : Subgroup Source := inK.range

noncomputable def srcP : Subgroup Source := inP.range

theorem inK_injective : Function.Injective inK := SemidirectProduct.inl_injective

theorem inP_injective : Function.Injective inP := SemidirectProduct.inr_injective

instance : srcK.Normal := by
  change inK.range.Normal
  rw [inK, SemidirectProduct.range_inl_eq_ker_rightHom]
  infer_instance

theorem srcP_card : Nat.card srcP = 7 := by
  calc
    Nat.card srcP = Nat.card Seven := (Nat.card_congr (MonoidHom.ofInjective inP_injective).toEquiv).symm
    _ = 7 := by simp [Seven]

theorem srcP_cyclic : IsCyclic srcP := by
  let e : Seven ≃* srcP := MonoidHom.ofInjective inP_injective
  exact isCyclic_of_surjective e e.surjective

theorem srcK_card : Nat.card srcK = 197^12 := by
  calc
    Nat.card srcK = Nat.card Kernel := (Nat.card_congr (MonoidHom.ofInjective inK_injective).toEquiv).symm
    _ = 197^12 := by
      have e : Kernel ≃ V × V :=
        { toFun := fun x => (x.vector,x.central)
          invFun := fun v => ⟨v.1,v.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr e, Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
      norm_num

theorem src_disjoint : Disjoint srcK srcP := by
  rw [Subgroup.disjoint_def]
  intro x hx hy
  obtain ⟨k, rfl⟩ := hx
  obtain ⟨p, hp⟩ := hy
  have he : p = 1 := congrArg (fun z : Source => z.right) hp
  rw [he, map_one] at hp
  exact hp.symm

theorem src_sup : srcK ⊔ srcP = ⊤ := by
  apply top_unique
  intro x _
  rw [← SemidirectProduct.inl_left_mul_inr_right x]
  exact Subgroup.mul_mem_sup ⟨_,rfl⟩ ⟨_,rfl⟩

theorem source_isFrobenius : IsFrobeniusGroupWith Source srcK srcP := by
  refine ⟨inferInstance, by rw [srcK_card]; norm_num, by rw [srcP_card]; decide,
    src_disjoint, src_sup, ?_⟩
  intro g hg x hx hc
  obtain ⟨p, rfl⟩ := hx
  obtain ⟨r, hr⟩ := hc
  have hh : g * inP p = inP r * g := by
    rw [hr, inv_mul_cancel_right]
  have hright := congrArg (fun z : Source => z.right) hh
  change g.right * p = r * g.right at hright
  rw [mul_comm g.right p] at hright
  have hpr : p = r := mul_right_cancel hright
  subst r
  by_cases hp : p = 1
  · rw [hp, map_one]
  · have hleft := congrArg (fun z : Source => z.left) hh
    change g.left * action g.right 1 = 1 * action p g.left at hleft
    rw [map_one, mul_one, one_mul] at hleft
    have hp' : (Multiplicative.toAdd p : ZMod 7).val ≠ 0 := by
      intro h
      apply hp
      change Multiplicative.toAdd p = 0
      rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd p), h, Nat.cast_zero]
    let i : Fin 7 := ⟨(Multiplicative.toAdd p).val, ZMod.val_lt _⟩
    have hi : i ≠ 0 := fun h => hp' (congrArg Fin.val h)
    have hgl : g.left = 1 := dilation_fixed hi hleft.symm
    exact (hg ⟨g.right, SemidirectProduct.ext hgl.symm rfl⟩).elim

theorem srcK_sylow : ∃ S : Sylow 197 Source, (S : Subgroup Source) = srcK := by
  let e : Source ≃ Kernel × Seven :=
    { toFun := fun x => (x.left,x.right)
      invFun := fun x => ⟨x.1,x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard : Nat.card Source = 197^12 * 7 := by
    have hk : Nat.card Kernel = Nat.card srcK :=
      Nat.card_congr (MonoidHom.ofInjective inK_injective).toEquiv
    have hp : Nat.card Seven = Nat.card srcP :=
      Nat.card_congr (MonoidHom.ofInjective inP_injective).toEquiv
    rw [Nat.card_congr e, Nat.card_prod, hk, hp, srcK_card, srcP_card]
  have h197 : Nat.Prime 197 := Fact.out
  have h7 : Nat.Prime 7 := by norm_num
  have he : Nat.card srcK = 197 ^ (Nat.card Source).factorization 197 := by
    rw [srcK_card, hcard, Nat.factorization_mul (by positivity) (by decide),
      Finsupp.add_apply, Nat.factorization_pow_self h197, h7.factorization]
    simp
  exact ⟨Sylow.ofCard srcK he, rfl⟩

theorem no_embedding_of_card49 {H : Type*} [Group H]
    (S D : Subgroup H) [S.Normal] (ι : Source →* H) (hι : Function.Injective ι)
    (hK : srcK.map ι = S) (hdis : Disjoint D S) (hsup : D ⊔ S = ⊤)
    (hcyc : IsCyclic D) (hcard : Nat.card D = 49) : False := by
  let f := ι.comp inK
  have hf : Function.Injective f := hι.comp inK_injective
  have hS : f.range = S := by
    rw [← hK]
    exact MonoidHom.range_comp _ _
  let E : Kernel ≃* S := (MonoidHom.ofInjective hf).trans (MulEquiv.subgroupCongr hS)
  let a := Multiplicative.ofAdd (1 : ZMod 7)
  let z := ι (inP a)
  have hz : z^7 = 1 := by
    change (ι (inP a))^7 = 1
    rw [← map_pow, ← map_pow, show a^7 = 1 by decide, map_one, map_one]
  obtain ⟨t, ht⟩ := quotient_has_seventh_root S D hdis hsup hcyc hcard hz
  apply no_target_conjugation S E z t ht
  intro x
  rw [MulAut.conjNormal_apply]
  change ι (inP a) * ι (inK x) * (ι (inP a))⁻¹ = ι (inK (dilation x))
  rw [← map_inv, ← map_mul, ← map_mul]
  congr 1
  rw [← map_inv inP]
  exact (SemidirectProduct.inl_aut a x).symm.trans (by
    change inK (action a x) = inK (dilation x)
    change inK ((dilation^1) x) = inK (dilation x)
    rw [pow_one])

end MO495690

namespace MO495690

open OMA.S_mo_495690

def line : Multiplicative F →* Kernel where
  toFun a := ⟨0, Multiplicative.toAdd a • basis 0⟩
  map_one' := by
    apply Kernel.ext'
    · rfl
    change (0 : F) • basis 0 = 0
    simp
  map_mul' a b := by
    apply Kernel.ext'
    · change 0 = (0 : V) + 0
      simp
    · change (Multiplicative.toAdd a + Multiplicative.toAdd b) • basis 0 =
        Multiplicative.toAdd a • basis 0 + Multiplicative.toAdd b • basis 0 + cocycle 0 0
      rw [add_smul]
      simp

theorem line_injective : Function.Injective line := by
  intro a b hab
  have he := congrArg (fun x : Kernel => x.central 0) hab
  change (Multiplicative.toAdd a • basis 0) 0 = (Multiplicative.toAdd b • basis 0) 0 at he
  simpa [basis] using he

def lineScalar (p : Seven) : F := (α ^ weight 0) ^ (Multiplicative.toAdd p).val

theorem action_line (p : Seven) (a : Multiplicative F) :
    action p (line a) = line (Multiplicative.ofAdd (lineScalar p * Multiplicative.toAdd a)) := by
  apply Kernel.ext'
  · funext i
    exact ((dilation_pow_coordinates (Multiplicative.toAdd p).val (line a) i).1).trans
      (mul_zero _)
  · funext i
    rw [show action p (line a) = (dilation ^ (Multiplicative.toAdd p).val) (line a) from rfl,
      (dilation_pow_coordinates _ _ i).2]
    change _ * (Multiplicative.toAdd a • basis 0) i =
      ((lineScalar p * Multiplicative.toAdd a) • basis 0) i
    by_cases hi : i = 0
    · subst i
      simp [basis, lineScalar]
    · simp [basis, Pi.single_eq_of_ne hi]

noncomputable def lineIn : Multiplicative F →* Source := inK.comp line

noncomputable def srcA : Subgroup Source := lineIn.range

theorem conjugate_line (g : Source) (a : Multiplicative F) :
    g * lineIn a * g⁻¹ =
      lineIn (Multiplicative.ofAdd (lineScalar g.right * Multiplicative.toAdd a)) := by
  have hp : inP g.right * inK (line a) * (inP g.right)⁻¹ =
      inK (action g.right (line a)) := by
    rw [← map_inv]
    exact (SemidirectProduct.inl_aut g.right (line a)).symm
  have hc := congrArg inK (commutes_of_vector_zero (x := action g.right (line a))
    (by rw [action_line]; rfl) g.left)
  change inK (action g.right (line a) * g.left) =
    inK (g.left * action g.right (line a)) at hc
  rw [map_mul, map_mul] at hc
  change g * inK (line a) * g⁻¹ = _
  calc
    _ = inK g.left * (inP g.right * inK (line a) * (inP g.right)⁻¹) * (inK g.left)⁻¹ := by
      conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right g]
      simp only [inK, inP, mul_inv_rev, mul_assoc]
    _ = _ := by
      rw [hp, ← hc, mul_assoc, mul_inv_cancel, mul_one, action_line]
      rfl

instance : srcA.Normal where
  conj_mem a ha g := by
    obtain ⟨v, rfl⟩ := ha
    rw [conjugate_line]
    exact ⟨_, rfl⟩

noncomputable def lineEquiv : Multiplicative F ≃* srcA :=
  MonoidHom.ofInjective (inK_injective.comp line_injective)

theorem srcA_card : Nat.card srcA = 197 :=
  (Nat.card_congr lineEquiv.toEquiv).symm.trans (Nat.card_zmod 197)

theorem srcA_chief : IsChiefFactorIn Source srcK srcA ⊥ := by
  refine ⟨bot_le, ?_, inferInstance, inferInstance, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨line a, rfl⟩
  · apply bot_lt_iff_ne_bot.mpr
    intro he
    have hc := srcA_card
    rw [he, Subgroup.card_bot] at hc
    omega
  · intro N _ _ hN
    let _ : Fact (Nat.card srcA).Prime := ⟨by rw [srcA_card]; exact Fact.out⟩
    rcases (N.subgroupOf srcA).eq_bot_or_eq_top_of_prime_card with h | h
    · left
      rw [← Subgroup.map_subgroupOf_eq_of_le hN, h, Subgroup.map_bot]
    · exact Or.inr (le_antisymm hN (Subgroup.subgroupOf_eq_top.mp h))

noncomputable def chiefEquiv : Multiplicative F ≃* (srcA ⧸ (⊥ : Subgroup Source).subgroupOf srcA) :=
  lineEquiv.trans (QuotientGroup.quotientBot.symm.trans
    (QuotientGroup.quotientMulEquivOfEq (by rw [Subgroup.bot_subgroupOf])))

theorem lineScalar_mul (p q : Seven) : lineScalar (p*q) = lineScalar p * lineScalar q := by
  have he := DFunLike.congr_fun (map_mul action p q) (line (Multiplicative.ofAdd 1))
  change action (p*q) (line (Multiplicative.ofAdd 1)) =
    action p (action q (line (Multiplicative.ofAdd 1))) at he
  rw [action_line (p*q), action_line q, action_line p] at he
  simpa using congrArg Multiplicative.toAdd (line_injective he)

noncomputable def chiefRep : srcP →* (Module.End F F)ˣ :=
  (((algebraMap F (Module.End F F)).toMonoidHom.comp
    { toFun := fun x : Source => lineScalar x.right
      map_one' := by change lineScalar 1 = 1; simp [lineScalar]
      map_mul' := fun x y => lineScalar_mul x.right y.right }).comp srcP.subtype).toHomUnits

theorem chiefEquiv_apply (v : F) :
    chiefEquiv (Multiplicative.ofAdd v) = QuotientGroup.mk (lineEquiv (Multiplicative.ofAdd v)) := rfl

theorem chiefRep_spec :
    IsChiefFactorRep srcP srcA ⊥ 197 F chiefRep chiefEquiv := by
  intro x v a ha hx
  rw [chiefEquiv_apply] at ha
  have hq : Function.Injective (QuotientGroup.mk :
      srcA → srcA ⧸ (⊥ : Subgroup Source).subgroupOf srcA) := by
    rw [Subgroup.bot_subgroupOf]
    exact (QuotientGroup.quotientBot (G := srcA)).symm.injective
  have ha' := hq ha
  subst a
  rw [chiefEquiv_apply]
  congr 1
  apply Subtype.ext
  exact conjugate_line x.val (Multiplicative.ofAdd v)

end MO495690

namespace MO495690

open OMA.S_mo_495690

abbrev Centralizer := Subgroup.centralizer (Set.range chiefRep)

noncomputable def endUnits : Fˣ ≃* (Module.End F F)ˣ :=
  Units.mapEquiv (MulOpposite.opMulEquiv.trans (RingEquiv.moduleEndSelf F).toMulEquiv)

noncomputable def centralizerUnits : Fˣ ≃* Centralizer := by
  let f : Fˣ →* Centralizer :=
    { toFun := fun u => ⟨endUnits u, by
        intro z _
        obtain ⟨v, rfl⟩ := endUnits.surjective z
        rw [← map_mul, ← map_mul, mul_comm u v]⟩
      map_one' := Subtype.ext (map_one endUnits)
      map_mul' := fun u v => Subtype.ext (map_mul endUnits u v) }
  apply MulEquiv.ofBijective f
  refine ⟨fun _ _ h => endUnits.injective (congrArg Subtype.val h), ?_⟩
  intro z
  obtain ⟨u, hu⟩ := endUnits.surjective z.val
  exact ⟨u, Subtype.ext hu⟩

theorem centralizer_card : Nat.card Centralizer = 196 := by
  rw [← Nat.card_congr centralizerUnits.toEquiv, Nat.card_eq_fintype_card, ZMod.card_units]

theorem exists_hall :
    ∃ C : Subgroup Centralizer,
      Nat.card C = 49 ∧ IsCyclic C ∧ IsHallPiSubgroup (IsPiPrime 7 197 (Module.finrank F F)) C := by
  let _ : IsCyclic Centralizer := isCyclic_of_surjective centralizerUnits centralizerUnits.surjective
  let _ : Finite Centralizer := Nat.finite_of_card_ne_zero (by rw [centralizer_card]; decide)
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Centralizer)
  let C := Subgroup.zpowers (g^4)
  have hc : Nat.card C = 49 := by
    change Nat.card (Subgroup.zpowers (g^4)) = 49
    rw [Nat.card_zpowers, orderOf_pow, hg, centralizer_card]
    decide
  have hi := C.card_mul_index
  rw [hc, centralizer_card] at hi
  have hi' : C.index = 4 := by omega
  refine ⟨C, hc, inferInstance, ?_, ?_⟩
  · intro r hr hd
    rw [hc, show (49 : ℕ) = 7^2 by decide] at hd
    have hr7 := hr.dvd_of_dvd_pow hd
    have he := (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hr7
    rcases he with h | rfl
    · exact (hr.ne_one h).elim
    · simp [IsPiPrime, Module.finrank_self]
      decide
  · intro r hr hd hp
    rw [hi', show (4 : ℕ) = 2^2 by decide] at hd
    have hr2 := hr.dvd_of_dvd_pow hd
    rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp hr2 with h | rfl
    · exact hr.ne_one h
    · exact (by decide : ¬ 7 ≤ 2) hp.2.2

end MO495690

open MO495690

set_option maxRecDepth 1024 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495690.main) := by
  intro h
  obtain ⟨C, hcard, hcyc, hhall⟩ := exists_hall
  obtain ⟨H, _, _, S, D, ι, hι, hFrob, hK, ⟨e⟩⟩ :=
    @h 7 197 (by decide) (by decide) (inferInstance : Fact (Nat.Prime 197)) (by decide) (by decide)
      Source inferInstance inferInstance srcK srcP source_isFrobenius srcK_sylow srcP_cyclic srcP_card
      srcA ⊥ inferInstance srcA_chief F inferInstance inferInstance inferInstance chiefRep chiefEquiv chiefRep_spec C hhall hcyc
  let _ : S.Normal := hFrob.1
  exact no_embedding_of_card49 S D ι hι hK hFrob.2.2.2.1.symm
    (by rw [sup_comm]; exact hFrob.2.2.2.2.1)
    (isCyclic_of_surjective e.symm e.symm.surjective)
    ((Nat.card_congr e.toEquiv).trans hcard)
