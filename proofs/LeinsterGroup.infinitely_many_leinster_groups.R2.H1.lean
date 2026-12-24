import OMAReductions.R_LeinsterGroup_infinitely_many_leinster_groups_R2
import Mathlib

-- Step LeinsterGroup.infinitely_many_leinster_groups.R2.H1
-- Proves that for every prime p ≥ 5, PSL₂(𝔽_p) = SL₂(𝔽_p) / {±I} is a finite
-- non-abelian simple group of order p * (p^2 - 1) / 2.

namespace OMA.LeinsterR2H1

/-- 2×2 matrices of determinant 1 over a commutative ring. -/
structure SL2 (F : Type) [CommRing F] where
  a : F
  b : F
  c : F
  d : F
  det : a * d - b * c = 1

namespace SL2

variable {F : Type} [CommRing F]

lemma ext {x y : SL2 F} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) (hd : x.d = y.d) : x = y := by
  cases x; cases y; simp only at ha hb hc hd; subst ha hb hc hd; rfl

def one : SL2 F := ⟨1, 0, 0, 1, by ring⟩

def negOne : SL2 F := ⟨-1, 0, 0, -1, by ring⟩

def mul (x y : SL2 F) : SL2 F :=
  ⟨x.a * y.a + x.b * y.c,
   x.a * y.b + x.b * y.d,
   x.c * y.a + x.d * y.c,
   x.c * y.b + x.d * y.d,
   by linear_combination y.det * (x.a * x.d - x.b * x.c) + x.det⟩

def inv (x : SL2 F) : SL2 F :=
  ⟨x.d, -x.b, -x.c, x.a, by linear_combination x.det⟩

instance : Group (SL2 F) where
  mul := mul
  one := one
  inv := inv
  mul_assoc x y z := by
    change mul (mul x y) z = mul x (mul y z)
    apply SL2.ext <;> dsimp [mul] <;> ring
  one_mul x := by
    change mul one x = x
    apply SL2.ext <;> dsimp [mul, one] <;> ring
  mul_one x := by
    change mul x one = x
    apply SL2.ext <;> dsimp [mul, one] <;> ring
  inv_mul_cancel x := by
    change mul (inv x) x = one
    apply SL2.ext <;> dsimp [mul, inv, one]
    · linear_combination x.det
    · ring
    · ring
    · linear_combination x.det

noncomputable instance instFintype [Fintype F] : Fintype (SL2 F) := by
  classical
  let e : SL2 F ≃ {q : F × F × F × F // q.1 * q.2.2.2 - q.2.1 * q.2.2.1 = 1} :=
    { toFun := fun M => ⟨(M.a, M.b, M.c, M.d), M.det⟩
      invFun := fun q => ⟨q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2, q.2⟩
      left_inv := fun M => by apply SL2.ext <;> rfl
      right_inv := fun q => by rcases q with ⟨⟨a, b, c, d⟩, h⟩; rfl }
  exact Fintype.ofEquiv _ e.symm

@[simp] lemma one_a : (1 : SL2 F).a = 1 := rfl
@[simp] lemma one_b : (1 : SL2 F).b = 0 := rfl
@[simp] lemma one_c : (1 : SL2 F).c = 0 := rfl
@[simp] lemma one_d : (1 : SL2 F).d = 1 := rfl

@[simp] lemma mul_a (x y : SL2 F) : (x * y).a = x.a * y.a + x.b * y.c := rfl
@[simp] lemma mul_b (x y : SL2 F) : (x * y).b = x.a * y.b + x.b * y.d := rfl
@[simp] lemma mul_c (x y : SL2 F) : (x * y).c = x.c * y.a + x.d * y.c := rfl
@[simp] lemma mul_d (x y : SL2 F) : (x * y).d = x.c * y.b + x.d * y.d := rfl

@[simp] lemma inv_a (x : SL2 F) : x⁻¹.a = x.d := rfl
@[simp] lemma inv_b (x : SL2 F) : x⁻¹.b = -x.b := rfl
@[simp] lemma inv_c (x : SL2 F) : x⁻¹.c = -x.c := rfl
@[simp] lemma inv_d (x : SL2 F) : x⁻¹.d = x.a := rfl

/-- Upper-triangular transvection `[[1, x], [0, 1]]`. -/
def U (x : F) : SL2 F := ⟨1, x, 0, 1, by ring⟩

/-- Lower-triangular transvection `[[1, 0], [y, 1]]`. -/
def L (y : F) : SL2 F := ⟨1, 0, y, 1, by ring⟩

/-- Weyl element `[[0, t], [-t⁻¹, 0]]`. -/
def W {K : Type} [Field K] (t : K) (ht : t ≠ 0) : SL2 K :=
  ⟨0, t, -t⁻¹, 0, by field_simp; ring⟩

/-- Diagonal element `[[a, 0], [0, a⁻¹]]`. -/
def D {K : Type} [Field K] (a : K) (ha : a ≠ 0) : SL2 K :=
  ⟨a, 0, 0, a⁻¹, by field_simp; ring⟩

lemma U_zero : U (0 : F) = 1 := by apply SL2.ext <;> rfl

lemma U_mul (x y : F) : U x * U y = U (x + y) := by
  apply SL2.ext <;> simp [U] <;> ring

lemma U_pow (x : F) (k : ℕ) : (U x) ^ k = U ((k : F) * x) := by
  induction k with
  | zero => simp [U_zero]
  | succ k ih =>
    rw [pow_succ, ih, U_mul, Nat.cast_succ]
    congr 1; ring

lemma negOne_mul (x : SL2 F) : negOne * x = ⟨-x.a, -x.b, -x.c, -x.d, by linear_combination x.det⟩ := by
  apply SL2.ext <;> simp [negOne]

lemma mul_negOne (x : SL2 F) : x * negOne = ⟨-x.a, -x.b, -x.c, -x.d, by linear_combination x.det⟩ := by
  apply SL2.ext <;> simp [negOne]

lemma negOne_mul_negOne : (negOne : SL2 F) * negOne = 1 := by
  apply SL2.ext <;> simp [negOne]

lemma negOne_inv : (negOne : SL2 F)⁻¹ = negOne := by
  apply SL2.ext <;> simp [negOne]

lemma conj_negOne (g : SL2 F) : g * negOne * g⁻¹ = negOne := by
  rw [mul_negOne, ← negOne_mul, mul_assoc, mul_inv_cancel, mul_one]

/-- The central subgroup `{I, -I}` of `SL2 F`. -/
def Z (F : Type) [CommRing F] : Subgroup (SL2 F) where
  carrier := {x | x = 1 ∨ x = negOne}
  mul_mem' := by
    rintro x y (rfl | rfl) (rfl | rfl)
    · left; simp
    · right; simp
    · right; simp
    · left; exact negOne_mul_negOne
  one_mem' := Or.inl rfl
  inv_mem' := by
    rintro x (rfl | rfl)
    · left; simp
    · right; exact negOne_inv

instance Z_normal : (Z F).Normal where
  conj_mem x hx g := by
    rcases hx with rfl | rfl
    · left; simp
    · right; exact conj_negOne g

section Field

variable {K : Type} [Field K]

lemma W_eq_UL (t : K) (ht : t ≠ 0) : W t ht = U t * L (-t⁻¹) * U t := by
  apply SL2.ext <;> simp only [W, U, L, mul_a, mul_b, mul_c, mul_d] <;> field_simp <;> ring

lemma D_eq_WW (a : K) (ha : a ≠ 0) : D a ha = W a ha * (W 1 one_ne_zero)⁻¹ := by
  apply SL2.ext <;> simp [D, W]

lemma conj_W1_U (x : K) : W 1 one_ne_zero * U (-x) * (W 1 one_ne_zero)⁻¹ = L x := by
  apply SL2.ext <;> simp [W, U, L]

/-- Every element of `SL2 K` lies in any subgroup containing all `U x` and `L y`. -/
lemma mem_of_U_L_mem (N : Subgroup (SL2 K))
    (hU : ∀ x : K, U x ∈ N) (hL : ∀ y : K, L y ∈ N) (M : SL2 K) : M ∈ N := by
  have hW : ∀ (t : K) (ht : t ≠ 0), W t ht ∈ N := fun t ht => by
    rw [W_eq_UL t ht]
    exact N.mul_mem (N.mul_mem (hU t) (hL (-t⁻¹))) (hU t)
  have hD : ∀ (a : K) (ha : a ≠ 0), D a ha ∈ N := fun a ha => by
    rw [D_eq_WW a ha]
    exact N.mul_mem (hW a ha) (N.inv_mem (hW 1 one_ne_zero))
  by_cases ha : M.a = 0
  · have hb : M.b ≠ 0 := by
      intro h0
      have := M.det
      rw [ha, h0] at this
      norm_num at this
    have hc : M.c = -M.b⁻¹ := by
      have := M.det
      rw [ha] at this
      field_simp at this ⊢
      linear_combination -this
    have hM : M = L (M.d * M.b⁻¹) * W M.b hb := by
      apply SL2.ext <;> simp [L, W, ha, hc]
      field_simp
    rw [hM]
    exact N.mul_mem (hL _) (hW M.b hb)
  · have hM : M = L (M.c * M.a⁻¹) * D M.a ha * U (M.a⁻¹ * M.b) := by
      apply SL2.ext <;> simp [L, D, U]
      · field_simp
      · field_simp
      · field_simp
        linear_combination M.det
    rw [hM]
    exact N.mul_mem (N.mul_mem (hL _) (hD M.a ha)) (hU _)

end Field

section PrimeField

open scoped Classical

variable {p : ℕ} [Fact p.Prime]

lemma card_SL2_zmod : Fintype.card (SL2 (ZMod p)) = p * (p ^ 2 - 1) := by
  classical
  let e : SL2 (ZMod p) ≃
      (({a : ZMod p // a ≠ 0} × (ZMod p × ZMod p)) ⊕ ({b : ZMod p // b ≠ 0} × ZMod p)) :=
    { toFun := fun M =>
        if ha : M.a ≠ 0 then
          Sum.inl (⟨M.a, ha⟩, (M.b, M.c))
        else
          have hb : M.b ≠ 0 := by
            intro h0
            have h1 := M.det
            rw [not_not.mp ha, h0] at h1
            norm_num at h1
          Sum.inr (⟨M.b, hb⟩, M.d)
      invFun := fun s =>
        match s with
        | Sum.inl (⟨a, ha⟩, (b, c)) =>
            ⟨a, b, c, a⁻¹ * (1 + b * c), by field_simp; ring⟩
        | Sum.inr (⟨b, hb⟩, d) =>
            ⟨0, b, -b⁻¹, d, by field_simp; ring⟩
      left_inv := fun M => by
        by_cases ha : M.a ≠ 0
        · simp only [dif_pos ha]
          apply SL2.ext <;> simp
          have h1 := M.det
          field_simp
          linear_combination -h1
        · simp only [dif_neg ha]
          have ha0 : M.a = 0 := not_not.mp ha
          have hb : M.b ≠ 0 := by
            intro h0
            have h1 := M.det
            rw [ha0, h0] at h1
            norm_num at h1
          apply SL2.ext <;> simp [ha0]
          have h1 := M.det
          rw [ha0] at h1
          field_simp
          linear_combination h1
      right_inv := fun s => by
        rcases s with ⟨⟨a, ha⟩, ⟨b, c⟩⟩ | ⟨⟨b, hb⟩, d⟩
        · simp [ha]
        · simp }
  rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_prod]
  have hne : Fintype.card {x : ZMod p // x ≠ 0} = p - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, ZMod.card]
  rw [hne, ZMod.card]
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  have h1 : 1 ≤ p ^ 2 := by nlinarith
  zify [hp1, h1]
  ring

lemma card_Z_zmod (hp5 : 5 ≤ p) : Fintype.card (Z (ZMod p)) = 2 := by
  classical
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    omega
  have h1ne : (1 : SL2 (ZMod p)) ≠ negOne := by
    intro h
    have ha : (1 : ZMod p) = -1 := congrArg SL2.a h
    apply h2ne
    linear_combination ha
  let e : Bool ≃ Z (ZMod p) :=
    { toFun := fun b => if b then ⟨1, Or.inl rfl⟩ else ⟨negOne, Or.inr rfl⟩
      invFun := fun x => decide (x.1 = 1)
      left_inv := fun b => by cases b <;> simp [h1ne.symm]
      right_inv := fun ⟨x, hx⟩ => by
        rcases hx with rfl | rfl
        · simp
        · simp [h1ne.symm] }
  rw [← Fintype.card_congr e, Fintype.card_bool]

/-- If a normal subgroup `N` of `SL2 (ZMod p)` contains `U t` for some `t ≠ 0`, then `N = ⊤`. -/
lemma eq_top_of_U_mem (N : Subgroup (SL2 (ZMod p))) [N.Normal]
    {t : ZMod p} (ht : t ≠ 0) (hmem : U t ∈ N) : N = ⊤ := by
  have hU : ∀ x : ZMod p, U x ∈ N := fun x => by
    let k : ℕ := (x * t⁻¹).val
    have hk : ((k : ZMod p) * t) = x := by
      simp only [k, ZMod.natCast_zmod_val]
      field_simp
    rw [← hk, ← U_pow]
    exact N.pow_mem hmem k
  have hL : ∀ y : ZMod p, L y ∈ N := fun y => by
    rw [← conj_W1_U y]
    exact Subgroup.Normal.conj_mem inferInstance (U (-y)) (hU (-y)) (W 1 one_ne_zero)
  rw [eq_top_iff]
  intro M _
  exact mem_of_U_L_mem N hU hL M

/-- Upper-triangular non-central element yields a non-trivial `U t ∈ N`. -/
lemma exists_U_mem_of_c_eq_zero (hp5 : 5 ≤ p) (N : Subgroup (SL2 (ZMod p))) [N.Normal]
    (M : SL2 (ZMod p)) (hM : M ∈ N) (hc : M.c = 0) (hnotZ : M ∉ Z (ZMod p)) :
    ∃ t : ZMod p, t ≠ 0 ∧ U t ∈ N := by
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    omega
  have ha0 : M.a ≠ 0 := by
    intro h0
    have h1 := M.det
    rw [h0, hc] at h1
    norm_num at h1
  have hd : M.d = M.a⁻¹ := by
    have h1 := M.det
    rw [hc] at h1
    field_simp at h1 ⊢
    linear_combination h1
  by_cases ha2 : M.a ^ 2 = 1
  · have hb : M.b ≠ 0 := by
      intro hb0
      apply hnotZ
      have ha_pm : M.a = 1 ∨ M.a = -1 := by
        have hfac : (M.a - 1) * (M.a + 1) = 0 := by linear_combination ha2
        rcases mul_eq_zero.mp hfac with h | h
        · left; linear_combination h
        · right; linear_combination h
      rcases ha_pm with ha1 | ha1
      · left; apply SL2.ext <;> simp [ha1, hb0, hc, hd]
      · right; apply SL2.ext <;> simp [negOne, ha1, hb0, hc, hd]
    refine ⟨2 * M.a * M.b, mul_ne_zero (mul_ne_zero h2ne ha0) hb, ?_⟩
    have hsq : M * M = U (2 * M.a * M.b) := by
      apply SL2.ext <;> simp [U, hc, hd]
      · simpa [sq] using ha2
      · have hinv : M.a⁻¹ = M.a := by
          field_simp
          exact ha2.symm
        rw [hinv]; ring
      · field_simp; exact ha2.symm
    rw [← hsq]
    exact N.mul_mem hM hM
  · refine ⟨M.a ^ 2 - 1, sub_ne_zero.mpr ha2, ?_⟩
    have hcomm : M * U 1 * M⁻¹ * (U 1)⁻¹ = U (M.a ^ 2 - 1) := by
      apply SL2.ext <;> simp [U, hc, hd]
      · field_simp
      · field_simp; ring
      · field_simp
    rw [← hcomm]
    have h1 : U 1 * M⁻¹ * (U 1)⁻¹ ∈ N :=
      Subgroup.Normal.conj_mem inferInstance M⁻¹ (N.inv_mem hM) (U 1)
    simpa [mul_assoc] using N.mul_mem hM h1

/-- Non-zero `c` and non-zero trace `a + d` yield a lower-triangular non-central element in `N`,
hence a non-trivial `U t ∈ N`. -/
lemma exists_U_mem_of_c_ne_zero_trace_ne_zero (hp5 : 5 ≤ p) (N : Subgroup (SL2 (ZMod p))) [N.Normal]
    (M : SL2 (ZMod p)) (hM : M ∈ N) (hc : M.c ≠ 0) (hs : M.a + M.d ≠ 0) :
    ∃ t : ZMod p, t ≠ 0 ∧ U t ∈ N := by
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    omega
  have h3ne : (3 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h)
    have hle : p ≤ 3 := Nat.le_of_dvd (by omega) hdvd
    omega
  let M1 : SL2 (ZMod p) := U (-M.a * M.c⁻¹) * M * (U (-M.a * M.c⁻¹))⁻¹
  have hM1 : M1 ∈ N := Subgroup.Normal.conj_mem inferInstance M hM _
  have hM1_a : M1.a = 0 := by
    simp [M1, U]; field_simp; ring
  have hM1_c : M1.c = M.c := by
    simp [M1, U]
  have hM1_d : M1.d = M.a + M.d := by
    simp [M1, U]; field_simp
  have hM1_b : M1.b = -M.c⁻¹ := by
    have h1 := M1.det
    rw [hM1_a, hM1_c] at h1
    field_simp at h1 ⊢
    linear_combination -h1
  let D2 : SL2 (ZMod p) := D (2 : ZMod p) h2ne
  let M2 : SL2 (ZMod p) := M1 * (D2 * M1⁻¹ * D2⁻¹)
  have hM2 : M2 ∈ N :=
    N.mul_mem hM1 (Subgroup.Normal.conj_mem inferInstance M1⁻¹ (N.inv_mem hM1) D2)
  have hM2_b : M2.b = 0 := by
    simp [M2, D2, D, hM1_a, hM1_b, hM1_c, hM1_d]
  have hM2_c : M2.c = (M.a + M.d) * M.c * (1 - (4 : ZMod p)⁻¹) := by
    simp only [M2, D2, D, mul_a, mul_b, mul_c, mul_d, inv_a, inv_b, inv_c, inv_d,
               hM1_a, hM1_b, hM1_c, hM1_d]
    have h4 : (4 : ZMod p) ≠ 0 := by
      have : (4 : ZMod p) = 2 * 2 := by ring
      rw [this]; exact mul_ne_zero h2ne h2ne
    field_simp
    ring
  have h1m4 : (1 : ZMod p) - (4 : ZMod p)⁻¹ ≠ 0 := by
    intro h
    have h4 : (4 : ZMod p) ≠ 0 := by
      have : (4 : ZMod p) = 2 * 2 := by ring
      rw [this]; exact mul_ne_zero h2ne h2ne
    apply h3ne
    have h41 : (4 : ZMod p) = 1 := by
      field_simp at h
      linear_combination h
    linear_combination h41
  have hM2_c_ne : M2.c ≠ 0 := by
    rw [hM2_c]
    exact mul_ne_zero (mul_ne_zero hs hc) h1m4
  let M3 : SL2 (ZMod p) := W 1 one_ne_zero * M2 * (W 1 one_ne_zero)⁻¹
  have hM3 : M3 ∈ N := Subgroup.Normal.conj_mem inferInstance M2 hM2 _
  have hM3_c : M3.c = 0 := by
    simp [M3, W, hM2_b]
  have hM3_b : M3.b = -M2.c := by
    simp [M3, W]
  have hM3_notZ : M3 ∉ Z (ZMod p) := by
    rintro (h | h)
    · have hb := congrArg SL2.b h
      rw [hM3_b, one_b] at hb
      exact hM2_c_ne (by linear_combination -hb)
    · have hb := congrArg SL2.b h
      rw [hM3_b] at hb
      simp only [negOne] at hb
      exact hM2_c_ne (by linear_combination -hb)
  exact exists_U_mem_of_c_eq_zero hp5 N M3 hM3 hM3_c hM3_notZ

/-- Every normal subgroup of `SL2 (ZMod p)` for prime `p ≥ 5` is either `≤ Z` or `= ⊤`. -/
lemma normal_le_Z_or_eq_top (hp5 : 5 ≤ p) (N : Subgroup (SL2 (ZMod p))) [N.Normal] :
    N ≤ Z (ZMod p) ∨ N = ⊤ := by
  by_cases hle : N ≤ Z (ZMod p)
  · exact Or.inl hle
  · right
    rw [SetLike.not_le_iff_exists] at hle
    obtain ⟨M, hM, hnotZ⟩ := hle
    by_cases hc : M.c = 0
    · obtain ⟨t, ht, hUt⟩ := exists_U_mem_of_c_eq_zero hp5 N M hM hc hnotZ
      exact eq_top_of_U_mem N ht hUt
    · by_cases hs : M.a + M.d ≠ 0
      · obtain ⟨t, ht, hUt⟩ := exists_U_mem_of_c_ne_zero_trace_ne_zero hp5 N M hM hc hs
        exact eq_top_of_U_mem N ht hUt
      · have hs0 : M.a + M.d = 0 := not_not.mp hs
        let M1 : SL2 (ZMod p) := U (-M.a * M.c⁻¹) * M * (U (-M.a * M.c⁻¹))⁻¹
        have hM1 : M1 ∈ N := Subgroup.Normal.conj_mem inferInstance M hM _
        have hM1_a : M1.a = 0 := by simp [M1, U]; field_simp; ring
        have hM1_c : M1.c = M.c := by simp [M1, U]
        have hM1_d : M1.d = 0 := by
          have h1 : M1.d = M.a + M.d := by simp [M1, U]; field_simp
          rw [h1, hs0]
        have hM1_b : M1.b = -M.c⁻¹ := by
          have h1 := M1.det
          rw [hM1_a, hM1_c] at h1
          field_simp at h1 ⊢
          linear_combination -h1
        have h2ne : (2 : ZMod p) ≠ 0 := by
          intro h
          have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
          have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
          omega
        have h3ne : (3 : ZMod p) ≠ 0 := by
          intro h
          have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h)
          have hle : p ≤ 3 := Nat.le_of_dvd (by omega) hdvd
          omega
        have hstep : ∀ x : ZMod p, x ≠ 0 → (2 : ZMod p) + x ^ 2 * M.c ^ 2 ≠ 0 → N = ⊤ := by
          intro x hx htr
          let K : SL2 (ZMod p) := U x * M1 * (U x)⁻¹ * M1⁻¹
          have hK : K ∈ N :=
            N.mul_mem (Subgroup.Normal.conj_mem inferInstance M1 hM1 (U x)) (N.inv_mem hM1)
          have hK_c : K.c = x * M.c ^ 2 := by
            simp [K, U, hM1_a, hM1_b, hM1_c, hM1_d]; ring
          have hK_tr : K.a + K.d = 2 + x ^ 2 * M.c ^ 2 := by
            simp [K, U, hM1_a, hM1_b, hM1_c, hM1_d]
            field_simp; ring
          have hKc_ne : K.c ≠ 0 := by
            rw [hK_c]; exact mul_ne_zero hx (pow_ne_zero 2 hc)
          have hKtr_ne : K.a + K.d ≠ 0 := by rw [hK_tr]; exact htr
          obtain ⟨t, ht, hUt⟩ := exists_U_mem_of_c_ne_zero_trace_ne_zero hp5 N K hK hKc_ne hKtr_ne
          exact eq_top_of_U_mem N ht hUt
        by_cases htr1 : (2 : ZMod p) + (1 : ZMod p) ^ 2 * M.c ^ 2 ≠ 0
        · exact hstep 1 one_ne_zero htr1
        · apply hstep 2 h2ne
          intro htr2
          have h1 : (2 : ZMod p) + M.c ^ 2 = 0 := by simpa using not_not.mp htr1
          have h3c : (3 : ZMod p) * M.c ^ 2 = 0 := by linear_combination htr2 - h1
          rcases mul_eq_zero.mp h3c with h30 | hc0
          · exact h3ne h30
          · exact hc (by simpa [sq] using hc0)

end PrimeField

end SL2

end OMA.LeinsterR2H1

open OMA.LeinsterR2H1 in
theorem OMA.solution : OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R2.H1 := by
  intro p hp5 hp
  classical
  have : Fact p.Prime := ⟨hp⟩
  let G := SL2 (ZMod p)
  let Z := SL2.Z (ZMod p)
  let S := G ⧸ Z
  have hcardG : Fintype.card G = p * (p ^ 2 - 1) := SL2.card_SL2_zmod
  have hcardZ : Fintype.card Z = 2 := SL2.card_Z_zmod hp5
  have hcardS : Fintype.card S = p * (p ^ 2 - 1) / 2 := by
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hlag
    change Fintype.card G = Fintype.card S * Fintype.card Z at hlag
    rw [hcardG, hcardZ] at hlag
    omega
  have hnonab : ¬ ∀ a b : S, a * b = b * a := by
    intro hcomm
    have h := hcomm (QuotientGroup.mk (SL2.U 1)) (QuotientGroup.mk (SL2.L 1))
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq] at h
    have hmem : (SL2.U (1 : ZMod p) * SL2.L 1)⁻¹ * (SL2.L 1 * SL2.U 1) ∈ Z := h
    rcases hmem with h1 | hneg
    · have hb := congrArg SL2.b h1
      simp [SL2.U, SL2.L] at hb
    · have hb := congrArg SL2.b hneg
      simp [SL2.U, SL2.L, SL2.negOne] at hb
  have hnontriv : Nontrivial S := by
    refine ⟨QuotientGroup.mk (SL2.U 1), 1, ?_⟩
    intro h
    have hmem : SL2.U (1 : ZMod p) ∈ Z := (QuotientGroup.eq_one_iff _).mp h
    rcases hmem with h1 | hneg
    · have hb := congrArg SL2.b h1
      simp [SL2.U] at hb
    · have hb := congrArg SL2.b hneg
      simp [SL2.U, SL2.negOne] at hb
  have hsimp : IsSimpleGroup S := by
    refine ⟨fun H hH => ?_⟩
    let N : Subgroup G := H.comap (QuotientGroup.mk' Z)
    have : N.Normal := Subgroup.Normal.comap hH (QuotientGroup.mk' Z)
    rcases SL2.normal_le_Z_or_eq_top hp5 N with hle | htop
    · left
      rw [eq_bot_iff]
      intro x hx
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Z x
      have hg : g ∈ Z := hle hx
      rw [Subgroup.mem_bot]
      exact (QuotientGroup.eq_one_iff g).mpr hg
    · right
      rw [eq_top_iff]
      intro x _
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Z x
      have hg : g ∈ N := by rw [htop]; trivial
      exact hg
  exact ⟨S, inferInstance, inferInstance, hsimp, hnonab, hcardS⟩
