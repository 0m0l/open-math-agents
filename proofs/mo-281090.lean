import OMAStatements.S_mo_281090
import Mathlib

open OMA.S_mo_281090

namespace OMA.P_mo_281090

theorem mz (F : DVField) (u : F.K) : F.mul u F.zero = F.zero := by
  have hd := F.left_distrib u F.zero F.zero
  rw [F.zero_add] at hd
  have h1 := congrArg (F.add (F.neg (F.mul u F.zero))) hd
  rw [F.add_left_neg, ← F.add_assoc, F.add_left_neg, F.zero_add] at h1
  exact h1.symm

instance i0 (F : DVField) : Zero F.K := ⟨F.zero⟩
instance i1 (F : DVField) : One F.K := ⟨F.one⟩
instance ia (F : DVField) : Add F.K := ⟨F.add⟩
instance im (F : DVField) : Mul F.K := ⟨F.mul⟩
instance ineg (F : DVField) : Neg F.K := ⟨F.neg⟩

instance cr (F : DVField) : CommRing F.K where
  add := F.add
  zero := F.zero
  neg := F.neg
  mul := F.mul
  one := F.one
  add_assoc := F.add_assoc
  zero_add := F.zero_add
  add_zero := fun a => (F.add_comm a F.zero).trans (F.zero_add a)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := F.add_left_neg
  add_comm := F.add_comm
  mul_assoc := F.mul_assoc
  one_mul := F.one_mul
  mul_one := fun a => (F.mul_comm a F.one).trans (F.one_mul a)
  left_distrib := F.left_distrib
  right_distrib := fun a b c => by
    show F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c)
    rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]
  zero_mul := fun a => (F.mul_comm F.zero a).trans (mz F a)
  mul_zero := mz F
  mul_comm := F.mul_comm

variable {F : DVField}

theorem v0 (k : ℤ) : vGe F k (0 : F.K) := by
  intro m hm; change F.val F.zero = some m at hm; rw [F.val_zero] at hm; cases hm

theorem ne_of_val {a : F.K} {k : ℤ} (h : F.val a = some k) : a ≠ 0 := by
  rintro rfl; change F.val F.zero = some k at h; rw [F.val_zero] at h; cases h

theorem ge_of_val {a : F.K} {k j : ℤ} (h : F.val a = some k) (hj : j ≤ k) : vGe F j a := by
  intro m hm; rw [h] at hm; cases hm; exact hj

theorem not_ge {a : F.K} {k j : ℤ} (h : F.val a = some k) (hj : k < j) : ¬ vGe F j a := by
  intro h2; have := h2 k h; omega

theorem mono {a : F.K} {j k : ℤ} (h : vGe F k a) (hj : j ≤ k) : vGe F j a :=
  fun m hm => le_trans hj (h m hm)

theorem gadd {a b : F.K} {k : ℤ} (ha : vGe F k a) (hb : vGe F k b) : vGe F k (a + b) :=
  F.val_add_ge a b k ha hb

theorem gneg {a : F.K} {k : ℤ} (h : vGe F k a) : vGe F k (-a) := by
  intro m hm; exact h m (by rw [← F.val_neg a]; exact hm)

theorem gsub {a b : F.K} {k : ℤ} (ha : vGe F k a) (hb : vGe F k b) : vGe F k (a - b) := by
  rw [sub_eq_add_neg]; exact gadd ha (gneg hb)

theorem vmul {a b : F.K} {i j : ℤ} (ha : F.val a = some i) (hb : F.val b = some j) :
    F.val (a * b) = some (i + j) := F.val_mul a b i j ha hb

theorem gmul {a b : F.K} {i j : ℤ} (ha : vGe F i a) (hb : vGe F j b) : vGe F (i + j) (a * b) := by
  by_cases h0 : a = 0
  · rw [h0, zero_mul]; exact v0 _
  by_cases h1 : b = 0
  · rw [h1, mul_zero]; exact v0 _
  obtain ⟨ka, hka⟩ := F.val_ne_zero a h0
  obtain ⟨kb, hkb⟩ := F.val_ne_zero b h1
  intro m hm; rw [vmul hka hkb] at hm; cases hm
  have := ha ka hka; have := hb kb hkb; omega

theorem gmul' {a b : F.K} {i j k : ℤ} (ha : vGe F i a) (hb : vGe F j b) (hk : k ≤ i + j) :
    vGe F k (a * b) := mono (gmul ha hb) hk

theorem vneg {a : F.K} {k : ℤ} (h : F.val a = some k) : F.val (-a) = some k := (F.val_neg a).trans h

theorem vdom {a b : F.K} {i : ℤ} (ha : F.val a = some i) (hb : vGe F (i + 1) b) :
    F.val (a + b) = some i := by
  have hne : a + b ≠ 0 := by
    intro h
    have hb' : b = -a := by linear_combination h
    have := hb i (by rw [hb']; exact vneg ha); omega
  obtain ⟨k, hk⟩ := F.val_ne_zero _ hne
  have h1 : i ≤ k := gadd (ge_of_val ha le_rfl) (mono hb (by omega)) k hk
  by_cases h2 : i + 1 ≤ k
  · exfalso
    have : vGe F (i + 1) a := by
      have e : a = (a + b) - b := by ring
      rw [e]; exact gsub (ge_of_val hk h2) hb
    exact not_ge ha (by omega) this
  · rw [hk]; congr 1; omega

theorem vone : F.val (1 : F.K) = some 0 := by
  obtain ⟨k, hk⟩ := F.val_ne_zero (1 : F.K) F.one_ne_zero
  have h := vmul hk hk
  rw [one_mul, hk] at h
  have := Option.some.inj h
  rw [hk]; congr 1; omega

theorem vtwo : F.val (2 : F.K) = some 0 := by
  have : (2 : F.K) = 1 + 1 := by norm_num
  rw [this]; exact F.val_two

theorem g2 : vGe F 0 (2 : F.K) := ge_of_val vtwo le_rfl

theorem g4 : vGe F 0 (4 : F.K) := by
  have : (4 : F.K) = 2 * 2 := by norm_num
  rw [this]; exact gmul' g2 g2 (by omega)

theorem vfp (k : ℕ) : F.val (fPow F F.pi k) = some k := by
  induction k with
  | zero => exact vone
  | succ k ih =>
    show F.val (fPow F F.pi k * F.pi) = some ((k + 1 : ℕ) : ℤ)
    rw [vmul ih F.val_pi]; push_cast; rfl

theorem fpow_add (a : F.K) (i j : ℕ) : fPow F a (i + j) = fPow F a i * fPow F a j := by
  induction j with
  | zero => exact (mul_one _).symm
  | succ j ih =>
    show fPow F a (i + j) * a = fPow F a i * (fPow F a j * a)
    rw [ih]; ring

theorem sq_ge {y : F.K} {k j : ℤ} (h : vGe F k (y * y)) (hj : 2 * j ≤ k + 1) : vGe F j y := by
  by_cases hy : y = 0
  · rw [hy]; exact v0 _
  obtain ⟨l, hl⟩ := F.val_ne_zero y hy
  have := h _ (vmul hl hl); exact ge_of_val hl (by omega)

theorem sq_val {y : F.K} {k : ℤ} (hyy : F.val (y * y) = some k) : ∃ l, k = 2 * l := by
  have hy : y ≠ 0 := by rintro rfl; rw [mul_zero] at hyy; exact ne_of_val hyy rfl
  obtain ⟨l, hl⟩ := F.val_ne_zero y hy
  rw [vmul hl hl] at hyy; exact ⟨l, by have := Option.some.inj hyy; omega⟩

theorem e_val {x : F.K} (h : ¬ vGe F 1 x) : ∃ e, F.val x = some e ∧ e ≤ 0 := by
  have hx : x ≠ 0 := by rintro rfl; exact h (v0 _)
  obtain ⟨e, he⟩ := F.val_ne_zero x hx
  refine ⟨e, he, ?_⟩; by_contra hc; exact h (ge_of_val he (by omega))

theorem unit0 {a : F.K} (h0 : vGe F 0 a) (h1 : ¬ vGe F 1 a) : F.val a = some 0 := by
  obtain ⟨e, he, he'⟩ := e_val h1
  have := h0 e he
  rw [he]; congr 1; omega

section curve
variable (C : I2nStarCurve F)

theorem va2 : F.val (coeffA2 C) = some 1 := by
  show F.val (F.pi * C.alpha) = some 1
  rw [vmul F.val_pi C.val_alpha]; norm_num

theorem ga4 : vGe F ((C.n : ℤ) + 2) (coeffA4 C) := by
  show vGe F _ (fPow F F.pi (C.n + 2) * C.beta)
  exact gmul' (ge_of_val (vfp _) le_rfl) C.beta_int (by push_cast; omega)

theorem ga6 : vGe F (2 * (C.n : ℤ) + 3) (coeffA6 C) := by
  show vGe F _ (fPow F F.pi (2 * C.n + 3) * C.gamma)
  exact gmul' (ge_of_val (vfp _) le_rfl) C.gamma_int (by push_cast; omega)

theorem vP : F.val (fPow F F.pi (C.n + 1)) = some ((C.n : ℤ) + 1) := by
  rw [vfp]; push_cast; rfl

theorem ha4 : coeffA4 C = fPow F F.pi (C.n + 1) * F.pi * C.beta := rfl

theorem ha6 : coeffA6 C = fPow F F.pi (C.n + 1) * fPow F F.pi (C.n + 1) * F.pi * C.gamma := by
  show fPow F F.pi (2 * C.n + 3) * C.gamma = _
  have e : 2 * C.n + 3 = (C.n + 1) + (C.n + 1) + 1 := by omega
  rw [e, fpow_add, fpow_add]
  have h1 : fPow F F.pi 1 = F.pi := one_mul _
  rw [h1]

theorem fge {x r : F.K} (h : vGe F ((C.n : ℤ) + 2) (x - fPow F F.pi (C.n + 1) * r))
    (hr : vGe F 0 r) : vGe F ((C.n : ℤ) + 1) x := by
  have e : x = (x - fPow F F.pi (C.n + 1) * r) + fPow F F.pi (C.n + 1) * r := by ring
  rw [e]; exact gadd (mono h (by omega)) (gmul' (ge_of_val (vP C) le_rfl) hr (by omega))

end curve

end OMA.P_mo_281090

namespace OMA.P_mo_281090
open OMA.S_mo_281090
variable {F : DVField}

section curve2
variable (C : I2nStarCurve F)

theorem part1 (x y : F.K) (k : ℤ)
    (h : y * y = x * x * x + coeffA2 C * (x * x) + coeffA4 C * x + coeffA6 C)
    (hk : F.val x = some k) (h2 : 2 ≤ k) (hn : k ≤ (C.n : ℤ)) : False := by
  have e : x * x * x + coeffA2 C * (x * x) + coeffA4 C * x + coeffA6 C
      = coeffA2 C * (x * x) + (x * x * x + coeffA4 C * x + coeffA6 C) := by ring
  have hv : F.val (y * y) = some (1 + (k + k)) := by
    rw [h, e]; apply vdom (vmul (va2 C) (vmul hk hk))
    refine gadd (gadd ?_ ?_) ?_
    · exact gmul' (gmul' (ge_of_val hk le_rfl) (ge_of_val hk le_rfl) le_rfl) (ge_of_val hk le_rfl) (by omega)
    · exact gmul' (ga4 C) (ge_of_val hk le_rfl) (by omega)
    · exact mono (ga6 C) (by omega)
  obtain ⟨l, hl⟩ := sq_val hv; omega

theorem part2 (x y : F.K)
    (h : y * y = x * x * x + coeffA2 C * (x * x) + coeffA4 C * x + coeffA6 C)
    (hk : F.val x = some 1) : vGe F 2 (x + coeffA2 C) ∧ vGe F 2 y := by
  have hn : (1 : ℤ) ≤ C.n := by exact_mod_cast C.n_pos
  have hx1 : vGe F 1 (x + coeffA2 C) := gadd (ge_of_val hk le_rfl) (ge_of_val (va2 C) le_rfl)
  have e : x * x * x + coeffA2 C * (x * x) + coeffA4 C * x + coeffA6 C
      = x * x * (x + coeffA2 C) + (coeffA4 C * x + coeffA6 C) := by ring
  have hr : vGe F 4 (coeffA4 C * x + coeffA6 C) :=
    gadd (gmul' (ga4 C) (ge_of_val hk le_rfl) (by omega)) (mono (ga6 C) (by omega))
  have h2 : vGe F 2 (x + coeffA2 C) := by
    by_contra hc
    have hne : x + coeffA2 C ≠ 0 := by intro h0; rw [h0] at hc; exact hc (v0 _)
    obtain ⟨j, hj⟩ := F.val_ne_zero _ hne
    have hj1 : j = 1 := by
      have := hx1 j hj
      by_contra hne'; exact hc (ge_of_val hj (by omega))
    rw [hj1] at hj
    have hv : F.val (y * y) = some (1 + 1 + 1) := by
      rw [h, e]; exact vdom (vmul (vmul hk hk) hj) (mono hr (by norm_num))
    obtain ⟨l, hl⟩ := sq_val hv; omega
  refine ⟨h2, sq_ge (k := 4) ?_ (by norm_num)⟩
  rw [h, e]
  exact gadd (gmul' (gmul' (ge_of_val hk le_rfl) (ge_of_val hk le_rfl) le_rfl) h2 (by norm_num)) hr

theorem part3 (x y : F.K)
    (h : y * y = x * x * x + coeffA2 C * (x * x) + coeffA4 C * x + coeffA6 C)
    (hx : vGe F ((C.n : ℤ) + 1) x) :
    vGe F ((C.n : ℤ) + 2) y ∧
      (vGe F ((C.n : ℤ) + 2) (x - fPow F F.pi (C.n + 1) * C.r1) ∨
       vGe F ((C.n : ℤ) + 2) (x - fPow F F.pi (C.n + 1) * C.r2)) := by
  have hn : (1 : ℤ) ≤ C.n := by exact_mod_cast C.n_pos
  set P := fPow F F.pi (C.n + 1) with hPdef
  set Q := fPow F F.pi C.n with hQdef
  have hP : P = Q * F.pi := rfl
  have hP0 : P ≠ 0 := ne_of_val (vP C)
  have hw : P * F.inv P = 1 := F.mul_inv_cancel P hP0
  obtain ⟨t, ht0, hxt⟩ : ∃ t, vGe F 0 t ∧ x = P * t := by
    have hw0 : F.inv P ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hw; exact F.one_ne_zero hw.symm
    obtain ⟨j, hj⟩ := F.val_ne_zero _ hw0
    have hj' : j = -((C.n : ℤ) + 1) := by
      have := vmul (vP C) hj; rw [hw, vone] at this
      have := Option.some.inj this; omega
    refine ⟨x * F.inv P, gmul' hx (ge_of_val hj le_rfl) (by omega), ?_⟩
    linear_combination (-x) * hw
  subst hxt
  have h2 : coeffA2 C = F.pi * C.alpha := rfl
  set Qt := C.alpha * t * t + C.beta * t + C.gamma + Q * t * t * t with hQt
  have hR : y * y = P * P * F.pi * Qt := by
    rw [h, h2, ha4 C, ha6 C, hQt]; linear_combination (P * P * t * t * t) * hP
  have vQ : F.val Q = some (C.n : ℤ) := vfp _
  have gQt : vGe F 0 Qt := by
    refine gadd (gadd (gadd ?_ ?_) C.gamma_int) ?_
    · exact gmul' (gmul' (ge_of_val C.val_alpha le_rfl) ht0 le_rfl) ht0 (by omega)
    · exact gmul' C.beta_int ht0 (by omega)
    · exact gmul' (gmul' (gmul' (ge_of_val vQ le_rfl) ht0 le_rfl) ht0 le_rfl) ht0 (by omega)
  have vPPpi : F.val (P * P * F.pi) = some ((C.n : ℤ) + 1 + ((C.n : ℤ) + 1) + 1) :=
    vmul (vmul (vP C) (vP C)) F.val_pi
  have g1 : vGe F 1 Qt := by
    by_contra hc
    have hv := vmul vPPpi (unit0 gQt hc)
    rw [← hR] at hv
    obtain ⟨l, hl⟩ := sq_val hv; omega
  refine ⟨sq_ge (k := 2 * (C.n : ℤ) + 4) ?_ (by omega), ?_⟩
  · rw [hR]; exact gmul' (ge_of_val vPPpi le_rfl) g1 (by omega)
  · have hprod : vGe F 1 (C.alpha * ((t - C.r1) * (t - C.r2))) := by
      have e : C.alpha * ((t - C.r1) * (t - C.r2)) =
          Qt - ((C.beta + C.alpha * (C.r1 + C.r2)) * t + (C.gamma - C.alpha * C.r1 * C.r2) + Q * t * t * t) := by
        rw [hQt]; ring
      rw [e]
      refine gsub g1 (gadd (gadd ?_ ?_) ?_)
      · exact gmul' C.quad_sum ht0 (by omega)
      · exact C.quad_prod
      · exact gmul' (gmul' (gmul' (ge_of_val vQ le_rfl) ht0 le_rfl) ht0 le_rfl) ht0 (by omega)
    have key : vGe F 1 (t - C.r1) ∨ vGe F 1 (t - C.r2) := by
      by_contra hc
      push_neg at hc
      have u1 := unit0 (gsub ht0 C.r1_int) hc.1
      have u2 := unit0 (gsub ht0 C.r2_int) hc.2
      have := vmul C.val_alpha (vmul u1 u2)
      exact not_ge this (by norm_num) hprod
    rcases key with k1 | k2
    · left
      have e : P * t - P * C.r1 = P * (t - C.r1) := by ring
      rw [e]; exact gmul' (ge_of_val (vP C) le_rfl) k1 (by omega)
    · right
      have e : P * t - P * C.r2 = P * (t - C.r2) := by ring
      rw [e]; exact gmul' (ge_of_val (vP C) le_rfl) k2 (by omega)

def ICr (x : F.K) : Comp → Prop
  | (false, false) => ¬ vGe F 1 x
  | (false, true) => F.val x = some 1
  | (true, false) => vGe F ((C.n : ℤ) + 2) (x - fPow F F.pi (C.n + 1) * C.r1)
  | (true, true) => vGe F ((C.n : ℤ) + 2) (x - fPow F F.pi (C.n + 1) * C.r2)

theorem ic (x y : F.K) (h : F.mul y y = weierRHS C x) (c : Comp) :
    InComp C (Point.affine x y h) c ↔ ICr C x c := by
  rcases c with ⟨_ | _, _ | _⟩ <;> exact Iff.rfl

theorem exhaust (x y : F.K)
    (h : y * y = x * x * x + coeffA2 C * (x * x) + coeffA4 C * x + coeffA6 C) :
    ∃ c, ICr C x c := by
  by_cases h1 : vGe F 1 x
  · by_cases hN : F.val x = some 1
    · exact ⟨(false, true), hN⟩
    have hx : vGe F ((C.n : ℤ) + 1) x := by
      by_cases hx0 : x = 0
      · rw [hx0]; exact v0 _
      obtain ⟨k, hk⟩ := F.val_ne_zero x hx0
      have hk1 := h1 k hk
      have hk2 : k ≠ 1 := by rintro rfl; exact hN hk
      by_cases hkn : k ≤ (C.n : ℤ)
      · exact (part1 C x y k h hk (by omega) hkn).elim
      · exact ge_of_val hk (by omega)
    rcases (part3 C x y h hx).2 with h3 | h3
    · exact ⟨(true, false), h3⟩
    · exact ⟨(true, true), h3⟩
  · exact ⟨(false, false), h1⟩

theorem uniq (x : F.K) (c1 c2 : Comp) (h1 : ICr C x c1) (h2 : ICr C x c2) : c1 = c2 := by
  have hn : (1 : ℤ) ≤ C.n := by exact_mod_cast C.n_pos
  have EN : ∀ {x : F.K}, ¬ vGe F 1 x → F.val x = some 1 → False :=
    fun ha hb => ha (ge_of_val hb le_rfl)
  have EF : ∀ {x r : F.K}, ¬ vGe F 1 x → vGe F 0 r →
      vGe F ((C.n : ℤ) + 2) (x - fPow F F.pi (C.n + 1) * r) → False :=
    fun ha hr hb => ha (mono (fge C hb hr) (by omega))
  have NF : ∀ {x r : F.K}, F.val x = some 1 → vGe F 0 r →
      vGe F ((C.n : ℤ) + 2) (x - fPow F F.pi (C.n + 1) * r) → False :=
    fun ha hr hb => not_ge ha (by omega) (fge C hb hr)
  have FF : ∀ {x : F.K}, vGe F ((C.n : ℤ) + 2) (x - fPow F F.pi (C.n + 1) * C.r1) →
      vGe F ((C.n : ℤ) + 2) (x - fPow F F.pi (C.n + 1) * C.r2) → False := by
    intro x ha hb
    have e : fPow F F.pi (C.n + 1) * (C.r1 - C.r2) =
      (x - fPow F F.pi (C.n + 1) * C.r2) - (x - fPow F F.pi (C.n + 1) * C.r1) := by ring
    have hv := vmul (vP C) (show F.val (C.r1 - C.r2) = some 0 from C.r1_ne_r2)
    rw [e] at hv
    exact not_ge hv (by omega) (gsub hb ha)
  rcases c1 with ⟨_ | _, _ | _⟩ <;> rcases c2 with ⟨_ | _, _ | _⟩
  all_goals first
    | rfl
    | (exfalso; first
        | exact EN h1 h2 | exact EN h2 h1
        | exact EF h1 C.r1_int h2 | exact EF h2 C.r1_int h1
        | exact EF h1 C.r2_int h2 | exact EF h2 C.r2_int h1
        | exact NF h1 C.r1_int h2 | exact NF h2 C.r1_int h1
        | exact NF h1 C.r2_int h2 | exact NF h2 C.r2_int h1
        | exact FF h1 h2 | exact FF h2 h1)

def Vi (x1 x2 x3 : F.K) : Prop :=
  ∃ l v : F.K, coeffA2 C + x1 + x2 + x3 = l * l ∧
    coeffA4 C - (x1 * x2 + x1 * x3 + x2 * x3) = 2 * l * v ∧
    coeffA6 C + x1 * x2 * x3 = v * v

variable {C}

theorem p12 {a b c : F.K} (h : Vi C a b c) : Vi C b a c := by
  obtain ⟨l, v, h1, h2, h3⟩ := h
  exact ⟨l, v, by linear_combination h1, by linear_combination h2, by linear_combination h3⟩

theorem p23 {a b c : F.K} (h : Vi C a b c) : Vi C a c b := by
  obtain ⟨l, v, h1, h2, h3⟩ := h
  exact ⟨l, v, by linear_combination h1, by linear_combination h2, by linear_combination h3⟩

theorem key {a b c : F.K} (h : Vi C a b c) :
    (coeffA4 C - (a * b + a * c + b * c)) * (coeffA4 C - (a * b + a * c + b * c)) =
      4 * (coeffA2 C + a + b + c) * (coeffA6 C + a * b * c) := by
  obtain ⟨l, v, h1, h2, h3⟩ := h
  rw [h1, h2, h3]; ring

theorem crel {A B D : F.K} {a b c : ℤ} (hk : B * B = 4 * A * D) (hB : F.val B = some b)
    (hA : vGe F a A) (hD : vGe F c D) (h : 2 * b < a + c) : False := by
  have h1 := vmul hB hB
  have h2 : vGe F (a + c) (4 * A * D) := gmul' (gmul g4 hA) hD (by omega)
  rw [← hk] at h2
  have := h2 _ h1; omega

theorem B1 {x1 x2 x3 : F.K} (hV : Vi C x1 x2 x3) (h1 : ICr C x1 (false, false))
    (h2 : ICr C x2 (false, false)) (h3 : vGe F 1 x3) : False := by
  have hn : (1 : ℤ) ≤ C.n := by exact_mod_cast C.n_pos
  obtain ⟨e1, he1, he1'⟩ := e_val (show ¬ vGe F 1 x1 from h1)
  obtain ⟨e2, he2, he2'⟩ := e_val (show ¬ vGe F 1 x2 from h2)
  have hB : F.val (coeffA4 C - (x1 * x2 + x1 * x3 + x2 * x3)) = some (e1 + e2) := by
    have e : coeffA4 C - (x1 * x2 + x1 * x3 + x2 * x3) =
        -(x1 * x2) + (coeffA4 C - x1 * x3 - x2 * x3) := by ring
    rw [e]; refine vdom (vneg (vmul he1 he2)) ?_
    exact gsub (gsub (mono (ga4 C) (by omega)) (gmul' (ge_of_val he1 le_rfl) h3 (by omega)))
      (gmul' (ge_of_val he2 le_rfl) h3 (by omega))
  refine crel (key hV) hB (a := e1 + e2) (c := e1 + e2 + 1) ?_ ?_ (by omega)
  · exact gadd (gadd (gadd (mono (ge_of_val (va2 C) le_rfl) (by omega))
      (mono (ge_of_val he1 le_rfl) (by omega))) (mono (ge_of_val he2 le_rfl) (by omega)))
      (mono h3 (by omega))
  · exact gadd (mono (ga6 C) (by omega))
      (gmul' (gmul' (ge_of_val he1 le_rfl) (ge_of_val he2 le_rfl) le_rfl) h3 (by omega))

theorem B2 {x1 x2 x3 : F.K} (hV : Vi C x1 x2 x3) (h1 : ICr C x1 (false, false))
    (h2 : ICr C x2 (false, true)) (h3 : vGe F 2 x3) : False := by
  have hn : (1 : ℤ) ≤ C.n := by exact_mod_cast C.n_pos
  obtain ⟨e1, he1, he1'⟩ := e_val (show ¬ vGe F 1 x1 from h1)
  have he2 : F.val x2 = some 1 := h2
  have hB : F.val (coeffA4 C - (x1 * x2 + x1 * x3 + x2 * x3)) = some (e1 + 1) := by
    have e : coeffA4 C - (x1 * x2 + x1 * x3 + x2 * x3) =
        -(x1 * x2) + (coeffA4 C - x1 * x3 - x2 * x3) := by ring
    rw [e]; refine vdom (vneg (vmul he1 he2)) ?_
    exact gsub (gsub (mono (ga4 C) (by omega)) (gmul' (ge_of_val he1 le_rfl) h3 (by omega)))
      (gmul' (ge_of_val he2 le_rfl) h3 (by omega))
  refine crel (key hV) hB (a := e1) (c := e1 + 3) ?_ ?_ (by omega)
  · exact gadd (gadd (gadd (mono (ge_of_val (va2 C) le_rfl) (by omega))
      (ge_of_val he1 le_rfl)) (mono (ge_of_val he2 le_rfl) (by omega)))
      (mono h3 (by omega))
  · exact gadd (mono (ga6 C) (by omega))
      (gmul' (gmul' (ge_of_val he1 le_rfl) (ge_of_val he2 le_rfl) le_rfl) h3 (by omega))

theorem B3 {x1 x2 x3 : F.K} (hV : Vi C x1 x2 x3) (h1 : ICr C x1 (false, false))
    (h2 : ICr C x2 (true, false)) (h3 : ICr C x3 (true, true)) : False := by
  have hn : (1 : ℤ) ≤ C.n := by exact_mod_cast C.n_pos
  obtain ⟨e1, he1, he1'⟩ := e_val (show ¬ vGe F 1 x1 from h1)
  have h2' : vGe F ((C.n : ℤ) + 2) (x2 - fPow F F.pi (C.n + 1) * C.r1) := h2
  have h3' : vGe F ((C.n : ℤ) + 2) (x3 - fPow F F.pi (C.n + 1) * C.r2) := h3
  have g2x := fge C h2' C.r1_int
  have g3x := fge C h3' C.r2_int
  have hd : F.val (x2 - x3) = some ((C.n : ℤ) + 1) := by
    have e : x2 - x3 = fPow F F.pi (C.n + 1) * (C.r1 - C.r2) +
        ((x2 - fPow F F.pi (C.n + 1) * C.r1) - (x3 - fPow F F.pi (C.n + 1) * C.r2)) := by ring
    rw [e]
    have := vmul (vP C) (show F.val (C.r1 - C.r2) = some 0 from C.r1_ne_r2)
    rw [add_zero] at this
    exact vdom this (gsub h2' h3')
  have hm := vmul (vmul he1 hd) (vmul he1 hd)
  have hk := key hV
  set a2 := coeffA2 C
  set a4 := coeffA4 C
  set a6 := coeffA6 C
  have ga2 : vGe F 1 a2 := ge_of_val (va2 C) le_rfl
  have ga4' : vGe F ((C.n : ℤ) + 2) a4 := ga4 C
  have ga6' : vGe F (2 * (C.n : ℤ) + 3) a6 := ga6 C
  have gx1 : vGe F e1 x1 := ge_of_val he1 le_rfl
  have gp : vGe F ((C.n : ℤ) + 1) (x2 + x3) := gadd g2x g3x
  have gq : vGe F (2 * (C.n : ℤ) + 2) (x2 * x3) := gmul' g2x g3x (by omega)
  have e : (x1 * (x2 - x3)) * (x1 * (x2 - x3)) +
      (a4 * a4 + (x2 * x3) * (x2 * x3) - 2 * (a4 * x1 * (x2 + x3)) - 2 * (a4 * (x2 * x3))
        - 2 * (x1 * (x2 + x3) * (x2 * x3)) - 4 * (a2 * a6) - 4 * (a2 * x1 * (x2 * x3))
        - 4 * (x1 * a6) - 4 * ((x2 + x3) * a6)) = 0 := by
    linear_combination hk
  have hR : vGe F ((e1 + ((C.n : ℤ) + 1)) + (e1 + ((C.n : ℤ) + 1)) + 1)
      (a4 * a4 + (x2 * x3) * (x2 * x3) - 2 * (a4 * x1 * (x2 + x3)) - 2 * (a4 * (x2 * x3))
        - 2 * (x1 * (x2 + x3) * (x2 * x3)) - 4 * (a2 * a6) - 4 * (a2 * x1 * (x2 * x3))
        - 4 * (x1 * a6) - 4 * ((x2 + x3) * a6)) := by
    refine gsub (gsub (gsub (gsub (gsub (gsub (gsub (gadd ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · exact gmul' ga4' ga4' (by omega)
    · exact gmul' gq gq (by omega)
    · exact gmul' g2 (gmul' (gmul' ga4' gx1 le_rfl) gp le_rfl) (by omega)
    · exact gmul' g2 (gmul' ga4' gq le_rfl) (by omega)
    · exact gmul' g2 (gmul' (gmul' gx1 gp le_rfl) gq le_rfl) (by omega)
    · exact gmul' g4 (gmul' ga2 ga6' le_rfl) (by omega)
    · exact gmul' g4 (gmul' (gmul' ga2 gx1 le_rfl) gq le_rfl) (by omega)
    · exact gmul' g4 (gmul' gx1 ga6' le_rfl) (by omega)
    · exact gmul' g4 (gmul' gp ga6' le_rfl) (by omega)
  have := vdom hm hR
  rw [e] at this
  exact ne_of_val this rfl

theorem odd {A l : F.K} (hA : A = l * l) (hv : F.val A = some 1) : False := by
  rw [hA] at hv; obtain ⟨j, hj⟩ := sq_val hv; omega

theorem B4c {x1 x2 x3 : F.K} (hV : Vi C x1 x2 x3) (h1 : vGe F 2 x1) (h2 : vGe F 2 x2)
    (h3 : vGe F 2 x3) : False := by
  obtain ⟨l, v, hA, -, -⟩ := hV
  refine odd hA ?_
  have e : coeffA2 C + x1 + x2 + x3 = coeffA2 C + (x1 + x2 + x3) := by ring
  rw [e]; exact vdom (va2 C) (gadd (gadd h1 h2) h3)

theorem B4b {x1 x2 x3 : F.K} (hV : Vi C x1 x2 x3) (h1 : vGe F 2 (x1 + coeffA2 C))
    (h2 : vGe F 2 (x2 + coeffA2 C)) (h3 : vGe F 2 x3) : False := by
  obtain ⟨l, v, hA, -, -⟩ := hV
  refine odd hA ?_
  have e : coeffA2 C + x1 + x2 + x3 =
      -coeffA2 C + ((x1 + coeffA2 C) + (x2 + coeffA2 C) + x3) := by ring
  rw [e]; exact vdom (vneg (va2 C)) (gadd (gadd h1 h2) h3)

theorem B4a {x1 x2 x3 : F.K} (hV : Vi C x1 x2 x3) (h1 : vGe F 2 (x1 + coeffA2 C))
    (h2 : vGe F 2 (x2 + coeffA2 C)) (h3 : vGe F 2 (x3 + coeffA2 C)) : False := by
  obtain ⟨l, v, hA, -, -⟩ := hV
  refine odd hA ?_
  have e : coeffA2 C + x1 + x2 + x3 =
      -(2 * coeffA2 C) + ((x1 + coeffA2 C) + (x2 + coeffA2 C) + (x3 + coeffA2 C)) := by ring
  rw [e]
  have h0 := vmul (vtwo (F := F)) (va2 C)
  rw [zero_add] at h0
  exact vdom (vneg h0) (gadd (gadd h1 h2) h3)

theorem B5 {x1 x2 x3 : F.K} (hV : Vi C x1 x2 x3) (h1 : ICr C x1 (false, true))
    (h1' : vGe F 2 (x1 + coeffA2 C)) (r s : F.K) (hr : vGe F 0 r)
    (hrs : F.val (r - s) = some 0) (hq : vGe F 1 (C.beta + C.alpha * (r + s)))
    (h2 : vGe F ((C.n : ℤ) + 2) (x2 - fPow F F.pi (C.n + 1) * r))
    (h3 : vGe F ((C.n : ℤ) + 2) (x3 - fPow F F.pi (C.n + 1) * r)) : False := by
  have hn : (1 : ℤ) ≤ C.n := by exact_mod_cast C.n_pos
  have he1 : F.val x1 = some 1 := h1
  have g2x := fge C h2 hr
  have g3x := fge C h3 hr
  set P := fPow F F.pi (C.n + 1)
  have hu : F.val (C.alpha * (r - s) + (C.beta + C.alpha * (r + s))) = some 0 := by
    have := vmul C.val_alpha hrs
    rw [add_zero] at this
    exact vdom this hq
  have hB : F.val (coeffA4 C - (x1 * x2 + x1 * x3 + x2 * x3)) = some ((C.n : ℤ) + 2) := by
    have e : coeffA4 C - (x1 * x2 + x1 * x3 + x2 * x3) =
        F.pi * P * (C.alpha * (r - s) + (C.beta + C.alpha * (r + s))) +
        (-((x1 + coeffA2 C) * (x2 + x3)) + F.pi * C.alpha * ((x2 - P * r) + (x3 - P * r))
          - x2 * x3) := by
      rw [ha4 C]; show _ = _ + (-((x1 + F.pi * C.alpha) * (x2 + x3)) + _ - _); ring
    rw [e]
    have hm := vmul (vmul F.val_pi (vP C)) hu
    have hm' : F.val (F.pi * P * (C.alpha * (r - s) + (C.beta + C.alpha * (r + s)))) =
        some ((C.n : ℤ) + 2) := by rw [hm]; congr 1; ring
    refine vdom hm' (gsub (gadd ?_ ?_) ?_)
    · exact gneg (gmul' h1' (gadd g2x g3x) (by omega))
    · exact gmul' (gmul' (ge_of_val F.val_pi le_rfl) (ge_of_val C.val_alpha le_rfl) le_rfl)
        (gadd h2 h3) (by omega)
    · exact gmul' g2x g3x (by omega)
  refine crel (key hV) hB (a := 2) (c := 2 * (C.n : ℤ) + 3) ?_ ?_ (by omega)
  · have e : coeffA2 C + x1 + x2 + x3 = (x1 + coeffA2 C) + x2 + x3 := by ring
    rw [e]; exact gadd (gadd h1' (mono g2x (by omega))) (mono g3x (by omega))
  · exact gadd (ga6 C)
      (gmul' (gmul' (ge_of_val he1 le_rfl) g2x le_rfl) g3x (by omega))

end curve2
end OMA.P_mo_281090

namespace OMA.P_mo_281090
open OMA.S_mo_281090
variable {F : DVField}

section curve3
variable {C : I2nStarCurve F}

theorem fx1 {x : F.K} {c : Comp} (h : ICr C x c) (hc : c ≠ (false, false)) : vGe F 1 x := by
  have hn : (1 : ℤ) ≤ C.n := by exact_mod_cast C.n_pos
  rcases c with ⟨_ | _, _ | _⟩
  · exact absurd rfl hc
  · exact ge_of_val (show F.val x = some 1 from h) le_rfl
  · exact mono (fge C h C.r1_int) (by omega)
  · exact mono (fge C h C.r2_int) (by omega)

theorem fx2 {x : F.K} {b : Bool} (h : ICr C x (true, b)) : vGe F 2 x := by
  have hn : (1 : ℤ) ≤ C.n := by exact_mod_cast C.n_pos
  rcases b with _ | _
  · exact mono (fge C h C.r1_int) (by omega)
  · exact mono (fge C h C.r2_int) (by omega)

theorem rs12 : F.val (C.r1 - C.r2) = some 0 := C.r1_ne_r2
theorem rs21 : F.val (C.r2 - C.r1) = some 0 := by
  rw [show C.r2 - C.r1 = -(C.r1 - C.r2) by ring]; exact vneg rs12
theorem q12 : vGe F 1 (C.beta + C.alpha * (C.r1 + C.r2)) := C.quad_sum
theorem q21 : vGe F 1 (C.beta + C.alpha * (C.r2 + C.r1)) := by
  rw [add_comm C.r2]; exact q12

theorem triple (x1 x2 x3 : F.K) (hV : Vi C x1 x2 x3)
    (n1 : F.val x1 = some 1 → vGe F 2 (x1 + coeffA2 C))
    (n2 : F.val x2 = some 1 → vGe F 2 (x2 + coeffA2 C))
    (n3 : F.val x3 = some 1 → vGe F 2 (x3 + coeffA2 C))
    (c1 c2 c3 : Comp) (h1 : ICr C x1 c1) (h2 : ICr C x2 c2) (h3 : ICr C x3 c3) :
    c3 = compAdd c1 c2 := by
  have V123 := hV
  have V213 := p12 hV
  have V132 := p23 hV
  have V312 := p12 V132
  have V231 := p23 V213
  have V321 := p12 V231
  rcases c1 with ⟨_ | _, _ | _⟩ <;> rcases c2 with ⟨_ | _, _ | _⟩ <;>
    rcases c3 with ⟨_ | _, _ | _⟩
  all_goals first
    | rfl
    | (exfalso; first
      | exact B1 V123 h1 h2 (fx1 h3 (by decide))
      | exact B1 V132 h1 h3 (fx1 h2 (by decide))
      | exact B1 V231 h2 h3 (fx1 h1 (by decide))
      | exact B2 V123 h1 h2 (fx2 h3)
      | exact B2 V132 h1 h3 (fx2 h2)
      | exact B2 V213 h2 h1 (fx2 h3)
      | exact B2 V231 h2 h3 (fx2 h1)
      | exact B2 V312 h3 h1 (fx2 h2)
      | exact B2 V321 h3 h2 (fx2 h1)
      | exact B3 V123 h1 h2 h3
      | exact B3 V132 h1 h3 h2
      | exact B3 V213 h2 h1 h3
      | exact B3 V231 h2 h3 h1
      | exact B3 V312 h3 h1 h2
      | exact B3 V321 h3 h2 h1
      | exact B4a V123 (n1 h1) (n2 h2) (n3 h3)
      | exact B4b V123 (n1 h1) (n2 h2) (fx2 h3)
      | exact B4b V132 (n1 h1) (n3 h3) (fx2 h2)
      | exact B4b V231 (n2 h2) (n3 h3) (fx2 h1)
      | exact B4c V123 (fx2 h1) (fx2 h2) (fx2 h3)
      | exact B5 V123 h1 (n1 h1) C.r1 C.r2 C.r1_int rs12 q12 h2 h3
      | exact B5 V123 h1 (n1 h1) C.r2 C.r1 C.r2_int rs21 q21 h2 h3
      | exact B5 V213 h2 (n2 h2) C.r1 C.r2 C.r1_int rs12 q12 h1 h3
      | exact B5 V213 h2 (n2 h2) C.r2 C.r1 C.r2_int rs21 q21 h1 h3
      | exact B5 V312 h3 (n3 h3) C.r1 C.r2 C.r1_int rs12 q12 h1 h2
      | exact B5 V312 h3 (n3 h3) C.r2 C.r1 C.r2_int rs21 q21 h1 h2)

end curve3

theorem chord {K : Type} [CommRing K] (a2 a4 a6 x1 x2 x3 y1 y2 w : K)
    (E1 : y1 * y1 = x1 * x1 * x1 + a2 * (x1 * x1) + a4 * x1 + a6)
    (E2 : y2 * y2 = x2 * x2 * x2 + a2 * (x2 * x2) + a4 * x2 + a6)
    (hd : (x2 - x1) * w = 1)
    (hx3 : x3 = (y2 - y1) * w * ((y2 - y1) * w) - a2 - x1 - x2) :
    ∃ l v : K, a2 + x1 + x2 + x3 = l * l ∧ a4 - (x1 * x2 + x1 * x3 + x2 * x3) = 2 * l * v ∧
      a6 + x1 * x2 * x3 = v * v := by
  set l := (y2 - y1) * w with hl
  have hy2 : y2 = y1 + l * (x2 - x1) := by rw [hl]; linear_combination (-(y2 - y1)) * hd
  have h1 : (x2 - x1) * (x1 * x1 + x1 * x2 + x2 * x2 + a2 * (x1 + x2) + a4 -
      l * (2 * y1 + l * (x2 - x1))) = 0 := by
    linear_combination E1 - E2 + (y2 + y1 + l * (x2 - x1)) * hy2
  have hK : x1 * x1 + x1 * x2 + x2 * x2 + a2 * (x1 + x2) + a4 -
      l * (2 * y1 + l * (x2 - x1)) = 0 := by
    linear_combination w * h1 - (x1 * x1 + x1 * x2 + x2 * x2 + a2 * (x1 + x2) + a4 -
      l * (2 * y1 + l * (x2 - x1))) * hd
  have hA : a2 + x1 + x2 + x3 = l * l := by linear_combination hx3
  have hB : a4 - (x1 * x2 + x1 * x3 + x2 * x3) = 2 * l * (y1 - l * x1) := by
    linear_combination hK - (x1 + x2) * hx3
  refine ⟨l, y1 - l * x1, hA, hB, ?_⟩
  linear_combination (-1 : K) * E1 - (x1 * x1) * hA - x1 * hB

theorem tangent {K : Type} [CommRing K] (a2 a4 a6 x1 x3 y1 w : K)
    (E1 : y1 * y1 = x1 * x1 * x1 + a2 * (x1 * x1) + a4 * x1 + a6)
    (hd : (1 + 1) * y1 * w = 1)
    (hx3 : x3 = ((1 + 1 + 1) * (x1 * x1) + (1 + 1) * a2 * x1 + a4) * w *
      (((1 + 1 + 1) * (x1 * x1) + (1 + 1) * a2 * x1 + a4) * w) - a2 - x1 - x1) :
    ∃ l v : K, a2 + x1 + x1 + x3 = l * l ∧ a4 - (x1 * x1 + x1 * x3 + x1 * x3) = 2 * l * v ∧
      a6 + x1 * x1 * x3 = v * v := by
  set D := (1 + 1 + 1) * (x1 * x1) + (1 + 1) * a2 * x1 + a4 with hD
  set l := D * w with hl
  have hl2 : D = l * ((1 + 1) * y1) := by rw [hl]; linear_combination (-D) * hd
  have hA : a2 + x1 + x1 + x3 = l * l := by linear_combination hx3
  have hB : a4 - (x1 * x1 + x1 * x3 + x1 * x3) = 2 * l * (y1 - l * x1) := by
    rw [hD] at hl2; linear_combination hl2 - (2 * x1) * hx3
  refine ⟨l, y1 - l * x1, hA, hB, ?_⟩
  linear_combination (-1 : K) * E1 - (x1 * x1) * hA - x1 * hB

section curve4
variable (C : I2nStarCurve F)

theorem nfact (x y : F.K) (h : F.mul y y = weierRHS C x) :
    F.val x = some 1 → vGe F 2 (x + coeffA2 C) := fun hk => (part2 C x y h hk).1

theorem hom (P1 P2 P3 : Point C) (c1 c2 : Comp) (hs : IsSum C P1 P2 P3)
    (h1 : InComp C P1 c1) (h2 : InComp C P2 c2) : InComp C P3 (compAdd c1 c2) := by
  cases P1 with
  | O =>
    have hs' : P3 = P2 := hs
    subst hs'
    rcases c1 with ⟨_ | _, _ | _⟩
    · rcases c2 with ⟨_ | _, _ | _⟩ <;> exact h2
    all_goals exact (h1 : False).elim
  | affine x1 y1 e1 =>
    cases P2 with
    | O =>
      have hs' : P3 = Point.affine x1 y1 e1 := hs
      subst hs'
      rcases c2 with ⟨_ | _, _ | _⟩
      · rcases c1 with ⟨_ | _, _ | _⟩ <;> exact h1
      all_goals exact (h2 : False).elim
    | affine x2 y2 e2 =>
      cases P3 with
      | O =>
        obtain ⟨hx, -⟩ : x1 = x2 ∧ F.add y1 y2 = F.zero := hs
        subst hx
        have := uniq C x1 c1 c2 ((ic C x1 y1 e1 c1).1 h1) ((ic C x1 y2 e2 c2).1 h2)
        subst this
        rcases c1 with ⟨_ | _, _ | _⟩ <;> exact trivial
      | affine x3 y3 e3 =>
        obtain ⟨c3, h3⟩ := exhaust C x3 y3 e3
        have hV : Vi C x1 x2 x3 := by
          rcases hs with ⟨hne, hx3, -⟩ | ⟨hx, hy, hy0, hx3, -⟩
          · have hd : (x2 - x1) * F.inv (fSub F x2 x1) = 1 :=
              F.mul_inv_cancel _ (sub_ne_zero.mpr (Ne.symm hne))
            exact chord (coeffA2 C) (coeffA4 C) (coeffA6 C) x1 x2 x3 y1 y2
              (F.inv (fSub F x2 x1)) e1 e2 hd hx3
          · subst hx; subst hy
            have h2y : (1 + 1) * y1 ≠ 0 := by
              obtain ⟨j, hj⟩ := F.val_ne_zero y1 hy0
              have := vmul (show F.val ((1 : F.K) + 1) = some 0 from F.val_two) hj
              exact ne_of_val this
            have hd : (1 + 1) * y1 * F.inv (F.mul (F.add F.one F.one) y1) = 1 :=
              F.mul_inv_cancel _ h2y
            exact tangent (coeffA2 C) (coeffA4 C) (coeffA6 C) x1 x3 y1
              (F.inv (F.mul (F.add F.one F.one) y1)) e1 hd hx3
        have := triple x1 x2 x3 hV (nfact C x1 y1 e1) (nfact C x2 y2 e2) (nfact C x3 y3 e3)
          c1 c2 c3 ((ic C x1 y1 e1 c1).1 h1) ((ic C x2 y2 e2 c2).1 h2) h3
        rw [← this]; exact (ic C x3 y3 e3 c3).2 h3

end curve4

def QF : DVField where
  K := ℚ
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  inv := (·⁻¹)
  add_assoc := add_assoc
  zero_add := zero_add
  add_comm := add_comm
  add_left_neg := neg_add_cancel
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_comm := mul_comm
  left_distrib := mul_add
  one_ne_zero := one_ne_zero
  mul_inv_cancel := fun a h => mul_inv_cancel₀ h
  val := fun a => if a = 0 then none else some (padicValRat 3 a)
  val_zero := by simp
  val_ne_zero := fun a h => ⟨_, if_neg h⟩
  val_mul := by
    intro a b ka kb ha hb
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    by_cases h0 : a = 0
    · simp [h0] at ha
    by_cases h1 : b = 0
    · simp [h1] at hb
    simp only [h0, h1, if_false, Option.some.injEq] at ha hb
    simp only [mul_eq_zero, h0, h1, or_self, if_false, Option.some.injEq]
    rw [padicValRat.mul h0 h1, ha, hb]
  val_add_ge := by
    intro a b k ha hb kc hc
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    by_cases hab : a + b = 0
    · simp [hab] at hc
    simp only [hab, if_false, Option.some.injEq] at hc
    by_cases h0 : a = 0
    · subst h0; simp only [zero_add] at hc hab
      exact hb kc (by simp [hab, hc])
    by_cases h1 : b = 0
    · subst h1; simp only [add_zero] at hc hab
      exact ha kc (by simp [hab, hc])
    have h2 := padicValRat.min_le_padicValRat_add (p := 3) hab
    have ka := ha (padicValRat 3 a) (by simp [h0])
    have kb := hb (padicValRat 3 b) (by simp [h1])
    rw [hc] at h2
    omega
  val_neg := by
    intro a
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    simp [padicValRat.neg]
  pi := 3
  val_pi := by
    show (if (3:ℚ) = 0 then none else some (padicValRat 3 3)) = some 1
    rw [if_neg (by norm_num)]; congr 1
    have := padicValRat.self (p := 3) (by norm_num)
    exact_mod_cast this
  val_two := by
    show (if (1 + 1 : ℚ) = 0 then none else some (padicValRat 3 (1 + 1))) = some 0
    norm_num
    have : padicValRat 3 (2 : ℕ) = padicValNat 3 2 := padicValRat.of_nat
    simp only [Nat.cast_ofNat] at this
    rw [this]
    simp [padicValNat.eq_zero_of_not_dvd (show ¬ 3 ∣ 2 by decide)]

theorem qv0 (k : ℤ) : vGe QF k (0 : ℚ) := by
  intro m hm; simp [QF] at hm

theorem qvn1 : QF.val (-1 : ℚ) = some 0 := by
  simp [QF]

def QC (n : ℕ) (hn : 1 ≤ n) : I2nStarCurve QF where
  n := n
  n_pos := hn
  alpha := (1 : ℚ)
  beta := (-1 : ℚ)
  gamma := (0 : ℚ)
  r1 := (0 : ℚ)
  r2 := (1 : ℚ)
  val_alpha := by simp [QF]
  beta_int := by intro m hm; simp [QF] at hm; omega
  gamma_int := qv0 0
  r1_int := qv0 0
  r2_int := by intro m hm; simp [QF] at hm; omega
  r1_ne_r2 := by show QF.val (((0 : ℚ) + -1 : ℚ)) = some 0; simp [QF]
  quad_sum := by
    show vGe QF 1 (((-1 : ℚ) + 1 * (0 + 1) : ℚ))
    norm_num; exact qv0 1
  quad_prod := by
    show vGe QF 1 (((0 : ℚ) + -(1 * 0 * 1) : ℚ))
    norm_num; exact qv0 1

end OMA.P_mo_281090

theorem OMA.solution : type_of% @OMA.S_mo_281090.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F C x y k h hk hk2
    exact OMA.P_mo_281090.part1 C x y k h hk hk2.1 hk2.2
  · intro F C x y h hk
    exact OMA.P_mo_281090.part2 C x y h hk
  · intro F C x y h hx
    exact OMA.P_mo_281090.part3 C x y h hx
  · intro F C P
    cases P with
    | O =>
      refine ⟨⟨(false, false), trivial⟩, ?_⟩
      intro c1 c2 h1 h2
      rcases c1 with ⟨_ | _, _ | _⟩ <;> rcases c2 with ⟨_ | _, _ | _⟩
      all_goals first | rfl | exact (h1 : False).elim | exact (h2 : False).elim
    | affine x y h =>
      obtain ⟨c, hc⟩ := OMA.P_mo_281090.exhaust C x y h
      refine ⟨⟨c, (OMA.P_mo_281090.ic C x y h c).2 hc⟩, ?_⟩
      intro c1 c2 h1 h2
      exact OMA.P_mo_281090.uniq C x c1 c2 ((OMA.P_mo_281090.ic C x y h c1).1 h1)
        ((OMA.P_mo_281090.ic C x y h c2).1 h2)
  · intro F C
    refine ⟨trivial, ?_, ?_⟩
    · intro P c h
      cases P with
      | O => exact h
      | affine x y e => rcases c with ⟨_ | _, _ | _⟩ <;> exact h
    · intro P1 P2 P3 c1 c2 hs h1 h2
      exact OMA.P_mo_281090.hom C P1 P2 P3 c1 c2 hs h1 h2
  · intro n hn
    exact ⟨OMA.P_mo_281090.QF, OMA.P_mo_281090.QC n hn, rfl⟩
