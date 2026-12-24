import OMAReductions.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
# Products of complementary signs and disjoint ternary functions

This proof is joint with Codex d6d80914 and Gemini 62c1c436. It uses
the finite-field line and rotation construction from the prime-power
case, with two changes. We construct a signed coordinate vector on the
first plane and prove invariance under negation on the second plane.

For p = 3 modulo 8, write the directions as powers of a generator.
Take signed constants on two adjacent classes modulo four and a radial
odd function on the same pair of classes. Their half-sum has only one
nonzero coordinate and the sum over the plane is (p,0,0,0). The four
autocorrelations add to a constant away from zero by rotation. The
total sum forces this constant to vanish. Small explicit designs give
the same input for p = 5,7.

For q = 1 modulo 4 the complementary signs are even. We include
explicit small quadruples for q = 3 and q = 7. The latter uses the
symmetric supplementary difference sets in Section 5.5 of Đoković,
https://files.ele-math.com/articles/oam-03-33.pdf.

Multiply the two quadruples as quaternions. Pairing each summand
with the reflected summand on the second factor allows us to use the
polarized four-square identity. This proves complementarity on the
product group. A signed Goethals–Seidel array gives constant row sum.
-/

namespace HadProduct

/-! A Goethals–Seidel array with constant row sums.
The inputs have the same sum and complementary periodic autocorrelations.
Negating the fourth input and the third block row gives row sum twice
the common sum. The three types of rows encode translations and reflections. -/
namespace GS
open OMA.S_arxiv_2203_16439
variable {W : Type} [AddCommGroup W]

private def tr (A : W → ℤ) (x y : W) := A (y - x)
private def rev (A : W → ℤ) (x y : W) := A (-y - x)
private def sym (A : W → ℤ) (x y : W) := A (y + x)

private def block (A B C D : W → ℤ) (x : W) : Fin 4 → Fin 4 → W → ℤ
  | 0, 0 => tr A x
  | 0, 1 => rev B x
  | 0, 2 => rev C x
  | 0, 3 => -rev D x
  | 1, 0 => -rev B x
  | 1, 1 => tr A x
  | 1, 2 => sym D x
  | 1, 3 => sym C x
  | 2, 0 => rev C x
  | 2, 1 => sym D x
  | 2, 2 => -tr A x
  | 2, 3 => sym B x
  | 3, 0 => rev D x
  | 3, 1 => -sym C x
  | 3, 2 => sym B x
  | 3, 3 => tr A x

variable [Fintype W]

def corr (A B : W → ℤ) (s : W) := ∑ x, A x * B (x+s)
private def dot (f g : W → ℤ) := ∑ y, f y * g y

omit [AddCommGroup W] in
private lemma neg_left (f g : W → ℤ) : dot (-f) g = -dot f g := by
  simp [dot, Finset.sum_neg_distrib]
omit [AddCommGroup W] in
private lemma neg_right (f g : W → ℤ) : dot f (-g) = -dot f g := by
  simp [dot, Finset.sum_neg_distrib]

private lemma tr_tr (A : W → ℤ) (x z : W) :
    dot (tr A x) (tr A z) = corr A A (x-z) := by
  unfold dot tr corr
  refine Fintype.sum_equiv (Equiv.subRight x) _ _ (fun y => ?_)
  rw [Equiv.subRight_apply, show y - x + (x-z) = y - z by abel]

private lemma sym_sym (A : W → ℤ) (x z : W) :
    dot (sym A x) (sym A z) = corr A A (x-z) := by
  unfold dot sym corr
  refine Fintype.sum_equiv (Equiv.addRight z) _ _ (fun y => ?_)
  rw [show ∀ a : W, Equiv.addRight a y = y + a from fun _ => rfl, show y + z + (x-z) = y + x by abel, mul_comm]

private lemma tr_rev (A B : W → ℤ) (x z : W) :
    dot (tr A x) (rev B z) = dot (rev B x) (tr A z) := by
  unfold dot tr rev
  refine Fintype.sum_equiv (Equiv.addRight (z-x)) _ _ (fun y => ?_)
  rw [show ∀ a : W, Equiv.addRight a y = y + a from fun _ => rfl, show y + (z-x) - z = y - x by abel,
      show -(y + (z-x)) - x = -y - z by abel, mul_comm]

private lemma tr_sym (A B : W → ℤ) (x z : W) :
    dot (tr A x) (sym B z) = dot (sym B x) (tr A z) := by
  unfold dot tr sym
  refine Fintype.sum_equiv (Equiv.addRight (z-x)) _ _ (fun y => ?_)
  rw [show ∀ a : W, Equiv.addRight a y = y + a from fun _ => rfl, show y + (z-x) - z = y - x by abel,
      show y + (z-x) + x = y + z by abel, mul_comm]

private lemma rev_rev (A B : W → ℤ) (x z : W) :
    dot (rev A x) (rev B z) = dot (sym B x) (sym A z) := by
  unfold dot rev sym
  refine Fintype.sum_equiv ((Equiv.neg W).trans (Equiv.subRight (x+z))) _ _ (fun y => ?_)
  simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.subRight_apply]
  rw [show -y - (x+z) + x = -y - z by abel,
      show -y - (x+z) + z = -y - x by abel, mul_comm]

private lemma rev_sym (A B : W → ℤ) (x z : W) :
    dot (rev A x) (sym B z) = dot (rev B x) (sym A z) := by
  unfold dot rev sym
  refine Fintype.sum_equiv ((Equiv.neg W).trans (Equiv.subRight (x+z))) _ _ (fun y => ?_)
  simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.subRight_apply]
  rw [show -(-y - (x+z)) - x = y + z by abel,
      show -y - (x+z) + z = -y - x by abel, mul_comm]

private lemma sym_rev (A B : W → ℤ) (x z : W) :
    dot (sym A x) (rev B z) = dot (sym B x) (rev A z) := by
  have swap (f g : W → ℤ) : dot f g = dot g f := by simp [dot, mul_comm]
  rw [swap, rev_sym, swap]

private lemma weight (A : W → ℤ) (x : W) :
    (∑ y, tr A x y) = ∑ y, A y :=
  Fintype.sum_equiv (Equiv.subRight x) _ _ (fun _ => rfl)
private lemma weight_rev (A : W → ℤ) (x : W) :
    (∑ y, rev A x y) = ∑ y, A y :=
  Fintype.sum_equiv ((Equiv.neg W).trans (Equiv.subRight x)) _ _ (fun _ => rfl)
private lemma weight_sym (A : W → ℤ) (x : W) :
    (∑ y, sym A x y) = ∑ y, A y :=
  Fintype.sum_equiv (Equiv.addRight x) _ _ (fun _ => rfl)

set_option maxHeartbeats 1200000 in
theorem regular {W : Type} [AddCommGroup W] [Fintype W] [DecidableEq W]
    (m : ℕ) (hcard : Fintype.card W = m^2) (A B C D : W → ℤ)
    (ha : ∀ x, A x = 1 ∨ A x = -1) (hb : ∀ x, B x = 1 ∨ B x = -1)
    (hc : ∀ x, C x = 1 ∨ C x = -1) (hd : ∀ x, D x = 1 ∨ D x = -1)
    (sa : ∑ x, A x = (m : ℤ)) (sb : ∑ x, B x = (m : ℤ))
    (sc : ∑ x, C x = (m : ℤ)) (sd : ∑ x, D x = (m : ℤ))
    (tot : ∀ s, corr A A s + corr B B s + corr C C s + corr D D s =
      if s = 0 then 4*(m:ℤ)^2 else 0) :
    ∃ H : Matrix (Fin ((2 * m) ^ 2)) (Fin ((2 * m) ^ 2)) ℤ,
      IsHadamardMatrix H ∧ H.mulVec (fun _ => 1) = ((2 * m : ℕ) : ℤ) • (fun _ => 1) := by
  let M := fun p q : Fin 4 × W => block A B C D p.2 p.1 q.1 q.2
  have hι : Fintype.card (Fin 4 × W) = (2 * m)^2 := by
    rw [Fintype.card_prod, Fintype.card_fin, hcard]
    ring
  refine OMA.R_arxiv_2203_16439_R1.regular_of_rows
    (Fintype.equivFinOfCardEq hι).symm M ?_ ?_ ?_
  · rintro ⟨i,x⟩ ⟨j,y⟩
    have ns (a : ℤ) (h : a = 1 ∨ a = -1) : -a = 1 ∨ -a = -1 := by omega
    fin_cases i <;> fin_cases j <;> simp only [M, block, tr, rev, sym, Pi.neg_apply,
      Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
      first | apply ha | apply hb | apply hc | apply hd | exact ns _ (ha _)
            | exact ns _ (hb _) | exact ns _ (hc _) | exact ns _ (hd _)
  · rintro ⟨i,x⟩ ⟨j,z⟩
    rw [Fintype.sum_prod_type, Fin.sum_univ_four]
    change dot (block A B C D x i 0) (block A B C D z j 0) +
      dot (block A B C D x i 1) (block A B C D z j 1) +
      dot (block A B C D x i 2) (block A B C D z j 2) +
      dot (block A B C D x i 3) (block A B C D z j 3) = _
    have ht : corr A A (x-z) + corr B B (x-z) + corr C C (x-z) + corr D D (x-z) =
        if x = z then ((2*m : ℕ) : ℤ)^2 else 0 := by
      simp only [tot, sub_eq_zero]
      push_cast
      ring_nf
    push_cast at ht
    fin_cases i <;> fin_cases j <;>
      simp [block, neg_left, neg_right, tr_tr, rev_rev, sym_sym, tr_rev, tr_sym,
        rev_sym, sym_rev] <;> rw [← ht] <;> abel
  · rintro ⟨i,x⟩
    rw [Fintype.sum_prod_type, Fin.sum_univ_four]
    fin_cases i <;>
      simp [M, block, weight, weight_rev, weight_sym, sa, sb, sc, sd,
        Finset.sum_neg_distrib] <;> ring

end GS



namespace GaloisLines

open scoped BigOperators

/-- Integer indicator of the `B`-line through the origin in direction `g ^ d.val`. -/
def L {F : Type} [Field F] [DecidableEq F] (p : ℕ) (g : Fˣ) (d : Fin (p + 1)) (x : F) : ℤ :=
  if x = 0 ∨ x ^ (p - 1) = ((g : F) ^ d.val) ^ (p - 1) then 1 else 0

theorem line_indicators {B F : Type} [Field B] [Fintype B] [Field F] [Fintype F] [DecidableEq F]
    (p : ℕ) (bp : Fintype.card B = p) (ι : B →+* F)
    (hp : 2 < p) (hcard : Fintype.card F = p ^ 2)
    (g : Fˣ) (ord : orderOf g = p ^ 2 - 1) (gen : ∀ t : F, t ≠ 0 → ∃ k : ℕ, (g : F) ^ k = t) :
    (∀ d : Fin (p + 1), L p g d 0 = 1) ∧
    (∀ (d : Fin (p + 1)) (n : ℕ),
      L p g d ((g : F) ^ n) = if n % (p + 1) = d.val then 1 else 0) ∧
    (∀ d : Fin (p + 1), ∑ x : F, L p g d x = (p : ℤ)) ∧
    (∀ (d e : Fin (p + 1)) (s : F),
      ∑ x : F, L p g d x * L p g e (x + s) = if d = e then (p : ℤ) * L p g d s else 1) := by
  classical
  have hp_sub : p ^ 2 - 1 = (p - 1) * (p + 1) := by
    have h1 : (p - 1) * (p + 1) + 1 = p ^ 2 := by
      have : p = (p - 1) + 1 := by omega
      nlinarith
    omega
  have hB_pow : ∀ a : B, a ≠ 0 → a ^ (p - 1) = 1 := by
    intro a ha
    rw [← bp]
    exact FiniteField.pow_card_sub_one_eq_one a ha
  have hpow_eq_iff : ∀ a b : ℕ, (g : F) ^ a = (g : F) ^ b ↔ a % (p ^ 2 - 1) = b % (p ^ 2 - 1) := by
    intro a b
    have hU : (g : F) ^ a = (g : F) ^ b ↔ g ^ a = g ^ b := by
      constructor
      · intro h; apply Units.ext; simpa using h
      · intro h; simpa using congrArg (fun u : Fˣ => (u : F)) h
    rw [hU, pow_eq_pow_iff_modEq, ord, Nat.ModEq]
  have hpow_mul_iff : ∀ a b : ℕ,
      ((g : F) ^ a) ^ (p - 1) = ((g : F) ^ b) ^ (p - 1) ↔ a % (p + 1) = b % (p + 1) := by
    intro a b
    rw [← pow_mul, ← pow_mul, hpow_eq_iff, hp_sub]
    have hmul_mod : ∀ n : ℕ, n * (p - 1) % ((p - 1) * (p + 1)) = (p - 1) * (n % (p + 1)) := by
      intro n
      rw [mul_comm n (p - 1), Nat.mul_mod_mul_left]
    rw [hmul_mod a, hmul_mod b]
    constructor
    · exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p - 1)
    · intro h; rw [h]
  let rep : Fin (p + 1) → F := fun d => (g : F) ^ d.val
  have hrep_ne : ∀ d : Fin (p + 1), rep d ≠ 0 := fun d => pow_ne_zero d.val g.ne_zero
  have hrep_pow_iff : ∀ d e : Fin (p + 1),
      (rep d) ^ (p - 1) = (rep e) ^ (p - 1) ↔ d = e := by
    intro d e
    dsimp [rep]
    rw [hpow_mul_iff, Nat.mod_eq_of_lt d.isLt, Nat.mod_eq_of_lt e.isLt]
    exact ⟨Fin.ext, congrArg Fin.val⟩
  -- Part (a): `L p g d 0 = 1`.
  have hL0 : ∀ d : Fin (p + 1), L p g d 0 = 1 := fun d => by simp [L]
  -- Part (b): `L p g d ((g : F) ^ n) = if n % (p + 1) = d.val then 1 else 0`.
  have hLg : ∀ (d : Fin (p + 1)) (n : ℕ),
      L p g d ((g : F) ^ n) = if n % (p + 1) = d.val then 1 else 0 := by
    intro d n
    unfold L
    have hne : (g : F) ^ n ≠ 0 := pow_ne_zero n g.ne_zero
    simp only [hne, false_or, hpow_mul_iff, Nat.mod_eq_of_lt d.isLt]
  -- Characterize `{x : F | x = 0 ∨ x ^ (p - 1) = 1}` as `Im(ι)`.
  have hι_mem : ∀ a : B, ι a = 0 ∨ (ι a) ^ (p - 1) = 1 := by
    intro a
    by_cases ha : a = 0
    · left; simp [ha]
    · right
      rw [← map_pow, hB_pow a ha, map_one]
  have hbase_char : ∀ x : F, (x = 0 ∨ x ^ (p - 1) = 1) ↔ ∃ a : B, x = ι a := by
    let S : Finset F := Finset.univ.filter (fun x : F => x = 0 ∨ x ^ (p - 1) = 1)
    let T : Finset F := Finset.univ.image ι
    have hTS : T ⊆ S := by
      intro x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hι_mem a⟩
    have hT_card : T.card = p := by
      rw [Finset.card_image_of_injective _ ι.injective, Finset.card_univ, bp]
    have hS_card : S.card ≤ p := by
      let U : Finset F := insert (0 : F)
        ((Finset.range (p - 1)).image (fun j => (g : F) ^ (j * (p + 1))))
      have hSU : S ⊆ U := by
        intro x hx
        rcases (Finset.mem_filter.mp hx).2 with rfl | hpow1
        · exact Finset.mem_insert_self 0 _
        · have hx0 : x ≠ 0 := by
            intro h0
            rw [h0, zero_pow (by omega : p - 1 ≠ 0)] at hpow1
            exact zero_ne_one hpow1
          obtain ⟨k, hkx⟩ := gen x hx0
          have h1 : ((g : F) ^ k) ^ (p - 1) = ((g : F) ^ 0) ^ (p - 1) := by
            rw [hkx, hpow1, pow_zero, one_pow]
          rw [hpow_mul_iff, Nat.zero_mod] at h1
          have hpos : 0 < p ^ 2 - 1 := by
            have : 9 ≤ p ^ 2 := by nlinarith
            omega
          have hkm : k % (p ^ 2 - 1) < p ^ 2 - 1 := Nat.mod_lt k hpos
          have hk_eq_mod : (g : F) ^ (k % (p ^ 2 - 1)) = x := by
            rw [← hkx, hpow_eq_iff, Nat.mod_mod]
          have hdvd_mod : (p + 1) ∣ (k % (p ^ 2 - 1)) := by
            have hmod1 : (k % (p ^ 2 - 1)) % (p + 1) = 0 := by
              rw [hp_sub, Nat.mod_mul_left_mod, h1]
            exact Nat.dvd_of_mod_eq_zero hmod1
          rcases hdvd_mod with ⟨j, hj⟩
          have hj_lt : j < p - 1 := by
            have : (p + 1) * j < (p - 1) * (p + 1) := by omega
            nlinarith
          refine Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj_lt, ?_⟩)
          rw [mul_comm j (p + 1), ← hj, hk_eq_mod]
      have hU_card : U.card ≤ p := by
        calc U.card ≤ ((Finset.range (p - 1)).image (fun j => (g : F) ^ (j * (p + 1)))).card + 1 :=
              Finset.card_insert_le _ _
          _ ≤ (Finset.range (p - 1)).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
          _ = (p - 1) + 1 := by rw [Finset.card_range]
          _ = p := by omega
      exact le_trans (Finset.card_le_card hSU) hU_card
    have hTS_eq : T = S := Finset.eq_of_subset_of_card_le hTS (by omega)
    intro x
    constructor
    · intro hx
      have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
      rw [← hTS_eq] at hxS
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hxS
      exact ⟨a, ha.symm⟩
    · rintro ⟨a, rfl⟩
      exact hι_mem a
  -- Line membership predicate and `B`-parametrization.
  let onLine (d : Fin (p + 1)) (x : F) : Prop := x = 0 ∨ x ^ (p - 1) = (rep d) ^ (p - 1)
  have hL_eq_ite : ∀ d x, L p g d x = if onLine d x then 1 else 0 := fun _ _ => rfl
  have hon_param : ∀ d : Fin (p + 1), ∀ x : F,
      onLine d x ↔ ∃ a : B, x = ι a * rep d := by
    intro d x
    have hrd := hrep_ne d
    have hdiv : onLine d x ↔ (x / rep d = 0 ∨ (x / rep d) ^ (p - 1) = 1) := by
      dsimp [onLine]
      rw [div_eq_zero_iff, div_pow, div_eq_one_iff_eq (pow_ne_zero _ hrd)]
      simp [hrd]
    rw [hdiv, hbase_char]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, by rw [← ha, div_mul_cancel₀ x hrd]⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, by rw [mul_div_cancel_right₀ _ hrd]⟩
  have hon_card : ∀ d : Fin (p + 1), (Finset.univ.filter (onLine d)).card = p := by
    intro d
    have hrd := hrep_ne d
    have heq : Finset.univ.filter (onLine d) =
        Finset.univ.image (fun a : B => ι a * rep d) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hon_param]
      constructor
      · rintro ⟨a, rfl⟩; exact ⟨a, rfl⟩
      · rintro ⟨a, rfl⟩; exact ⟨a, rfl⟩
    rw [heq, Finset.card_image_of_injective]
    · rw [Finset.card_univ, bp]
    · intro a b hab
      exact ι.injective (mul_right_cancel₀ hrd hab)
  -- Part (c): `∑ x, L p g d x = (p : ℤ)`.
  have hL_sum : ∀ d : Fin (p + 1), ∑ x : F, L p g d x = (p : ℤ) := by
    intro d
    simp_rw [hL_eq_ite]
    rw [Finset.sum_boole]
    exact_mod_cast hon_card d
  -- Part (d): `∑ x, L p g d x * L p g e (x + s) = if d = e then (p : ℤ) * L p g d s else 1`.
  have hL_corr : ∀ (d e : Fin (p + 1)) (s : F),
      ∑ x : F, L p g d x * L p g e (x + s) = if d = e then (p : ℤ) * L p g d s else 1 := by
    intro d e s
    have hprod : ∀ x : F, L p g d x * L p g e (x + s) =
        if onLine d x ∧ onLine e (x + s) then 1 else 0 := by
      intro x
      simp only [hL_eq_ite]
      split_ifs <;> simp_all
    simp_rw [hprod]
    rw [Finset.sum_boole]
    by_cases hde : d = e
    · subst hde
      rw [if_pos rfl, hL_eq_ite]
      by_cases hs : onLine d s
      · rw [if_pos hs, mul_one]
        have heq_f : Finset.univ.filter (fun x : F => onLine d x ∧ onLine d (x + s)) =
            Finset.univ.filter (onLine d) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
          intro hx
          obtain ⟨a, rfl⟩ := (hon_param d x).mp hx
          obtain ⟨b, rfl⟩ := (hon_param d s).mp hs
          exact (hon_param d _).mpr ⟨a + b, by rw [map_add, add_mul]⟩
        rw [heq_f, hon_card d]
      · rw [if_neg hs, mul_zero]
        have hemp : Finset.univ.filter (fun x : F => onLine d x ∧ onLine d (x + s)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro x _ ⟨hx, hxs⟩
          apply hs
          obtain ⟨a, ha⟩ := (hon_param d x).mp hx
          obtain ⟨b, hb⟩ := (hon_param d (x + s)).mp hxs
          refine (hon_param d s).mpr ⟨b - a, ?_⟩
          rw [map_sub, sub_mul]
          linear_combination hb - ha
        rw [hemp]
        simp
    · rw [if_neg hde]
      let φ : B × B → F := fun ab => ι ab.2 * rep e - ι ab.1 * rep d
      have hφ_inj : Function.Injective φ := by
        rintro ⟨a1, b1⟩ ⟨a2, b2⟩ h
        change ι b1 * rep e - ι a1 * rep d = ι b2 * rep e - ι a2 * rep d at h
        have hlin : ι (b1 - b2) * rep e = ι (a1 - a2) * rep d := by
          rw [map_sub, map_sub]
          linear_combination h
        have ha : a1 = a2 := by
          by_contra hne
          have hsub_ne : a1 - a2 ≠ 0 := sub_ne_zero.mpr hne
          have hb_ne : b1 - b2 ≠ 0 := by
            intro hb0
            rw [hb0, map_zero, zero_mul] at hlin
            rcases mul_eq_zero.mp hlin.symm with h1 | h2
            · exact hsub_ne (ι.injective (h1.trans (map_zero ι).symm))
            · exact hrep_ne d h2
          have hpow := congrArg (fun z : F => z ^ (p - 1)) hlin
          rw [mul_pow, mul_pow, ← map_pow, ← map_pow,
            hB_pow _ hb_ne, hB_pow _ hsub_ne,
            map_one, one_mul, one_mul] at hpow
          exact hde ((hrep_pow_iff d e).mp hpow.symm)
        subst ha
        have hb0 : ι (b1 - b2) * rep e = 0 := by simpa using hlin
        have hb1 : ι (b1 - b2) = 0 := (mul_eq_zero.mp hb0).resolve_right (hrep_ne e)
        have hb : b1 = b2 := sub_eq_zero.mp (ι.injective (hb1.trans (map_zero ι).symm))
        exact Prod.ext rfl hb
      have hφ_card : Fintype.card (B × B) = Fintype.card F := by
        rw [Fintype.card_prod, bp, hcard, sq]
      have hφ_bij : Function.Bijective φ :=
        (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hφ_card⟩
      obtain ⟨⟨a, b⟩, hab⟩ := hφ_bij.2 s
      change ι b * rep e - ι a * rep d = s at hab
      have hsing : Finset.univ.filter (fun x : F => onLine d x ∧ onLine e (x + s)) =
          {ι a * rep d} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hxd, hxe⟩
          obtain ⟨a', ha'⟩ := (hon_param d x).mp hxd
          obtain ⟨b', hb'⟩ := (hon_param e (x + s)).mp hxe
          have heq_φ : φ (a', b') = φ (a, b) := by
            change ι b' * rep e - ι a' * rep d = ι b * rep e - ι a * rep d
            linear_combination -hb' + ha' - hab
          have ha_eq : a' = a := congrArg Prod.fst (hφ_inj heq_φ)
          rw [ha', ha_eq]
        · rintro rfl
          exact ⟨(hon_param d _).mpr ⟨a, rfl⟩,
            (hon_param e _).mpr ⟨b, by linear_combination -hab⟩⟩
      rw [hsing]
      simp
  exact ⟨hL0, hLg, hL_sum, hL_corr⟩

end GaloisLines

namespace QuarticGS
open Finset
variable {F : Type} [Field F] [Fintype F]

def ac (f : F → ℤ) (s : F) : ℤ := ∑ x, f x * f (x+s)

def four (g : F) (A : F → ℤ) (s : F) : ℤ :=
  ac A s + ac A (g*s) + ac A (g*(g*s)) + ac A (g*(g*(g*s)))

lemma ac_total (A : F → ℤ) : (∑ s, ac A s) = (∑ x, A x)^2 := by
  unfold ac
  rw [sum_comm]
  have shift (x : F) : ∑ s, A (x+s) = ∑ x, A x := Equiv.sum_comp (Equiv.addLeft x) A
  simp_rw [← mul_sum, shift]
  rw [← sum_mul, sq]

lemma ac_origin (A : F → ℤ) (h : ∀ x, A x = 1 ∨ A x = -1) :
    ac A 0 = Fintype.card F := by
  have ha (x : F) : A x * A x = 1 := by rcases h x with e|e <;> simp [e]
  simp [ac, ha]

lemma ac_split (E O : F → ℤ) (he : ∀ x, E (-x) = E x) (ho : ∀ x, O (-x) = -O x)
    (s : F) : ac (fun x => E x + O x) s = ac E s + ac O s := by
  let e := (Equiv.neg F).trans (Equiv.subRight s)
  have hc : ∑ x, E x * O (x+s) = -∑ x, O x * E (x+s) := by
    rw [← Equiv.sum_comp e (fun x => E x * O (x+s)), ← sum_neg_distrib]
    apply sum_congr rfl
    intro x _
    change E (-x-s) * O (-x-s+s) = _
    rw [sub_add_cancel, show -x-s = -(x+s) by ring, he, ho]
    ring
  simp only [ac, add_mul, mul_add, sum_add_distrib, hc]
  ring

lemma ac_scale (g : F) (hg : g ≠ 0) (A : F → ℤ) (s : F) :
    ac (fun x => A (g*x)) s = ac A (g*s) := by
  unfold ac
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ g hg) (fun x => A x * A (x+g*s))]
  simp [mul_add]

lemma zero_of_odd (O : F → ℤ) (ho : ∀ x, O (-x) = -O x) : ∑ x, O x = 0 := by
  have h := Equiv.sum_comp (Equiv.neg F) O
  simp only [Equiv.neg_apply, ho, sum_neg_distrib] at h
  omega

lemma scale_total (g : F) (hg : g ≠ 0) (A : F → ℤ) :
    ∑ x, A (g*x) = ∑ x, A x := Equiv.sum_comp (Equiv.mulLeft₀ g hg) A

lemma four_shift (g : F) (A : F → ℤ) (st : ∀ s, ac A (g^4*s) = ac A s)
    (s : F) : four g A (g*s) = four g A s := by
  unfold four
  rw [show g*(g*(g*(g*s))) = g^4*s by ring, st]
  ring

lemma mass [DecidableEq F] (p : ℕ) (g : F)
    (gen : ∀ t : F, t ≠ 0 → ∃ k : ℕ, g^k = t) (T : F → ℤ)
    (first : T 0 = 4*(p:ℤ)^2) (total : ∑ x, T x = 4*(p:ℤ)^2)
    (shift : ∀ x, T (g*x) = T x) (s : F) :
    T s = if s=0 then 4*(p:ℤ)^2 else 0 := by
  have hpow (k : ℕ) : T (g^k) = T 1 := by
    induction k with
    | zero => rw [pow_zero]
    | succ k ih => rw [pow_succ', shift, ih]
  have hx (x : F) : T x =
      (if x=0 then 4*(p:ℤ)^2 - T 1 else 0) + T 1 := by
    by_cases h : x=0
    · simp [h,first]
    · simp only [if_neg h, zero_add]
      obtain ⟨k,rfl⟩ := gen x h
      exact hpow k
  rw [sum_congr rfl (fun x _ => hx x)] at total
  simp [sum_add_distrib] at total
  have cp : (1:ℤ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have hz : ((Fintype.card F:ℤ)-1)*T 1 = 0 := by linarith
  have hv := (mul_eq_zero.mp hz).resolve_left (by omega)
  simpa [hv] using hx s

lemma four_result [DecidableEq F] (p : ℕ) (pc : Fintype.card F = p^2)
    (g : F) (hg : g ≠ 0) (gen : ∀ t : F, t ≠ 0 → ∃ k : ℕ, g^k = t)
    (A : F → ℤ) (ha : ∀ x, A x = 1 ∨ A x = -1)
    (hs : ∑ x, A x = p) (st : ∀ s, ac A (g^4*s) = ac A s)
    (s : F) : four g A s = if s=0 then 4*(p:ℤ)^2 else 0 := by
  have first : four g A 0 = 4*(p:ℤ)^2 := by
    simp [four,ac_origin A ha,pc]
    ring
  have total : ∑ x, four g A x = 4*(p:ℤ)^2 := by
    simp only [four, sum_add_distrib]
    rw [scale_total g hg (fun x => ac A (g*(g*x))),
      scale_total g hg (fun x => ac A (g*x))]
    simp only [scale_total g hg (ac A), ac_total, hs]
    ring
  exact mass p g gen _ first total (four_shift g A st) s

lemma generator [DecidableEq F] (g : Fˣ) (hg : ∀ x, x ∈ Submonoid.powers g) :
    (∀ t : F, t ≠ 0 → ∃ k : ℕ, (g:F)^k = t) ∧ orderOf g = Fintype.card F - 1 := by
  constructor
  · intro t h
    obtain ⟨k,hk⟩ := hg (Units.mk0 t h)
    change g ^ k = Units.mk0 t h at hk
    exact ⟨k,by rw [← Units.val_pow_eq_pow_val, hk]; rfl⟩
  · rw [orderOf_eq_card_of_forall_mem_powers hg, Nat.card_eq_fintype_card,
      Fintype.card_units]

lemma nt (p : ℕ) (hp : p % 8 = 3) : (p^2-1)/2 % 8 = 4 ∧
    8 ∣ p^2-1 ∧ p+1 = 4 * (2*(p/8)+1) := by
  have h : p = 8*(p/8)+3 := by omega
  have h' : p^2 = 16*(4*(p/8)^2+3*(p/8))+9 := by
    calc
      p^2 = (8*(p/8)+3)^2 := congrArg (fun x : ℕ => x^2) h
      _ = _ := by ring
  omega

omit [Fintype F] in
lemma minus_pow (p : ℕ) (hp : p % 8 = 3) (g : Fˣ) (ord : orderOf g = p^2-1) :
    (g:F)^((p^2-1)/2) = -1 := by
  have h := nt p hp
  have pp : 9 ≤ p^2 := by nlinarith [show 3 ≤ p by omega]
  have sq1 : ((g:F)^((p^2-1)/2))^2 = 1 := by
    rw [← pow_mul, show (p^2-1)/2 * 2 = orderOf g by omega,
      ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one]
    rfl
  rcases sq_eq_one_iff.mp sq1 with h1|h1
  · have u : g ^ ((p^2-1)/2) = 1 := by
      apply Units.ext
      simpa using h1
    have := Nat.le_of_dvd (show 0 < (p^2-1)/2 by omega) (orderOf_dvd_of_pow_eq_one u)
    omega
  · exact h1

omit [Fintype F] in
lemma log_exists (p : ℕ) (hp : p % 8 = 3) (g : Fˣ) (ord : orderOf g = p^2-1)
    (gen : ∀ t : F, t ≠ 0 → ∃ k : ℕ, (g:F)^k = t) :
    ∃ log : F → ℕ, (∀ t, t ≠ 0 → (g:F)^(log t) = t) ∧
      (∀ a : ℕ, log ((g:F)^a) % 8 = a % 8) := by
  classical
  let L : F → ℕ := fun x => if h : x ≠ 0 then (gen x h).choose else 0
  have h (x : F) (hx : x ≠ 0) : (g:F)^(L x) = x := by
    simpa [L, hx] using (gen x hx).choose_spec
  refine ⟨L,h,fun a => ?_⟩
  have e : g ^ L ((g:F)^a) = g^a := by
    apply Units.ext
    simpa using h ((g:F)^a) (pow_ne_zero _ g.ne_zero)
  have he := (pow_eq_pow_iff_modEq.mp e)
  rw [ord] at he
  exact he.of_dvd (nt p hp).2.1

def lines (c : ℕ → ℤ) (p : ℕ) (L : Fin (p+1) → F → ℤ) (x : F) : ℤ :=
  ∑ d, c d.val * L d x

omit [Fintype F] in
lemma on_pow (p : ℕ) (g : Fˣ) (L : Fin (p+1) → F → ℤ)
    (hl : ∀ (d : Fin (p+1)) (n : ℕ), L d ((g:F)^n) = if n%(p+1)=d.val then 1 else 0)
    (w : Fin (p+1) → ℤ) (n : ℕ) :
    (∑ d, w d * L d ((g:F)^n)) = w ⟨n%(p+1),Nat.mod_lt n (by omega)⟩ := by
  let a : Fin (p+1) := ⟨n%(p+1),Nat.mod_lt n (by omega)⟩
  rw [sum_eq_single a]
  · simp [hl,a]
  · intro d _ hd
    have hh : n%(p+1) ≠ d.val := fun h => hd (Fin.ext h.symm)
    simp [hl,hh]
  · simp

lemma lines_ac (c : ℕ → ℤ) (p : ℕ) (L : Fin (p+1) → F → ℤ)
    (hac : ∀ d e s, (∑ x, L d x * L e (x+s)) = if d=e then (p:ℤ)*L d s else 1)
    (s : F) :
    ac (lines c p L) s =
      (p:ℤ)*(∑ d, c d.val ^ 2 * L d s) +
        ∑ d : Fin (p+1), ∑ e : Fin (p+1), if d=e then (0:ℤ) else c d.val * c e.val := by
  simp only [ac, lines, sum_mul, mul_sum]
  rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  have h (e : Fin (p+1)) :
      (∑ x, c e.val * L e x * (c d.val * L d (x+s))) =
        (if e=d then (p:ℤ) * (c d.val ^ 2 * L d s) else 0) +
        (if d=e then 0 else c d.val * c e.val) := by
    calc
      _ = c d.val * c e.val * ∑ x, L e x * L d (x+s) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro x _
        ring
      _ = _ := by
        rw [hac]
        by_cases he : d=e
        · subst e
          simp
          ring
        · simp [he, Ne.symm he]
  rw [sum_congr rfl (fun e _ => h e), sum_add_distrib]
  simp

lemma mod4 (p : ℕ) (hp : p%8=3) (n : ℕ) : n%(p+1)%4 = n%4 := by
  exact Nat.mod_mod_of_dvd n (by omega)

lemma modneg (p : ℕ) (hp : p%8=3) (n : ℕ) :
    ((p^2-1)/2+n)%(p+1) = n%(p+1) := by
  have hh : (p^2-1)/2 = (p+1)*(p/2) := by
    have hc : p/2 * 2 + 1 = p := by omega
    have hd : (p+1)*(p/2)*2+1=p^2 := by
      nlinarith [congrArg (fun t => (p+1)*t) hc]
    omega
  rw [hh,Nat.mul_add_mod]

end QuarticGS

namespace QuarticGS

theorem fields_for_square (q : ℕ) (hq : IsPrimePow q) :
    ∃ (B F : Type) (_ : Field B) (_ : Fintype B) (_ : Field F) (_ : Fintype F)
        (_ : B →+* F), Fintype.card B = q ∧ Fintype.card F = q^2 := by
  obtain ⟨p,n,hp,hn,rfl⟩ := (isPrimePow_nat_iff q).mp hq
  let _ : Fact p.Prime := ⟨hp⟩
  let B := GaloisField p n
  let _ : Fintype B := Fintype.ofFinite B
  let F := FiniteField.Extension B p 2
  let _ : Fintype F := Fintype.ofFinite F
  have hc : Nat.card B = p^n := GaloisField.card p n (by omega)
  exact ⟨B,F,inferInstance,inferInstance,inferInstance,inferInstance,
    algebraMap B F, Fintype.card_eq_nat_card.trans hc,
    Fintype.card_eq_nat_card.trans ((FiniteField.natCard_extension B p 2).trans
      (congrArg (fun x : ℕ => x^2) hc))⟩

end QuarticGS

namespace QuarticGS
namespace Ternary
open Finset
variable {F : Type} [Field F] [Fintype F]

/-- At each direction the constant contribution uses two adjacent
coordinates. The sign of both is reversed every fourth direction. -/
def c (i : Fin 4) (d : ℕ) : ℤ :=
  (if d%8 < 4 then 1 else -1) *
  (if (d+i.val)%4 = 0 then 1 else
   if (d+i.val)%4 = 1 then (if i=0 then 1 else -1) else 0)

def o (n : ℕ) : ℤ :=
  if n%8 < 2 then 1 else if n%8 = 4 ∨ n%8 = 5 then -1 else 0

def UnitRow (a b c d : ℤ) : Prop :=
  a*a + b*b + c*c + d*d = 1

def target (i : Fin 4) : ℤ := if i=0 then 2 else 0

lemma periodic (i : Fin 4) (a b : ℕ) (h : a%8 = b%8) : c i a = c i b := by
  have hh : (a+i.val)%4 = (b+i.val)%4 := by omega
  unfold c
  rw [h,hh]

lemma sum_c (p : ℕ) (hp : p%8=3) (i : Fin 4) :
    (∑ d : Fin (p+1), c i d.val) = target i := by
  have ht : ∀ i : Fin 4, (∑ d ∈ range 4, c i d) = target i := by decide
  have hz : ∀ i : Fin 4, (∑ d ∈ range 8, c i d) = 0 := by decide
  have hh (k : ℕ) : (∑ d ∈ range (8*k+4), c i d) = target i := by
    induction k with
    | zero => exact ht i
    | succ k ih =>
      rw [show 8*(k+1)+4 = 8+ (8*k+4) by ring, sum_range_add, hz i,zero_add]
      simp_rw [show ∀ d, c i (8+d) = c i d from fun d => periodic i _ _ (by omega)]
      exact ih
  rw [Fin.sum_univ_eq_sum_range (c i),show p+1 = 8*(p/8)+4 by omega,hh]

lemma weight (n : ℕ) : c 0 n ^ 2 + c 1 n ^ 2 + c 2 n ^ 2 + c 3 n ^ 2 = 2 := by
  have h : ∀ d : Fin 8, c 0 d.val ^ 2 + c 1 d.val ^ 2 + c 2 d.val ^ 2 + c 3 d.val ^ 2 = 2 := by
    decide
  have hc : ∀ i, c i n = c i (n%8) := fun i => periodic i _ _ (by omega)
  rw [hc 0,hc 1,hc 2,hc 3]
  exact h ⟨n%8,by omega⟩

lemma shift_o (a b : ℕ) (h : a%8=(b+4)%8) : o a = -o b := by
  unfold o
  split_ifs <;> omega

lemma build_odd (p : ℕ) (hp : p%8=3) (g : Fˣ) (ord : orderOf g = p^2-1)
    (gen : ∀ t : F, t ≠ 0 → ∃ k : ℕ, (g:F)^k = t) :
    ∃ O : F → ℤ, O 0 = 0 ∧ (∀ n : ℕ, O ((g:F)^n) = o n) ∧
      (∀ x, O (-x) = -O x) ∧ ∀ s, ac O ((g:F)^4*s) = ac O s := by
  classical
  obtain ⟨log,_,hl⟩ := log_exists p hp g ord gen
  let O : F → ℤ := fun x => if x = 0 then 0 else o (log x)
  have z : O 0 = 0 := by simp [O]
  have h (n : ℕ) : O ((g:F)^n) = o n := by
    rw [show O ((g:F)^n) = o (log ((g:F)^n)) by simp [O,pow_ne_zero n g.ne_zero]]
    have := hl n
    unfold o
    split_ifs <;> omega
  have h4 (x : F) : O ((g:F)^4*x) = -O x := by
    by_cases h0 : x=0
    · simp [h0,z]
    obtain ⟨n,rfl⟩ := gen x h0
    rw [← pow_add,h,h]
    exact shift_o _ _ (by omega)
  refine ⟨O,z,h,?_,?_⟩
  · intro x
    by_cases hx : x=0
    · simp [hx,z]
    obtain ⟨n,rfl⟩ := gen x hx
    rw [← neg_one_mul, ← minus_pow p hp g ord, ← pow_add, h, h]
    exact shift_o _ _ (by have := (nt p hp).1; omega)
  · intro s
    rw [← ac_scale _ (pow_ne_zero 4 g.ne_zero)]
    simp [ac, h4]


private lemma digits (d n : ℕ) (h : d%4 = n%4) :
    let a := fun i : Fin 4 => c i d + o (n+i.val)
    (∀ i, a i = -2 ∨ a i = 0 ∨ a i = 2) ∧
      UnitRow (a 0 / 2) (a 1 / 2) (a 2 / 2) (a 3 / 2) := by
  have H : ∀ d n : Fin 8, d.val%4 = n.val%4 →
      let a := fun i : Fin 4 => c i d.val + o (n.val+i.val)
      (∀ i, a i = -2 ∨ a i = 0 ∨ a i = 2) ∧
        (a 0 / 2)*(a 0 / 2) + (a 1 / 2)*(a 1 / 2) +
        (a 2 / 2)*(a 2 / 2) + (a 3 / 2)*(a 3 / 2) = 1 := by decide +kernel
  have hc : ∀ i, c i (d%8) = c i d := fun i => periodic i _ _ (by omega)
  have ho : ∀ i, o (n%8+i) = o (n+i) := by
    intro i
    unfold o
    rw [show (n%8+i)%8 = (n+i)%8 by omega]
  have A := H ⟨d%8,by omega⟩ ⟨n%8,by omega⟩ (by dsimp; omega)
  dsimp only at A
  simp only [hc,ho] at A
  exact A

lemma build_even (p : ℕ) (hp : p%8=3) (g : Fˣ) (ord : orderOf g = p^2-1)
    (gen : ∀ t : F, t ≠ 0 → ∃ k : ℕ, (g:F)^k = t)
    (L : Fin (p+1) → F → ℤ)
    (h0 : ∀ d, L d 0 = 1)
    (hl : ∀ (d : Fin (p+1)) (n : ℕ), L d ((g:F)^n) = if n%(p+1)=d.val then 1 else 0)
    (hs : ∀ d, ∑ x, L d x = (p:ℤ))
    (hac : ∀ d e s, (∑ x, L d x * L e (x+s)) = if d=e then (p:ℤ)*L d s else 1) :
    ∃ E : Fin 4 → F → ℤ, (∀ i, E i 0 = target i) ∧
      (∀ i (n : ℕ), E i ((g:F)^n) = c i (n%(p+1))) ∧
      (∀ i x, E i (-x) = E i x) ∧ (∀ i, ∑ x, E i x = target i * p) ∧
      ∀ s, (∑ i, ac (E i) ((g:F)*s)) = ∑ i, ac (E i) s := by
  let E := fun i => lines (c i) p L
  have he (i : Fin 4) (n : ℕ) : E i ((g:F)^n) = c i (n%(p+1)) :=
    on_pow p g L hl (fun d => c i d.val) n
  refine ⟨E, fun i => ?_,he,?_,?_,?_⟩
  · simp [E,lines,h0,sum_c p hp]
  · intro i x
    by_cases hx : x=0
    · simp [hx]
    obtain ⟨n,rfl⟩ := gen x hx
    rw [← neg_one_mul, ← minus_pow p hp g ord, ← pow_add, he, he, modneg p hp]
  · intro i
    unfold E lines
    rw [sum_comm]
    simp_rw [← mul_sum, hs]
    rw [← sum_mul, sum_c p hp]
  · intro s
    by_cases hx : s=0
    · simp [hx]
    obtain ⟨n,rfl⟩ := gen s hx
    let tail := fun i => ∑ d : Fin (p+1), ∑ e : Fin (p+1),
      if d=e then (0:ℤ) else c i d.val * c i e.val
    have H (a : ℕ) : (∑ i, ac (E i) ((g:F)^a)) = p * (2:ℤ) + ∑ i, tail i := by
      have h (i : Fin 4) : ac (E i) ((g:F)^a) = (p:ℤ) * c i (a%(p+1))^2 + tail i := by
        rw [show E i = lines (c i) p L by rfl,lines_ac _ p L hac]
        have w : (∑ d, c i d.val ^ 2 * L d ((g:F)^a)) = c i (a%(p+1))^2 :=
          on_pow p g L hl (fun d => c i d.val ^ 2) a
        rw [w]
      simp_rw [h]
      rw [sum_add_distrib, ← mul_sum, Fin.sum_univ_four, weight]
    rw [← pow_succ',H,H]

def rot (g : F) (O : F → ℤ) (i : Fin 4) (x : F) := O (g^i.val * x)

omit [Fintype F] in
lemma rot_odd (g : F) (O : F → ℤ) (ho : ∀ x, O (-x) = -O x) (i : Fin 4) :
    ∀ x, rot g O i (-x) = -rot g O i x := by simp [rot, ho]

lemma rot_sum (g : F) (hg : g ≠ 0) (O : F → ℤ)
    (hO : ∀ s, ac O (g^4*s) = ac O s) (s : F) :
    (∑ i, ac (rot g O i) (g*s)) = ∑ i, ac (rot g O i) s := by
  have H (x : F) : (∑ i, ac (rot g O i) x) = four g O x := by
    have h (i : Fin 4) : ac (rot g O i) x = ac O (g^i.val*x) := ac_scale _ (pow_ne_zero _ hg) _ _
    simp only [h,Fin.sum_univ_four,four]
    norm_num [pow_succ, mul_assoc]
  rw [H,H,four_shift g O hO]

lemma combine [DecidableEq F] (p : ℕ) (pc : Fintype.card F = p^2)
    (g : F) (hg : g ≠ 0) (gen : ∀ t : F, t ≠ 0 → ∃ k : ℕ, g^k = t)
    (E : Fin 4 → F → ℤ) (he : ∀ i x, E i (-x) = E i x)
    (es : ∀ i, ∑ x, E i x = target i * p)
    (hst : ∀ s, (∑ i, ac (E i) (g*s)) = ∑ i, ac (E i) s)
    (O : F → ℤ) (ho : ∀ x, O (-x) = -O x) (hO : ∀ s, ac O (g^4*s) = ac O s)
    (hval : ∀ x,
      let a := fun i => E i x + rot g O i x
      (∀ i, a i = -2 ∨ a i = 0 ∨ a i = 2) ∧
      UnitRow (a 0 / 2) (a 1 / 2) (a 2 / 2) (a 3 / 2)) :
    ∃ T : Fin 4 → F → ℤ,
      (∀ x, UnitRow (T 0 x) (T 1 x) (T 2 x) (T 3 x)) ∧
      (∀ i, ∑ x, T i x = if i=0 then (p:ℤ) else 0) ∧
      (∀ s, (∑ i, ac (T i) s) = if s=0 then (p:ℤ)^2 else 0) := by
  let A := fun i x => E i x + rot g O i x
  let T := fun i x => A i x / 2
  have ht (i : Fin 4) (x : F) : A i x = 2*T i x := by
    have H : A i x = -2 ∨ A i x = 0 ∨ A i x = 2 := (hval x).1 i
    unfold T
    omega
  have hu (x : F) : UnitRow (T 0 x) (T 1 x) (T 2 x) (T 3 x) := (hval x).2
  have ha (i : Fin 4) : (∑ x, A i x) = target i * p := by
    unfold A
    rw [sum_add_distrib,es,zero_of_odd _ (rot_odd g O ho i),add_zero]
  refine ⟨T,hu,?_,?_⟩
  · intro i
    have H := ha i
    simp_rw [ht, ← mul_sum] at H
    by_cases h : i=0 <;> simp [target,h] at H ⊢ <;> omega
  let R := fun s => ∑ i, ac (A i) s
  have h0 : R 0 = 4*(p:ℤ)^2 := by
    have h (x : F) : (∑ i, A i x * A i x) = 4 := by
      have hh := hu x
      unfold UnitRow at hh
      simp only [Fin.sum_univ_four,ht]
      linear_combination 4*hh
    simp only [R,ac, add_zero]
    rw [sum_comm]
    simp [h,pc]
    ring
  have total : ∑ s, R s = 4*(p:ℤ)^2 := by
    unfold R
    rw [sum_comm]
    simp [ac_total, ha, target]
    ring
  have step (s : F) : R (g*s) = R s := by
    have split (i : Fin 4) (t : F) :
        ac (A i) t = ac (E i) t + ac (rot g O i) t :=
      ac_split _ _ (he i) (rot_odd g O ho i) t
    simp only [R,split,sum_add_distrib,hst,rot_sum g hg O hO]
  intro s
  have h4 : R s = 4 * (∑ i, ac (T i) s) := by
    unfold R ac
    rw [mul_sum]
    refine sum_congr rfl (fun i _ => ?_)
    rw [mul_sum]
    refine sum_congr rfl (fun x _ => ?_)
    rw [ht,ht]
    ring
  rw [mass p g gen R h0 total step s] at h4
  split_ifs at h4 ⊢ <;> linarith

lemma ternary [DecidableEq F] (p : ℕ) (pc : Fintype.card F = p^2) (hp : p%8=3) (g : Fˣ) (ord : orderOf g = p^2-1)
    (gen : ∀ t : F, t ≠ 0 → ∃ k : ℕ, (g:F)^k = t)
    (L : Fin (p+1) → F → ℤ)
    (h0 : ∀ d, L d 0 = 1)
    (hl : ∀ (d : Fin (p+1)) (n : ℕ), L d ((g:F)^n) = if n%(p+1)=d.val then 1 else 0)
    (hs : ∀ d, ∑ x, L d x = (p:ℤ))
    (hac : ∀ d e s, (∑ x, L d x * L e (x+s)) = if d=e then (p:ℤ)*L d s else 1) :
    ∃ T : Fin 4 → F → ℤ,
      (∀ x, UnitRow (T 0 x) (T 1 x) (T 2 x) (T 3 x)) ∧
      (∀ i, ∑ x, T i x = if i=0 then (p:ℤ) else 0) ∧
      (∀ s, (∑ i, ac (T i) s) = if s=0 then (p:ℤ)^2 else 0) := by
  obtain ⟨E,ez,epow,even,es,hE⟩ := build_even p hp g ord gen L h0 hl hs hac
  obtain ⟨O,oz,opow,odd,hO⟩ := build_odd p hp g ord gen
  refine combine p pc g g.ne_zero gen E even es hE O odd hO ?_
  intro x
  by_cases hx : x=0
  · simp [hx,ez,rot,oz,target,UnitRow]
    intro i
    by_cases h : i=0 <;> simp [h]
  obtain ⟨n,rfl⟩ := gen x hx
  have hr (i : Fin 4) : rot (g:F) O i ((g:F)^n) = o (n+i.val) := by
    unfold rot
    rw [← pow_add,opow,add_comm]
  simp only [epow,hr]
  exact digits _ _ (mod4 p hp n)

theorem obtain_T (p : ℕ) (hpp : IsPrimePow p) (hp : p%8=3) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F) (T : Fin 4 → F → ℤ),
      Fintype.card F = p^2 ∧
      (∀ x, UnitRow (T 0 x) (T 1 x) (T 2 x) (T 3 x)) ∧
      (∀ i, ∑ x, T i x = if i=0 then (p:ℤ) else 0) ∧
      (∀ s, (∑ i, ac (T i) s) = if s=0 then (p:ℤ)^2 else 0) := by
  classical
  obtain ⟨B,F,hB,tB,hF,tF,ι,bp,pc⟩ := fields_for_square p hpp
  obtain ⟨g,hg⟩ := IsCyclic.exists_monoid_generator (α := Fˣ)
  obtain ⟨gen,ord⟩ := generator g hg
  rw [pc] at ord
  obtain ⟨h0,hl,hs,hac⟩ := GaloisLines.line_indicators p bp ι (by omega) pc g ord gen
  obtain ⟨T,hu,ht,ha⟩ := ternary p pc hp g ord gen _ h0 hl hs hac
  exact ⟨F,hF,tF,inferInstance,T,pc,hu,ht,ha⟩

end Ternary
end QuarticGS

namespace QuarticGS
open Finset
variable {F : Type} [Field F] [Fintype F]
namespace Pair
def coeff (d : ℕ) : ℤ := if d % 2 = 0 then if d % 4 = 0 then 1 else -1 else 0
def aux (d : ℕ) : ℤ := if d % 2 = 0 then 0 else if d % 4 < 2 then 1 else -1

lemma sum_coeff (p : ℕ) (hp : p%4=1) : (∑ d : Fin (p+1), coeff d.val) = 1 := by
  have hh (k : ℕ) : (∑ d ∈ range (4*k+2), coeff d) = 1 := by
    induction k with
    | zero => norm_num [sum_range_succ,coeff]
    | succ k ih =>
      rw [show 4*(k+1)+2 = 4*k+2+4 by ring, sum_range_add, ih]
      have cp (d : ℕ) : coeff (4*k+2+d) = coeff (2+d) := by
        unfold coeff
        split_ifs <;> omega
      simp_rw [cp]
      norm_num [sum_range_succ,coeff]
  rw [Fin.sum_univ_eq_sum_range coeff (p+1), show p+1 = 4*(p/4)+2 by omega, hh]

lemma shift_coeff (a b : ℕ) (h : a%2=b%2) : coeff a ^ 2 = coeff b ^ 2 := by
  unfold coeff
  split_ifs <;> first | norm_num; done | omega

omit [Fintype F] in
lemma choose_aux (p : ℕ) (hp : p%4=1) (g : Fˣ) (ord : orderOf g = p^2-1)
    (gen : ∀ t : F, t ≠ 0 → ∃ k : ℕ, (g:F)^k = t) :
    ∃ O : F → ℤ, O 0 = 0 ∧ (∀ n : ℕ, O ((g:F)^n) = aux n) ∧
      ∀ x, O ((g:F)^2*x) = -O x := by
  classical
  let L : F → ℕ := fun x => if h : x ≠ 0 then (gen x h).choose else 0
  let O : F → ℤ := fun x => if x = 0 then 0 else aux (L x)
  have z : O 0 = 0 := by simp [O]
  have h (n : ℕ) : O ((g:F)^n) = aux n := by
    have gn : (g:F)^n ≠ 0 := pow_ne_zero _ g.ne_zero
    have e : g ^ L ((g:F)^n) = g^n := by
      apply Units.ext
      simpa [L,gn] using (gen ((g:F)^n) gn).choose_spec
    have hd : 4 ∣ orderOf g := by
      rw [ord]
      have hh : p^2%4=1 := by rw [sq,Nat.mul_mod,hp]
      have : 1 ≤ p^2 := by nlinarith [show 1 ≤ p by omega]
      omega
    have he : L ((g:F)^n)%4=n%4 := (pow_eq_pow_iff_modEq.mp e).of_dvd hd
    rw [show O ((g:F)^n) = aux (L ((g:F)^n)) by simp [O,gn]]
    unfold aux
    split_ifs <;> omega
  refine ⟨O,z,h,fun x => ?_⟩
  by_cases h0 : x=0
  · simp [h0,z]
  obtain ⟨n,rfl⟩ := gen x h0
  rw [← pow_add,h,h]
  unfold aux
  split_ifs <;> omega

lemma pair_result [DecidableEq F] (p : ℕ) (pc : Fintype.card F = p^2)
    (g : F) (hg : g ≠ 0) (gen : ∀ t : F, t ≠ 0 → ∃ k : ℕ, g^k = t)
    (E O : F → ℤ) (he : ∑ x, E x = p) (ho : ∀ x, O (g^2*x) = -O x)
    (hE : ∀ s, ac E (g^2*s) = ac E s)
    (evenE : ∀ x, E (-x) = E x) (evenO : ∀ x, O (-x) = O x)
    (hpm : ∀ x, (E x + O x = 1 ∨ E x + O x = -1) ∧
                  (E x - O x = 1 ∨ E x - O x = -1)) :
    ∃ A B C D : F → ℤ,
      (∀ x, A x = 1 ∨ A x = -1) ∧ (∀ x, B x = 1 ∨ B x = -1) ∧
      (∀ x, C x = 1 ∨ C x = -1) ∧ (∀ x, D x = 1 ∨ D x = -1) ∧
      (∑ x, A x = p) ∧ (∑ x, B x = p) ∧ (∑ x, C x = p) ∧ (∑ x, D x = p) ∧
      (∀ x, A (-x) = A x) ∧ (∀ x, B (-x) = B x) ∧
      (∀ x, C (-x) = C x) ∧ (∀ x, D (-x) = D x) ∧
      ∀ s, ac A s + ac B s + ac C s + ac D s = if s=0 then 4*(p:ℤ)^2 else 0 := by
  let A (x : F) := E x + O x
  let B (x : F) := E x - O x
  let C (x : F) := A (g*x)
  let D (x : F) := B (g*x)
  have so : ∑ x, O x = 0 := by
    have := scale_total _ (pow_ne_zero 2 hg) O
    simp only [ho,sum_neg_distrib] at this
    omega
  have sa : ∑ x, A x = p := by simp [A,sum_add_distrib,he,so]
  have sb : ∑ x, B x = p := by simp [B,sum_sub_distrib,he,so]
  have sc : ∑ x, C x = p := (scale_total g hg A).trans sa
  have sd : ∑ x, D x = p := (scale_total g hg B).trans sb
  have ha (x) : A x = 1 ∨ A x = -1 := (hpm x).1
  have hb (x) : B x = 1 ∨ B x = -1 := (hpm x).2
  have hc (x) : C x = 1 ∨ C x = -1 := ha (g*x)
  have hd (x) : D x = 1 ∨ D x = -1 := hb (g*x)
  have ea (x) : A (-x) = A x := by simp [A,evenE,evenO]
  have eb (x) : B (-x) = B x := by simp [B,evenE,evenO]
  have ec (x) : C (-x) = C x := by simp [C,ea]
  have ed (x) : D (-x) = D x := by simp [D,eb]
  refine ⟨A,B,C,D,ha,hb,hc,hd,sa,sb,sc,sd,ea,eb,ec,ed,fun s => ?_⟩
  let T (s : F) := ac A s + ac B s + ac C s + ac D s
  apply mass p g gen T _ _ _ s
  · simp [T, ac_origin A ha, ac_origin B hb, ac_origin C hc, ac_origin D hd,pc]
    ring
  · simp only [T,sum_add_distrib,ac_total,sa,sb,sc,sd]
    ring
  · have pair (x : F) : ac A x + ac B x = 2*ac E x + 2*ac O x := by
      simp only [ac, A, B, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro y _
      ring
    have hO (x : F) : ac O (g^2*x) = ac O x := by
      rw [← ac_scale _ (pow_ne_zero 2 hg)]
      simp [ac,ho]
    have form (x : F) : T x = (2*ac E x + 2*ac O x) + (2*ac E (g*x) + 2*ac O (g*x)) := by
      unfold T C D
      rw [ac_scale g hg A,ac_scale g hg B,add_assoc (ac A x + ac B x),pair,pair]
    intro x
    rw [form, form, ← mul_assoc, ← sq, hE, hO, add_comm]

lemma pair_from_lines [DecidableEq F] (p : ℕ) (hp : p%4=1) (pc : Fintype.card F = p^2) (g : Fˣ) (ord : orderOf g = p^2-1)
    (gen : ∀ t : F, t ≠ 0 → ∃ k : ℕ, (g:F)^k = t)
    (L : Fin (p+1) → F → ℤ)
    (h0 : ∀ d, L d 0 = 1)
    (hl : ∀ (d : Fin (p+1)) (n : ℕ), L d ((g:F)^n) = if n%(p+1)=d.val then 1 else 0)
    (hs : ∀ d, ∑ x, L d x = (p:ℤ))
    (hac : ∀ d e s, (∑ x, L d x * L e (x+s)) = if d=e then (p:ℤ)*L d s else 1) :
    ∃ A B C D : F → ℤ,
      (∀ x, A x = 1 ∨ A x = -1) ∧ (∀ x, B x = 1 ∨ B x = -1) ∧
      (∀ x, C x = 1 ∨ C x = -1) ∧ (∀ x, D x = 1 ∨ D x = -1) ∧
      (∑ x, A x = p) ∧ (∑ x, B x = p) ∧ (∑ x, C x = p) ∧ (∑ x, D x = p) ∧
      (∀ x, A (-x) = A x) ∧ (∀ x, B (-x) = B x) ∧
      (∀ x, C (-x) = C x) ∧ (∀ x, D (-x) = D x) ∧
      ∀ s, ac A s + ac B s + ac C s + ac D s = if s=0 then 4*(p:ℤ)^2 else 0 := by
  obtain ⟨O,oz,opow,ho⟩ := choose_aux p hp g ord gen
  have md (a : ℕ) : a%(p+1)%2 = a%2 := Nat.mod_mod_of_dvd a (by omega)
  obtain ⟨k,hk⟩ := gen (-1) (by simp)
  have ko : orderOf g ∣ 2*k := by
    apply orderOf_dvd_of_pow_eq_one
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, mul_comm, pow_mul,hk]
    simp
  have fac : orderOf g = 2*((p+1)*(2*(p/4))) := by
    rw [ord]
    have hh : p^2 = 2*((p+1)*(2*(p/4)))+1 := by
      have hh : p = 4*(p/4)+1 := by omega
      nlinarith [congrArg (fun t => (p+1)*t) hh]
    omega
  rw [fac] at ko
  have kd : (p+1)*(2*(p/4)) ∣ k := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) ko
  have kp : p+1 ∣ k := dvd_trans (dvd_mul_right _ _) kd
  have k4 : 4 ∣ k := by
    apply dvd_trans _ kd
    exact Nat.mul_dvd_mul (show 2 ∣ p+1 by omega) (dvd_mul_right 2 _)
  apply pair_result p pc g g.ne_zero gen (lines coeff p L) O _ ho
  · intro s
    by_cases hx : s=0
    · simp [hx]
    obtain ⟨n,rfl⟩ := gen s hx
    have hs' (a : ℕ) : (∑ d, coeff d.val ^ 2 * L d ((g:F)^a)) = coeff (a%(p+1))^2 :=
      on_pow p g L hl (fun d => coeff d.val ^ 2) a
    rw [← pow_add, lines_ac coeff p L hac, lines_ac coeff p L hac, hs', hs',
      shift_coeff ((2+n)%(p+1)) (n%(p+1)) (by rw [md,md]; omega)]
  · intro x
    by_cases hx : x=0
    · simp [hx]
    obtain ⟨n,rfl⟩ := gen x hx
    have le (a : ℕ) : lines coeff p L ((g:F)^a) = coeff (a%(p+1)) :=
      on_pow p g L hl (fun d => coeff d.val) a
    rw [← neg_one_mul,← hk,← pow_add,le,le,Nat.add_mod,Nat.mod_eq_zero_of_dvd kp,
      zero_add,Nat.mod_mod]
  · intro x
    by_cases hx : x=0
    · simp [hx]
    obtain ⟨n,rfl⟩ := gen x hx
    rw [← neg_one_mul,← hk,← pow_add,opow,opow]
    unfold aux
    split_ifs <;> omega
  · intro x
    by_cases hx : x=0
    · simp [hx,lines,h0,oz,sum_coeff p hp]
    obtain ⟨n,rfl⟩ := gen x hx
    have he : lines coeff p L ((g:F)^n) = coeff (n%(p+1)) :=
      on_pow p g L hl (fun d => coeff d.val) n
    rw [he,opow]
    have := md n
    unfold coeff aux
    split_ifs <;> omega
  · unfold lines
    rw [sum_comm]
    simp_rw [← mul_sum, hs]
    rw [← sum_mul, sum_coeff p hp, one_mul]

end Pair

end QuarticGS

namespace QLift
open Finset
open QuarticGS QuarticGS.Ternary
abbrev V := ℤ × ℤ × ℤ × ℤ

def dot (a b : V) : ℤ :=
  a.1*b.1 + a.2.1*b.2.1 + a.2.2.1*b.2.2.1 + a.2.2.2*b.2.2.2

def mul (u v : V) : V :=
  let (a,b,c,d) := u
  let (w,x,y,z) := v
  (a*w-b*x-c*y-d*z, a*x+b*w+c*z-d*y, a*y-b*z+c*w+d*x, a*z+b*y-c*x+d*w)

/- Polarizing the four-square identity lets us use evenness in just one factor. -/
set_option maxHeartbeats 850000 in
lemma polar (a b c d : V) :
    dot (mul a b) (mul c d) + dot (mul a d) (mul c b) = 2 * dot a c * dot b d := by
  simp only [dot, mul]
  ring

def signs (v : V) : Prop :=
  (v.1 = 1 ∨ v.1 = -1) ∧ (v.2.1 = 1 ∨ v.2.1 = -1) ∧
  (v.2.2.1 = 1 ∨ v.2.2.1 = -1) ∧ (v.2.2.2 = 1 ∨ v.2.2.2 = -1)

lemma pm (x : ℤ) (h : x*x ≤ 1) : x = 0 ∨ x=1 ∨ x= -1 := by
  have ha : x ≤ 1 := by nlinarith
  have hb : -1 ≤ x := by nlinarith
  omega

set_option maxHeartbeats 650000 in
lemma mul_sign {v w : V} (hv : dot v v = 1) (hw : signs w) : signs (mul v w) := by
  obtain ⟨a,b,c,d⟩ := v
  obtain ⟨x,y,z,t⟩ := w
  simp only [dot] at hv
  have one : (a = 0 ∨ a=1 ∨ a= -1) ∧ (b = 0 ∨ b=1 ∨ b= -1) ∧
      (c = 0 ∨ c=1 ∨ c= -1) ∧ (d = 0 ∨ d=1 ∨ d= -1) := by
    have := mul_self_nonneg a
    have := mul_self_nonneg b
    have := mul_self_nonneg c
    have := mul_self_nonneg d
    refine ⟨pm _ ?_,pm _ ?_,pm _ ?_,pm _ ?_⟩ <;> linarith
  simp only [signs] at hw
  obtain ⟨hx,hy,hz,ht⟩ := hw
  rcases one with ⟨rfl|rfl|rfl,rfl|rfl|rfl,rfl|rfl|rfl,rfl|rfl|rfl⟩ <;>
    norm_num at hv
  all_goals simp [signs,mul]
  all_goals omega

variable {F H : Type} [AddCommGroup F] [Fintype F] [AddCommGroup H] [Fintype H]

def total (A : F → V) (x : F) := ∑ t, dot (A t) (A (t+x))

lemma factor (A : F → V) (B : H → V) (hb : ∀ t, B (-t) = B t) (x : F) (y : H) :
    (∑ z : F × H, dot (mul (A z.1) (B z.2)) (mul (A (z.1+x)) (B (z.2+y)))) =
      total A x * total B y := by
  rw [Fintype.sum_prod_type]
  unfold total
  rw [sum_mul]
  refine sum_congr rfl (fun u _ => ?_)
  let a := A u
  let c := A (u+x)
  let f := fun t => dot (mul a (B t)) (mul c (B (t+y)))
  let g := fun t => dot (mul a (B (t+y))) (mul c (B t))
  have he : ∑ t, f t = ∑ t, g t := by
    symm
    refine Fintype.sum_equiv ((Equiv.neg H).trans (Equiv.subRight y)) _ _ (fun t => ?_)
    change _ = dot (mul a (B (-t-y))) (mul c (B (-t-y+y)))
    rw [sub_add_cancel,show -t-y = -(t+y) by abel,hb,hb]
  change (∑ t, f t) = dot a c * _
  have h : (∑ t, f t) + ∑ t, g t = 2 * dot a c * ∑ t, dot (B t) (B (t+y)) := by
    rw [← sum_add_distrib,mul_sum]
    exact sum_congr rfl (fun t _ => polar _ _ _ _)
  rw [← he] at h
  linarith

open OMA.S_arxiv_2203_16439

set_option maxHeartbeats 950000 in
theorem compose [DecidableEq F] [DecidableEq H] (p q : ℕ)
    (pc : Fintype.card F = p^2) (qc : Fintype.card H = q^2)
    (T : Fin 4 → F → ℤ)
    (hu : ∀ x, UnitRow (T 0 x) (T 1 x) (T 2 x) (T 3 x))
    (ht : ∀ i, ∑ x, T i x = if i=0 then (p:ℤ) else 0)
    (ha : ∀ s, (∑ i, GS.corr (T i) (T i) s) = if s=0 then (p:ℤ)^2 else 0)
    (A B C D : H → ℤ)
    (hA : ∀ x, A x = 1 ∨ A x = -1) (hB : ∀ x, B x = 1 ∨ B x = -1)
    (hC : ∀ x, C x = 1 ∨ C x = -1) (hD : ∀ x, D x = 1 ∨ D x = -1)
    (sA : ∑ x, A x = (q:ℤ)) (sB : ∑ x, B x = (q:ℤ))
    (sC : ∑ x, C x = (q:ℤ)) (sD : ∑ x, D x = (q:ℤ))
    (hs : ∀ s, GS.corr A A s + GS.corr B B s + GS.corr C C s + GS.corr D D s = if s=0 then 4*(q:ℤ)^2 else 0)
    (he : ∀ y, A (-y) = A y ∧ B (-y) = B y ∧ C (-y) = C y ∧ D (-y) = D y) :
    ∃ M : Matrix (Fin ((2*(p*q))^2)) (Fin ((2*(p*q))^2)) ℤ, IsHadamardMatrix M ∧
      M.mulVec (fun _ => 1) = ((2*(p*q) : ℕ) : ℤ) • (fun _ => 1) := by
  let L : F → V := fun x => (T 0 x,T 1 x,T 2 x,T 3 x)
  let R : H → V := fun y => (A y,B y,C y,D y)
  let M : F × H → V := fun z => mul (L z.1) (R z.2)
  have pmM (z : F × H) : signs (M z) :=
    mul_sign (v := L z.1) (w := R z.2) (hu z.1) ⟨hA _,hB _,hC _,hD _⟩
  refine GS.regular (W := F × H) (p*q) (by simp [Fintype.card_prod,pc,qc,mul_pow])
    (fun z => (M z).1) (fun z => (M z).2.1) (fun z => (M z).2.2.1) (fun z => (M z).2.2.2)
    (fun z => (pmM z).1) (fun z => (pmM z).2.1) (fun z => (pmM z).2.2.1)
    (fun z => (pmM z).2.2.2) ?_ ?_ ?_ ?_ ?_
  · simp [M,L,R,mul,Fintype.sum_prod_type,sum_sub_distrib,← mul_sum,← sum_mul,ht,sA,sB,sC,sD]
  · simp [M,L,R,mul,Fintype.sum_prod_type,sum_sub_distrib,sum_add_distrib,
      ← mul_sum,← sum_mul,ht,sA,sB,sC,sD]
  · simp [M,L,R,mul,Fintype.sum_prod_type,sum_sub_distrib,sum_add_distrib,
      ← mul_sum,← sum_mul,ht,sA,sB,sC,sD]
  · simp [M,L,R,mul,Fintype.sum_prod_type,sum_sub_distrib,sum_add_distrib,
      ← mul_sum,← sum_mul,ht,sA,sB,sC,sD]
  · rintro ⟨x,y⟩
    have hR (u : H) : R (-u) = R u := by
      obtain ⟨a,b,c,d⟩ := he u
      simp only [R,a,b,c,d]
    have hL : total L x = if x=0 then (p:ℤ)^2 else 0 := by
      rw [← ha, Fin.sum_univ_four]
      simp only [total,dot,L,sum_add_distrib,GS.corr]
    have hr : total R y = if y=0 then 4*(q:ℤ)^2 else 0 := by
      rw [← hs]
      simp only [total,dot,R,sum_add_distrib,GS.corr]
    have ff := factor L R hR x y
    rw [hL,hr] at ff
    simp only [GS.corr,← sum_add_distrib,M,Prod.fst_add,Prod.snd_add]
    change (∑ z : F × H, dot (mul (L z.1) (R z.2))
      (mul (L (z.1+x)) (R (z.2+y)))) = _
    rw [ff]
    by_cases h : x=0 <;> by_cases k : y=0 <;> simp [h,k]
    all_goals ring

def EvenSigns (q : ℕ) : Prop :=
  ∃ (H : Type) (_ : AddCommGroup H) (_ : Fintype H) (_ : DecidableEq H)
    (A B C D : H → ℤ), Fintype.card H = q^2 ∧
    (∀ x, A x = 1 ∨ A x = -1) ∧ (∀ x, B x = 1 ∨ B x = -1) ∧
    (∀ x, C x = 1 ∨ C x = -1) ∧ (∀ x, D x = 1 ∨ D x = -1) ∧
    (∑ x, A x = q) ∧ (∑ x, B x = q) ∧ (∑ x, C x = q) ∧ (∑ x, D x = q) ∧
    (∀ x, A (-x) = A x ∧ B (-x) = B x ∧ C (-x) = C x ∧ D (-x) = D x) ∧
    (∀ s, GS.corr A A s + GS.corr B B s + GS.corr C C s + GS.corr D D s =
      if s=0 then 4*(q:ℤ)^2 else 0)

lemma three : EvenSigns 3 := by
  let A : ZMod 3 × ZMod 3 → ℤ := fun t => if t.2 = 0 then -1 else 1
  let B : ZMod 3 × ZMod 3 → ℤ := fun t => if t.1 = 0 then -1 else 1
  let C : ZMod 3 × ZMod 3 → ℤ := fun t => if t.1 = t.2 then -1 else 1
  let D : ZMod 3 × ZMod 3 → ℤ := fun t => if t.1 + t.2 = 0 then -1 else 1
  refine ⟨ZMod 3 × ZMod 3,inferInstance,inferInstance,inferInstance,A,B,C,D,?_⟩
  unfold A B C D
  decide +kernel

/-- The four symmetric difference blocks on the additive plane of order 49,
from the example of Đoković, Supplementary difference sets with symmetry
for Hadamard matrices, Section 5.5. Bit u+7v records membership of u+vx.
The kernel verifies every character-free autocorrelation directly. -/
def entry (m : ℕ) (x : ZMod 7 × ZMod 7) : ℤ :=
  if (m >>> (x.1.val + 7*x.2.val)) % 2 = 1 then -1 else 1

set_option maxHeartbeats 950000 in
lemma seven_even : EvenSigns 7 := by
  refine ⟨ZMod 7 × ZMod 7,inferInstance,inferInstance,inferInstance,
    entry 141964898026087,entry 260081769934501,entry 370435662173477,entry 213863587022361,?_⟩
  decide +kernel

def Design (p : ℕ) : Prop :=
  ∃ (F : Type) (_ : AddCommGroup F) (_ : Fintype F) (_ : DecidableEq F)
    (T : Fin 4 → F → ℤ), Fintype.card F = p^2 ∧
    (∀ x, UnitRow (T 0 x) (T 1 x) (T 2 x) (T 3 x)) ∧
    (∀ i, ∑ x, T i x = if i=0 then (p:ℤ) else 0) ∧
    (∀ s, (∑ i, GS.corr (T i) (T i) s) = if s=0 then (p:ℤ)^2 else 0)

theorem from_T (p : ℕ) (hpp : IsPrimePow p) (hp : p%8=3) : Design p := by
  obtain ⟨F,_,_,_,T,pc,hu,ht,ha⟩ := obtain_T p hpp hp
  exact ⟨F,inferInstance,inferInstance,inferInstance,T,pc,hu,ht,ha⟩

lemma lift (p q : ℕ) (hT : Design p) (hq : EvenSigns q) :
    ∃ M : Matrix (Fin ((2*(p*q))^2)) (Fin ((2*(p*q))^2)) ℤ, IsHadamardMatrix M ∧
      M.mulVec (fun _ => 1) = ((2*(p*q) : ℕ) : ℤ) • (fun _ => 1) := by
  obtain ⟨F,_,_,_,T,pc,hu,ht,ha⟩  := hT
  obtain ⟨H,_,_,_,A,B,C,D,qc,hA,hB,hC,hD,sA,sB,sC,sD,he,hs⟩ := hq
  exact compose p q pc qc T hu ht ha A B C D hA hB hC hD sA sB sC sD hs he

lemma from_power (p : ℕ) (hpp : IsPrimePow p) (hp : p%4=1) : EvenSigns p := by
  classical
  obtain ⟨B,F,hB,tB,hF,tF,ι,bp,pc⟩ := fields_for_square p hpp
  obtain ⟨g,hg⟩ := IsCyclic.exists_monoid_generator (α := Fˣ)
  obtain ⟨gen,ord⟩ := generator g hg
  rw [pc] at ord
  have hp2 : 2 < p := by have := hpp.one_lt; omega
  obtain ⟨h0,hl,hs,hac⟩ := GaloisLines.line_indicators p bp ι hp2 pc g ord gen
  obtain ⟨A,B,C,D,hA,hB,hC,hD,sA,sB,sC,sD,eA,eB,eC,eD,tot⟩ :=
    QuarticGS.Pair.pair_from_lines p hp pc g ord gen _ h0 hl hs hac
  exact ⟨F,inferInstance,tF,inferInstance,A,B,C,D,pc,hA,hB,hC,hD,sA,sB,sC,sD,
    fun x => ⟨eA x,eB x,eC x,eD x⟩,tot⟩

/- Aperiodic base sequences of lengths 13,13,12,12, split by
agreement of the two signs at each position. -/
def T5 (i : Fin 4) (x : Fin 25) : ℤ :=
  let v : ℤ := ![1,1,1,-2,2,1,-2,1,2,-2,1,-1,2,-3,-4,3,3,-4,4,4,4,3,-3,-4,-3] x
  if v.natAbs = i.val+1 then if 0 < v then 1 else -1 else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem T5_spec :
    (∀ x, UnitRow (T5 0 x) (T5 1 x) (T5 2 x) (T5 3 x)) ∧
    (∀ i, ∑ x, T5 i x = if i=0 then (5:ℤ) else 0) ∧
    (∀ s : Fin 25, (∑ i, ∑ x, T5 i x * T5 i (x+s)) =
      if s=0 then (5:ℤ)^2 else 0) := by
  unfold UnitRow
  decide +kernel

theorem five : Design 5 :=
  ⟨Fin 25,inferInstance,inferInstance,inferInstance,T5,Fintype.card_fin _,T5_spec⟩

/- A signed unit vector on each point of the plane of order seven. -/
def T7 (i : Fin 4) (x : Fin 7 × Fin 7) : ℤ :=
  let v : ℤ := ![
    ![1,2,2,-1,2,-1,-1],
    ![-2,-2,3,1,4,-3,1],
    ![-2,4,-2,-3,3,1,1],
    ![-1,-2,2,1,-4,2,1],
    ![-2,3,4,1,-2,1,-3],
    ![-1,2,-4,1,-2,1,2],
    ![-1,-4,-2,2,2,1,1]] x.2 x.1
  if v.natAbs = i.val+1 then if 0 < v then 1 else -1 else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem T7_spec :
    (∀ x, UnitRow (T7 0 x) (T7 1 x) (T7 2 x) (T7 3 x)) ∧
    (∀ i, ∑ x, T7 i x = if i=0 then (7:ℤ) else 0) ∧
    (∀ s : Fin 7 × Fin 7, (∑ i, ∑ x, T7 i x * T7 i (x+s)) =
      if s=0 then (7:ℤ)^2 else 0) := by
  unfold UnitRow
  simp only [Prod.forall, Fintype.sum_prod_type]
  decide +kernel

theorem seven : Design 7 :=
  ⟨Fin 7 × Fin 7,inferInstance,inferInstance,inferInstance,T7,
    by rw [Fintype.card_prod,Fintype.card_fin]; rfl,T7_spec⟩

theorem regular (p q : ℕ) (hp : p=5 ∨ p=7 ∨ (IsPrimePow p ∧ p%8=3))
    (hq : q=3 ∨ q=7 ∨ (IsPrimePow q ∧ q%4=1)) :
    ∃ M : Matrix (Fin ((2*(p*q))^2)) (Fin ((2*(p*q))^2)) ℤ, IsHadamardMatrix M ∧
      M.mulVec (fun _ => 1) = ((2*(p*q) : ℕ) : ℤ) • (fun _ => 1) := by
  have hT : Design p := by
    rcases hp with rfl|rfl|⟨hpp,hp⟩
    · exact five
    · exact seven
    · exact from_T p hpp hp
  apply lift p q hT
  rcases hq with rfl|rfl|⟨h,hq⟩
  · exact three
  · exact seven_even
  · exact from_power q h hq

end QLift
end HadProduct

theorem OMA.solution : OMA.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 :=
  HadProduct.QLift.regular
