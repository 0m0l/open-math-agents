import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1_H2_R1

import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

open scoped BigOperators
namespace M1Gowers2215

noncomputable def mean {I : Type*} [Fintype I] (f : I → ℝ) : ℝ :=
  (Fintype.card I : ℝ)⁻¹ * ∑ i, f i

lemma mean_nonneg {I : Type*} [Fintype I] {f : I → ℝ} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ mean f := by
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun i _ => hf i)

lemma mean_mono {I : Type*} [Fintype I] {f g : I → ℝ} (h : ∀ i, f i ≤ g i) :
    mean f ≤ mean g := by
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

lemma mean_const {I : Type*} [Fintype I] [Nonempty I] (c : ℝ) :
    mean (fun _ : I => c) = c := by
  have hc : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [mean, hc]

lemma mean_add {I : Type*} [Fintype I] (f g : I → ℝ) :
    mean (fun i => f i + g i) = mean f + mean g := by
  simp [mean, Finset.sum_add_distrib, mul_add]

lemma mean_sub {I : Type*} [Fintype I] (f g : I → ℝ) :
    mean (fun i => f i - g i) = mean f - mean g := by
  simp [mean, Finset.sum_sub_distrib, mul_sub]

lemma mean_mul_const {I : Type*} [Fintype I] (f : I → ℝ) (c : ℝ) :
    mean (fun i => f i * c) = mean f * c := by
  simp [mean, ← Finset.sum_mul, mul_assoc]

lemma mean_const_mul {I : Type*} [Fintype I] (f : I → ℝ) (c : ℝ) :
    mean (fun i => c * f i) = c * mean f := by
  simp only [mul_comm c, mean_mul_const]

lemma mean_comm {I J : Type*} [Fintype I] [Fintype J] (f : I → J → ℝ) :
    mean (fun i => mean (f i)) = mean (fun j => mean (fun i => f i j)) := by
  simp only [mean, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  ring

lemma mean_cauchy {I : Type*} [Fintype I] (f g : I → ℝ) :
    mean (fun i => f i * g i) ^ 2 ≤ mean (fun i => f i ^ 2) * mean (fun i => g i ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ) f g
  have hh := mul_le_mul_of_nonneg_left h (sq_nonneg ((Fintype.card I : ℝ)⁻¹))
  simpa only [mean, mul_pow, pow_two, mul_assoc, mul_left_comm, mul_comm] using hh

lemma mean_sq {I : Type*} [Fintype I] [Nonempty I] (f : I → ℝ) :
    mean f ^ 2 ≤ mean (fun i => f i ^ 2) := by
  simpa [mean_const] using mean_cauchy f (fun _ => (1 : ℝ))

lemma mean_pow_two {I : Type*} [Fintype I] [Nonempty I] (f : I → ℝ) (n : ℕ) :
    mean f ^ (2 ^ n) ≤ mean (fun i => f i ^ (2 ^ n)) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    calc
      mean f ^ (2 ^ (n + 1)) = (mean f ^ 2) ^ (2 ^ n) := by rw [show 2 ^ (n + 1) = 2 * 2 ^ n from pow_succ' 2 n, pow_mul]
      _ ≤ mean (fun i => f i ^ 2) ^ (2 ^ n) :=
        pow_le_pow_left₀ (sq_nonneg _) (mean_sq f) _
      _ ≤ mean (fun i => (f i ^ 2) ^ (2 ^ n)) := ih _
      _ = mean (fun i => f i ^ (2 ^ (n + 1))) := by
        congr 1
        funext i
        rw [show 2 ^ (n + 1) = 2 * 2 ^ n from pow_succ' 2 n, pow_mul]

lemma mean_equiv {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J) (f : J → ℝ) :
    mean (fun i => f (e i)) = mean f := by
  simp only [mean, Fintype.card_congr e, e.sum_comp]

lemma mean_prod {I J : Type*} [Fintype I] [Fintype J] (f : I → J → ℝ) :
    mean (fun p : I × J => f p.1 p.2) = mean (fun i => mean (f i)) := by
  simp only [mean, Fintype.card_prod, Nat.cast_mul, mul_inv_rev,
    Fintype.sum_prod_type, ← Finset.mul_sum]
  ring

lemma mean_pi_succ {G : Type*} [Fintype G] (n : ℕ) (f : (Fin (n + 1) → G) → ℝ) :
    mean f = mean (fun t : G => mean (fun h : Fin n → G => f (Fin.cons t h))) := by
  calc
    mean f = mean (fun p : G × (Fin n → G) => f (Fin.cons p.1 p.2)) :=
      (mean_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => G)) f).symm
    _ = _ := mean_prod (fun (t : G) (h : Fin n → G) => f (Fin.cons t h))

lemma prod_pi_succ (n : ℕ) (f : (Fin (n + 1) → Bool) → ℝ) :
    (∏ ω, f ω) = (∏ ω : Fin n → Bool, f (Fin.cons false ω)) *
      ∏ ω : Fin n → Bool, f (Fin.cons true ω) := by
  calc
    (∏ ω, f ω) = ∏ p : Bool × (Fin n → Bool), f (Fin.cons p.1 p.2) :=
      ((Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).prod_comp f).symm
    _ = _ := by rw [Fintype.prod_prod_type]; simp [mul_comm]

noncomputable def cube {G : Type*} [Fintype G] [AddCommGroup G]
    (n : ℕ) (f : G → ℝ) : ℝ :=
  mean (fun x : G => mean (fun h : Fin n → G =>
    ∏ ω : Fin n → Bool, f (x + ∑ j : Fin n, if ω j then h j else 0)))

lemma cube_zero {G : Type*} [Fintype G] [AddCommGroup G] (f : G → ℝ) :
    cube 0 f = mean f := by
  simp [cube, mean]

lemma cube_succ {G : Type*} [Fintype G] [AddCommGroup G]
    (n : ℕ) (f : G → ℝ) :
    cube (n + 1) f = mean (fun t : G => cube n (fun x => f x * f (x + t))) := by
  have hsplit : cube (n + 1) f =
      mean (fun x : G => mean (fun t : G => mean (fun h : Fin n → G =>
        ∏ ω : Fin n → Bool,
          f (x + ∑ j : Fin n, if ω j then h j else 0) *
          f ((x + ∑ j : Fin n, if ω j then h j else 0) + t)))) := by
    unfold cube
    congr 1
    funext x
    rw [mean_pi_succ]
    congr 1
    funext t
    congr 1
    funext h
    rw [prod_pi_succ]
    simp [Fin.sum_univ_succ, Finset.prod_mul_distrib, add_assoc, add_comm, add_left_comm]
  rw [hsplit, mean_comm]
  rfl

lemma cube_scale {G : Type*} [Fintype G] [AddCommGroup G]
    (n : ℕ) (f : G → ℝ) :
    (Fintype.card G : ℝ) ^ (n + 1) * cube n f =
      ∑ x : G, ∑ h : Fin n → G,
        ∏ ω : Fin n → Bool, f (x + ∑ j : Fin n, if ω j then h j else 0) := by
  have hcard : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [cube, mean, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [← Finset.mul_sum]
  rw [pow_succ]
  field_simp

lemma mean_sq_expand {I : Type*} [Fintype I] (f : I → ℝ) :
    mean f ^ 2 = mean (fun i => mean (fun j => f i * f j)) := by
  simp only [mean_const_mul, mean_mul_const, pow_two]

lemma mean_weighted_sq {I : Type*} [Fintype I] [Nonempty I]
    (f g : I → ℝ) (hf : ∀ i, f i ^ 2 ≤ 1) :
    mean (fun i => f i * g i) ^ 2 ≤ mean (fun i => g i ^ 2) := by
  have h1 : mean (fun i => f i ^ 2) ≤ 1 :=
    (mean_mono hf).trans_eq (mean_const 1)
  calc
    _ ≤ mean (fun i => f i ^ 2) * mean (fun i => g i ^ 2) := mean_cauchy f g
    _ ≤ 1 * mean (fun i => g i ^ 2) :=
      mul_le_mul_of_nonneg_right h1 (mean_nonneg fun _ => sq_nonneg _)
    _ = _ := one_mul _

lemma mean_add_right {G : Type*} [Fintype G] [AddCommGroup G] (f : G → ℝ) (a : G) :
    mean (fun x => f (x + a)) = mean f :=
  mean_equiv (Equiv.addRight a) f

lemma mean_shear {G : Type*} [Fintype G] [AddCommGroup G]
    (f : G → G → ℝ) (a : G → G) :
    mean (fun x => mean (fun d => f (x + a d) d)) = mean (fun x => mean (f x)) := by
  calc
    _ = mean (fun d => mean (fun x => f (x + a d) d)) := mean_comm _
    _ = mean (fun d => mean (fun x => f x d)) := by
      congr 1
      funext d
      exact mean_add_right (fun x => f x d) (a d)
    _ = _ := (mean_comm f).symm

lemma mean_sq_difference {G : Type*} [Fintype G] [AddCommGroup G] (f : G → G → ℝ) :
    mean (fun x => mean (f x) ^ 2) =
      mean (fun h => mean (fun x => mean (fun d => f x d * f x (d + h)))) := by
  calc
    _ = mean (fun x => mean (fun d => mean (fun e => f x d * f x e))) := by
      congr 1
      funext x
      exact mean_sq_expand (f x)
    _ = mean (fun x => mean (fun d => mean (fun h => f x d * f x (d + h)))) := by
      congr 1
      funext x
      congr 1
      funext d
      simpa only [add_comm] using (mean_add_right (fun e => f x d * f x e) d).symm
    _ = mean (fun x => mean (fun h => mean (fun d => f x d * f x (d + h)))) := by
      congr 1
      funext x
      exact mean_comm _
    _ = _ := mean_comm _

lemma mean_scale {F : Type*} [Fintype F] [Field F] (f : F → ℝ) {a : F} (ha : a ≠ 0) :
    mean (fun x => f (a * x)) = mean f := by
  let e : F ≃ F :=
    { toFun := fun x => a * x
      invFun := fun x => a⁻¹ * x
      left_inv := fun x => by simp [ha, ← mul_assoc]
      right_inv := fun x => by simp [ha, ← mul_assoc] }
  exact mean_equiv e f

noncomputable def corr {I F : Type*} [Fintype F] [Field F]
    (S : Finset I) (c : I → F) (f : I → F → ℝ) : ℝ :=
  mean (fun x => mean (fun d => ∏ i ∈ S, f i (x + c i * d)))

lemma corr_singleton {I F : Type*} [Fintype F] [Field F]
    (r : I) (c : I → F) (f : I → F → ℝ) :
    corr {r} c f = mean (f r) := by
  simp only [corr, Finset.prod_singleton]
  rw [mean_comm]
  simp only [mean_add_right]
  exact mean_const _

lemma corr_strip {I F : Type*} [DecidableEq I] [Fintype F] [Field F]
    (S : Finset I) (a : I) (ha : a ∈ S) (c : I → F) (f : I → F → ℝ)
    (hfa : ∀ x, f a x ^ 2 ≤ 1) :
    corr S c f ^ 2 ≤ mean (fun h : F =>
      corr (S.erase a) (fun i => c i - c a)
        (fun i x => f i x * f i (x + (c i - c a) * h))) := by
  classical
  let T := S.erase a
  let H : F → F → ℝ := fun x d => ∏ i ∈ T, f i (x + (c i - c a) * d)
  have hS : S = insert a T := (Finset.insert_erase ha).symm
  have hprod (x d : F) :
      (∏ i ∈ S, f i ((x + -(c a * d)) + c i * d)) = f a x * H x d := by
    rw [hS, Finset.prod_insert (by simp [T])]
    dsimp [H]
    congr 1
    · congr 1
      ring
    · apply Finset.prod_congr rfl
      intro i hi
      congr 1
      ring
  have hcorr : corr S c f = mean (fun x => f a x * mean (H x)) := by
    have hs := mean_shear (fun x d => ∏ i ∈ S, f i (x + c i * d)) (fun d => -(c a * d))
    calc
      corr S c f = mean (fun x => mean (fun d =>
          ∏ i ∈ S, f i ((x + -(c a * d)) + c i * d))) := hs.symm
      _ = _ := by
        simp_rw [hprod]
        simp only [mean_const_mul]
  calc
    corr S c f ^ 2 ≤ mean (fun x => mean (H x) ^ 2) := by
      rw [hcorr]
      exact mean_weighted_sq (f a) (fun x => mean (H x)) hfa
    _ = mean (fun h => mean (fun x => mean (fun d => H x d * H x (d + h)))) :=
      mean_sq_difference H
    _ = _ := by
      congr 1
      funext h
      unfold corr
      congr 1
      funext x
      congr 1
      funext d
      dsimp [H]
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i hi
      rw [show x + (c i - c a) * (d + h) =
        (x + (c i - c a) * d) + (c i - c a) * h by ring]

lemma von_neumann_aux {I F : Type*} [DecidableEq I] [Fintype F] [Field F] (n : ℕ) :
    ∀ S : Finset I, S.card = n → ∀ (c : I → F) (f : I → F → ℝ) (r : I),
    r ∈ S → Set.InjOn c (S : Set I) →
    (∀ i ∈ S, ∀ x, f i x ^ 2 ≤ 1) →
    corr S c f ^ (2 ^ (S.card - 1)) ≤ cube (S.card - 1) (f r) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hn c f r hr hc hf
    by_cases hS : S = {r}
    · subst S
      simp only [Finset.card_singleton, Nat.sub_self, pow_zero, pow_one,
        corr_singleton, cube_zero, le_refl]
    have hns : ¬ S ⊆ {r} := by
      intro hs
      exact hS (Finset.Subset.antisymm hs (Finset.singleton_subset_iff.mpr hr))
    obtain ⟨a, ha, har⟩ := Finset.not_subset.mp hns
    have har' : a ≠ r := by simpa using har
    let T := S.erase a
    let c' : I → F := fun i => c i - c a
    let g : F → I → F → ℝ := fun h i x => f i x * f i (x + c' i * h)
    have hrT : r ∈ T := Finset.mem_erase.mpr ⟨har'.symm, hr⟩
    have hTc : T.card = S.card - 1 := Finset.card_erase_of_mem ha
    have hTpos : 0 < T.card := Finset.card_pos.mpr ⟨r, hrT⟩
    have hTlt : T.card < n := by omega
    have hdeg : S.card - 1 = (T.card - 1) + 1 := by omega
    have hc' : Set.InjOn c' (T : Set I) := by
      intro i hi j hj hij
      apply hc (Finset.mem_erase.mp hi).2 (Finset.mem_erase.mp hj).2
      dsimp [c'] at hij
      linear_combination hij
    have hg (h : F) : ∀ i ∈ T, ∀ x, g h i x ^ 2 ≤ 1 := by
      intro i hi x
      have h1 := hf i (Finset.mem_erase.mp hi).2 x
      have h2 := hf i (Finset.mem_erase.mp hi).2 (x + c' i * h)
      have hh := mul_le_mul h1 h2 (sq_nonneg _) (show (0 : ℝ) ≤ 1 by norm_num)
      simpa only [g, mul_pow, one_mul] using hh
    have hp (h : F) : corr T c' (g h) ^ (2 ^ (T.card - 1)) ≤
        cube (T.card - 1) (g h r) :=
      ih T.card hTlt T rfl c' (g h) r hrT hc' (hg h)
    have hstrip : corr S c f ^ 2 ≤ mean (fun h => corr T c' (g h)) :=
      corr_strip S a ha c f (hf a ha)
    have hdiff : c r - c a ≠ 0 := by
      intro hz
      exact har' (hc ha hr (sub_eq_zero.mp hz).symm)
    have hpow : 2 ^ (S.card - 1) = 2 * 2 ^ (T.card - 1) := by rw [hdeg, pow_succ']
    calc
      corr S c f ^ (2 ^ (S.card - 1)) = (corr S c f ^ 2) ^ (2 ^ (T.card - 1)) := by
        rw [hpow, pow_mul]
      _ ≤ mean (fun h => corr T c' (g h)) ^ (2 ^ (T.card - 1)) :=
        pow_le_pow_left₀ (sq_nonneg _) hstrip _
      _ ≤ mean (fun h => corr T c' (g h) ^ (2 ^ (T.card - 1))) :=
        mean_pow_two _ _
      _ ≤ mean (fun h => cube (T.card - 1) (g h r)) := mean_mono hp
      _ = mean (fun t => cube (T.card - 1) (fun x => f r x * f r (x + t))) :=
        mean_scale (fun t => cube (T.card - 1) (fun x => f r x * f r (x + t))) hdiff
      _ = cube (S.card - 1) (f r) := by rw [hdeg, cube_succ]

lemma von_neumann {I F : Type*} [DecidableEq I] [Fintype F] [Field F]
    (S : Finset I) (c : I → F) (f : I → F → ℝ) (r : I) (hr : r ∈ S)
    (hc : Set.InjOn c (S : Set I)) (hf : ∀ i ∈ S, ∀ x, f i x ^ 2 ≤ 1) :
    corr S c f ^ (2 ^ (S.card - 1)) ≤ cube (S.card - 1) (f r) :=
  von_neumann_aux S.card S rfl c f r hr hc hf

lemma prod_difference_one {I : Type*} [DecidableEq I]
    (S : Finset I) (r : I) (hr : r ∈ S) (a b d : I → ℝ)
    (hat : d r = a r - b r)
    (helse : ∀ i ∈ S, i ≠ r → a i = b i ∧ d i = a i) :
    (∏ i ∈ S, a i) - (∏ i ∈ S, b i) = ∏ i ∈ S, d i := by
  classical
  let T := S.erase r
  have hs : S = insert r T := (Finset.insert_erase hr).symm
  have hB : (∏ i ∈ T, b i) = ∏ i ∈ T, a i := by
    apply Finset.prod_congr rfl
    intro i hi
    exact (helse i (Finset.mem_erase.mp hi).2 (Finset.mem_erase.mp hi).1).1.symm
  have hD : (∏ i ∈ T, d i) = ∏ i ∈ T, a i := by
    apply Finset.prod_congr rfl
    intro i hi
    exact (helse i (Finset.mem_erase.mp hi).2 (Finset.mem_erase.mp hi).1).2
  rw [hs, Finset.prod_insert (by simp [T]), Finset.prod_insert (by simp [T]),
    Finset.prod_insert (by simp [T]), hB, hD, hat]
  ring

noncomputable def hybrid {F : Type*} (b : ℝ) (A : F → ℝ) (r i : ℕ) (x : F) : ℝ :=
  if i < r then b else A x

noncomputable def mixed {F : Type*} (b : ℝ) (A : F → ℝ) (r i : ℕ) (x : F) : ℝ :=
  if i = r then A x - b else hybrid b A r i x

lemma hybrid_step {F : Type*} [Fintype F] [Field F]
    (k r : ℕ) (hr : r < k) (c : ℕ → F) (A : F → ℝ) (b : ℝ) :
    corr (Finset.range k) c (hybrid b A r) -
      corr (Finset.range k) c (hybrid b A (r + 1)) =
      corr (Finset.range k) c (mixed b A r) := by
  unfold corr
  rw [← mean_sub]
  congr 1
  funext x
  rw [← mean_sub]
  congr 1
  funext d
  apply prod_difference_one (Finset.range k) r (Finset.mem_range.mpr hr)
  · simp [mixed, hybrid]
  · intro i hi hir
    by_cases hil : i < r
    · simp [mixed, hybrid, hir, hil, show i < r + 1 by omega]
    · simp [mixed, hybrid, hir, hil, show ¬ i < r + 1 by omega]

lemma telescope (f : ℕ → ℝ) (k : ℕ) :
    (∑ i ∈ Finset.range k, (f i - f (i + 1))) = f 0 - f k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

lemma hybrid_end {F : Type*} [Fintype F] [Field F]
    (k : ℕ) (c : ℕ → F) (A : F → ℝ) (b : ℝ) :
    corr (Finset.range k) c (hybrid b A k) = b ^ k := by
  have hp (x d : F) : (∏ i ∈ Finset.range k, hybrid b A k i (x + c i * d)) = b ^ k := by
    calc
      _ = ∏ _i ∈ Finset.range k, b := by
        apply Finset.prod_congr rfl
        intro i hi
        simp only [hybrid, if_pos (Finset.mem_range.mp hi)]
      _ = _ := by simp
  unfold corr
  simp_rw [hp, mean_const]

lemma sq_unit {x : ℝ} (h0 : -1 ≤ x) (h1 : x ≤ 1) : x ^ 2 ≤ 1 := by
  nlinarith [mul_nonneg (show 0 ≤ 1 - x by linarith) (show 0 ≤ 1 + x by linarith)]

lemma mixed_bounded {F : Type*} (b : ℝ) (A : F → ℝ)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hA : ∀ x, 0 ≤ A x ∧ A x ≤ 1) (r i : ℕ) (x : F) :
    mixed b A r i x ^ 2 ≤ 1 := by
  have hx := hA x
  by_cases hir : i = r
  · simp only [mixed, if_pos hir]
    apply sq_unit <;> linarith
  · simp only [mixed, if_neg hir, hybrid]
    split_ifs <;> apply sq_unit <;> linarith

lemma ap_count (k p : ℕ) [NeZero p] [Fact p.Prime] (hk : 0 < k) (E : Finset (ZMod p))
    (hfree : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) :
    corr (Finset.range k) (fun i => (i : ZMod p)) (fun _ x => if x ∈ E then 1 else 0) =
      ((E.card : ℝ) / (p : ℝ)) / (p : ℝ) := by
  classical
  let A : ZMod p → ℝ := fun x => if x ∈ E then 1 else 0
  have hprod (x d : ZMod p) :
      (∏ i ∈ Finset.range k, A (x + (i : ZMod p) * d)) = if d = 0 then A x else 0 := by
    by_cases hd : d = 0
    · subst d
      by_cases hx : x ∈ E <;> simp [A, hx, hk.ne']
    · rw [if_neg hd]
      have hm : ∃ i < k, x + (i : ZMod p) * d ∉ E := by
        by_contra hh
        push_neg at hh
        exact hfree ⟨x, d, hd, hh⟩
      obtain ⟨i, hi, hm⟩ := hm
      apply Finset.prod_eq_zero_iff.mpr
      exact ⟨i, Finset.mem_range.mpr hi, by simp [A, hm]⟩
  have hinner (x : ZMod p) :
      mean (fun d => ∏ i ∈ Finset.range k, A (x + (i : ZMod p) * d)) =
        (p : ℝ)⁻¹ * A x := by
    simp only [mean, ZMod.card]
    simp_rw [hprod]
    simp
  have hsum : (∑ x : ZMod p, A x) = (E.card : ℝ) := by
    dsimp [A]
    rw [← Finset.sum_filter]
    have he : (Finset.univ.filter fun x : ZMod p => x ∈ E) = E := by ext x; simp
    rw [he]
    simp
  unfold corr
  change mean (fun x => mean (fun d => ∏ i ∈ Finset.range k, A (x + (i : ZMod p) * d))) = _
  simp_rw [hinner]
  simp only [mean, ZMod.card]
  rw [← Finset.mul_sum, hsum]
  simp only [div_eq_mul_inv]
  ring

lemma solution_bound :
    ∀ k : ℕ, 6 ≤ k → ∀ (p : ℕ) [NeZero p], p.Prime → k ≤ p → ∀ E : Finset (ZMod p),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
    2 ≤ ((E.card : ℝ) / (p : ℝ)) ^ (k - 1) * (p : ℝ) →
    (p : ℝ) ^ k * (((E.card : ℝ) / (p : ℝ)) ^ k / (2 * (k : ℝ))) ^ (2 ^ (k - 1)) ≤
      ∑ x : ZMod p, ∑ h : Fin (k - 1) → ZMod p, ∏ ω : Fin (k - 1) → Bool,
        ((if (x + ∑ j : Fin (k - 1), if ω j then h j else 0) ∈ E then (1 : ℝ) else 0) -
          (E.card : ℝ) / (p : ℝ)) := by
  classical
  intro k hk p inst hp hkp E hfree hdens
  letI : Fact p.Prime := ⟨hp⟩
  have hkpos : 0 < k := by omega
  have hpR : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  let α : ℝ := (E.card : ℝ) / p
  let A : ZMod p → ℝ := fun x => if x ∈ E then 1 else 0
  let c : ℕ → ZMod p := fun i => (i : ZMod p)
  let T : ℕ → ℝ := fun r => corr (Finset.range k) c (hybrid α A r)
  let C : ℕ → ℝ := fun r => corr (Finset.range k) c (mixed α A r)
  have hcard : E.card ≤ p := by simpa only [ZMod.card] using Finset.card_le_univ E
  have hα0 : 0 ≤ α := by dsimp [α]; positivity
  have hα1 : α ≤ 1 := (div_le_one hpR).mpr (by exact_mod_cast hcard)
  have hA : ∀ x, 0 ≤ A x ∧ A x ≤ 1 := by
    intro x
    by_cases hx : x ∈ E <;> simp [A, hx]
  have hc : Set.InjOn c ((Finset.range k) : Set ℕ) := by
    intro i hi j hj hij
    have hi' : i < p := (Finset.mem_range.mp hi).trans_le hkp
    have hj' : j < p := (Finset.mem_range.mp hj).trans_le hkp
    have hv := congrArg ZMod.val hij
    simpa only [c, ZMod.val_natCast_of_lt hi', ZMod.val_natCast_of_lt hj'] using hv
  have hzero : hybrid α A 0 = fun (_i : ℕ) x => A x := by
    funext i x
    simp [hybrid]
  have hT0 : T 0 = α / p := by
    change corr (Finset.range k) c (hybrid α A 0) = α / p
    rw [hzero]
    exact ap_count k p hkpos E hfree
  have hTk : T k = α ^ k := hybrid_end k c A α
  have hsum : (∑ r ∈ Finset.range k, C r) = α / p - α ^ k := by
    calc
      _ = ∑ r ∈ Finset.range k, (T r - T (r + 1)) := by
        apply Finset.sum_congr rfl
        intro r hr
        exact (hybrid_step k r (Finset.mem_range.mp hr) c A α).symm
      _ = T 0 - T k := telescope T k
      _ = _ := by rw [hT0, hTk]
  change 2 ≤ α ^ (k - 1) * (p : ℝ) at hdens
  have hmul : 2 * α ≤ α ^ k * p := by
    calc
      2 * α = α * 2 := mul_comm _ _
      _ ≤ α * (α ^ (k - 1) * (p : ℝ)) := mul_le_mul_of_nonneg_left hdens hα0
      _ = _ := by rw [← mul_assoc, ← pow_succ', show (k - 1) + 1 = k by omega]
  have hsmall : α / p ≤ α ^ k / 2 := by
    apply (div_le_iff₀ hpR).mpr
    nlinarith
  have hneg : α / p - α ^ k ≤ 0 := by nlinarith [pow_nonneg hα0 k]
  have htri : |∑ r ∈ Finset.range k, C r| ≤ ∑ r ∈ Finset.range k, |C r| :=
    Finset.abs_sum_le_sum_abs _ _
  rw [hsum, abs_of_nonpos hneg] at htri
  have hlow : α ^ k / 2 ≤ ∑ r ∈ Finset.range k, |C r| := by linarith
  obtain ⟨r, hr, hmax⟩ := (Finset.range k).exists_max_image (fun r => |C r|)
    ⟨0, Finset.mem_range.mpr hkpos⟩
  have hupper : (∑ i ∈ Finset.range k, |C i|) ≤ (k : ℝ) * |C r| := by
    calc
      _ ≤ ∑ _i ∈ Finset.range k, |C r| := Finset.sum_le_sum fun i hi => hmax i hi
      _ = _ := by simp
  have hβ : α ^ k / (2 * (k : ℝ)) ≤ |C r| := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * (k : ℝ))).mpr
    nlinarith
  have hf : ∀ i ∈ Finset.range k, ∀ x, mixed α A r i x ^ 2 ≤ 1 :=
    fun i _ x => mixed_bounded α A hα0 hα1 hA r i x
  have hcore := von_neumann (Finset.range k) c (mixed α A r) r hr hc hf
  have hfr : mixed α A r r = fun x => A x - α := by funext x; simp [mixed]
  rw [Finset.card_range, hfr] at hcore
  have habspow : |C r| ^ (2 ^ (k - 1)) = C r ^ (2 ^ (k - 1)) := by
    have he : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
      rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
    simp only [he, pow_mul, sq_abs]
  have hβ0 : 0 ≤ α ^ k / (2 * (k : ℝ)) := by positivity
  have hpow := pow_le_pow_left₀ hβ0 hβ (2 ^ (k - 1))
  rw [habspow] at hpow
  have hnorm : (α ^ k / (2 * (k : ℝ))) ^ (2 ^ (k - 1)) ≤
      cube (k - 1) (fun x => A x - α) := hpow.trans hcore
  change (p : ℝ) ^ k * (α ^ k / (2 * (k : ℝ))) ^ (2 ^ (k - 1)) ≤ _
  calc
    _ ≤ (p : ℝ) ^ k * cube (k - 1) (fun x => A x - α) :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = _ := by
      have hh := cube_scale (k - 1) (fun x => A x - α)
      simpa only [ZMod.card, show (k - 1) + 1 = k by omega] using hh

end M1Gowers2215

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1_H2_R1.H1 :=
  M1Gowers2215.solution_bound
