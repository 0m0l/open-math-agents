import OMAStatements.S_mo_468506
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_468506

namespace OMA.Y468506

universe u

section
variable {A : Type u} [CommRing A]

theorem dop_zero_iff (P : A → A) : IsDiffOp 0 P ↔ ∀ a b : A, P (a * b) = a * P b := Iff.rfl

theorem dop_succ_iff (n : ℕ) (P : A → A) :
    IsDiffOp (n + 1) P ↔ ∀ a : A, IsDiffOp n (fun b => P (a * b) - a * P b) := Iff.rfl

theorem dop_congr {n : ℕ} {P Q : A → A} (h : ∀ x, P x = Q x) (hP : IsDiffOp n P) :
    IsDiffOp n Q := by
  have : P = Q := funext h
  subst this; exact hP

theorem dop_eq {n m : ℕ} {P : A → A} (h : n = m) (hP : IsDiffOp n P) : IsDiffOp m P := by
  subst h; exact hP

theorem dop_const0 : ∀ (n : ℕ), IsDiffOp n (fun _ : A => (0 : A))
  | 0 => by rw [dop_zero_iff]; intro a b; simp
  | n + 1 => by
    rw [dop_succ_iff]; intro a
    exact dop_congr (fun b => by simp) (dop_const0 n)

theorem dop_add : ∀ (n : ℕ) (P Q : A → A), IsDiffOp n P → IsDiffOp n Q →
    IsDiffOp n (fun b => P b + Q b)
  | 0, P, Q, hP, hQ => by
    rw [dop_zero_iff] at *; intro a b; rw [hP, hQ, mul_add]
  | n + 1, P, Q, hP, hQ => by
    rw [dop_succ_iff] at *; intro a
    exact dop_congr (fun b => by ring) (dop_add n _ _ (hP a) (hQ a))

theorem dop_smul : ∀ (n : ℕ) (c : A) (P : A → A), IsDiffOp n P → IsDiffOp n (fun b => c * P b)
  | 0, c, P, hP => by
    rw [dop_zero_iff] at *; intro a b; rw [hP]; ring
  | n + 1, c, P, hP => by
    rw [dop_succ_iff] at *; intro a
    exact dop_congr (fun b => by ring) (dop_smul n c _ (hP a))

theorem dop_mono : ∀ (n : ℕ) (P : A → A), IsDiffOp n P → IsDiffOp (n + 1) P
  | 0, P, hP => by
    rw [dop_succ_iff]; intro a
    rw [dop_zero_iff] at hP
    exact dop_congr (fun b => by rw [hP]; ring) (dop_const0 0)
  | n + 1, P, hP => by
    rw [dop_succ_iff] at *; intro a
    exact dop_mono n _ (hP a)

theorem dop_mono_le {n m : ℕ} (h : n ≤ m) (P : A → A) (hP : IsDiffOp n P) : IsDiffOp m P := by
  induction h with
  | refl => exact hP
  | step _ ih => exact dop_mono _ _ ih

theorem dop_id : IsDiffOp 0 (fun b : A => b) := by
  rw [dop_zero_iff]; intro a b; rfl

end

theorem sumNat_first {M : Type u} [AddCommMonoid M] (f : ℕ → M) :
    ∀ n, sumNat f (n + 1) = f 0 + sumNat (fun i => f (i + 1)) n
  | 0 => by simp [sumNat]
  | n + 1 => by
    show sumNat f (n + 1) + f (n + 1) = f 0 + (sumNat (fun i => f (i + 1)) n + f (n + 1))
    rw [sumNat_first f n, add_assoc]

theorem sumNat_range {M : Type u} [AddCommMonoid M] (f : ℕ → M) :
    ∀ n, sumNat f n = ∑ i ∈ Finset.range n, f i
  | 0 => by simp [sumNat]
  | n + 1 => by
    show sumNat f n + f n = _
    rw [sumNat_range f n, Finset.sum_range_succ]

section
variable {A : Type u} [CommRing A]

theorem dop_sumNat (N : ℕ) (F : ℕ → A → A) :
    ∀ n, (∀ i < n, IsDiffOp N (F i)) → IsDiffOp N (fun b => sumNat (fun i => F i b) n)
  | 0, _ => dop_const0 N
  | n + 1, h => dop_add N _ _ (dop_sumNat N F n (fun i hi => h i (by omega))) (h n (by omega))

theorem hs_order (k : ℕ) (H : ℕ → A → A) (hH : IsHasseSchmidt k H) :
    ∀ m, m ≤ k → IsDiffOp m (H m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases m with _ | m
    · exact dop_congr (fun b => (hH.1 b).symm) dop_id
    · rw [dop_succ_iff]; intro a
      have key : ∀ b, sumNat (fun i => H (i + 1) a * H (m - i) b) (m + 1) =
          H (m + 1) (a * b) - a * H (m + 1) b := by
        intro b
        rw [hH.2.2.2.2 (m + 1) hm a b, sumNat_first (fun i => H i a * H (m + 1 - i) b) (m + 1)]
        simp only [Nat.sub_zero, Nat.add_sub_add_right, hH.1]
        ring
      refine dop_congr key (dop_sumNat _ (fun i b => H (i + 1) a * H (m - i) b) _ (fun i hi => ?_))
      exact dop_smul _ _ _ (dop_mono_le (by omega) _ (ih (m - i) (by omega) (by omega)))

/-! IterDual lemmas -/

theorem iterMul_succ (k : ℕ) (x y : IterDual A (k + 1)) :
    iterMul (k + 1) x y =
      (iterMul k x.1 y.1, iterAdd k (iterMul k x.1 y.2) (iterMul k x.2 y.1)) := by
  obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y; rfl

theorem iterAdd_succ (k : ℕ) (x y : IterDual A (k + 1)) :
    iterAdd (k + 1) x y = (iterAdd k x.1 y.1, iterAdd k x.2 y.2) := by
  obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y; rfl

theorem evalMask_succ (k : ℕ) (s : Fin (k + 1) → Bool) (x : IterDual A (k + 1)) :
    evalMask (k + 1) s x = if s 0 then evalMask k (fun i => s i.succ) x.2
      else evalMask k (fun i => s i.succ) x.1 := by
  obtain ⟨x1, x2⟩ := x; rfl

theorem baseProj_succ (k : ℕ) (x : IterDual A (k + 1)) : baseProj (k + 1) x = baseProj k x.1 := by
  obtain ⟨x1, x2⟩ := x; rfl

theorem maskWeight_succ (k : ℕ) (s : Fin (k + 1) → Bool) :
    maskWeight (k + 1) s = (if s 0 then 1 else 0) + maskWeight k (fun i => s i.succ) := rfl

/-- constants -/
def iterC : ∀ k : ℕ, A → IterDual A k
  | 0, r => r
  | k + 1, r => (iterC k r, iterC k 0)

theorem evalMask_add : ∀ (k : ℕ) (s : Fin k → Bool) (x y : IterDual A k),
    evalMask k s (iterAdd k x y) = evalMask k s x + evalMask k s y
  | 0, _, _, _ => rfl
  | k + 1, s, x, y => by
    rw [iterAdd_succ, evalMask_succ, evalMask_succ, evalMask_succ]
    split_ifs
    · exact evalMask_add k _ _ _
    · exact evalMask_add k _ _ _

theorem baseProj_add : ∀ (k : ℕ) (x y : IterDual A k),
    baseProj k (iterAdd k x y) = baseProj k x + baseProj k y
  | 0, _, _ => rfl
  | k + 1, x, y => by
    rw [iterAdd_succ, baseProj_succ, baseProj_succ, baseProj_succ]
    exact baseProj_add k _ _

theorem baseProj_mul : ∀ (k : ℕ) (x y : IterDual A k),
    baseProj k (iterMul k x y) = baseProj k x * baseProj k y
  | 0, _, _ => rfl
  | k + 1, x, y => by
    rw [iterMul_succ, baseProj_succ, baseProj_succ, baseProj_succ]
    exact baseProj_mul k _ _

theorem baseProj_C : ∀ (k : ℕ) (r : A), baseProj k (iterC k r) = r
  | 0, _ => rfl
  | k + 1, r => baseProj_C k r

theorem evalMask_mul_C : ∀ (k : ℕ) (s : Fin k → Bool) (r : A) (y : IterDual A k),
    evalMask k s (iterMul k (iterC k r) y) = r * evalMask k s y
  | 0, _, _, _ => rfl
  | k + 1, s, r, y => by
    rw [iterMul_succ, evalMask_succ, evalMask_succ]
    split_ifs
    · show evalMask k _ (iterAdd k (iterMul k (iterC k r) y.2) (iterMul k (iterC k 0) y.1)) = _
      rw [evalMask_add, evalMask_mul_C, evalMask_mul_C, zero_mul, add_zero]
    · exact evalMask_mul_C k _ r _

theorem evalMask_mul_addL : ∀ (k : ℕ) (s : Fin k → Bool) (x x' y : IterDual A k),
    evalMask k s (iterMul k (iterAdd k x x') y) =
      evalMask k s (iterMul k x y) + evalMask k s (iterMul k x' y)
  | 0, _, _, _, _ => add_mul _ _ _
  | k + 1, s, x, x', y => by
    rw [iterMul_succ, iterMul_succ, iterMul_succ, iterAdd_succ, evalMask_succ, evalMask_succ,
      evalMask_succ]
    split_ifs
    · simp only [evalMask_add, evalMask_mul_addL k]
      ring
    · exact evalMask_mul_addL k _ _ _ _

theorem evalMask_w0 : ∀ (k : ℕ) (s : Fin k → Bool) (x : IterDual A k),
    maskWeight k s = 0 → evalMask k s x = baseProj k x
  | 0, _, _, _ => rfl
  | k + 1, s, x, h => by
    rw [maskWeight_succ] at h
    have h0 : s 0 = false := by
      by_contra hc; simp [hc] at h
    rw [h0] at h
    rw [evalMask_succ, h0, baseProj_succ]
    exact evalMask_w0 k _ _ (by simpa using h)

/-- componentwise order bounds -/
def Good (k n W : ℕ) (Φ : A → IterDual A k) : Prop :=
  ∀ s : Fin k → Bool, maskWeight k s < W →
    IsDiffOp (n + maskWeight k s) (fun b => evalMask k s (Φ b))

theorem good_fst (k n W : ℕ) (Φ : A → IterDual A (k + 1)) (h : Good (k + 1) n W Φ) :
    Good k n W (fun b => (Φ b).1) := by
  intro s' hs'
  have e1 : (fun i : Fin k => (Fin.cons false s' : Fin (k + 1) → Bool) i.succ) = s' :=
    funext fun i => Fin.cons_succ _ _ _
  have e0 : (Fin.cons false s' : Fin (k + 1) → Bool) 0 = false := Fin.cons_zero _ _
  have := h (Fin.cons false s') (by rw [maskWeight_succ, e0, e1]; simpa using hs')
  rw [maskWeight_succ, e0, e1] at this
  refine dop_eq (by simp) (dop_congr (fun b => ?_) this)
  rw [evalMask_succ, e0, e1]; rfl

theorem good_snd (k n W W' : ℕ) (Φ : A → IterDual A (k + 1)) (h : Good (k + 1) n W Φ)
    (hW : W' + 1 ≤ W) : Good k (n + 1) W' (fun b => (Φ b).2) := by
  intro s' hs'
  have e1 : (fun i : Fin k => (Fin.cons true s' : Fin (k + 1) → Bool) i.succ) = s' :=
    funext fun i => Fin.cons_succ _ _ _
  have e0 : (Fin.cons true s' : Fin (k + 1) → Bool) 0 = true := Fin.cons_zero _ _
  have := h (Fin.cons true s') (by rw [maskWeight_succ, e0, e1]; simp; omega)
  rw [maskWeight_succ, e0, e1] at this
  refine dop_eq (by simp; omega) (dop_congr (fun b => ?_) this)
  rw [evalMask_succ, e0, e1]; rfl

theorem good_cmul : ∀ (k n W : ℕ) (c : IterDual A k) (Φ : A → IterDual A k),
    Good k n W Φ → Good k n W (fun b => iterMul k c (Φ b))
  | 0, n, W, c, Φ, h => by
    intro s hs
    exact dop_smul _ c _ (h s hs)
  | k + 1, n, W, c, Φ, h => by
    intro s hs
    rw [maskWeight_succ] at hs ⊢
    have h1 := good_fst k n W Φ h
    by_cases hs0 : s 0 = true
    · rw [hs0] at hs ⊢
      simp only [if_true] at hs ⊢
      have t1 := good_cmul k (n + 1) (W - 1) c.1 _ (good_snd k n W (W - 1) Φ h (by omega))
        (fun i => s i.succ) (by omega)
      have t2 := dop_mono _ _ (good_cmul k n W c.2 _ h1 (fun i => s i.succ) (by omega))
      have t3 := dop_add _ _ _ t1 (dop_eq (by omega) t2)
      refine dop_eq (by omega) (dop_congr (fun b => ?_) t3)
      rw [iterMul_succ, evalMask_succ, if_pos hs0, evalMask_add]
    · simp only [hs0] at hs ⊢
      simp only [Bool.false_eq_true, if_false, zero_add] at hs ⊢
      have t1 := good_cmul k n W c.1 _ h1 (fun i => s i.succ) hs
      refine dop_congr (fun b => ?_) t1
      rw [iterMul_succ, evalMask_succ, if_neg hs0]

theorem good_aug : ∀ (k n W : ℕ) (c : IterDual A k) (Φ : A → IterDual A k),
    baseProj k c = 0 → Good k n W Φ → ∀ (s : Fin k → Bool) (m : ℕ),
      maskWeight k s = m + 1 → m < W →
      IsDiffOp (n + m) (fun b => evalMask k s (iterMul k c (Φ b)))
  | 0, n, W, c, Φ, _, _, s, m, hw, _ => by
    exact absurd hw (by simp [maskWeight])
  | k + 1, n, W, c, Φ, hc, h, s, m, hw, hm => by
    rw [baseProj_succ] at hc
    rw [maskWeight_succ] at hw
    have h1 := good_fst k n W Φ h
    by_cases hs0 : s 0 = true
    · rw [hs0] at hw
      simp only [if_true] at hw
      have t2 := good_cmul k n W c.2 _ h1 (fun i => s i.succ) (by omega)
      have t1 : IsDiffOp (n + m)
          (fun b => evalMask k (fun i => s i.succ) (iterMul k c.1 (Φ b).2)) := by
        rcases m with _ | m'
        · refine dop_congr (fun b => ?_) (dop_const0 _)
          rw [evalMask_w0 k _ _ (by omega), baseProj_mul, hc, zero_mul]
        · have := good_aug k (n + 1) (W - 1) c.1 _ hc
            (good_snd k n W (W - 1) Φ h (by omega)) (fun i => s i.succ) m' (by omega) (by omega)
          exact dop_eq (by omega) this
      have t3 := dop_add _ _ _ t1 (dop_eq (by omega) t2)
      refine dop_congr (fun b => ?_) t3
      rw [iterMul_succ, evalMask_succ, if_pos hs0, evalMask_add]
    · simp only [hs0, Bool.false_eq_true, if_false, zero_add] at hw
      have t1 := good_aug k n W c.1 _ hc h1 (fun i => s i.succ) m hw hm
      refine dop_congr (fun b => ?_) t1
      rw [iterMul_succ, evalMask_succ, if_neg hs0]

theorem sec_good (k : ℕ) (φ : A → IterDual A k) (hφ : IsIterTangentSec k φ) :
    ∀ W, Good k 0 W φ := by
  obtain ⟨_, _, _, hmul, hbase⟩ := hφ
  intro W
  induction W with
  | zero => intro s hs; omega
  | succ W ih =>
    intro s hs
    rcases hw : maskWeight k s with _ | m
    · refine dop_congr (fun b => ?_) dop_id
      rw [evalMask_w0 k s _ hw, hbase]
    · refine dop_eq (show 0 + m + 1 = 0 + (m + 1) by omega) ?_
      rw [dop_succ_iff]; intro a
      have := good_aug k 0 W (iterAdd k (φ a) (iterC k (-a))) φ
        (by rw [baseProj_add, hbase, baseProj_C]; ring) ih s m hw (by omega)
      refine dop_congr (fun b => ?_) this
      rw [evalMask_mul_addL, evalMask_mul_C, hmul a b]; ring

theorem part1 (k : ℕ) (φ : A → IterDual A k) (hφ : IsIterTangentSec k φ) (s : Fin k → Bool) :
    IsDiffOp (maskWeight k s) (fun a => evalMask k s (φ a)) := by
  have := sec_good k φ hφ (maskWeight k s + 1) s (by omega)
  rwa [zero_add] at this

/-! derivation lifts -/

theorem der_zero (D : A → A) (hD : IsDerivation D) : D 0 = 0 := by
  have := hD.1 0 0; simpa using this

theorem der_one (D : A → A) (hD : IsDerivation D) : D 1 = 0 := by
  have := hD.2 1 1; simpa using this

theorem derLift_sec : ∀ (k : ℕ) (Ds : Fin k → A → A), (∀ i, IsDerivation (Ds i)) →
    IsIterTangentSec k (derLift k Ds)
  | 0, _, _ => ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  | k + 1, Ds, hDs => by
    obtain ⟨z, o, ad, mu, ba⟩ := derLift_sec k (fun i => Ds i.succ) (fun i => hDs i.succ)
    have hD := hDs 0
    refine ⟨?_, ?_, fun a b => ?_, fun a b => ?_, fun a => ?_⟩
    · show (derLift k _ 0, derLift k _ (Ds 0 0)) = (iterZero k, iterZero k)
      rw [der_zero _ hD, z]
    · show (derLift k _ 1, derLift k _ (Ds 0 1)) = (iterOne k, iterZero k)
      rw [der_one _ hD, z, o]
    · show (derLift k _ (a + b), derLift k _ (Ds 0 (a + b))) =
        (iterAdd k (derLift k _ a) (derLift k _ b),
          iterAdd k (derLift k _ (Ds 0 a)) (derLift k _ (Ds 0 b)))
      rw [hD.1, ad, ad]
    · show (derLift k _ (a * b), derLift k _ (Ds 0 (a * b))) =
        (iterMul k (derLift k _ a) (derLift k _ b),
          iterAdd k (iterMul k (derLift k _ a) (derLift k _ (Ds 0 b)))
            (iterMul k (derLift k _ (Ds 0 a)) (derLift k _ b)))
      rw [hD.2, mu, ad, mu, mu]
    · exact ba a

theorem evalMask_derLift : ∀ (k : ℕ) (Ds : Fin k → A → A) (s : Fin k → Bool) (a : A),
    evalMask k s (derLift k Ds a) = compMask k s Ds a
  | 0, _, _, _ => rfl
  | k + 1, Ds, s, a => by
    rw [evalMask_succ]
    show _ = if s 0 then _ else _
    split_ifs
    · exact evalMask_derLift k _ _ _
    · exact evalMask_derLift k _ _ _

theorem part2 (k : ℕ) (Ds : Fin k → A → A) (hDs : ∀ i : Fin k, IsDerivation (Ds i)) :
      IsIterTangentSec k (derLift k Ds) ∧
      (∀ (s : Fin k → Bool) (a : A), evalMask k s (derLift k Ds a) = compMask k s Ds a) ∧
      (∀ s : Fin k → Bool, IsDiffOp (maskWeight k s) (compMask k s Ds)) :=
  ⟨derLift_sec k Ds hDs, evalMask_derLift k Ds, fun s =>
    dop_congr (fun a => evalMask_derLift k Ds s a) (part1 k _ (derLift_sec k Ds hDs) s)⟩

/-! diagonal Weil -/

/-- convolution -/
def conv (f g : ℕ → A) (m : ℕ) : A := sumNat (fun i => f i * g (m - i)) (m + 1)

theorem diagWeil_succ (k : ℕ) (f : ℕ → A) :
    diagWeil (k + 1) f = (diagWeil k f, diagWeil k (fun m => ((m + 1 : ℕ) : A) * f (m + 1))) :=
  rfl

theorem dW_congr : ∀ (k : ℕ) (f g : ℕ → A), (∀ m ≤ k, f m = g m) → diagWeil k f = diagWeil k g
  | 0, f, g, h => h 0 le_rfl
  | k + 1, f, g, h => by
    rw [diagWeil_succ, diagWeil_succ, dW_congr k f g (fun m hm => h m (by omega)),
      dW_congr k (fun m => ((m + 1 : ℕ) : A) * f (m + 1)) (fun m => ((m + 1 : ℕ) : A) * g (m + 1))
        (fun m hm => by rw [h (m + 1) (by omega)])]

theorem dW_add : ∀ (k : ℕ) (f g : ℕ → A),
    diagWeil k (fun m => f m + g m) = iterAdd k (diagWeil k f) (diagWeil k g)
  | 0, _, _ => rfl
  | k + 1, f, g => by
    rw [diagWeil_succ, diagWeil_succ, diagWeil_succ, iterAdd_succ]
    have e : (fun m => ((m + 1 : ℕ) : A) * (f (m + 1) + g (m + 1))) =
        fun m => ((m + 1 : ℕ) : A) * f (m + 1) + ((m + 1 : ℕ) : A) * g (m + 1) :=
      funext fun m => mul_add _ _ _
    rw [e, dW_add k f g, dW_add k]

theorem conv_leib (f g : ℕ → A) (m : ℕ) :
    ((m + 1 : ℕ) : A) * conv f g (m + 1) =
      conv f (fun j => ((j + 1 : ℕ) : A) * g (j + 1)) m +
        conv (fun j => ((j + 1 : ℕ) : A) * f (j + 1)) g m := by
  simp only [conv, sumNat_range]
  have e1 : ∑ i ∈ Finset.range (m + 1), f i * (((m - i + 1 : ℕ) : A) * g (m - i + 1)) =
      ∑ i ∈ Finset.range (m + 1 + 1), ((m + 1 - i : ℕ) : A) * (f i * g (m + 1 - i)) := by
    rw [Finset.sum_range_succ _ (m + 1)]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have : m - i + 1 = m + 1 - i := by omega
    rw [this]; ring
  have e2 : ∑ i ∈ Finset.range (m + 1), ((i + 1 : ℕ) : A) * f (i + 1) * g (m - i) =
      ∑ i ∈ Finset.range (m + 1 + 1), ((i : ℕ) : A) * (f i * g (m + 1 - i)) := by
    rw [Finset.sum_range_succ' _ (m + 1)]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have : m + 1 - (i + 1) = m - i := by omega
    rw [this]; ring
  rw [e1, e2, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' : i ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have : ((m + 1 - i : ℕ) : A) + (i : A) = ((m + 1 : ℕ) : A) := by
    rw [← Nat.cast_add, Nat.sub_add_cancel hi']
  rw [← add_mul, this]

theorem dW_mul : ∀ (k : ℕ) (f g : ℕ → A),
    diagWeil k (conv f g) = iterMul k (diagWeil k f) (diagWeil k g)
  | 0, f, g => by
    show conv f g 0 = f 0 * g 0
    simp [conv, sumNat]
  | k + 1, f, g => by
    rw [diagWeil_succ, diagWeil_succ, diagWeil_succ, iterMul_succ]
    have e : (fun m => ((m + 1 : ℕ) : A) * conv f g (m + 1)) = fun m =>
        conv f (fun j => ((j + 1 : ℕ) : A) * g (j + 1)) m +
          conv (fun j => ((j + 1 : ℕ) : A) * f (j + 1)) g m :=
      funext fun m => conv_leib f g m
    rw [e, dW_add, dW_mul k f g, dW_mul k, dW_mul k]

theorem dW_zero : ∀ (k : ℕ), diagWeil k (fun _ => (0 : A)) = iterZero k
  | 0 => rfl
  | k + 1 => by
    rw [diagWeil_succ]
    have e : (fun m : ℕ => ((m + 1 : ℕ) : A) * 0) = fun _ => 0 := funext fun m => mul_zero _
    rw [e, dW_zero k]; rfl

theorem dW_one : ∀ (k : ℕ), diagWeil k (fun m => if m = 0 then (1 : A) else 0) = iterOne k
  | 0 => rfl
  | k + 1 => by
    rw [diagWeil_succ]
    have e : (fun m : ℕ => ((m + 1 : ℕ) : A) * (if m + 1 = 0 then (1 : A) else 0)) =
        fun _ => 0 := funext fun m => by simp
    rw [e, dW_zero k, dW_one k]; rfl

theorem dW_base : ∀ (k : ℕ) (f : ℕ → A), baseProj k (diagWeil k f) = f 0
  | 0, _ => rfl
  | k + 1, f => by rw [diagWeil_succ, baseProj_succ]; exact dW_base k f

theorem dW_eval : ∀ (k : ℕ) (s : Fin k → Bool) (f : ℕ → A),
    evalMask k s (diagWeil k f) = ((natFact (maskWeight k s) : ℕ) : A) * f (maskWeight k s)
  | 0, _, f => by simp [natFact, maskWeight]; rfl
  | k + 1, s, f => by
    rw [evalMask_succ, maskWeight_succ, diagWeil_succ]
    by_cases hs0 : s 0 = true
    · simp only [hs0, if_true]
      rw [dW_eval k]
      rw [show 1 + maskWeight k (fun i => s i.succ) = maskWeight k (fun i => s i.succ) + 1 by ring]
      show _ = (((maskWeight k (fun i => s i.succ) + 1) *
        natFact (maskWeight k (fun i => s i.succ)) : ℕ) : A) * _
      push_cast; ring
    · simp only [hs0, Bool.false_eq_true, if_false, zero_add]
      exact dW_eval k _ f

theorem part3 (k : ℕ) (H : ℕ → A → A) (hH : IsHasseSchmidt k H) :
      IsIterTangentSec k (diagEmbed k H) ∧
      (∀ (s : Fin k → Bool) (a : A),
        evalMask k s (diagEmbed k H a) =
          ((natFact (maskWeight k s) : Nat) : A) * H (maskWeight k s) a) ∧
      (∀ m : Nat, m ≤ k → IsDiffOp m (H m)) := by
  obtain ⟨h0, hz, ho, hadd, hmul⟩ := hH
  refine ⟨⟨?_, ?_, fun a b => ?_, fun a b => ?_, fun a => ?_⟩, fun s a => dW_eval k s _,
    hs_order k H ⟨h0, hz, ho, hadd, hmul⟩⟩
  · rw [← dW_zero k]; exact dW_congr k _ _ (fun m hm => hz m hm)
  · rw [← dW_one k]
    refine dW_congr k _ _ (fun m hm => ?_)
    rcases m with _ | m
    · simp [h0]
    · simp [ho (m + 1) (by omega) hm]
  · unfold diagEmbed; rw [← dW_add]
    exact dW_congr k _ _ (fun m hm => hadd m hm a b)
  · unfold diagEmbed; rw [← dW_mul]
    exact dW_congr k _ _ (fun m hm => hmul m hm a b)
  · unfold diagEmbed; rw [dW_base]; exact h0 a

theorem part4 (φ : A → IterDual A 2) (hφ : IsIterTangentSec 2 φ) (a b : A) :
    evalMask 2 (fun _ => true) (φ (a * b)) - a * evalMask 2 (fun _ => true) (φ b) -
        evalMask 2 (fun _ => true) (φ a) * b =
      evalMask 2 (fun i : Fin 2 => i.1 == 0) (φ a) * evalMask 2 (fun i : Fin 2 => i.1 == 1) (φ b) +
      evalMask 2 (fun i : Fin 2 => i.1 == 1) (φ a) * evalMask 2 (fun i : Fin 2 => i.1 == 0) (φ b) := by
  obtain ⟨_, _, _, hmul, hbase⟩ := hφ
  have ha := hbase a
  have hb := hbase b
  rw [hmul]
  generalize φ a = x at ha ⊢
  generalize φ b = y at hb ⊢
  obtain ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩ := x
  obtain ⟨⟨y1, y2⟩, ⟨y3, y4⟩⟩ := y
  change x1 = a at ha
  change y1 = b at hb
  subst ha; subst hb
  change (x1 * y4 + x2 * y3 + (x3 * y2 + x4 * y1)) - x1 * y4 - x4 * y1 = x3 * y2 + x2 * y3
  ring

theorem part5 (H : Nat → A → A) (hH : IsHasseSchmidt 2 H) (a b : A) :
    H 2 (a * b) - a * H 2 b - H 2 a * b = H 1 a * H 1 b := by
  rw [hH.2.2.2.2 2 le_rfl a b]
  simp [sumNat, hH.1]
  ring

theorem part6 (X Y : A) (ev0 : A → Int) (dX dY : A → A) (hc : IsCoordDiffRing A X Y ev0 dX dY) :
      IsDiffOp 2 (fun a => dX (dX a) + dY (dY a)) ∧
      (∀ a : A, dX (dX a) + dY (dY a) =
        evalMask 2 (fun _ => true) (derLift 2 (fun _ => dX) a) +
          evalMask 2 (fun _ => true) (derLift 2 (fun _ => dY) a)) ∧
      ¬ ∃ H : Nat → A → A, IsHasseSchmidt 2 H ∧ ∀ a : A, H 2 a = dX (dX a) + dY (dY a) := by
  obtain ⟨e1, eadd, emul, eX, eY, hX, hY, xx, xy, yx, yy⟩ := hc
  have oX := (part2 2 (fun _ => dX) (fun _ => hX)).2.2 (fun _ => true)
  have oY := (part2 2 (fun _ => dY) (fun _ => hY)).2.2 (fun _ => true)
  have hw : maskWeight 2 (fun _ : Fin 2 => true) = 2 := rfl
  rw [hw] at oX oY
  refine ⟨dop_add 2 _ _ oX oY, fun a => rfl, ?_⟩
  rintro ⟨H, hH, hH2⟩
  have hX0 := der_zero _ hX
  have hX1 := der_one _ hX
  have hY0 := der_zero _ hY
  have hY1 := der_one _ hY
  have l1 : dX (dX X) + dY (dY X) = 0 := by rw [xx, yx, hX1, hY0, add_zero]
  have l2 : dX (dX Y) + dY (dY Y) = 0 := by rw [xy, yy, hX0, hY1, add_zero]
  have l3 : dX (dX (X * X)) + dY (dY (X * X)) = 2 := by
    simp only [hX.2, hY.2, hX.1, hY.1, xx, xy, yx, yy, hX0, hX1, hY0, hY1, mul_one, one_mul,
      mul_zero, zero_mul, add_zero, zero_add]
    norm_num
  have l4 : dX (dX (Y * Y)) + dY (dY (Y * Y)) = 2 := by
    simp only [hX.2, hY.2, hX.1, hY.1, xx, xy, yx, yy, hX0, hX1, hY0, hY1, mul_one, one_mul,
      mul_zero, zero_mul, add_zero, zero_add]
    norm_num
  have l5 : dX (dX (X * Y)) + dY (dY (X * Y)) = 0 := by
    simp only [hX.2, hY.2, hX.1, hY.1, xx, xy, yx, yy, hX0, hX1, hY0, hY1, mul_one, one_mul,
      mul_zero, zero_mul, add_zero, zero_add]
  have q1 := part5 H hH X X
  have q2 := part5 H hH Y Y
  have q3 := part5 H hH X Y
  rw [hH2, hH2, l3, l1] at q1
  rw [hH2, hH2, l4, l2] at q2
  rw [hH2, hH2, hH2, l5, l1, l2] at q3
  have h4 : (4 : A) = 0 := by
    linear_combination (H 1 Y * H 1 Y) * q1 + 2 * q2 - (H 1 X * H 1 Y) * q3
  have ev00 : ev0 0 = 0 := by have := eadd 0 0; simp at this; linarith
  have : ev0 4 = 4 := by
    rw [show (4 : A) = 1 + 1 + 1 + 1 by norm_num, eadd, eadd, eadd, e1]; norm_num
  rw [h4, ev00] at this
  norm_num at this

end

theorem part7 : ∃ (A : Type) (_ : CommRing A) (X Y : A) (ev0 : A → Int) (dX dY : A → A),
    IsCoordDiffRing A X Y ev0 dX dY := by
  refine ⟨MvPolynomial (Fin 2) ℤ, inferInstance, MvPolynomial.X 0, MvPolynomial.X 1,
    fun p => MvPolynomial.eval 0 p, fun p => MvPolynomial.pderiv 0 p,
    fun p => MvPolynomial.pderiv 1 p, ?_⟩
  refine ⟨by simp, fun a b => by simp, fun a b => by simp, by simp, by simp, ⟨fun a b => by simp,
    fun a b => ?_⟩, ⟨fun a b => by simp, fun a b => ?_⟩, by simp, by simp, by simp, by simp⟩
  · simp only [Derivation.leibniz, smul_eq_mul]; ring
  · simp only [Derivation.leibniz, smul_eq_mul]; ring

end OMA.Y468506

open OMA.Y468506 in
theorem OMA.solution : type_of% @OMA.S_mo_468506.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, part7⟩
  · intro A _ k φ hφ s; exact part1 k φ hφ s
  · intro A _ k Ds hDs; exact part2 k Ds hDs
  · intro A _ k H hH; exact part3 k H hH
  · intro A _ φ hφ s01 s10 s11 a b; exact part4 φ hφ a b
  · intro A _ H hH a b; exact part5 H hH a b
  · intro A _ X Y ev0 dX dY hc lap DX DY s11; exact part6 X Y ev0 dX dY hc
