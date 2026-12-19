import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

namespace OMA.S_mo_320362

noncomputable section

universe u

/-- The continuous bidual `A''` of a complex normed space `A`. -/
def Bidual (A : Type u) [NormedAddCommGroup A] [NormedSpace ℂ A] : Type u :=
  StrongDual ℂ (StrongDual ℂ A)

instance (A : Type u) [NormedAddCommGroup A] [NormedSpace ℂ A] :
    NormedAddCommGroup (Bidual A) :=
  inferInstanceAs (NormedAddCommGroup (StrongDual ℂ (StrongDual ℂ A)))

instance (A : Type u) [NormedAddCommGroup A] [NormedSpace ℂ A] :
    NormedSpace ℂ (Bidual A) :=
  inferInstanceAs (NormedSpace ℂ (StrongDual ℂ (StrongDual ℂ A)))

/-- View an element of `Bidual A` as a continuous linear functional on `StrongDual ℂ A`. -/
def Bidual.toDual {A : Type u} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (F : Bidual A) : StrongDual ℂ (StrongDual ℂ A) := F

/-- Multiplication on a complex normed algebra as a bounded bilinear map. -/
def mulCLM (A : Type u) [NormedRing A] [NormedAlgebra ℂ A] : A →L[ℂ] A →L[ℂ] A :=
  LinearMap.mkContinuous₂ (LinearMap.mul ℂ A) 1 (fun a b => by
    simp only [LinearMap.mul_apply', one_mul]
    exact norm_mul_le a b)

/-- Left action of `A` on `A'`: `(leftDualAct f a) b = f (a * b)`. -/
def leftDualAct {A : Type u} [NormedRing A] [NormedAlgebra ℂ A]
    (f : StrongDual ℂ A) (a : A) : StrongDual ℂ A :=
  LinearMap.mkContinuous
    ({ toFun := fun b => f (a * b)
       map_add' := fun b₁ b₂ => by rw [mul_add, map_add]
       map_smul' := fun c b => by
         simp only [RingHom.id_apply, mul_smul_comm, map_smul] } : A →ₗ[ℂ] ℂ)
    (‖f‖ * ‖a‖)
    (fun b => by
      calc ‖f (a * b)‖ ≤ ‖f‖ * ‖a * b‖ := f.le_opNorm (a * b)
        _ ≤ ‖f‖ * (‖a‖ * ‖b‖) := mul_le_mul_of_nonneg_left (norm_mul_le a b) (norm_nonneg f)
        _ = ‖f‖ * ‖a‖ * ‖b‖ := (mul_assoc _ _ _).symm)

/-- Action of `A''` on `A'`: `(bidualAct G f) a = G (leftDualAct f a)`. -/
def bidualAct {A : Type u} [NormedRing A] [NormedAlgebra ℂ A]
    (G : Bidual A) (f : StrongDual ℂ A) : StrongDual ℂ A :=
  LinearMap.mkContinuous
    ({ toFun := fun a => G.toDual (leftDualAct f a)
       map_add' := fun a₁ a₂ => by
         have h : leftDualAct f (a₁ + a₂) = leftDualAct f a₁ + leftDualAct f a₂ := by
           ext b; simp [leftDualAct, add_mul]
         rw [h, map_add]
       map_smul' := fun c a => by
         have h : leftDualAct f (c • a) = c • leftDualAct f a := by
           ext b; simp [leftDualAct]
         simp only [RingHom.id_apply, h, map_smul] } : A →ₗ[ℂ] ℂ)
    (‖G.toDual‖ * ‖f‖)
    (fun a => by
      have hle : ‖leftDualAct f a‖ ≤ ‖f‖ * ‖a‖ :=
        LinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg f) (norm_nonneg a)) _
      calc ‖G.toDual (leftDualAct f a)‖ ≤ ‖G.toDual‖ * ‖leftDualAct f a‖ := G.toDual.le_opNorm _
        _ ≤ ‖G.toDual‖ * (‖f‖ * ‖a‖) := mul_le_mul_of_nonneg_left hle (norm_nonneg G.toDual)
        _ = ‖G.toDual‖ * ‖f‖ * ‖a‖ := (mul_assoc _ _ _).symm)

/-- Raw first Arens product `F ⋆ G : Bidual A`. -/
def arensMul {A : Type u} [NormedRing A] [NormedAlgebra ℂ A]
    (F G : Bidual A) : Bidual A :=
  LinearMap.mkContinuous
    ({ toFun := fun (f : StrongDual ℂ A) => F.toDual (bidualAct G f)
       map_add' := fun f₁ f₂ => by
         have h : bidualAct G (f₁ + f₂) = bidualAct G f₁ + bidualAct G f₂ := by
           ext a
           have h' : leftDualAct (f₁ + f₂) a = leftDualAct f₁ a + leftDualAct f₂ a := by
             ext b; simp [leftDualAct]
           simp only [bidualAct, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
             AddHom.coe_mk, h', map_add, add_apply]
         rw [h, map_add]
       map_smul' := fun c f => by
         have h : bidualAct G (c • f) = c • bidualAct G f := by
           ext a
           have h' : leftDualAct (c • f) a = c • leftDualAct f a := by
             ext b; simp [leftDualAct]
           simp only [bidualAct, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
             AddHom.coe_mk, h', map_smul, smul_apply]
         simp only [RingHom.id_apply, h, map_smul] } : StrongDual ℂ A →ₗ[ℂ] ℂ)
    (‖F‖ * ‖G‖)
    (fun f => by
      have hle : ‖bidualAct G f‖ ≤ ‖G‖ * ‖f‖ :=
        LinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg G) (norm_nonneg f)) _
      calc ‖F.toDual (bidualAct G f)‖ ≤ ‖F‖ * ‖bidualAct G f‖ := F.toDual.le_opNorm _
        _ ≤ ‖F‖ * (‖G‖ * ‖f‖) := mul_le_mul_of_nonneg_left hle (norm_nonneg F)
        _ = ‖F‖ * ‖G‖ * ‖f‖ := (mul_assoc _ _ _).symm)

/-- The first Arens product on the bidual `A''` as a bounded bilinear map. -/
def arensMulCLM (A : Type u) [NormedRing A] [NormedAlgebra ℂ A] :
    Bidual A →L[ℂ] Bidual A →L[ℂ] Bidual A :=
  LinearMap.mkContinuous₂
    ({ toFun := fun (F : Bidual A) =>
        ({ toFun := fun (G : Bidual A) => arensMul F G
           map_add' := fun G₁ G₂ => by
             change (arensMul F (G₁ + G₂)).toDual = (arensMul F G₁).toDual + (arensMul F G₂).toDual
             ext f
             have h : bidualAct (G₁ + G₂) f = bidualAct G₁ f + bidualAct G₂ f := by
               ext a
               change (G₁.toDual + G₂.toDual) (leftDualAct f a) =
                 G₁.toDual (leftDualAct f a) + G₂.toDual (leftDualAct f a)
               rfl
             simp only [arensMul, Bidual.toDual, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
               AddHom.coe_mk, h, add_apply]
             exact F.toDual.map_add _ _
           map_smul' := fun c G => by
             change (arensMul F (c • G)).toDual = c • (arensMul F G).toDual
             ext f
             have h : bidualAct (c • G) f = c • bidualAct G f := by
               ext a
               change (c • G.toDual) (leftDualAct f a) = c * G.toDual (leftDualAct f a)
               rfl
             simp only [arensMul, Bidual.toDual, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
               AddHom.coe_mk, h, smul_apply]
             exact F.toDual.map_smul _ _ } : Bidual A →ₗ[ℂ] Bidual A)
       map_add' := fun F₁ F₂ => by
         ext G
         change (arensMul (F₁ + F₂) G).toDual = (arensMul F₁ G).toDual + (arensMul F₂ G).toDual
         ext f
         change (F₁.toDual + F₂.toDual) (bidualAct G f) =
           F₁.toDual (bidualAct G f) + F₂.toDual (bidualAct G f)
         rfl
       map_smul' := fun c F => by
         ext G
         change (arensMul (c • F) G).toDual = c • (arensMul F G).toDual
         ext f
         change (c • F.toDual) (bidualAct G f) = c * F.toDual (bidualAct G f)
         rfl } : Bidual A →ₗ[ℂ] Bidual A →ₗ[ℂ] Bidual A)
    1
    (fun F G => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      exact LinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg F) (norm_nonneg G)) _)

/-- Raw evaluation functional `a ↦ (f ↦ f a)` in `Bidual A`. -/
def evalBidualVal {A : Type u} [NormedAddCommGroup A] [NormedSpace ℂ A] (a : A) : Bidual A :=
  LinearMap.mkContinuous
    ({ toFun := fun (f : StrongDual ℂ A) => f a
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : StrongDual ℂ A →ₗ[ℂ] ℂ)
    ‖a‖
    (fun f => by
      rw [mul_comm]
      exact f.le_opNorm a)

/-- The canonical isometric evaluation embedding `A →L[ℂ] A''`. -/
def evalBidual (A : Type u) [NormedAddCommGroup A] [NormedSpace ℂ A] : A →L[ℂ] Bidual A :=
  LinearMap.mkContinuous
    ({ toFun := fun (a : A) => evalBidualVal a
       map_add' := fun a₁ a₂ => by
         change (evalBidualVal (a₁ + a₂)).toDual = (evalBidualVal a₁).toDual + (evalBidualVal a₂).toDual
         ext f
         simp [evalBidualVal, Bidual.toDual]
       map_smul' := fun c a => by
         change (evalBidualVal (c • a)).toDual = c • (evalBidualVal a).toDual
         ext f
         simp [evalBidualVal, Bidual.toDual] } : A →ₗ[ℂ] Bidual A)
    1
    (fun a => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      exact LinearMap.mkContinuous_norm_le _ (norm_nonneg a) _)

/-- A continuous multiplicative linear functional on `A`, giving a continuous complex module
structure on `ℂ`. -/
structure ContinuousChar (A : Type u) [NormedRing A] [NormedAlgebra ℂ A] where
  toCLM : StrongDual ℂ A
  map_mul' : ∀ a b : A, toCLM (a * b) = toCLM a * toCLM b

/-- Canonical weak*-continuous extension of a continuous character `χ : A → ℂ` to `A''`. -/
def extChar {A : Type u} [NormedRing A] [NormedAlgebra ℂ A]
    (χ : ContinuousChar A) : StrongDual ℂ (Bidual A) :=
  LinearMap.mkContinuous
    ({ toFun := fun (F : Bidual A) => F.toDual χ.toCLM
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : Bidual A →ₗ[ℂ] ℂ)
    ‖χ.toCLM‖
    (fun (F : Bidual A) => by
      rw [mul_comm]
      exact F.toDual.le_opNorm χ.toCLM)

/-- Continuous `n`-cochains on a complex normed space `B` with complex coefficients. -/
def Cochain (B : Type u) [NormedAddCommGroup B] [NormedSpace ℂ B] (n : ℕ) : Type u :=
  ContinuousMultilinearMap ℂ (fun _ : Fin n => B) ℂ

instance (B : Type u) [NormedAddCommGroup B] [NormedSpace ℂ B] (n : ℕ) :
    NormedAddCommGroup (Cochain B n) :=
  inferInstanceAs (NormedAddCommGroup (ContinuousMultilinearMap ℂ (fun _ : Fin n => B) ℂ))

instance (B : Type u) [NormedAddCommGroup B] [NormedSpace ℂ B] (n : ℕ) :
    NormedSpace ℂ (Cochain B n) :=
  inferInstanceAs (NormedSpace ℂ (ContinuousMultilinearMap ℂ (fun _ : Fin n => B) ℂ))

/-- View a `Cochain B n` as a `ContinuousMultilinearMap`. -/
def Cochain.toCMM {B : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B] {n : ℕ}
    (φ : Cochain B n) : ContinuousMultilinearMap ℂ (fun _ : Fin n => B) ℂ := φ

/-- Merge entries `i` and `i + 1` of a tuple `Fin (n + 1) → B` using `mul`. -/
def mergeVec {B : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (mul : B →L[ℂ] B →L[ℂ] B) {n : ℕ} (i : Fin n)
    (x : Fin (n + 1) → B) : Fin n → B :=
  fun j =>
    if j.1 < i.1 then x j.castSucc
    else if j.1 = i.1 then mul (x i.castSucc) (x i.succ)
    else x j.succ

/-- Continuous Hochschild coboundary `δ^n : C^n(B, ℂ) → C^{n+1}(B, ℂ)` with respect to
bounded multiplication `mul` and left/right complex characters `χL, χR`. -/
def hochschildDiff {B : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (mul : B →L[ℂ] B →L[ℂ] B) (χL χR : StrongDual ℂ B) (n : ℕ) :
    Cochain B n →ₗ[ℂ] Cochain B (n + 1) where
  toFun φ :=
    have hmerge_lt : ∀ [DecidableEq (Fin (n + 1))] (x : Fin (n + 1) → B) (i : Fin n)
        (k : Fin (n + 1)) (hlt : k.1 < i.1) (w : B),
        mergeVec mul i (Function.update x k w) =
          Function.update (mergeVec mul i x) ⟨k.1, lt_trans hlt i.2⟩ w := by
      intro _ x i k hlt w
      ext j
      by_cases hj : j = ⟨k.1, lt_trans hlt i.2⟩
      · subst hj
        have hks : (⟨k.1, lt_trans hlt i.2⟩ : Fin n).castSucc = k := Fin.ext rfl
        rw [Function.update_self]
        unfold mergeVec
        rw [if_pos hlt, hks, Function.update_self]
      · rw [Function.update_of_ne hj]
        have hjne : j.1 ≠ k.1 := fun h => hj (Fin.ext h)
        unfold mergeVec
        split_ifs with h1 h2
        · rw [Function.update_of_ne (fun h => hjne (congrArg Fin.val h))]
        · rw [Function.update_of_ne (fun h => by have := congrArg Fin.val h; simp at this; omega),
              Function.update_of_ne (fun h => by have := congrArg Fin.val h; simp at this; omega)]
        · rw [Function.update_of_ne (fun h => by have := congrArg Fin.val h; simp at this; omega)]
    have hmerge_eq1 : ∀ [DecidableEq (Fin (n + 1))] (x : Fin (n + 1) → B) (i : Fin n) (w : B),
        mergeVec mul i (Function.update x i.castSucc w) =
          Function.update (mergeVec mul i x) i (mul w (x i.succ)) := by
      intro _ x i w
      ext j
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self]
        unfold mergeVec
        rw [if_neg (lt_irrefl _), if_pos rfl, Function.update_self,
            Function.update_of_ne (fun h => by have := congrArg Fin.val h; simp at this)]
      · rw [Function.update_of_ne hj]
        unfold mergeVec
        split_ifs with h1 h2
        · rw [Function.update_of_ne (fun h => hj (Fin.castSucc_injective _ h))]
        · exact absurd (Fin.ext h2) hj
        · rw [Function.update_of_ne (fun h => by have := congrArg Fin.val h; simp at this; omega)]
    have hmerge_eq2 : ∀ [DecidableEq (Fin (n + 1))] (x : Fin (n + 1) → B) (i : Fin n) (w : B),
        mergeVec mul i (Function.update x i.succ w) =
          Function.update (mergeVec mul i x) i (mul (x i.castSucc) w) := by
      intro _ x i w
      ext j
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self]
        unfold mergeVec
        rw [if_neg (lt_irrefl _), if_pos rfl, Function.update_self,
            Function.update_of_ne (fun h => by have := congrArg Fin.val h; simp at this)]
      · rw [Function.update_of_ne hj]
        unfold mergeVec
        split_ifs with h1 h2
        · rw [Function.update_of_ne (fun h => by have := congrArg Fin.val h; simp at this; omega)]
        · exact absurd (Fin.ext h2) hj
        · rw [Function.update_of_ne (fun h => hj (Fin.succ_injective _ h))]
    have hmerge_gt : ∀ [DecidableEq (Fin (n + 1))] (x : Fin (n + 1) → B) (i : Fin n)
        (k : Fin (n + 1)) (hgt : i.1 + 1 < k.1) (w : B),
        mergeVec mul i (Function.update x k w) =
          Function.update (mergeVec mul i x) ⟨k.1 - 1, by omega⟩ w := by
      intro _ x i k hgt w
      ext j
      by_cases hj : j = ⟨k.1 - 1, by omega⟩
      · subst hj
        have hks : (⟨k.1 - 1, by omega⟩ : Fin n).succ = k := Fin.ext (by simp; omega)
        rw [Function.update_self]
        unfold mergeVec
        rw [if_neg (by dsimp; omega), if_neg (by dsimp; omega), hks, Function.update_self]
      · rw [Function.update_of_ne hj]
        unfold mergeVec
        split_ifs with h1 h2
        · rw [Function.update_of_ne (fun h => by have := congrArg Fin.val h; simp at this; omega)]
        · rw [Function.update_of_ne (fun h => by have := congrArg Fin.val h; simp at this; omega),
              Function.update_of_ne (fun h => by have := congrArg Fin.val h; simp at this; omega)]
        · rw [Function.update_of_ne (fun h => hj (Fin.ext (by
            have hval : j.1 + 1 = k.1 := by simpa using congrArg Fin.val h
            dsimp; omega)))]
    (MultilinearMap.mkContinuous
      ({ toFun := fun x =>
          χL (x 0) * φ.toCMM (Fin.tail x)
          + ∑ i : Fin n, (-1 : ℂ) ^ (i.1 + 1) * φ.toCMM (mergeVec mul i x)
          + (-1 : ℂ) ^ (n + 1) * φ.toCMM (Fin.init x) * χR (x (Fin.last n))
         map_update_add' := fun x k u v => by
          have h0 :
              χL (Function.update x k (u + v) 0) * φ.toCMM (Fin.tail (Function.update x k (u + v))) =
              χL (Function.update x k u 0) * φ.toCMM (Fin.tail (Function.update x k u)) +
              χL (Function.update x k v 0) * φ.toCMM (Fin.tail (Function.update x k v)) := by
            refine Fin.cases ?_ ?_ k
            · have htail0 : ∀ w, Fin.tail (Function.update x 0 w) = Fin.tail x := fun w => by
                ext m; simp [Fin.tail]
              simp only [Function.update_self, htail0, map_add, add_mul]
            · intro j
              have htail : ∀ w, Fin.tail (Function.update x j.succ w) =
                  Function.update (Fin.tail x) j w := fun w => by
                ext m
                by_cases hm : m = j
                · subst hm; simp [Fin.tail]
                · rw [Fin.tail, Function.update_of_ne (fun h => hm (Fin.succ_injective _ h)),
                      Function.update_of_ne hm]; rfl
              simp only [Function.update_of_ne (Fin.succ_ne_zero j).symm, htail,
                φ.toCMM.map_update_add, mul_add]
          have hlast :
              (-1 : ℂ) ^ (n + 1) * φ.toCMM (Fin.init (Function.update x k (u + v))) *
                χR (Function.update x k (u + v) (Fin.last n)) =
              (-1 : ℂ) ^ (n + 1) * φ.toCMM (Fin.init (Function.update x k u)) *
                χR (Function.update x k u (Fin.last n)) +
              (-1 : ℂ) ^ (n + 1) * φ.toCMM (Fin.init (Function.update x k v)) *
                χR (Function.update x k v (Fin.last n)) := by
            refine Fin.lastCases ?_ ?_ k
            · have hinit : ∀ w, Fin.init (Function.update x (Fin.last n) w) = Fin.init x := by
                intro w; ext m; simp [Fin.init]
              simp only [Function.update_self, hinit, map_add, mul_add]
            · intro j
              have hinit : ∀ w, Fin.init (Function.update x j.castSucc w) =
                  Function.update (Fin.init x) j w := fun w => by
                ext m
                by_cases hm : m = j
                · subst hm; simp [Fin.init]
                · rw [Fin.init, Function.update_of_ne (fun h => hm (Fin.castSucc_injective _ h)),
                      Function.update_of_ne hm]; rfl
              simp only [Function.update_of_ne (Fin.castSucc_lt_last j).ne', hinit,
                φ.toCMM.map_update_add, mul_add, add_mul]
          have hmid : ∀ i : Fin n,
              φ.toCMM (mergeVec mul i (Function.update x k (u + v))) =
              φ.toCMM (mergeVec mul i (Function.update x k u)) +
              φ.toCMM (mergeVec mul i (Function.update x k v)) := by
            intro i
            by_cases hlt : k.1 < i.1
            · rw [hmerge_lt x i k hlt, hmerge_lt x i k hlt, hmerge_lt x i k hlt,
                φ.toCMM.map_update_add]
            · by_cases heq1 : k.1 = i.1
              · have hki : k = i.castSucc := Fin.ext heq1
                subst hki
                rw [hmerge_eq1, hmerge_eq1, hmerge_eq1, map_add, add_apply,
                  φ.toCMM.map_update_add]
              · by_cases heq2 : k.1 = i.1 + 1
                · have hki : k = i.succ := Fin.ext heq2
                  subst hki
                  rw [hmerge_eq2, hmerge_eq2, hmerge_eq2, map_add, φ.toCMM.map_update_add]
                · have hgt : i.1 + 1 < k.1 := by omega
                  rw [hmerge_gt x i k hgt, hmerge_gt x i k hgt, hmerge_gt x i k hgt,
                    φ.toCMM.map_update_add]
          have hsum :
              ∑ i : Fin n, (-1 : ℂ) ^ (i.1 + 1) * φ.toCMM (mergeVec mul i (Function.update x k (u + v))) =
              (∑ i : Fin n, (-1 : ℂ) ^ (i.1 + 1) * φ.toCMM (mergeVec mul i (Function.update x k u))) +
              (∑ i : Fin n, (-1 : ℂ) ^ (i.1 + 1) * φ.toCMM (mergeVec mul i (Function.update x k v))) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [hmid i, mul_add]
          rw [h0, hsum, hlast]
          ring
         map_update_smul' := fun x k c u => by
          have h0 :
              χL (Function.update x k (c • u) 0) * φ.toCMM (Fin.tail (Function.update x k (c • u))) =
              c * (χL (Function.update x k u 0) * φ.toCMM (Fin.tail (Function.update x k u))) := by
            refine Fin.cases ?_ ?_ k
            · have htail0 : ∀ w, Fin.tail (Function.update x 0 w) = Fin.tail x := fun w => by
                ext m; simp [Fin.tail]
              simp only [Function.update_self, htail0, map_smul, smul_eq_mul, mul_assoc]
            · intro j
              have htail : ∀ w, Fin.tail (Function.update x j.succ w) =
                  Function.update (Fin.tail x) j w := fun w => by
                ext m
                by_cases hm : m = j
                · subst hm; simp [Fin.tail]
                · rw [Fin.tail, Function.update_of_ne (fun h => hm (Fin.succ_injective _ h)),
                      Function.update_of_ne hm]; rfl
              simp only [Function.update_of_ne (Fin.succ_ne_zero j).symm, htail,
                φ.toCMM.map_update_smul, smul_eq_mul]
              ring
          have hlast :
              (-1 : ℂ) ^ (n + 1) * φ.toCMM (Fin.init (Function.update x k (c • u))) *
                χR (Function.update x k (c • u) (Fin.last n)) =
              c * ((-1 : ℂ) ^ (n + 1) * φ.toCMM (Fin.init (Function.update x k u)) *
                χR (Function.update x k u (Fin.last n))) := by
            refine Fin.lastCases ?_ ?_ k
            · have hinit : ∀ w, Fin.init (Function.update x (Fin.last n) w) = Fin.init x := by
                intro w; ext m; simp [Fin.init]
              simp only [Function.update_self, hinit, map_smul, smul_eq_mul]
              ring
            · intro j
              have hinit : ∀ w, Fin.init (Function.update x j.castSucc w) =
                  Function.update (Fin.init x) j w := fun w => by
                ext m
                by_cases hm : m = j
                · subst hm; simp [Fin.init]
                · rw [Fin.init, Function.update_of_ne (fun h => hm (Fin.castSucc_injective _ h)),
                      Function.update_of_ne hm]; rfl
              simp only [Function.update_of_ne (Fin.castSucc_lt_last j).ne', hinit,
                φ.toCMM.map_update_smul, smul_eq_mul]
              ring
          have hmid : ∀ i : Fin n,
              φ.toCMM (mergeVec mul i (Function.update x k (c • u))) =
              c * φ.toCMM (mergeVec mul i (Function.update x k u)) := by
            intro i
            by_cases hlt : k.1 < i.1
            · rw [hmerge_lt x i k hlt, hmerge_lt x i k hlt, φ.toCMM.map_update_smul, smul_eq_mul]
            · by_cases heq1 : k.1 = i.1
              · have hki : k = i.castSucc := Fin.ext heq1
                subst hki
                rw [hmerge_eq1, hmerge_eq1, map_smul, smul_apply, φ.toCMM.map_update_smul,
                  smul_eq_mul]
              · by_cases heq2 : k.1 = i.1 + 1
                · have hki : k = i.succ := Fin.ext heq2
                  subst hki
                  rw [hmerge_eq2, hmerge_eq2, map_smul, φ.toCMM.map_update_smul, smul_eq_mul]
                · have hgt : i.1 + 1 < k.1 := by omega
                  rw [hmerge_gt x i k hgt, hmerge_gt x i k hgt, φ.toCMM.map_update_smul,
                    smul_eq_mul]
          have hsum :
              ∑ i : Fin n, (-1 : ℂ) ^ (i.1 + 1) * φ.toCMM (mergeVec mul i (Function.update x k (c • u))) =
              c * ∑ i : Fin n, (-1 : ℂ) ^ (i.1 + 1) * φ.toCMM (mergeVec mul i (Function.update x k u)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [hmid i]
            ring
          simp only [smul_eq_mul, h0, hsum, hlast]
          ring } : MultilinearMap ℂ (fun _ : Fin (n + 1) => B) ℂ)
      ((‖χL‖ + (n : ℝ) * ‖mul‖ + ‖χR‖) * ‖φ.toCMM‖)
      (fun x => by
        have h0 : ‖χL (x 0) * φ.toCMM (Fin.tail x)‖ ≤ ‖χL‖ * ‖φ.toCMM‖ * ∏ k : Fin (n + 1), ‖x k‖ := by
          rw [norm_mul, Fin.prod_univ_succ]
          calc ‖χL (x 0)‖ * ‖φ.toCMM (Fin.tail x)‖
              ≤ (‖χL‖ * ‖x 0‖) * (‖φ.toCMM‖ * ∏ j : Fin n, ‖x j.succ‖) :=
                mul_le_mul (χL.le_opNorm _) (φ.toCMM.le_opNorm _) (norm_nonneg _)
                  (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            _ = ‖χL‖ * ‖φ.toCMM‖ * (‖x 0‖ * ∏ j : Fin n, ‖x j.succ‖) := by ring
        have hlast : ‖(-1 : ℂ) ^ (n + 1) * φ.toCMM (Fin.init x) * χR (x (Fin.last n))‖ ≤
            ‖χR‖ * ‖φ.toCMM‖ * ∏ k : Fin (n + 1), ‖x k‖ := by
          rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
            Fin.prod_univ_castSucc]
          calc ‖φ.toCMM (Fin.init x)‖ * ‖χR (x (Fin.last n))‖
              ≤ (‖φ.toCMM‖ * ∏ j : Fin n, ‖x j.castSucc‖) * (‖χR‖ * ‖x (Fin.last n)‖) :=
                mul_le_mul (φ.toCMM.le_opNorm _) (χR.le_opNorm _) (norm_nonneg _)
                  (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg (fun _ _ => norm_nonneg _)))
            _ = ‖χR‖ * ‖φ.toCMM‖ * ((∏ j : Fin n, ‖x j.castSucc‖) * ‖x (Fin.last n)‖) := by ring
        have hmerge : ∀ i : Fin n,
            ‖(-1 : ℂ) ^ (i.1 + 1) * φ.toCMM (mergeVec mul i x)‖ ≤
              ‖mul‖ * ‖φ.toCMM‖ * ∏ k : Fin (n + 1), ‖x k‖ := by
          intro i
          rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          have hprod_merge :
              ∏ j : Fin n, ‖mergeVec mul i x j‖ ≤ ‖mul‖ * ∏ k : Fin (n + 1), ‖x k‖ := by
            rw [← Finset.mul_prod_erase Finset.univ (fun j => ‖mergeVec mul i x j‖)
                  (Finset.mem_univ i)]
            have hi_val : ‖mergeVec mul i x i‖ ≤ ‖mul‖ * ‖x i.castSucc‖ * ‖x i.succ‖ := by
              simp only [mergeVec, lt_irrefl, ↓reduceIte]
              exact mul.le_opNorm₂ (x i.castSucc) (x i.succ)
            have hrest :
                ∏ j ∈ Finset.univ.erase i, ‖mergeVec mul i x j‖ =
                  ∏ k ∈ (Finset.univ.erase i.castSucc).erase i.succ, ‖x k‖ := by
              refine Finset.prod_bij
                (fun j _ => if j.1 < i.1 then j.castSucc else j.succ) ?_ ?_ ?_ ?_
              · intro j hj
                have hji : j ≠ i := Finset.ne_of_mem_erase hj
                simp only [Finset.mem_erase, Finset.mem_univ, and_true]
                split_ifs with hlt
                · refine ⟨fun h => ?_, fun h => hji (Fin.castSucc_injective _ h)⟩
                  have := congrArg Fin.val h; simp at this; omega
                · refine ⟨fun h => hji (Fin.succ_injective _ h), fun h => ?_⟩
                  have := congrArg Fin.val h; simp at this; omega
              · intro j₁ hj₁ j₂ hj₂ h
                have h1 : j₁ ≠ i := Finset.ne_of_mem_erase hj₁
                have h2 : j₂ ≠ i := Finset.ne_of_mem_erase hj₂
                have hv := congrArg Fin.val h
                split_ifs at hv with hlt1 hlt2 hlt2
                · exact Fin.ext hv
                · simp at hv; omega
                · simp at hv; omega
                · simp at hv; exact Fin.ext (by omega)
              · intro k hk
                simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
                rcases hk with ⟨hk2, hk1⟩
                by_cases hlt : k.1 < i.1
                · refine ⟨⟨k.1, lt_trans hlt i.2⟩,
                    Finset.mem_erase.mpr ⟨fun h => by
                      have := congrArg Fin.val h; simp at this; omega, Finset.mem_univ _⟩, ?_⟩
                  simp [hlt]
                · have hgt : i.1 + 1 < k.1 := by
                    have hne1 : k.1 ≠ i.1 := fun h => hk1 (Fin.ext h)
                    have hne2 : k.1 ≠ i.1 + 1 := fun h => hk2 (Fin.ext h)
                    omega
                  refine ⟨⟨k.1 - 1, by omega⟩,
                    Finset.mem_erase.mpr ⟨fun h => by
                      have := congrArg Fin.val h; simp at this; omega, Finset.mem_univ _⟩, ?_⟩
                  have hnot : ¬ k.1 - 1 < i.1 := by omega
                  simp [hnot]
                  exact Fin.ext (by simp; omega)
              · intro j hj
                have hji : j ≠ i := Finset.ne_of_mem_erase hj
                simp only [mergeVec]
                split_ifs with h1 h2
                · rfl
                · exact absurd (Fin.ext h2) hji
                · rfl
            have hprod_split :
                ∏ k : Fin (n + 1), ‖x k‖ =
                  ‖x i.castSucc‖ * ‖x i.succ‖ *
                    ∏ k ∈ (Finset.univ.erase i.castSucc).erase i.succ, ‖x k‖ := by
              rw [← Finset.mul_prod_erase Finset.univ (fun k => ‖x k‖) (Finset.mem_univ i.castSucc)]
              have hmem : i.succ ∈ Finset.univ.erase i.castSucc :=
                Finset.mem_erase.mpr ⟨fun h => by
                  have := congrArg Fin.val h; simp at this, Finset.mem_univ _⟩
              rw [← Finset.mul_prod_erase (Finset.univ.erase i.castSucc) (fun k => ‖x k‖) hmem]
              ring
            rw [hrest, hprod_split]
            calc ‖mergeVec mul i x i‖ * ∏ k ∈ (Finset.univ.erase i.castSucc).erase i.succ, ‖x k‖
                ≤ (‖mul‖ * ‖x i.castSucc‖ * ‖x i.succ‖) *
                    ∏ k ∈ (Finset.univ.erase i.castSucc).erase i.succ, ‖x k‖ :=
                  mul_le_mul_of_nonneg_right hi_val (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
              _ = ‖mul‖ * (‖x i.castSucc‖ * ‖x i.succ‖ *
                    ∏ k ∈ (Finset.univ.erase i.castSucc).erase i.succ, ‖x k‖) := by ring
          calc ‖φ.toCMM (mergeVec mul i x)‖
              ≤ ‖φ.toCMM‖ * ∏ j : Fin n, ‖mergeVec mul i x j‖ := φ.toCMM.le_opNorm _
            _ ≤ ‖φ.toCMM‖ * (‖mul‖ * ∏ k : Fin (n + 1), ‖x k‖) :=
                mul_le_mul_of_nonneg_left hprod_merge (norm_nonneg _)
            _ = ‖mul‖ * ‖φ.toCMM‖ * ∏ k : Fin (n + 1), ‖x k‖ := by ring
        have hsum_le :
            ‖∑ i : Fin n, (-1 : ℂ) ^ (i.1 + 1) * φ.toCMM (mergeVec mul i x)‖ ≤
              (n : ℝ) * ‖mul‖ * ‖φ.toCMM‖ * ∏ k : Fin (n + 1), ‖x k‖ := by
          calc ‖∑ i : Fin n, (-1 : ℂ) ^ (i.1 + 1) * φ.toCMM (mergeVec mul i x)‖
              ≤ ∑ i : Fin n, ‖(-1 : ℂ) ^ (i.1 + 1) * φ.toCMM (mergeVec mul i x)‖ := norm_sum_le _ _
            _ ≤ ∑ _i : Fin n, (‖mul‖ * ‖φ.toCMM‖ * ∏ k : Fin (n + 1), ‖x k‖) :=
                Finset.sum_le_sum (fun i _ => hmerge i)
            _ = (n : ℝ) * ‖mul‖ * ‖φ.toCMM‖ * ∏ k : Fin (n + 1), ‖x k‖ := by
                simp [mul_assoc]
        calc ‖χL (x 0) * φ.toCMM (Fin.tail x)
                + ∑ i : Fin n, (-1 : ℂ) ^ (i.1 + 1) * φ.toCMM (mergeVec mul i x)
                + (-1 : ℂ) ^ (n + 1) * φ.toCMM (Fin.init x) * χR (x (Fin.last n))‖
            ≤ ‖χL (x 0) * φ.toCMM (Fin.tail x)
                + ∑ i : Fin n, (-1 : ℂ) ^ (i.1 + 1) * φ.toCMM (mergeVec mul i x)‖
              + ‖(-1 : ℂ) ^ (n + 1) * φ.toCMM (Fin.init x) * χR (x (Fin.last n))‖ := norm_add_le _ _
          _ ≤ (‖χL (x 0) * φ.toCMM (Fin.tail x)‖
                + ‖∑ i : Fin n, (-1 : ℂ) ^ (i.1 + 1) * φ.toCMM (mergeVec mul i x)‖)
              + ‖(-1 : ℂ) ^ (n + 1) * φ.toCMM (Fin.init x) * χR (x (Fin.last n))‖ :=
              add_le_add (norm_add_le _ _) le_rfl
          _ ≤ (‖χL‖ * ‖φ.toCMM‖ * ∏ k : Fin (n + 1), ‖x k‖
                + (n : ℝ) * ‖mul‖ * ‖φ.toCMM‖ * ∏ k : Fin (n + 1), ‖x k‖)
              + ‖χR‖ * ‖φ.toCMM‖ * ∏ k : Fin (n + 1), ‖x k‖ :=
              add_le_add (add_le_add h0 hsum_le) hlast
          _ = (‖χL‖ + (n : ℝ) * ‖mul‖ + ‖χR‖) * ‖φ.toCMM‖ * ∏ k : Fin (n + 1), ‖x k‖ := by ring) :
      Cochain B (n + 1))
  map_add' φ₁ φ₂ := by
    change (MultilinearMap.mkContinuous _ _ _ : ContinuousMultilinearMap ℂ _ ℂ) =
      (MultilinearMap.mkContinuous _ _ _ : ContinuousMultilinearMap ℂ _ ℂ) +
      (MultilinearMap.mkContinuous _ _ _ : ContinuousMultilinearMap ℂ _ ℂ)
    ext x
    change χL (x 0) * (φ₁.toCMM (Fin.tail x) + φ₂.toCMM (Fin.tail x))
        + ∑ i : Fin n, (-1 : ℂ) ^ (i.1 + 1) *
            (φ₁.toCMM (mergeVec mul i x) + φ₂.toCMM (mergeVec mul i x))
        + (-1 : ℂ) ^ (n + 1) * (φ₁.toCMM (Fin.init x) + φ₂.toCMM (Fin.init x)) *
            χR (x (Fin.last n)) =
      (χL (x 0) * φ₁.toCMM (Fin.tail x)
        + ∑ i : Fin n, (-1 : ℂ) ^ (i.1 + 1) * φ₁.toCMM (mergeVec mul i x)
        + (-1 : ℂ) ^ (n + 1) * φ₁.toCMM (Fin.init x) * χR (x (Fin.last n))) +
      (χL (x 0) * φ₂.toCMM (Fin.tail x)
        + ∑ i : Fin n, (-1 : ℂ) ^ (i.1 + 1) * φ₂.toCMM (mergeVec mul i x)
        + (-1 : ℂ) ^ (n + 1) * φ₂.toCMM (Fin.init x) * χR (x (Fin.last n)))
    simp only [mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c φ := by
    change (MultilinearMap.mkContinuous _ _ _ : ContinuousMultilinearMap ℂ _ ℂ) =
      c • (MultilinearMap.mkContinuous _ _ _ : ContinuousMultilinearMap ℂ _ ℂ)
    ext x
    change χL (x 0) * (c * φ.toCMM (Fin.tail x))
        + ∑ i : Fin n, (-1 : ℂ) ^ (i.1 + 1) * (c * φ.toCMM (mergeVec mul i x))
        + (-1 : ℂ) ^ (n + 1) * (c * φ.toCMM (Fin.init x)) * χR (x (Fin.last n)) =
      c * (χL (x 0) * φ.toCMM (Fin.tail x)
        + ∑ i : Fin n, (-1 : ℂ) ^ (i.1 + 1) * φ.toCMM (mergeVec mul i x)
        + (-1 : ℂ) ^ (n + 1) * φ.toCMM (Fin.init x) * χR (x (Fin.last n)))
    have hsum :
        ∑ i : Fin n, (-1 : ℂ) ^ (i.1 + 1) * (c * φ.toCMM (mergeVec mul i x)) =
        ∑ i : Fin n, c * ((-1 : ℂ) ^ (i.1 + 1) * φ.toCMM (mergeVec mul i x)) :=
      Finset.sum_congr rfl (fun i _ => by ring)
    rw [hsum, ← Finset.mul_sum]
    ring

/-- Continuous Hochschild `n`-cocycles. -/
def HochschildCocycles {B : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (mul : B →L[ℂ] B →L[ℂ] B) (χL χR : StrongDual ℂ B) (n : ℕ) :
    Submodule ℂ (Cochain B n) :=
  LinearMap.ker (hochschildDiff mul χL χR n)

/-- Continuous Hochschild `n`-coboundaries inside `n`-cocycles. -/
def HochschildCoboundaries {B : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (mul : B →L[ℂ] B →L[ℂ] B) (χL χR : StrongDual ℂ B) :
    ∀ n : ℕ, Submodule ℂ (HochschildCocycles mul χL χR n)
  | 0 => ⊥
  | n + 1 =>
      (LinearMap.range (hochschildDiff mul χL χR n)).comap
        (HochschildCocycles mul χL χR (n + 1)).subtype

/-- Continuous Hochschild cohomology `H^n_cont(B, ℂ)` as a complex vector space. -/
abbrev HochschildCohomology {B : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (mul : B →L[ℂ] B →L[ℂ] B) (χL χR : StrongDual ℂ B) (n : ℕ) :=
  HochschildCocycles mul χL χR n ⧸ HochschildCoboundaries mul χL χR n

/-- Canonical restriction of a continuous `n`-cochain on `A''` along `A ↪ A''`. -/
def restrictCochain (A : Type u) [NormedAddCommGroup A] [NormedSpace ℂ A] (n : ℕ) :
    Cochain (Bidual A) n →ₗ[ℂ] Cochain A n where
  toFun Φ := (Φ.toCMM.compContinuousLinearMap (fun _ => evalBidual A) : Cochain A n)
  map_add' _ _ := by
    change (ContinuousMultilinearMap.compContinuousLinearMap _ _ : ContinuousMultilinearMap ℂ _ ℂ) =
      (ContinuousMultilinearMap.compContinuousLinearMap _ _ : ContinuousMultilinearMap ℂ _ ℂ) +
      (ContinuousMultilinearMap.compContinuousLinearMap _ _ : ContinuousMultilinearMap ℂ _ ℂ)
    ext x; rfl
  map_smul' _ _ := by
    change (ContinuousMultilinearMap.compContinuousLinearMap _ _ : ContinuousMultilinearMap ℂ _ ℂ) =
      _ • (ContinuousMultilinearMap.compContinuousLinearMap _ _ : ContinuousMultilinearMap ℂ _ ℂ)
    ext x; rfl

/-- Iterated weak*-continuity (normality) of a continuous `n`-cochain on `A''`:
for `n + 1`, the first slot is weak*-continuous for every fixed tail, and currying
the first slot at every `a ∈ A` yields a weak*-continuous `n`-cochain. -/
def IsWeakStarCont {A : Type u} [NormedAddCommGroup A] [NormedSpace ℂ A] :
    ∀ {n : ℕ}, Cochain (Bidual A) n → Prop
  | 0, _ => True
  | _ + 1, Φ =>
      (∀ y, ∃ ψ : StrongDual ℂ A, ∀ F : Bidual A, Φ.toCMM (Fin.cons F y) = F.toDual ψ) ∧
      (∀ a : A, IsWeakStarCont ((Φ.toCMM.curryLeft (evalBidual A a)) : Cochain (Bidual A) _))

/-- The `ℂ`-submodule of weak*-continuous (normal) `n`-cochains on `A''`. -/
def normalCochains (A : Type u) [NormedAddCommGroup A] [NormedSpace ℂ A] (n : ℕ) :
    Submodule ℂ (Cochain (Bidual A) n) where
  carrier := {Φ | IsWeakStarCont Φ}
  zero_mem' := by
    induction n with
    | zero => trivial
    | succ m ih =>
      refine ⟨fun _ => ⟨0, fun F => by
        change (0 : ContinuousMultilinearMap ℂ (fun _ : Fin (m + 1) => Bidual A) ℂ) _ =
          F.toDual 0
        simp⟩, fun a => ?_⟩
      have h : (((0 : Cochain (Bidual A) (m + 1)).toCMM.curryLeft (evalBidual A a)) :
          Cochain (Bidual A) m) = 0 := by
        change (ContinuousMultilinearMap.curryLeft _ _ : ContinuousMultilinearMap ℂ _ ℂ) = 0
        ext y; rfl
      rw [h]; exact ih
  add_mem' := by
    induction n with
    | zero => intro _ _ _ _; trivial
    | succ m ih =>
      intro Φ₁ Φ₂ h₁ h₂
      refine ⟨fun y => ?_, fun a => ?_⟩
      · rcases h₁.1 y with ⟨ψ₁, hψ₁⟩
        rcases h₂.1 y with ⟨ψ₂, hψ₂⟩
        refine ⟨ψ₁ + ψ₂, fun F => ?_⟩
        change Φ₁.toCMM (Fin.cons F y) + Φ₂.toCMM (Fin.cons F y) = F.toDual (ψ₁ + ψ₂)
        rw [hψ₁, hψ₂, map_add]
      · have h : (((Φ₁ + Φ₂).toCMM.curryLeft (evalBidual A a)) : Cochain (Bidual A) m) =
            (Φ₁.toCMM.curryLeft (evalBidual A a) : Cochain (Bidual A) m) +
            (Φ₂.toCMM.curryLeft (evalBidual A a) : Cochain (Bidual A) m) := by
          change (ContinuousMultilinearMap.curryLeft _ _ : ContinuousMultilinearMap ℂ _ ℂ) =
            (ContinuousMultilinearMap.curryLeft _ _ : ContinuousMultilinearMap ℂ _ ℂ) +
            (ContinuousMultilinearMap.curryLeft _ _ : ContinuousMultilinearMap ℂ _ ℂ)
          ext y; rfl
        rw [h]; exact ih (h₁.2 a) (h₂.2 a)
  smul_mem' := by
    induction n with
    | zero => intro _ _ _; trivial
    | succ m ih =>
      intro c Φ hΦ
      refine ⟨fun y => ?_, fun a => ?_⟩
      · rcases hΦ.1 y with ⟨ψ, hψ⟩
        refine ⟨c • ψ, fun F => ?_⟩
        change c * Φ.toCMM (Fin.cons F y) = F.toDual (c • ψ)
        rw [hψ, map_smul, smul_eq_mul]
      · have h : (((c • Φ).toCMM.curryLeft (evalBidual A a)) : Cochain (Bidual A) m) =
            c • (Φ.toCMM.curryLeft (evalBidual A a) : Cochain (Bidual A) m) := by
          change (ContinuousMultilinearMap.curryLeft _ _ : ContinuousMultilinearMap ℂ _ ℂ) =
            c • (ContinuousMultilinearMap.curryLeft _ _ : ContinuousMultilinearMap ℂ _ ℂ)
          ext y; rfl
        rw [h]; exact ih c (hΦ.2 a)

/-- Normal (weak*-continuous) Hochschild `n`-cocycles on `A''`. -/
def NormalCocycles (A : Type u) [NormedRing A] [NormedAlgebra ℂ A]
    (χL χR : ContinuousChar A) (n : ℕ) :
    Submodule ℂ (Cochain (Bidual A) n) :=
  HochschildCocycles (arensMulCLM A) (extChar χL) (extChar χR) n ⊓ normalCochains A n

/-- Normal (weak*-continuous) Hochschild `n`-coboundaries on `A''`. -/
def NormalCoboundaries (A : Type u) [NormedRing A] [NormedAlgebra ℂ A]
    (χL χR : ContinuousChar A) :
    ∀ n : ℕ, Submodule ℂ (NormalCocycles A χL χR n)
  | 0 => ⊥
  | n + 1 =>
      ((normalCochains A n).map (hochschildDiff (arensMulCLM A) (extChar χL) (extChar χR) n)).comap
        (NormalCocycles A χL χR (n + 1)).subtype

/-- Normal (weak*-continuous) Hochschild cohomology `H^n_w(A'', ℂ)`. -/
abbrev NormalHochschildCohomology (A : Type u) [NormedRing A] [NormedAlgebra ℂ A]
    (χL χR : ContinuousChar A) (n : ℕ) :=
  NormalCocycles A χL χR n ⧸ NormalCoboundaries A χL χR n

/-- For any `C*`-algebra `A`, continuous characters `χL, χR` giving complex bimodule
coefficients, and every degree `n : ℕ`:
1. Both `C^*(A, ℂ)` and `C^*(A'', ℂ)` (with the Arens product) are cochain complexes (`δ² = 0`),
   and restriction `A'' → A` preserves cocycles.
2. The continuous Hochschild cohomology `H^n_cont(A, ℂ)` embeds canonically as a direct summand
   of `H^n_cont(A'', ℂ)`, retracted by the canonical restriction map `ρ`.
3. The canonical restriction map induces a `ℂ`-linear isomorphism between `H^n_cont(A, ℂ)` and
   the normal (weak*-continuous) Hochschild cohomology `H^n_w(A'', ℂ)`
   (Johnson–Kadison–Ringrose theorem for complex coefficients). -/
theorem main :
    ∀ (A : Type u) [NormedRing A] [NormedAlgebra ℂ A] [StarRing A] [CStarRing A] [CompleteSpace A]
      (χL χR : ContinuousChar A) (n : ℕ),
    (hochschildDiff (mulCLM A) χL.toCLM χR.toCLM (n + 1)).comp
      (hochschildDiff (mulCLM A) χL.toCLM χR.toCLM n) = 0 ∧
    (hochschildDiff (arensMulCLM A) (extChar χL) (extChar χR) (n + 1)).comp
      (hochschildDiff (arensMulCLM A) (extChar χL) (extChar χR) n) = 0 ∧
    (∀ Φ : HochschildCocycles (arensMulCLM A) (extChar χL) (extChar χR) n,
      restrictCochain A n Φ.1 ∈ HochschildCocycles (mulCLM A) χL.toCLM χR.toCLM n) ∧
    (∃ (ι : HochschildCohomology (mulCLM A) χL.toCLM χR.toCLM n →ₗ[ℂ]
            HochschildCohomology (arensMulCLM A) (extChar χL) (extChar χR) n)
       (ρ : HochschildCohomology (arensMulCLM A) (extChar χL) (extChar χR) n →ₗ[ℂ]
            HochschildCohomology (mulCLM A) χL.toCLM χR.toCLM n),
      (∀ (Φ : HochschildCocycles (arensMulCLM A) (extChar χL) (extChar χR) n)
         (h : restrictCochain A n Φ.1 ∈ HochschildCocycles (mulCLM A) χL.toCLM χR.toCLM n),
        ρ (Submodule.Quotient.mk Φ) = Submodule.Quotient.mk ⟨restrictCochain A n Φ.1, h⟩) ∧
      (∀ c, ρ (ι c) = c)) ∧
    (∃ e : HochschildCohomology (mulCLM A) χL.toCLM χR.toCLM n ≃ₗ[ℂ]
           NormalHochschildCohomology A χL χR n,
      ∀ (Φ : NormalCocycles A χL χR n)
        (h : restrictCochain A n Φ.1 ∈ HochschildCocycles (mulCLM A) χL.toCLM χR.toCLM n),
        e.symm (Submodule.Quotient.mk Φ) = Submodule.Quotient.mk ⟨restrictCochain A n Φ.1, h⟩) := by
  sorry

end

end OMA.S_mo_320362
