import OMAStatements.S_mo_210047
import Mathlib

/-!
# Disproof of MathOverflow 210047

For the free-group epimorphism `π : FreeGroup (Fin 3) →* FreeGroup (Fin 2)` killing the third
generator `z = e₂` (with canonical lifting `i : FreeGroup (Fin 2) →* FreeGroup (Fin 3)` on the
first two generators), for every `p ≥ 1` and `N = 2^p` we construct unitary Fourier wavepackets
`P_k = N⁻¹ ∑_{m < N} ζ^{-km} z^m ∈ ℂ[ker π]` (`ζ = e^{2πi/N}`, `k < N`), pairwise distinct
positive words `g_k = u_k e₀ u_k` with length-`p` partial word `w(g_k) = i(u_k)`, the element
`a = ∑_{k < N} (P_k · (i(g_k) P_k i(g_k)⁻¹)) i(g_k) = ∑_{k < N} P_k i(g_k) P_k ∈ ℂ[F₃]`, and a
unitary character `χ : ker π →* Circle` (via a wreath-product representation into
`Perm (F₂ × Circle)`). Discrete Fourier Parseval and Cauchy–Schwarz yield `‖a‖_max ≤ 1` across
all unitary representations of `F₃`, whereas `χ(w(g_k)⁻¹(a(g_k))) = 1` for all `k < N`, giving
`∑_g |χ(w(g)⁻¹(a(g)))|^2 ≥ 2^p` and forcing `C_p ≤ 2^{-p}`, refuting any polynomial bound.
-/

namespace MO210047Proof

open OMA.S_mo_210047

abbrev F3 := FreeGroup (Fin 3)
abbrev G2 := FreeGroup (Fin 2)

def projHom : F3 →* G2 :=
  FreeGroup.lift fun j : Fin 3 =>
    match j with
    | 0 => FreeGroup.of 0
    | 1 => FreeGroup.of 1
    | 2 => 1

def liftHom : G2 →* F3 :=
  FreeGroup.lift fun b : Fin 2 => FreeGroup.of b.castSucc

lemma proj_lift (g : G2) : projHom (liftHom g) = g := by
  have h : projHom.comp liftHom = MonoidHom.id G2 := by
    apply FreeGroup.ext_hom; intro b; fin_cases b <;> simp [projHom, liftHom]
  exact DFunLike.congr_fun h g

lemma proj_surj : Function.Surjective projHom :=
  fun g => ⟨liftHom g, proj_lift g⟩

def genZ : projHom.ker :=
  ⟨FreeGroup.of 2, by simp [projHom]⟩

/-! ### Wreath-product construction of unitary characters on `ker projHom` -/

def shiftPerm (g : G2) : Equiv.Perm (G2 × Circle) where
  toFun q := (g * q.1, q.2)
  invFun q := (g⁻¹ * q.1, q.2)
  left_inv q := by simp
  right_inv q := by simp

noncomputable def phasePerm (ψ : G2 → Circle) : Equiv.Perm (G2 × Circle) where
  toFun q := (q.1, ψ q.1 * q.2)
  invFun q := (q.1, (ψ q.1)⁻¹ * q.2)
  left_inv q := by simp
  right_inv q := by simp

noncomputable def wreathHom (ψ : G2 → Circle) : F3 →* Equiv.Perm (G2 × Circle) :=
  FreeGroup.lift fun j : Fin 3 =>
    match j with
    | 0 => shiftPerm (FreeGroup.of 0)
    | 1 => shiftPerm (FreeGroup.of 1)
    | 2 => phasePerm ψ

lemma wreathHom_fst (ψ : G2 → Circle) (w : F3) :
    ∀ (t : G2) (z : Circle), (wreathHom ψ w (t, z)).1 = projHom w * t := by
  refine FreeGroup.induction_on (C := fun w =>
    ∀ (t : G2) (z : Circle), (wreathHom ψ w (t, z)).1 = projHom w * t) w ?_ ?_ ?_ ?_
  · intro t z; simp
  · intro j t z; fin_cases j <;> simp [wreathHom, projHom, shiftPerm, phasePerm]
  · intro j _ t z; fin_cases j <;> simp [wreathHom, projHom, shiftPerm, phasePerm]
  · intro x y hx hy t z
    simp only [map_mul, Equiv.Perm.mul_apply, hx, hy, mul_assoc]

lemma wreathHom_snd_mul (ψ : G2 → Circle) (w : F3) :
    ∀ (t : G2) (z₁ z₂ : Circle),
      (wreathHom ψ w (t, z₁ * z₂)).2 = (wreathHom ψ w (t, z₁)).2 * z₂ := by
  refine FreeGroup.induction_on (C := fun w =>
    ∀ (t : G2) (z₁ z₂ : Circle),
      (wreathHom ψ w (t, z₁ * z₂)).2 = (wreathHom ψ w (t, z₁)).2 * z₂) w ?_ ?_ ?_ ?_
  · intro t z₁ z₂; simp
  · intro j t z₁ z₂
    fin_cases j <;> simp [wreathHom, shiftPerm, phasePerm, mul_assoc]
  · intro j _ t z₁ z₂
    fin_cases j <;> simp [wreathHom, shiftPerm, phasePerm, mul_assoc]
  · intro x y hx hy t z₁ z₂
    simp only [map_mul, Equiv.Perm.mul_apply]
    have h1 := hy t z₁ z₂
    have hpair : wreathHom ψ y (t, z₁ * z₂) =
        ((wreathHom ψ y (t, z₁)).1, (wreathHom ψ y (t, z₁)).2 * z₂) := by
      ext1
      · rw [wreathHom_fst, wreathHom_fst]
      · exact h1
    rw [hpair, hx]

def shiftMonoidHom : G2 →* Equiv.Perm (G2 × Circle) where
  toFun := shiftPerm
  map_one' := by ext ⟨t, z⟩ <;> simp [shiftPerm]
  map_mul' g₁ g₂ := by ext ⟨t, z⟩ <;> simp [shiftPerm, mul_assoc]

lemma wreathHom_lift (ψ : G2 → Circle) (g : G2) :
    wreathHom ψ (liftHom g) = shiftPerm g := by
  have h : (wreathHom ψ).comp liftHom = shiftMonoidHom := by
    apply FreeGroup.ext_hom; intro b; fin_cases b <;> rfl
  exact DFunLike.congr_fun h g

noncomputable def kerChar (ψ : G2 → Circle) : projHom.ker →* Circle where
  toFun h := (wreathHom ψ h.1 (1, 1)).2
  map_one' := rfl
  map_mul' h₁ h₂ := by
    simp only [Subgroup.coe_mul, map_mul, Equiv.Perm.mul_apply]
    have hfst : (wreathHom ψ h₂.1 (1, 1)).1 = 1 := by
      rw [wreathHom_fst, MonoidHom.mem_ker.mp h₂.2, one_mul]
    conv_lhs =>
      rw [show wreathHom ψ h₂.1 (1, 1) = (1, 1 * (wreathHom ψ h₂.1 (1, 1)).2) from
        Prod.ext hfst (one_mul _).symm]
    exact wreathHom_snd_mul ψ h₁.1 1 1 _

lemma kerChar_conj_genZ (ψ : G2 → Circle) (g : G2) :
    kerChar ψ (conjKerElem projHom (liftHom g) genZ) = ψ g⁻¹ := by
  change (wreathHom ψ (liftHom g * FreeGroup.of 2 * (liftHom g)⁻¹) (1, 1)).2 = ψ g⁻¹
  rw [map_mul, map_mul, map_inv, wreathHom_lift]
  simp [wreathHom, shiftPerm, phasePerm]

/-! ### Positive binary words and prefix separation -/

def bitList : ℕ → ℕ → List (Fin 2)
  | 0, _ => []
  | p + 1, k => ⟨k % 2, Nat.mod_lt k (by omega)⟩ :: bitList p (k / 2)

lemma bitList_length (p k : ℕ) : (bitList p k).length = p := by
  induction p generalizing k with
  | zero => rfl
  | succ p ih => simp [bitList, ih]

lemma bitList_inj (p : ℕ) : ∀ {a b : ℕ}, a < 2 ^ p → b < 2 ^ p →
    bitList p a = bitList p b → a = b := by
  induction p with
  | zero => intro a b ha hb _; omega
  | succ p ih =>
    intro a b ha hb heq
    simp only [bitList, List.cons.injEq, Fin.ext_iff] at heq
    have hpow : 2 ^ (p + 1) = 2 ^ p * 2 := by ring
    have hq : a / 2 = b / 2 := ih (by omega) (by omega) heq.2
    omega

lemma reduce_allBool {α : Type} [DecidableEq α] (b : Bool) :
    ∀ L : List α, FreeGroup.reduce (L.map fun x => (x, b)) = L.map fun x => (x, b)
  | [] => rfl
  | [x] => rfl
  | x :: y :: t => by
    have ih : FreeGroup.reduce ((y, b) :: t.map fun z => (z, b)) =
        (y, b) :: t.map fun z => (z, b) := reduce_allBool b (y :: t)
    rw [List.map_cons, List.map_cons, FreeGroup.reduce.cons, ih]
    simp

def posG (L : List (Fin 2)) : G2 :=
  FreeGroup.mk (L.map fun b => (b, true))

lemma toWord_posG (L : List (Fin 2)) :
    (posG L).toWord = L.map fun b => (b, true) := by
  rw [posG, FreeGroup.toWord_mk, reduce_allBool]

lemma posG_inj {L₁ L₂ : List (Fin 2)} (h : posG L₁ = posG L₂) : L₁ = L₂ := by
  have hw := congr_arg FreeGroup.toWord h
  rw [toWord_posG, toWord_posG] at hw
  exact List.map_injective_iff.mpr (fun _ _ h' => (Prod.mk.inj h').1) hw

lemma posG_append (L₁ L₂ : List (Fin 2)) : posG (L₁ ++ L₂) = posG L₁ * posG L₂ := by
  simp [posG, List.map_append, FreeGroup.mul_mk]

lemma toWord_lift_posG (L : List (Fin 2)) :
    (liftHom (posG L)).toWord = L.map fun b => (b.castSucc, true) := by
  have hmk : liftHom (posG L) = FreeGroup.mk (L.map fun b => (b.castSucc, true)) := by
    induction L with
    | nil => rfl
    | cons b L ih =>
      rw [show b :: L = [b] ++ L from rfl, posG_append, map_mul, ih]
      simp [posG, liftHom, FreeGroup.of, FreeGroup.mul_mk]
  have hmap : (L.map fun b => (b.castSucc, true)) =
      (L.map Fin.castSucc).map (fun x => (x, true)) := by simp [List.map_map]
  rw [hmk, FreeGroup.toWord_mk, hmap, reduce_allBool]

lemma posG_ne_inv_posG {L₁ L₂ : List (Fin 2)} (h₁ : L₁ ≠ []) :
    posG L₁ ≠ (posG L₂)⁻¹ := by
  intro heq
  have hw := congr_arg FreeGroup.toWord heq
  rw [toWord_posG, FreeGroup.toWord_inv, toWord_posG] at hw
  cases L₁ with
  | nil => exact h₁ rfl
  | cons b₁ t₁ =>
    have hmem : (b₁, true) ∈ FreeGroup.invRev (L₂.map fun b => (b, true)) := by
      rw [← hw]; simp
    simp [FreeGroup.invRev] at hmem

lemma partialWord_lift_posG (p : ℕ) (L₁ L₂ : List (Fin 2)) (hL₁ : L₁.length = p) :
    partialWord p (liftHom (posG (L₁ ++ L₂))) = liftHom (posG L₁) := by
  unfold partialWord
  rw [toWord_lift_posG, List.map_append, List.take_left' (by simp [hL₁])]
  have h := congr_arg FreeGroup.mk (toWord_lift_posG L₁)
  rw [FreeGroup.mk_toWord] at h
  exact h.symm

/-! ### Unitary Fourier projections and `‖a‖_max ≤ 1` -/

lemma sum_root_pow {N : ℕ} {ζ : ℂ} (hζN : ζ ^ N = 1)
    (hprim : ∀ j : ℕ, 0 < j → j < N → ζ ^ j ≠ 1) {m l : ℕ} (hm : m < N) (hl : l < N) :
    (∑ k ∈ Finset.range N, (ζ ^ ((m : ℤ) - (l : ℤ))) ^ k) = if m = l then (N : ℂ) else 0 := by
  by_cases hml : m = l
  · subst hml; simp
  · rw [if_neg hml]
    set q : ℂ := ζ ^ ((m : ℤ) - (l : ℤ))
    have hq1 : q ≠ 1 := by
      rcases lt_or_gt_of_ne hml with hlt | hgt
      · have hsub : (m : ℤ) - (l : ℤ) = -((l - m : ℕ) : ℤ) := by omega
        simp only [q, hsub, zpow_neg, zpow_natCast, ne_eq, inv_eq_one]
        exact hprim (l - m) (by omega) (by omega)
      · have hsub : (m : ℤ) - (l : ℤ) = ((m - l : ℕ) : ℤ) := by omega
        simp only [q, hsub, zpow_natCast]
        exact hprim (m - l) (by omega) (by omega)
    have hqN : q ^ N = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζN, one_zpow]
    rw [geom_sum_eq hq1, hqN, sub_self, zero_div]

lemma fourier_parseval {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V : H ≃ₗᵢ[ℂ] H) {N : ℕ} (hN : 0 < N) {ω : ℂ} (hωN : ω ^ N = 1) (hω1 : ‖ω‖ = 1)
    (hprim : ∀ j : ℕ, 0 < j → j < N → ω ^ j ≠ 1) (ξ : H) :
    (∑ k : Fin N,
      ‖∑ m ∈ Finset.range N, ((N : ℂ)⁻¹ * ω ^ (k.1 * m)) • ((V ^ m) ξ)‖ ^ 2) =
    ‖ξ‖ ^ 2 := by
  have hconj : starRingEnd ℂ ω = ω⁻¹ := by
    apply mul_left_cancel₀ (norm_ne_zero_iff.mp (by rw [hω1]; exact one_ne_zero))
    rw [mul_inv_cancel₀ (norm_ne_zero_iff.mp (by rw [hω1]; exact one_ne_zero)),
      Complex.mul_conj, Complex.normSq_eq_norm_sq, hω1]; norm_num
  have hterm : ∀ k : Fin N,
      (‖∑ m ∈ Finset.range N, ((N : ℂ)⁻¹ * ω ^ (k.1 * m)) • ((V ^ m) ξ)‖ ^ 2 : ℂ) =
      ((N : ℂ)⁻¹) ^ 2 * ∑ m ∈ Finset.range N, ∑ l ∈ Finset.range N,
        (ω ^ ((l : ℤ) - (m : ℤ))) ^ k.1 * (inner ℂ ((V ^ m) ξ) ((V ^ l) ξ)) := by
    intro k
    have hnsq : (‖∑ m ∈ Finset.range N, ((N : ℂ)⁻¹ * ω ^ (k.1 * m)) • ((V ^ m) ξ)‖ : ℂ) ^ 2 =
        (inner ℂ (∑ m ∈ Finset.range N, ((N : ℂ)⁻¹ * ω ^ (k.1 * m)) • ((V ^ m) ξ))
          (∑ m ∈ Finset.range N, ((N : ℂ)⁻¹ * ω ^ (k.1 * m)) • ((V ^ m) ξ))) := by
      simp [@inner_self_eq_norm_sq_to_K ℂ]
    rw [hnsq, sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, map_mul, map_inv₀, map_natCast,
      map_pow, hconj]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hpow : (ω⁻¹) ^ (k.1 * m) * ω ^ (k.1 * l) = (ω ^ ((l : ℤ) - (m : ℤ))) ^ k.1 := by
      have hω0 : ω ≠ 0 := by intro h; rw [h, norm_zero] at hω1; norm_num at hω1
      rw [inv_pow, ← zpow_natCast ω (k.1 * m), ← zpow_neg, ← zpow_natCast ω (k.1 * l),
        ← zpow_natCast _ k.1, ← zpow_mul, ← zpow_add₀ hω0]
      congr 1; push_cast; ring
    calc ((N : ℂ)⁻¹ * (ω⁻¹) ^ (k.1 * m)) * (((N : ℂ)⁻¹ * ω ^ (k.1 * l)) * (inner ℂ ((V ^ m) ξ) ((V ^ l) ξ)))
        = ((N : ℂ)⁻¹) ^ 2 * (((ω⁻¹) ^ (k.1 * m) * ω ^ (k.1 * l)) * (inner ℂ ((V ^ m) ξ) ((V ^ l) ξ))) := by
          ring
      _ = ((N : ℂ)⁻¹) ^ 2 * ((ω ^ ((l : ℤ) - (m : ℤ))) ^ k.1 * (inner ℂ ((V ^ m) ξ) ((V ^ l) ξ))) := by
          rw [hpow]
  have hC : ((∑ k : Fin N,
      ‖∑ m ∈ Finset.range N, ((N : ℂ)⁻¹ * ω ^ (k.1 * m)) • ((V ^ m) ξ)‖ ^ 2 : ℝ) : ℂ) =
      ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    simp_rw [hterm]
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k =>
      ∑ m ∈ Finset.range N, ∑ l ∈ Finset.range N,
        (ω ^ ((l : ℤ) - (m : ℤ))) ^ k * (inner ℂ ((V ^ m) ξ) ((V ^ l) ξ)))]
    rw [Finset.sum_comm]
    have hswap : (∑ m ∈ Finset.range N, ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
        (ω ^ ((l : ℤ) - (m : ℤ))) ^ k * (inner ℂ ((V ^ m) ξ) ((V ^ l) ξ))) =
        ∑ m ∈ Finset.range N, (N : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.sum_comm]
      have hinner : ∀ l ∈ Finset.range N,
          (∑ k ∈ Finset.range N, (ω ^ ((l : ℤ) - (m : ℤ))) ^ k * (inner ℂ ((V ^ m) ξ) ((V ^ l) ξ))) =
          if l = m then (N : ℂ) * (inner ℂ ((V ^ m) ξ) ((V ^ m) ξ)) else 0 := by
        intro l hl
        rw [← Finset.sum_mul, sum_root_pow hωN hprim (Finset.mem_range.mp hl)
          (Finset.mem_range.mp hm)]
        split_ifs with h <;> simp [h]
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' _ m, if_pos hm,
        @inner_self_eq_norm_sq_to_K ℂ, LinearIsometryEquiv.norm_map]; push_cast; rfl
    rw [hswap, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    push_cast; field_simp [hNc]
  exact_mod_cast hC

lemma unitaryRepEval_single {F H : Type} [Group F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : F →* (H ≃ₗᵢ[ℂ] H)) (f : F) (c : ℂ) :
    unitaryRepEval ρ (MonoidAlgebra.single f c) =
      c • (ρ f).toLinearIsometry.toContinuousLinearMap := by
  exact MonoidAlgebra.lift_single _ _ _

lemma unitaryRepEval_add {F H : Type} [Group F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : F →* (H ≃ₗᵢ[ℂ] H)) (x y : MonoidAlgebra ℂ F) :
    unitaryRepEval ρ (x + y) = unitaryRepEval ρ x + unitaryRepEval ρ y :=
  map_add (unitaryRepEval ρ) x y

lemma unitaryRepEval_sum {F H ι : Type} [Group F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : F →* (H ≃ₗᵢ[ℂ] H)) (s : Finset ι) (g : ι → MonoidAlgebra ℂ F) :
    unitaryRepEval ρ (∑ i ∈ s, g i) = ∑ i ∈ s, unitaryRepEval ρ (g i) := map_sum (unitaryRepEval ρ) g s

lemma unitaryRepEval_mul {F H : Type} [Group F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : F →* (H ≃ₗᵢ[ℂ] H)) (x y : MonoidAlgebra ℂ F) :
    unitaryRepEval ρ (x * y) = (unitaryRepEval ρ x).comp (unitaryRepEval ρ y) := map_mul (unitaryRepEval ρ) x y

lemma maxCStarNorm_nonneg {F : Type} [Group F] (x : MonoidAlgebra ℂ F) :
    0 ≤ maxCStarNorm x := by
  unfold maxCStarNorm
  by_cases hbdd : BddAbove {r : ℝ | ∃ (H : Type) (_ : NormedAddCommGroup H)
      (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (ρ : F →* (H ≃ₗᵢ[ℂ] H)),
      r = ‖unitaryRepEval ρ x‖}
  · refine le_csSup_of_le hbdd (b := ‖unitaryRepEval (1 : F →* (ℂ ≃ₗᵢ[ℂ] ℂ)) x‖) ?_
      (norm_nonneg _)
    exact ⟨ℂ, inferInstance, inferInstance, inferInstance, 1, rfl⟩
  · rw [csSup_of_not_bddAbove hbdd, Real.sSup_empty]

lemma maxCStarNorm_le_of_bound {F : Type} [Group F] (x : MonoidAlgebra ℂ F) {B : ℝ}
    (h : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (ρ : F →* (H ≃ₗᵢ[ℂ] H)), ‖unitaryRepEval ρ x‖ ≤ B) :
    maxCStarNorm x ≤ B := by
  refine csSup_le ⟨‖unitaryRepEval (1 : F →* (ℂ ≃ₗᵢ[ℂ] ℂ)) x‖,
    ⟨ℂ, inferInstance, inferInstance, inferInstance, 1, rfl⟩⟩ ?_
  rintro _ ⟨H, h1, h2, h3, ρ, rfl⟩
  exact @h H h1 h2 h3 ρ

/-! ### Exponential counterexample on `F₃ ↠ F₂` for every `p ≥ 1` -/

noncomputable def primRoot (N : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))

noncomputable def rootCircle (N k : ℕ) : Circle :=
  Circle.exp (2 * Real.pi * (k : ℝ) / (N : ℝ))

lemma coe_rootCircle (N k : ℕ) : (rootCircle N k : ℂ) = primRoot N ^ k := by
  simp only [rootCircle, primRoot, Circle.coe_exp, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

lemma primRoot_props {N : ℕ} (hN : 0 < N) :
    primRoot N ^ N = 1 ∧ ‖primRoot N‖ = 1 ∧
      ∀ j : ℕ, 0 < j → j < N → primRoot N ^ j ≠ 1 := by
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [primRoot, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hNc, Complex.exp_two_pi_mul_I]
  · rw [primRoot, show (2 * Real.pi * Complex.I / (N : ℂ)) =
      ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  · intro j hj0 hjN heq
    rw [primRoot, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at heq
    rcases heq with ⟨m, hm⟩
    have hmul : (j : ℂ) * (2 * Real.pi * Complex.I) = (m : ℂ) * (N : ℂ) * (2 * Real.pi * Complex.I) := by
      have hm' := congr_arg (· * (N : ℂ)) hm
      rw [← mul_div_assoc, div_mul_cancel₀ _ hNc] at hm'
      linear_combination hm'
    have hpiI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hj : (j : ℤ) = m * (N : ℤ) := by exact_mod_cast mul_right_cancel₀ hpiI hmul
    rcases lt_trichotomy m 0 with hlt | rfl | hgt
    · nlinarith
    · omega
    · nlinarith

lemma charEval_add {K : Type} [Group K] (χ : K →* Circle) (x y : MonoidAlgebra ℂ K) :
    charEval χ (x + y) = charEval χ x + charEval χ y :=
  map_add (charEval χ) x y

lemma charEval_sum {K ι : Type} [Group K] (χ : K →* Circle) (s : Finset ι)
    (f : ι → MonoidAlgebra ℂ K) :
    charEval χ (∑ i ∈ s, f i) = ∑ i ∈ s, charEval χ (f i) := map_sum (charEval χ) f s

lemma charEval_mul {K : Type} [Group K] (χ : K →* Circle) (x y : MonoidAlgebra ℂ K) :
    charEval χ (x * y) = charEval χ x * charEval χ y := map_mul (charEval χ) x y

lemma conjKer_mul {F G : Type} [Group F] [Group G] (π : F →* G) (w : F)
    (x y : MonoidAlgebra ℂ π.ker) :
    conjKer π w (x * y) = conjKer π w x * conjKer π w y := by
  let φ : π.ker →* π.ker := MonoidHom.mk' (conjKerElem π w) (fun h₁ h₂ => by
    ext; simp [conjKerElem, mul_assoc])
  exact MonoidAlgebra.mapDomain_mul φ x y

lemma conjKer_conjKer {F G : Type} [Group F] [Group G] (π : F →* G) (w₁ w₂ : F)
    (x : MonoidAlgebra ℂ π.ker) :
    conjKer π w₁ (conjKer π w₂ x) = conjKer π (w₁ * w₂) x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [conjKer]
  | add x₁ x₂ h₁ h₂ => simp only [conjKer, MonoidAlgebra.mapDomain_add] at h₁ h₂ ⊢; rw [h₁, h₂]
  | single h c => simp [conjKer, conjKerElem, mul_assoc]

lemma mapDomain_conjKer_mul_single {F G : Type} [Group F] [Group G] (π : F →* G) (w : F)
    (x : MonoidAlgebra ℂ π.ker) :
    MonoidAlgebra.mapDomain π.ker.subtype (conjKer π w x) * MonoidAlgebra.single w 1 =
      MonoidAlgebra.single w 1 * MonoidAlgebra.mapDomain π.ker.subtype x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [conjKer]
  | add x₁ x₂ h₁ h₂ =>
    simp only [conjKer, MonoidAlgebra.mapDomain_add, add_mul, mul_add] at h₁ h₂ ⊢
    rw [h₁, h₂]
  | single h c =>
    simp [conjKer, conjKerElem, MonoidAlgebra.single_mul_single, mul_assoc]

lemma counterexample_at_p {p : ℕ} (hp : 1 ≤ p) :
    ∃ (a : G2 →₀ MonoidAlgebra ℂ projHom.ker) (χ : projHom.ker →* Circle),
      maxCStarNorm (assemble projHom liftHom a) ^ 2 ≤ 1 ∧
      ((2 : ℝ) ^ p) ≤ ∑ g ∈ a.support,
        ‖charEval χ (conjKer projHom (partialWord p (liftHom g))⁻¹ (a g))‖ ^ 2 := by
  classical
  set N : ℕ := 2 ^ p
  have hN : 0 < N := by positivity
  have ⟨hζN, hζ1, hζprim⟩ := primRoot_props hN
  set ζ : ℂ := primRoot N
  have hζ0 : ζ ≠ 0 := fun h => by rw [h, norm_zero] at hζ1; norm_num at hζ1
  let P : Fin N → MonoidAlgebra ℂ projHom.ker := fun k =>
    ∑ m ∈ Finset.range N,
      MonoidAlgebra.single (genZ ^ m) ((N : ℂ)⁻¹ * (ζ⁻¹) ^ (k.1 * m))
  let u : Fin N → G2 := fun k => posG (bitList p k.1)
  let v : Fin N → G2 := fun k => posG (0 :: bitList p k.1)
  let g : Fin N → G2 := fun k => u k * v k
  have hu_inj : Function.Injective u := fun k₁ k₂ h =>
    Fin.ext (bitList_inj p k₁.2 k₂.2 (posG_inj h))
  have hv_inv_inj : Function.Injective (fun k : Fin N => (v k)⁻¹) := fun k₁ k₂ h => by
    have hv := posG_inj (inv_inj.mp h)
    exact Fin.ext (bitList_inj p k₁.2 k₂.2 (List.cons.inj hv).2)
  have hg_eq : ∀ k : Fin N, g k = posG (bitList p k.1 ++ (0 :: bitList p k.1)) :=
    fun k => (posG_append _ _).symm
  have hg_inj : Function.Injective g := fun k₁ k₂ h => by
    have hL := posG_inj ((hg_eq k₁).symm.trans (h.trans (hg_eq k₂)))
    have ht := congr_arg (List.take p) hL
    rw [List.take_left' (bitList_length p k₁.1), List.take_left' (bitList_length p k₂.1)] at ht
    exact Fin.ext (bitList_inj p k₁.2 k₂.2 ht)
  have hdisj : ∀ k₁ k₂ : Fin N, u k₁ ≠ (v k₂)⁻¹ := fun k₁ k₂ =>
    posG_ne_inv_posG (by intro h; have := congr_arg List.length h; simp [bitList_length] at this; omega)
  let coeff : Fin N → MonoidAlgebra ℂ projHom.ker := fun k =>
    P k * conjKer projHom (liftHom (g k)) (P k)
  let a : G2 →₀ MonoidAlgebra ℂ projHom.ker :=
    ∑ k : Fin N, Finsupp.single (g k) (coeff k)
  have ha_apply : ∀ k : Fin N, a (g k) = coeff k := fun k => by
    simp only [a, Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; exact if_neg (fun h => hjk (hg_inj h))
    · intro hk; exact absurd (Finset.mem_univ k) hk
  let ψ : G2 → Circle := fun x =>
    if hu : ∃ k : Fin N, x = u k then rootCircle N (Classical.choose hu).1
    else if hv : ∃ k : Fin N, x = (v k)⁻¹ then rootCircle N (Classical.choose hv).1
    else 1
  have hψ_u : ∀ k : Fin N, ψ (u k) = rootCircle N k.1 := fun k => by
    have hex : ∃ j : Fin N, u k = u j := ⟨k, rfl⟩
    simp only [ψ, dif_pos hex]
    rw [← hu_inj (Classical.choose_spec hex)]
  have hψ_v : ∀ k : Fin N, ψ (v k)⁻¹ = rootCircle N k.1 := fun k => by
    have hno : ¬ ∃ j : Fin N, (v k)⁻¹ = u j := fun ⟨j, hj⟩ => hdisj j k hj.symm
    have hex : ∃ j : Fin N, (v k)⁻¹ = (v j)⁻¹ := ⟨k, rfl⟩
    simp only [ψ, dif_neg hno, dif_pos hex]
    rw [← hv_inv_inj (Classical.choose_spec hex)]
  let χ : projHom.ker →* Circle := kerChar ψ
  refine ⟨a, χ, ?_, ?_⟩
  · -- Upper bound: `maxCStarNorm (assemble projHom liftHom a) ≤ 1`
    have hnorm_le : maxCStarNorm (assemble projHom liftHom a) ≤ 1 := by
      have hass : assemble projHom liftHom a =
          ∑ k : Fin N,
            MonoidAlgebra.mapDomain projHom.ker.subtype (P k) *
              MonoidAlgebra.single (liftHom (g k)) 1 *
              MonoidAlgebra.mapDomain projHom.ker.subtype (P k) := by
        unfold assemble
        have hlin : ∀ s : Finset (Fin N),
            (∑ k ∈ s, Finsupp.single (g k) (coeff k)).sum
              (fun x b => MonoidAlgebra.mapDomain projHom.ker.subtype b *
                MonoidAlgebra.single (liftHom x) 1) =
            ∑ k ∈ s, MonoidAlgebra.mapDomain projHom.ker.subtype (coeff k) *
              MonoidAlgebra.single (liftHom (g k)) 1 := by
          intro s; induction s using Finset.induction_on with
          | empty => simp
          | insert k s hk ih =>
            rw [Finset.sum_insert hk, Finsupp.sum_add_index' (by simp)
              (fun _ _ _ => by simp [MonoidAlgebra.mapDomain_add, add_mul]),
              Finsupp.sum_single_index (by simp), ih, Finset.sum_insert hk]
        rw [hlin]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [coeff, MonoidAlgebra.mapDomain_mul, mul_assoc,
          mapDomain_conjKer_mul_single]
      refine maxCStarNorm_le_of_bound _ fun H _ _ _ ρ => ?_
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => ?_
      rw [one_mul]
      set A := unitaryRepEval ρ (assemble projHom liftHom a)
      let V : H ≃ₗᵢ[ℂ] H := ρ (FreeGroup.of 2)
      let T : Fin N → H →L[ℂ] H := fun k =>
        unitaryRepEval ρ (MonoidAlgebra.mapDomain projHom.ker.subtype (P k))
      have hT_apply : ∀ (k : Fin N) (η : H), T k η =
          ∑ m ∈ Finset.range N, ((N : ℂ)⁻¹ * (ζ⁻¹) ^ (k.1 * m)) • ((V ^ m) η) := by
        intro k η
        have hmap : MonoidAlgebra.mapDomain projHom.ker.subtype (P k) =
            ∑ m ∈ Finset.range N, MonoidAlgebra.single ((genZ ^ m : projHom.ker) : F3)
              ((N : ℂ)⁻¹ * (ζ⁻¹) ^ (k.1 * m)) := by
          dsimp only [P]
          have hgen : ∀ s : Finset ℕ, MonoidAlgebra.mapDomain projHom.ker.subtype
              (∑ m ∈ s, MonoidAlgebra.single (genZ ^ m) ((N : ℂ)⁻¹ * (ζ⁻¹) ^ (k.1 * m))) =
              ∑ m ∈ s, MonoidAlgebra.single ((genZ ^ m : projHom.ker) : F3)
                ((N : ℂ)⁻¹ * (ζ⁻¹) ^ (k.1 * m)) := by
            intro s; induction s using Finset.induction_on with
            | empty => simp
            | insert m s hm ih =>
              rw [Finset.sum_insert hm, MonoidAlgebra.mapDomain_add,
                MonoidAlgebra.mapDomain_single, ih, Finset.sum_insert hm]; rfl
          exact hgen _
        dsimp only [T]
        rw [hmap, unitaryRepEval_sum, sum_apply]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [unitaryRepEval_single, smul_apply]
        congr 1
        rw [Subgroup.coe_pow, map_pow]; rfl
      let S : Fin N → H → H := fun k η =>
        ∑ m ∈ Finset.range N, ((N : ℂ)⁻¹ * ζ ^ (k.1 * m)) • ((V.symm ^ m) η)
      have hconj_ζ : starRingEnd ℂ ζ = ζ⁻¹ := by
        apply mul_left_cancel₀ hζ0
        rw [mul_inv_cancel₀ hζ0, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ1]; norm_num
      have hadj : ∀ (k : Fin N) (η₁ η₂ : H), (inner ℂ (η₁) (T k η₂)) = (inner ℂ (S k η₁) (η₂)) := by
        intro k η₁ η₂
        rw [hT_apply, inner_sum, sum_inner]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [inner_smul_right, inner_smul_left, map_mul, map_inv₀, map_natCast, map_pow, hconj_ζ]
        congr 1
        have hV : ∀ r : ℕ, (V.symm ^ r) = (V ^ r).symm := fun r => by
          induction r with
          | zero => rfl
          | succ r ih =>
            ext x; rw [pow_succ, pow_succ', ih]; rfl
        rw [hV m, ← (V ^ m).inner_map_map ((V ^ m).symm η₁) η₂, (V ^ m).apply_symm_apply]
      have hinv_props : (ζ⁻¹) ^ N = 1 ∧ ‖ζ⁻¹‖ = 1 ∧
          ∀ j : ℕ, 0 < j → j < N → (ζ⁻¹) ^ j ≠ 1 :=
        ⟨by rw [inv_pow, hζN, inv_one], by rw [norm_inv, hζ1, inv_one],
         fun j hj0 hjN h => hζprim j hj0 hjN (inv_eq_one.mp (by rwa [← inv_pow]))⟩
      have hpars_T : (∑ k : Fin N, ‖T k ξ‖ ^ 2) = ‖ξ‖ ^ 2 := by
        simpa only [hT_apply] using
          fourier_parseval V hN hinv_props.1 hinv_props.2.1 hinv_props.2.2 ξ
      set η := A ξ
      have hpars_S : (∑ k : Fin N, ‖S k η‖ ^ 2) = ‖η‖ ^ 2 :=
        fourier_parseval V.symm hN hζN hζ1 hζprim η
      have hA_apply : A ξ = ∑ k : Fin N, T k ((ρ (liftHom (g k))) (T k ξ)) := by
        simp only [A, hass, unitaryRepEval_sum, unitaryRepEval_mul, unitaryRepEval_single,
          one_smul, sum_apply,
          ContinuousLinearMap.comp_apply, T]
        rfl
      have hsq : ‖η‖ ^ 2 ≤ ‖η‖ * ‖ξ‖ := by
        have h1 : ‖η‖ ^ 2 = ((inner ℂ (η) (A ξ))).re := by
          change ‖η‖ ^ 2 = ((inner ℂ (η) (η))).re
          have hns := @inner_self_eq_norm_sq_to_K ℂ _ _ _ _ η
          have hre := congr_arg Complex.re hns
          have hcast : ((‖η‖ : ℂ) ^ 2).re = ‖η‖ ^ 2 := by
            rw [← Complex.ofReal_pow, Complex.ofReal_re]
          exact (hre.trans hcast).symm
        rw [h1, hA_apply, inner_sum, Complex.re_sum]
        calc ∑ k : Fin N, ((inner ℂ (η) (T k ((ρ (liftHom (g k))) (T k ξ))))).re
            = ∑ k : Fin N, ((inner ℂ (S k η) ((ρ (liftHom (g k))) (T k ξ)))).re := by
              refine Finset.sum_congr rfl fun k _ => by rw [hadj]
          _ ≤ ∑ k : Fin N, ‖S k η‖ * ‖T k ξ‖ := by
              refine Finset.sum_le_sum fun k _ => ?_
              calc ((inner ℂ (S k η) ((ρ (liftHom (g k))) (T k ξ)))).re
                  ≤ ‖(inner ℂ (S k η) ((ρ (liftHom (g k))) (T k ξ)))‖ := Complex.re_le_norm _
                _ ≤ ‖S k η‖ * ‖(ρ (liftHom (g k))) (T k ξ)‖ := norm_inner_le_norm _ _
                _ = ‖S k η‖ * ‖T k ξ‖ := by rw [LinearIsometryEquiv.norm_map]
          _ ≤ Real.sqrt (∑ k : Fin N, ‖S k η‖ ^ 2) * Real.sqrt (∑ k : Fin N, ‖T k ξ‖ ^ 2) :=
              Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
          _ = ‖η‖ * ‖ξ‖ := by
              rw [hpars_S, hpars_T, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
      by_cases hη0 : ‖η‖ = 0
      · rw [hη0]; exact norm_nonneg ξ
      · exact le_of_mul_le_mul_left (by rwa [sq] at hsq)
          (lt_of_le_of_ne (norm_nonneg η) (Ne.symm hη0))
    nlinarith [maxCStarNorm_nonneg (assemble projHom liftHom a)]
  · -- Lower bound: character sum is at least `N = 2 ^ p`
    have heval : ∀ k : Fin N,
        charEval χ (conjKer projHom (partialWord p (liftHom (g k)))⁻¹ (a (g k))) = 1 := by
      intro k
      have hpw : partialWord p (liftHom (g k)) = liftHom (u k) := by
        rw [hg_eq k]; exact partialWord_lift_posG p _ _ (bitList_length p k.1)
      have hfactor : conjKer projHom (liftHom (u k))⁻¹ (coeff k) =
          conjKer projHom (liftHom (u k)⁻¹) (P k) * conjKer projHom (liftHom (v k)) (P k) := by
        simp only [coeff, g, conjKer_mul, conjKer_conjKer, map_inv, map_mul, inv_mul_cancel_left]
      have hP_eval : ∀ (y : G2), χ (conjKerElem projHom (liftHom y) genZ) = rootCircle N k.1 →
          charEval χ (conjKer projHom (liftHom y) (P k)) = 1 := by
        intro y hy
        let φ : projHom.ker →* projHom.ker := MonoidHom.mk' (conjKerElem projHom (liftHom y))
          (fun h₁ h₂ => by ext; simp [conjKerElem, mul_assoc])
        have hmap : conjKer projHom (liftHom y) (P k) =
            ∑ m ∈ Finset.range N, MonoidAlgebra.single (conjKerElem projHom (liftHom y) (genZ ^ m))
              ((N : ℂ)⁻¹ * (ζ⁻¹) ^ (k.1 * m)) := by
          dsimp only [P, conjKer]
          have hgen : ∀ s : Finset ℕ, MonoidAlgebra.mapDomain (conjKerElem projHom (liftHom y))
              (∑ m ∈ s, MonoidAlgebra.single (genZ ^ m) ((N : ℂ)⁻¹ * (ζ⁻¹) ^ (k.1 * m))) =
              ∑ m ∈ s, MonoidAlgebra.single (conjKerElem projHom (liftHom y) (genZ ^ m))
                ((N : ℂ)⁻¹ * (ζ⁻¹) ^ (k.1 * m)) := by
            intro s; induction s using Finset.induction_on with
            | empty => simp
            | insert m s hm ih =>
              rw [Finset.sum_insert hm, MonoidAlgebra.mapDomain_add,
                MonoidAlgebra.mapDomain_single, ih, Finset.sum_insert hm]
          exact hgen _
        rw [hmap, charEval_sum]
        have hterm : ∀ m ∈ Finset.range N,
            charEval χ (MonoidAlgebra.single (conjKerElem projHom (liftHom y) (genZ ^ m))
              ((N : ℂ)⁻¹ * (ζ⁻¹) ^ (k.1 * m))) = (N : ℂ)⁻¹ := by
          intro m _
          have hpow : conjKerElem projHom (liftHom y) (genZ ^ m) =
              (conjKerElem projHom (liftHom y) genZ) ^ m := map_pow φ genZ m
          change MonoidAlgebra.lift ℂ ℂ projHom.ker (Circle.coeHom.comp χ) _ = _
          rw [MonoidAlgebra.lift_single, smul_eq_mul, MonoidHom.comp_apply,
            hpow, map_pow, map_pow, hy]
          change (N : ℂ)⁻¹ * (ζ⁻¹) ^ (k.1 * m) * (rootCircle N k.1 : ℂ) ^ m = (N : ℂ)⁻¹
          rw [coe_rootCircle, ← pow_mul, mul_assoc, inv_pow,
            inv_mul_cancel₀ (pow_ne_zero _ hζ0), mul_one]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')]
      rw [ha_apply k, hpw, hfactor, charEval_mul,
        hP_eval (u k)⁻¹ (by rw [kerChar_conj_genZ, inv_inv]; exact hψ_u k),
        hP_eval (v k) (by rw [kerChar_conj_genZ]; exact hψ_v k), one_mul]
    have hmem : Finset.image g Finset.univ ⊆ a.support := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      rw [Finsupp.mem_support_iff]
      intro h0
      have := heval k
      rw [h0, conjKer, MonoidAlgebra.mapDomain_zero, map_zero] at this; exact zero_ne_one this
    calc ((2 : ℝ) ^ p) = (N : ℝ) := by simp [N]
      _ = ∑ _k : Fin N, (1 : ℝ) := by simp
      _ = ∑ k : Fin N,
          ‖charEval χ (conjKer projHom (partialWord p (liftHom (g k)))⁻¹ (a (g k)))‖ ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => by rw [heval k]; simp
      _ = ∑ x ∈ Finset.image g Finset.univ,
          ‖charEval χ (conjKer projHom (partialWord p (liftHom x))⁻¹ (a x))‖ ^ 2 :=
          (Finset.sum_image (f := fun x => ‖charEval χ (conjKer projHom (partialWord p (liftHom x))⁻¹ (a x))‖ ^ 2) fun _ _ _ _ h => hg_inj h).symm
      _ ≤ ∑ x ∈ a.support,
          ‖charEval χ (conjKer projHom (partialWord p (liftHom x))⁻¹ (a x))‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hmem fun _ _ _ => sq_nonneg _

lemma exists_two_pow_gt (M : ℝ) (d : ℕ) : ∃ p : ℕ, 1 ≤ p ∧ M * ((p : ℝ) + 1) ^ d < (2 : ℝ) ^ p := by
  have htend : Filter.Tendsto (fun p : ℕ => ((p : ℝ) ^ d) / (2 : ℝ) ^ p)
      Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt d one_lt_two
  have hshift := htend.comp (Filter.tendsto_add_atTop_nat 1)
  have heps : (0 : ℝ) < (2 * (max M 1))⁻¹ := by positivity
  rcases (Metric.tendsto_atTop.mp hshift) _ heps with ⟨P, hP⟩
  refine ⟨max P 1, le_max_right _ _, ?_⟩
  set p := max P 1
  have h1 := hP p (le_max_left _ _)
  simp only [Function.comp_apply, Real.dist_eq, sub_zero, Nat.cast_add, Nat.cast_one] at h1
  have hnn : 0 ≤ ((p : ℝ) + 1) ^ d / (2 : ℝ) ^ (p + 1) := by positivity
  rw [abs_of_nonneg hnn] at h1
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (p + 1) := by positivity
  have h2 : ((p : ℝ) + 1) ^ d < (2 * max M 1)⁻¹ * (2 : ℝ) ^ (p + 1) :=
    (div_lt_iff₀ hpow).mp h1
  have hMpos : (0 : ℝ) < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have h3 : max M 1 * ((p : ℝ) + 1) ^ d < (2 : ℝ) ^ p := by
    calc max M 1 * ((p : ℝ) + 1) ^ d
        < max M 1 * ((2 * max M 1)⁻¹ * (2 : ℝ) ^ (p + 1)) :=
          mul_lt_mul_of_pos_left h2 hMpos
      _ = (2 : ℝ) ^ p := by rw [pow_succ]; field_simp [hMpos.ne']
  have hp1 : (0 : ℝ) < ((p : ℝ) + 1) ^ d := by positivity
  linarith [mul_le_mul_of_nonneg_right (le_max_left M 1) hp1.le]

end MO210047Proof


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_210047.main) := by
  intro hmain
  obtain ⟨C, d, M, hM, hC, hest⟩ :=
    hmain 3 MO210047Proof.G2 MO210047Proof.projHom MO210047Proof.proj_surj
      (fun g => MO210047Proof.liftHom g) MO210047Proof.proj_lift
  obtain ⟨p, hp1, hgt⟩ := MO210047Proof.exists_two_pow_gt M d
  obtain ⟨a, χ, hmax, hsum⟩ := MO210047Proof.counterexample_at_p hp1
  have hden : 0 < M * ((p : ℝ) + 1) ^ d := by positivity
  have hCp : 0 < C p := lt_of_lt_of_le (inv_pos.mpr hden) (hC p)
  have h1 : (M * ((p : ℝ) + 1) ^ d)⁻¹ * (2 : ℝ) ^ p ≤ 1 := by
    calc (M * ((p : ℝ) + 1) ^ d)⁻¹ * (2 : ℝ) ^ p
        ≤ C p * (2 : ℝ) ^ p := mul_le_mul_of_nonneg_right (hC p) (by positivity)
      _ ≤ C p * (∑ g ∈ a.support,
            ‖OMA.S_mo_210047.charEval χ
              (OMA.S_mo_210047.conjKer MO210047Proof.projHom
                (OMA.S_mo_210047.partialWord p (MO210047Proof.liftHom g))⁻¹ (a g))‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum hCp.le
      _ ≤ OMA.S_mo_210047.maxCStarNorm
            (OMA.S_mo_210047.assemble MO210047Proof.projHom
              (fun g => MO210047Proof.liftHom g) a) ^ 2 := hest p a χ
      _ ≤ 1 := hmax
  have h2 : (2 : ℝ) ^ p ≤ M * ((p : ℝ) + 1) ^ d := by
    have := mul_le_mul_of_nonneg_left h1 hden.le
    rwa [← mul_assoc, mul_inv_cancel₀ hden.ne', one_mul, mul_one] at this
  linarith
