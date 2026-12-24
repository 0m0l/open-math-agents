import OMAStatements.S_mo_455578
import Mathlib
-- Credit: @pankajarm

open scoped TensorProduct TensorPower
open OMA.S_mo_455578

namespace OMA.P455

variable {k V : Type} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}

theorem sum_comp' {ι M N P : Type} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    [AddCommGroup P] [Module k P] (s : Finset ι) (f : ι → M →ₗ[k] N) (g : P →ₗ[k] M) :
    (∑ i ∈ s, f i) ∘ₗ g = ∑ i ∈ s, f i ∘ₗ g := by
  ext x; simp

theorem comp_sum' {ι M N P : Type} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    [AddCommGroup P] [Module k P] (s : Finset ι) (f : ι → M →ₗ[k] N) (g : N →ₗ[k] P) :
    g ∘ₗ (∑ i ∈ s, f i) = ∑ i ∈ s, g ∘ₗ f i := by
  ext x; simp

theorem pi_self (i : Fin n) : proj k V n i ∘ₗ incl k V n i = LinearMap.id := by
  ext x; simp [proj, incl]

theorem pi_ne (i j : Fin n) (h : i ≠ j) : proj k V n i ∘ₗ incl k V n j = 0 := by
  ext x; simp [proj, incl, h]

theorem pi_self' (i : Fin n) (x) : proj k V n i (incl k V n i x) = x := by
  simp [proj, incl]

theorem pi_ne' (i j : Fin n) (h : i ≠ j) (x) : proj k V n i (incl k V n j x) = 0 := by
  simp [proj, incl, h]

theorem ext_src {M : Type} [AddCommGroup M] [Module k M] (f g : TCoalg k V n →ₗ[k] M)
    (h : ∀ m, f ∘ₗ incl k V n m = g ∘ₗ incl k V n m) : f = g :=
  LinearMap.pi_ext' h

theorem ext_tgt {M : Type} [AddCommGroup M] [Module k M] (f g : M →ₗ[k] TCoalg k V n)
    (h : ∀ m, proj k V n m ∘ₗ f = proj k V n m ∘ₗ g) : f = g := by
  exact LinearMap.ext fun x => funext fun m => LinearMap.congr_fun (h m) x

theorem sum_incl_proj : ∑ m : Fin n, incl k V n m ∘ₗ proj k V n m = LinearMap.id := by
  apply ext_src; intro j
  rw [sum_comp', Finset.sum_eq_single j]
  · rw [LinearMap.comp_assoc, pi_self]; rfl
  · intro b _ hb; rw [LinearMap.comp_assoc, pi_ne _ _ hb, LinearMap.comp_zero]
  · simp

theorem comp_split {M N : Type} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (f : TCoalg k V n →ₗ[k] N) (g : M →ₗ[k] TCoalg k V n) :
    f ∘ₗ g = ∑ m : Fin n, (f ∘ₗ incl k V n m) ∘ₗ (proj k V n m ∘ₗ g) := by
  conv_lhs => rw [← LinearMap.id_comp g, ← sum_incl_proj]
  rw [sum_comp', comp_sum']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [LinearMap.comp_assoc]

/-- lowering tensor length by at least `r` -/
def Low (k V : Type) [CommRing k] [AddCommGroup V] [Module k V] (n : ℕ) (r : ℕ)
    (X : TCoalg k V n →ₗ[k] TCoalg k V n) : Prop :=
  ∀ i j : Fin n, j.1 < i.1 + r → proj k V n i ∘ₗ X ∘ₗ incl k V n j = 0

theorem Low.comp {r s : ℕ} {X Y : TCoalg k V n →ₗ[k] TCoalg k V n}
    (hX : Low k V n r X) (hY : Low k V n s Y) : Low k V n (r + s) (X ∘ₗ Y) := by
  intro i j hij
  have := comp_split (proj k V n i ∘ₗ X) (Y ∘ₗ incl k V n j)
  rw [show proj k V n i ∘ₗ (X ∘ₗ Y) ∘ₗ incl k V n j = (proj k V n i ∘ₗ X) ∘ₗ (Y ∘ₗ incl k V n j)
    by simp only [LinearMap.comp_assoc], this]
  refine Finset.sum_eq_zero fun m _ => ?_
  by_cases hm : m.1 < i.1 + r
  · have h1 : (proj k V n i ∘ₗ X) ∘ₗ incl k V n m = 0 := by
      rw [LinearMap.comp_assoc]; exact hX i m hm
    rw [h1, LinearMap.zero_comp]
  · have h1 : proj k V n m ∘ₗ (Y ∘ₗ incl k V n j) = 0 := hY m j (by omega)
    rw [h1, LinearMap.comp_zero]

theorem Low.add {r : ℕ} {X Y : TCoalg k V n →ₗ[k] TCoalg k V n}
    (hX : Low k V n r X) (hY : Low k V n r Y) : Low k V n r (X + Y) := by
  intro i j hij
  rw [LinearMap.add_comp, LinearMap.comp_add, hX i j hij, hY i j hij, add_zero]

theorem Low.sub {r : ℕ} {X Y : TCoalg k V n →ₗ[k] TCoalg k V n}
    (hX : Low k V n r X) (hY : Low k V n r Y) : Low k V n r (X - Y) := by
  intro i j hij
  rw [LinearMap.sub_comp, LinearMap.comp_sub, hX i j hij, hY i j hij, sub_zero]

theorem Low.smul {r : ℕ} {X : TCoalg k V n →ₗ[k] TCoalg k V n} (c : k)
    (hX : Low k V n r X) : Low k V n r (c • X) := by
  intro i j hij
  rw [LinearMap.smul_comp, LinearMap.comp_smul, hX i j hij, smul_zero]

theorem Low.mono {r s : ℕ} {X : TCoalg k V n →ₗ[k] TCoalg k V n}
    (hX : Low k V n r X) (h : s ≤ r) : Low k V n s X :=
  fun i j hij => hX i j (by omega)

theorem Low.eq_zero {X : TCoalg k V n →ₗ[k] TCoalg k V n} (hX : Low k V n n X) : X = 0 := by
  apply ext_src; intro j; apply ext_tgt; intro i
  rw [hX i j (by omega)]; rfl

theorem Low.pow {r : ℕ} {X : TCoalg k V n →ₗ[k] TCoalg k V n} (hX : Low k V n r X) (m : ℕ) :
    Low k V n (r * m) (X ^ m) := by
  induction m with
  | zero =>
    intro i j h
    rw [pow_zero, Module.End.one_eq_id, LinearMap.id_comp]
    exact pi_ne i j (fun e => by subst e; omega)
  | succ m ih =>
    rw [pow_succ, Module.End.mul_eq_comp]
    have := ih.comp hX
    rwa [← Nat.mul_succ] at this

theorem Low.zero_left {r : ℕ} {X : TCoalg k V n →ₗ[k] TCoalg k V n} (hX : Low k V n r X)
    (j : Fin n) (hj : j.1 < r) : X ∘ₗ incl k V n j = 0 := by
  apply ext_tgt; intro i
  simp only [LinearMap.comp_zero, LinearMap.comp_assoc]; exact hX i j (by omega)

theorem Low.zero_right {r : ℕ} {X : TCoalg k V n →ₗ[k] TCoalg k V n} (hX : Low k V n r X)
    (i : Fin n) (hi : n ≤ i.1 + r) : proj k V n i ∘ₗ X = 0 := by
  apply ext_src; intro j
  rw [LinearMap.comp_assoc, hX i j (by omega)]; rfl


open PiTensorProduct in
theorem mulEquiv_symm_tprod (a b : ℕ) (f : Fin (a + b) → V) :
    (TensorPower.mulEquiv (R := k) (M := V) (n := a) (m := b)).symm (tprod k f) =
      tprod k (fun i => f (Fin.castAdd b i)) ⊗ₜ tprod k (fun i => f (Fin.natAdd a i)) := by
  rw [LinearEquiv.symm_apply_eq]
  have := TensorPower.tprod_mul_tprod k (fun i => f (Fin.castAdd b i)) (fun i => f (Fin.natAdd a i))
  rw [TensorPower.gMul_def] at this
  rw [this, Fin.append_castAdd_natAdd]

open PiTensorProduct in
theorem mulEquiv_tprod (a b : ℕ) (f : Fin a → V) (g : Fin b → V) :
    (TensorPower.mulEquiv (R := k) (M := V) (n := a) (m := b)) (tprod k f ⊗ₜ tprod k g) =
      tprod k (Fin.append f g) := by
  have := TensorPower.tprod_mul_tprod k f g
  rw [TensorPower.gMul_def] at this
  exact this

theorem incl_congr (a b : ℕ) (h : a = b) (ha : a < n) (hb : b < n) (x : ⨂[k]^(a + 1) V) :
    incl k V n ⟨a, ha⟩ x = incl k V n ⟨b, hb⟩ (TensorPower.cast k V (by rw [h]) x) := by
  subst h; simp

theorem pi_cast (a b : ℕ) (h : a = b) (ha : a < n) (hb : b < n) :
    proj k V n ⟨a, ha⟩ ∘ₗ incl k V n ⟨b, hb⟩ =
      (TensorPower.cast k V (show b + 1 = a + 1 by rw [h])).toLinearMap := by
  subst h; rw [pi_self, TensorPower.cast_refl]; rfl

theorem dec_incl (m : Fin n) : deconcat k V n ∘ₗ incl k V n m =
    ∑ i : Fin m.1, (TensorProduct.map
        (incl k V n ⟨i.1, Nat.lt_trans i.2 m.2⟩)
        (incl k V n ⟨m.1 - 1 - i.1, by omega⟩)) ∘ₗ
      ((TensorPower.mulEquiv (R := k) (M := V)
          (n := i.1 + 1) (m := m.1 - 1 - i.1 + 1)).symm.toLinearMap ∘ₗ
        (TensorPower.cast k V (show m.1 + 1 = (i.1 + 1) + (m.1 - 1 - i.1 + 1) by omega)).toLinearMap) := by
  unfold deconcat
  rw [sum_comp', Finset.sum_eq_single m]
  · rw [sum_comp']
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [LinearMap.comp_assoc, pi_self, LinearMap.comp_id]
  · intro b _ hb
    rw [sum_comp']
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [LinearMap.comp_assoc, pi_ne _ _ hb, LinearMap.comp_zero]
  · simp

/-- general shape of D2 -/
theorem d2_exact (σ : V →ₗ[k] V) (b₂ : ⨂[k]^2 V →ₗ[k] ⨂[k]^1 V) (i j : Fin n)
    (h : j.1 ≠ i.1 + 1) : proj k V n i ∘ₗ barDiff2 k V n σ b₂ ∘ₗ incl k V n j = 0 := by
  unfold barDiff2
  rw [sum_comp', comp_sum']
  refine Finset.sum_eq_zero fun m _ => ?_
  by_cases hi : i = ⟨m.1, by omega⟩
  · have hj : (⟨m.1 + 1, by omega⟩ : Fin n) ≠ j := by
      intro e; subst hi; rw [← e] at h; exact h rfl
    simp only [LinearMap.comp_assoc, pi_ne _ _ hj, LinearMap.comp_zero]
  · rw [← LinearMap.comp_assoc, ← LinearMap.comp_assoc, pi_ne _ _ hi]; simp

theorem d2_low (σ : V →ₗ[k] V) (b₂ : ⨂[k]^2 V →ₗ[k] ⨂[k]^1 V) :
    Low k V n 1 (barDiff2 k V n σ b₂) :=
  fun i j hij => d2_exact σ b₂ i j (by omega)

theorem d2_incl (σ : V →ₗ[k] V) (b₂ : ⨂[k]^2 V →ₗ[k] ⨂[k]^1 V) (b : ℕ) (hb : b + 1 < n) :
    barDiff2 k V n σ b₂ ∘ₗ incl k V n ⟨b + 1, hb⟩ =
      incl k V n ⟨b, by omega⟩ ∘ₗ (barDiff2Step k V σ b₂ b ∘ₗ
        (TensorPower.cast k V (show b + 1 + 1 = b + 2 by omega)).toLinearMap) := by
  unfold barDiff2
  rw [sum_comp', Finset.sum_eq_single ⟨b, by omega⟩]
  · simp only [LinearMap.comp_assoc, pi_self, LinearMap.comp_id]
  · intro m _ hm
    have : (⟨m.1 + 1, by omega⟩ : Fin n) ≠ ⟨b + 1, hb⟩ := by
      intro e; apply hm; ext; simp [Fin.ext_iff] at e; exact e
    simp only [LinearMap.comp_assoc, pi_ne _ _ this, LinearMap.comp_zero]
  · simp

theorem proj0_d2 (σ : V →ₗ[k] V) (b₂ : ⨂[k]^2 V →ₗ[k] ⨂[k]^1 V) (hn : 1 < n) :
    proj k V n ⟨0, by omega⟩ ∘ₗ barDiff2 k V n σ b₂ =
      barDiff2Step k V σ b₂ 0 ∘ₗ ((TensorPower.cast k V (show 0 + 1 + 1 = 0 + 2 by omega)).toLinearMap
        ∘ₗ proj k V n ⟨1, hn⟩) := by
  unfold barDiff2
  rw [comp_sum', Finset.sum_eq_single ⟨0, by omega⟩]
  · simp only [← LinearMap.comp_assoc, pi_self, LinearMap.id_comp]
  · intro m _ hm
    have : (⟨0, by omega⟩ : Fin n) ≠ ⟨m.1, by omega⟩ := by
      intro e; apply hm; ext; simp [Fin.ext_iff] at e ⊢; omega
    simp only [← LinearMap.comp_assoc, pi_ne _ _ this, LinearMap.zero_comp]
  · simp


theorem sandwich (a b i j : Fin n) (f : ⨂[k]^(b.1 + 1) V →ₗ[k] ⨂[k]^(a.1 + 1) V) (h : i ≠ a ∨ j ≠ b) :
    proj k V n i ∘ₗ (incl k V n a ∘ₗ (f ∘ₗ proj k V n b)) ∘ₗ incl k V n j = 0 := by
  rcases h with h | h
  · rw [← LinearMap.comp_assoc, ← LinearMap.comp_assoc, pi_ne _ _ h]; simp
  · simp only [LinearMap.comp_assoc, pi_ne _ _ (Ne.symm h), LinearMap.comp_zero]

section theta
variable (hn : 3 ≤ n) (φ : ⨂[k]^(n - 1) V →ₗ[k] ⨂[k]^1 V)
include hn

theorem theta_eq : specCoderiv k V n hn φ =
    incl k V n ⟨0, by omega⟩ ∘ₗ ((φ ∘ₗ (TensorPower.cast k V (show n - 2 + 1 = n - 1 by omega)).toLinearMap)
      ∘ₗ proj k V n ⟨n - 2, by omega⟩) +
    incl k V n ⟨1, by omega⟩ ∘ₗ ((((TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := 1)).toLinearMap).comp
      (((TensorProduct.map φ LinearMap.id).comp
          (((TensorPower.mulEquiv (R := k) (M := V) (n := n - 1) (m := 1)).symm.toLinearMap).comp
            ((TensorPower.cast k V (show n - 1 + 1 = (n - 1) + 1 by omega)).toLinearMap)) +
        (TensorProduct.map LinearMap.id φ).comp
          (((TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := n - 1)).symm.toLinearMap).comp
            ((TensorPower.cast k V (show n - 1 + 1 = 1 + (n - 1) by omega)).toLinearMap))))) ∘ₗ
        proj k V n ⟨n - 1, by omega⟩) := rfl

theorem theta_low : Low k V n (n - 2) (specCoderiv k V n hn φ) := by
  intro i j hij
  rw [theta_eq, LinearMap.add_comp, LinearMap.comp_add]
  have hA : proj k V n i ∘ₗ (incl k V n ⟨0, by omega⟩ ∘ₗ
      ((φ ∘ₗ (TensorPower.cast k V (show n - 2 + 1 = n - 1 by omega)).toLinearMap)
      ∘ₗ proj k V n ⟨n - 2, by omega⟩)) ∘ₗ incl k V n j = 0 := by
    by_cases hj : (⟨n - 2, by omega⟩ : Fin n) = j
    · have hi : i ≠ ⟨0, by omega⟩ := by
        intro e; rw [Fin.ext_iff] at hj e; simp at hj e; omega
      simp only [← LinearMap.comp_assoc, pi_ne _ _ hi, LinearMap.zero_comp]
    · simp only [LinearMap.comp_assoc, pi_ne _ _ hj, LinearMap.comp_zero]
  have hB : ∀ (f : ⨂[k]^(n - 1 + 1) V →ₗ[k] ⨂[k]^(1 + 1) V),
      proj k V n i ∘ₗ (incl k V n ⟨1, by omega⟩ ∘ₗ (f ∘ₗ proj k V n ⟨n - 1, by omega⟩)) ∘ₗ
        incl k V n j = 0 := by
    intro f
    by_cases hj : (⟨n - 1, by omega⟩ : Fin n) = j
    · have hi : i ≠ ⟨1, by omega⟩ := by
        intro e; rw [Fin.ext_iff] at hj e; simp at hj e; omega
      simp only [← LinearMap.comp_assoc, pi_ne _ _ hi, LinearMap.zero_comp]
    · simp only [LinearMap.comp_assoc, pi_ne _ _ hj, LinearMap.comp_zero]
  rw [hA, hB, add_zero]

theorem theta_incl_a (m : Fin n) (hm : m.1 = n - 2) :
    specCoderiv k V n hn φ ∘ₗ incl k V n m = incl k V n ⟨0, by omega⟩ ∘ₗ
      (φ ∘ₗ (TensorPower.cast k V (show m.1 + 1 = n - 1 by omega)).toLinearMap) := by
  obtain ⟨m, hm'⟩ := m; simp only at hm; subst hm
  rw [theta_eq, LinearMap.add_comp]
  have h1 : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨n - 2, by omega⟩ := by
    intro e; simp [Fin.ext_iff] at e; omega
  simp only [LinearMap.comp_assoc, pi_self, pi_ne _ _ h1, LinearMap.comp_zero, LinearMap.comp_id,
    add_zero]

theorem theta_incl_z (m : Fin n) (hm : m.1 < n - 2) :
    specCoderiv k V n hn φ ∘ₗ incl k V n m = 0 := by
  rw [theta_eq, LinearMap.add_comp]
  have h1 : (⟨n - 1, by omega⟩ : Fin n) ≠ m := by
    intro e; rw [Fin.ext_iff] at e; simp at e; omega
  have h2 : (⟨n - 2, by omega⟩ : Fin n) ≠ m := by
    intro e; rw [Fin.ext_iff] at e; simp at e; omega
  simp only [LinearMap.comp_assoc, pi_ne _ _ h1, pi_ne _ _ h2, LinearMap.comp_zero, add_zero]

theorem theta_incl_top (m : Fin n) (hm : m.1 = n - 1) :
    specCoderiv k V n hn φ ∘ₗ incl k V n m = incl k V n ⟨1, by omega⟩ ∘ₗ
    (((TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := 1)).toLinearMap).comp
      (((TensorProduct.map φ LinearMap.id).comp
          (((TensorPower.mulEquiv (R := k) (M := V) (n := n - 1) (m := 1)).symm.toLinearMap).comp
            ((TensorPower.cast k V (show m.1 + 1 = (n - 1) + 1 by omega)).toLinearMap)) +
        (TensorProduct.map LinearMap.id φ).comp
          (((TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := n - 1)).symm.toLinearMap).comp
            ((TensorPower.cast k V (show m.1 + 1 = 1 + (n - 1) by omega)).toLinearMap))))) := by
  obtain ⟨m, hm'⟩ := m; simp only at hm; subst hm
  rw [theta_eq, LinearMap.add_comp]
  have h1 : (⟨n - 2, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
    intro e; simp [Fin.ext_iff] at e; omega
  simp only [LinearMap.comp_assoc, pi_self, pi_ne _ _ h1, LinearMap.comp_zero, LinearMap.comp_id,
    zero_add]

theorem theta_p0 : proj k V n ⟨0, (by omega)⟩ ∘ₗ specCoderiv k V n hn φ ∘ₗ
    incl k V n ⟨n - 2, (by omega)⟩ =
    φ ∘ₗ (TensorPower.cast k V (show n - 2 + 1 = n - 1 by omega)).toLinearMap := by
  rw [theta_incl_a hn φ _ rfl, ← LinearMap.comp_assoc, pi_self, LinearMap.id_comp]

end theta


theorem incl_cast (a b : ℕ) (h : a + 1 = b + 1) (ha : a < n) (hb : b < n) (x : ⨂[k]^(a + 1) V) :
    incl k V n ⟨b, hb⟩ (TensorPower.cast k V h x) = incl k V n ⟨a, ha⟩ x := by
  obtain rfl : a = b := by omega
  simp

theorem incl_eq_cast (a b : ℕ) (hab : a = b) (ha : a < n) (hb : b < n) (x : ⨂[k]^(a + 1) V)
    (y : ⨂[k]^(b + 1) V) (h : TensorPower.cast k V (by rw [hab]) x = y) :
    incl k V n ⟨a, ha⟩ x = incl k V n ⟨b, hb⟩ y := by
  subst hab; subst h; simp

theorem cast_self' (a : ℕ) (h : a = a) (x : ⨂[k]^a V) : TensorPower.cast k V h x = x := by simp

theorem tprod_congr' {a b : ℕ} (h : a = b) (g : Fin a → V) (g' : Fin b → V)
    (hg : ∀ i, g i = g' (Fin.cast h i)) :
    TensorPower.cast k V h (PiTensorProduct.tprod k g) = PiTensorProduct.tprod k g' := by
  subst h; simp only [TensorPower.cast_refl, LinearEquiv.refl_apply]; congr 1; funext i
  simpa using hg i

theorem spl_mul (a b c d : ℕ) (h1 : a = c) (h2 : b = d) (h : a + b = c + d)
    (Y : ⨂[k]^a V ⊗[k] ⨂[k]^b V) :
    (TensorPower.mulEquiv (R := k) (M := V) (n := c) (m := d)).symm
      (TensorPower.cast k V h (TensorPower.mulEquiv Y)) =
      TensorProduct.map (TensorPower.cast k V h1).toLinearMap (TensorPower.cast k V h2).toLinearMap Y := by
  subst h1 h2
  simp

theorem dec_incl0 (h : 0 < n) : deconcat k V n ∘ₗ incl k V n ⟨0, h⟩ = 0 := by
  rw [dec_incl]; simp

theorem rl_map {M : Type} [AddCommGroup M] [Module k M] (X : TCoalg k V n →ₗ[k] TCoalg k V n)
    (f : M →ₗ[k] TCoalg k V n) {M' : Type} [AddCommGroup M'] [Module k M'] (f' : M' →ₗ[k] TCoalg k V n) :
    (X.rTensor (TCoalg k V n) + X.lTensor (TCoalg k V n)) ∘ₗ TensorProduct.map f f' =
      TensorProduct.map (X ∘ₗ f) f' + TensorProduct.map f (X ∘ₗ f') := by
  rw [LinearMap.add_comp, LinearMap.rTensor, LinearMap.lTensor, ← TensorProduct.map_comp,
    ← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.id_comp]

theorem rl_map' {M : Type} [AddCommGroup M] [Module k M] (X : TCoalg k V n →ₗ[k] TCoalg k V n)
    (f : M →ₗ[k] TCoalg k V n) {M' : Type} [AddCommGroup M'] [Module k M']
    (f' : M' →ₗ[k] TCoalg k V n) {P : Type} [AddCommGroup P] [Module k P] (S : P →ₗ[k] M ⊗[k] M') :
    (X.rTensor (TCoalg k V n) + X.lTensor (TCoalg k V n)) ∘ₗ (TensorProduct.map f f' ∘ₗ S) =
      (TensorProduct.map (X ∘ₗ f) f' + TensorProduct.map f (X ∘ₗ f')) ∘ₗ S := by
  rw [← LinearMap.comp_assoc, rl_map]

theorem theta_coder (hn : 3 ≤ n) (φ : ⨂[k]^(n - 1) V →ₗ[k] ⨂[k]^1 V) :
    deconcat k V n ∘ₗ specCoderiv k V n hn φ =
      ((specCoderiv k V n hn φ).rTensor (TCoalg k V n) +
        (specCoderiv k V n hn φ).lTensor (TCoalg k V n)) ∘ₗ deconcat k V n := by
  apply ext_src; intro j
  rw [LinearMap.comp_assoc, LinearMap.comp_assoc, dec_incl, comp_sum']
  simp only [LinearMap.add_comp, ← LinearMap.comp_assoc, LinearMap.rTensor_comp_map,
    LinearMap.lTensor_comp_map]
  by_cases hj : j.1 = n - 1
  · obtain ⟨j, hj'⟩ := j; simp only at hj; subst hj
    rw [LinearMap.comp_assoc, theta_incl_top hn φ ⟨n - 1, hj'⟩ rfl, ← LinearMap.comp_assoc]
    rw [dec_incl ⟨1, by omega⟩, Fin.sum_univ_one]
    rw [Finset.sum_add_distrib]
    rw [Finset.sum_eq_single ⟨n - 2, (by show n - 2 < n - 1; omega)⟩ (fun b _ hb => by
        rw [theta_incl_z hn φ _ (by
          have : b.1 ≠ n - 2 := fun e => hb (Fin.ext e)
          simp; omega)]
        simp) (fun h => absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single ⟨0, (by show 0 < n - 1; omega)⟩ (fun b _ hb => by
        rw [theta_incl_z hn φ _ (by
          have : b.1 ≠ 0 := fun e => hb (Fin.ext e)
          simp; omega)]
        simp) (fun h => absurd (Finset.mem_univ _) h)]
    rw [theta_incl_a hn φ _ (by simp), theta_incl_a hn φ _ (by simp; omega)]
    apply PiTensorProduct.ext; apply MultilinearMap.ext; intro f
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.add_apply,
      LinearEquiv.coe_coe, TensorPower.cast_tprod, mulEquiv_symm_tprod, map_add,
      TensorProduct.map_tmul, LinearMap.id_apply]
    rw [spl_mul 1 1 _ _ rfl rfl, spl_mul 1 1 _ _ rfl rfl]
    simp only [TensorProduct.map_tmul, LinearEquiv.coe_coe, TensorPower.cast_tprod]
    congr 1 <;> congr 1
    · apply incl_eq_cast _ _ (by simp)
      rw [TensorPower.cast_cast]; erw [cast_self']
      congr 2
      try (funext i; simp only [Function.comp_apply]; congr 1; ext; simp <;> omega)
    · apply incl_eq_cast _ _ (by simp; omega)
      apply tprod_congr'; intro i; simp only [Function.comp_apply]; congr 1; ext; simp <;> omega
    · apply incl_eq_cast _ _ (by simp)
      rw [TensorPower.cast_cast]; erw [cast_self']
      congr 2
      try (funext i; simp only [Function.comp_apply]; congr 1; ext; simp <;> omega)
  · have hL : (deconcat k V n ∘ₗ specCoderiv k V n hn φ) ∘ₗ incl k V n j = 0 := by
      rw [LinearMap.comp_assoc]
      by_cases h2 : j.1 = n - 2
      · rw [theta_incl_a hn φ j h2, ← LinearMap.comp_assoc, dec_incl0, LinearMap.zero_comp]
      · have := j.2
        rw [theta_incl_z hn φ j (by omega), LinearMap.comp_zero]
    rw [hL]; symm; apply Finset.sum_eq_zero; intro i _
    have := i.2; have := j.2
    rw [theta_incl_z hn φ _ (by simp; omega), theta_incl_z hn φ _ (by simp; omega)]; simp

theorem theta_sq (hn : 3 ≤ n) (φ : ⨂[k]^(n - 1) V →ₗ[k] ⨂[k]^1 V) :
    TensorProduct.map (specCoderiv k V n hn φ) (specCoderiv k V n hn φ) ∘ₗ deconcat k V n = 0 := by
  apply ext_src; intro j
  rw [LinearMap.comp_assoc, dec_incl, comp_sum']
  apply Finset.sum_eq_zero; intro i _
  have := i.2; have := j.2
  rw [← LinearMap.comp_assoc, ← TensorProduct.map_comp]
  by_cases hi : i.1 < n - 2
  · rw [theta_incl_z hn φ _ (by simp; omega)]; simp
  · rw [theta_incl_z hn φ ⟨j.1 - 1 - i.1, by omega⟩ (by simp; omega)]; simp

theorem spec_auto (hn : 3 ≤ n) (φ : ⨂[k]^(n - 1) V →ₗ[k] ⨂[k]^1 V) :
    IsBarCoalgAuto k V n (specBarAuto k V n hn φ) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold specBarAuto
    rw [TensorProduct.map_add_left, TensorProduct.map_add_right, TensorProduct.map_add_right,
      LinearMap.comp_add, theta_coder]
    simp only [LinearMap.add_comp, theta_sq, TensorProduct.map_id, LinearMap.id_comp,
      LinearMap.comp_id, add_zero]
    rw [LinearMap.rTensor, LinearMap.lTensor]; abel
  · intro i j hij
    unfold specBarAuto
    rw [LinearMap.add_comp, LinearMap.comp_add, LinearMap.id_comp,
      pi_ne _ _ (fun e => by rw [e] at hij; exact lt_irrefl _ hij),
      theta_low hn φ i j (by omega), add_zero]
  · intro i
    unfold specBarAuto
    rw [LinearMap.add_comp, LinearMap.comp_add, LinearMap.id_comp, pi_self,
      theta_low hn φ i i (by omega), add_zero]

noncomputable def lg {R : Type} [Ring R] [Module ℚ R] (M : ℕ) (x : R) : R :=
  ∑ i ∈ Finset.range M, ((-1 : ℚ) ^ i / (i + 1)) • x ^ (i + 1)

theorem lg_map {R S : Type} [Ring R] [Module ℚ R] [Ring S] [Module ℚ S] (f : R →+* S) (M : ℕ)
    (x : R) : f (lg M x) = lg M (f x) := by
  simp [lg, map_sum, map_rat_smul, map_pow]

theorem lg_zero {R : Type} [Ring R] [Module ℚ R] (M : ℕ) : lg M (0 : R) = 0 := by
  simp [lg]

open Polynomial in
theorem deriv_lg {R : Type} [CommRing R] [Algebra ℚ R] (M : ℕ) (u : R[X]) :
    derivative (lg M u) = (∑ i ∈ Finset.range M, (-u) ^ i) * derivative u := by
  unfold lg
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_rat_smul, derivative_pow]
  simp only [add_tsub_cancel_right, Polynomial.C_eq_natCast]
  rw [mul_assoc, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  have h1 : (-1 : ℚ) ^ i / (i + 1) * ((i + 1 : ℕ) : ℚ) = (-1) ^ i := by
    push_cast; field_simp
  rw [h1]
  rcases Nat.even_or_odd i with h | h
  · simp [h.neg_one_pow, h.neg_pow]
  · simp [h.neg_one_pow, h.neg_pow]

open Polynomial in
theorem eq_zero_of_deriv {R : Type} [CommRing R] [Algebra ℚ R] (H : R[X])
    (hd : derivative H = 0) (h0 : H.eval 0 = 0) : H = 0 := by
  ext m
  cases m with
  | zero => simpa [Polynomial.coeff_zero_eq_eval_zero] using h0
  | succ m =>
    have := congrArg (fun p => p.coeff m) hd
    simp only [coeff_derivative, coeff_zero] at this
    have hu : IsUnit ((m : R) + 1) := by
      have : ((m : R) + 1) = algebraMap ℚ R ((m : ℚ) + 1) := by simp
      rw [this]; exact (IsUnit.mk0 _ (by positivity)).map _
    simpa using (hu.mul_left_eq_zero).mp this

open Polynomial in
theorem lg_id {R : Type} [CommRing R] [Algebra ℚ R] (N : ℕ) (a b : R) (ha : a ^ N = 0)
    (hb : b ^ N = 0) : lg (2 * N) (a + b + a * b) = lg (2 * N) a + lg (2 * N) b := by
  set α : R[X] := C a * X with hαdef
  set β : R[X] := C b * X with hβdef
  have hα : α ^ N = 0 := by rw [hαdef, mul_pow, ← C_pow, ha, C_0, zero_mul]
  have hβ : β ^ N = 0 := by rw [hβdef, mul_pow, ← C_pow, hb, C_0, zero_mul]
  have hα2 : α ^ (2 * N) = 0 := pow_eq_zero_of_le (by omega) hα
  have hβ2 : β ^ (2 * N) = 0 := pow_eq_zero_of_le (by omega) hβ
  have hγ : (α + β + α * β) ^ (2 * N) = 0 := by
    rw [show α + β + α * β = α * (1 + β) + β by ring]
    refine (Commute.all _ _).add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero (m := N) (n := N)
      ?_ hβ (by omega)
    rw [mul_pow, hα, zero_mul]
  have key : ∀ u : R[X], u ^ (2 * N) = 0 →
      (1 + u) * derivative (lg (2 * N) u) = derivative u := by
    intro u hu
    rw [deriv_lg, ← mul_assoc, mul_comm (1 + u), show (1 + u) = 1 - (-u) by ring,
      geom_sum_mul_neg, neg_pow, hu, mul_zero, sub_zero, one_mul]
  set H := lg (2 * N) (α + β + α * β) - lg (2 * N) α - lg (2 * N) β with hH
  have hd : derivative H = 0 := by
    have e1 := key _ hγ
    have e2 := key _ hα2
    have e3 := key _ hβ2
    have hu : IsUnit ((1 + α) * (1 + β)) :=
      (IsNilpotent.isUnit_one_add ⟨N, hα⟩).mul (IsNilpotent.isUnit_one_add ⟨N, hβ⟩)
    apply hu.mul_right_eq_zero.mp
    rw [hH, map_sub, map_sub]
    have : (1 + α) * (1 + β) = 1 + (α + β + α * β) := by ring
    rw [mul_sub, mul_sub, this, e1, ← this,
      show (1 + α) * (1 + β) * derivative (lg (2 * N) α) =
        (1 + β) * ((1 + α) * derivative (lg (2 * N) α)) by ring, e2,
      show (1 + α) * (1 + β) * derivative (lg (2 * N) β) =
        (1 + α) * ((1 + β) * derivative (lg (2 * N) β)) by ring, e3]
    simp only [derivative_add, derivative_mul]
    ring
  have h0 : H.eval 0 = 0 := by
    have := lg_map (Polynomial.evalRingHom (0 : R)) (2 * N)
    simp only [coe_evalRingHom] at this
    rw [hH, eval_sub, eval_sub, this, this, this]
    simp [hαdef, hβdef, lg_zero]
  have hz := eq_zero_of_deriv H hd h0
  have := congrArg (Polynomial.eval (1 : R)) hz
  have hm := lg_map (Polynomial.evalRingHom (1 : R)) (2 * N)
  simp only [coe_evalRingHom] at hm
  rw [hH, eval_sub, eval_sub, hm, hm, hm, eval_zero] at this
  simp only [hαdef, hβdef, eval_add, eval_mul, eval_C, eval_X, mul_one] at this
  rw [sub_sub, sub_eq_zero] at this
  exact this


theorem pi_cast' (a b : ℕ) (h : a = b) (ha : a < n) (hb : b < n) (x : ⨂[k]^(b + 1) V) :
    proj k V n ⟨a, ha⟩ (incl k V n ⟨b, hb⟩ x) = TensorPower.cast k V (by simp [h]) x := by
  subst h; simp [pi_self']

theorem p00 (h1 : 1 < n) : ∃ S : ⨂[k]^(1 + 1) V →ₗ[k] ⨂[k]^1 V ⊗[k] ⨂[k]^1 V,
    Function.Injective S ∧
    TensorProduct.map (proj k V n ⟨0, by omega⟩) (proj k V n ⟨0, by omega⟩) ∘ₗ deconcat k V n =
      S ∘ₗ proj k V n ⟨1, h1⟩ := by
  refine ⟨(TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := 1)).symm.toLinearMap,
    LinearEquiv.injective _, ?_⟩
  apply ext_src; intro j
  rw [LinearMap.comp_assoc, LinearMap.comp_assoc, dec_incl, comp_sum']
  by_cases hj : j.1 = 1
  · obtain ⟨j, hj'⟩ := j; simp only at hj; subst hj
    rw [Fin.sum_univ_one, pi_self, LinearMap.comp_id]
    apply PiTensorProduct.ext; apply MultilinearMap.ext; intro f
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      TensorPower.cast_tprod, mulEquiv_symm_tprod, TensorProduct.map_tmul]
    rw [pi_cast' 0 _ (by simp), pi_cast' 0 _ (by simp)]
    simp only [TensorPower.cast_tprod]
    congr 1 <;> congr 1 <;> funext i <;> simp only [Function.comp_apply] <;> congr 1 <;> ext <;>
      simp <;> omega
  · have : proj k V n ⟨1, h1⟩ ∘ₗ incl k V n j = 0 := pi_ne _ _ (fun e => hj (by rw [← e]))
    rw [this, LinearMap.comp_zero]
    apply Finset.sum_eq_zero; intro i _
    rw [← LinearMap.comp_assoc, ← TensorProduct.map_comp]
    have := i.2; have := j.2
    by_cases hi : i.1 = 0
    · rw [pi_ne ⟨0, by omega⟩ ⟨j.1 - 1 - i.1, by omega⟩ (by
        intro e; rw [Fin.ext_iff] at e; simp at e; omega)]
      simp
    · rw [pi_ne ⟨0, by omega⟩ ⟨i.1, by omega⟩ (by
        intro e; rw [Fin.ext_iff] at e; simp at e; omega)]
      simp

section ops
variable (hn : 3 ≤ n) (σ : V →ₗ[k] V) (b₂ : ⨂[k]^2 V →ₗ[k] ⨂[k]^1 V)

theorem dn_low (b : ⨂[k]^n V →ₗ[k] ⨂[k]^1 V) : Low k V n (n - 1) (barDiffN k V n hn b) := by
  intro i j hij
  unfold barDiffN
  by_cases hj : (⟨n - 1, by omega⟩ : Fin n) = j
  · have hi : i ≠ ⟨0, by omega⟩ := by
      intro e; rw [Fin.ext_iff] at hj e; simp at hj e; omega
    simp only [← LinearMap.comp_assoc, pi_ne _ _ hi, LinearMap.zero_comp]
  · simp only [LinearMap.comp_assoc, pi_ne _ _ hj, LinearMap.comp_zero]

theorem dn_comp (G : TCoalg k V n →ₗ[k] TCoalg k V n) (hG : Low k V n 1 G)
    (b : ⨂[k]^n V →ₗ[k] ⨂[k]^1 V) : G ∘ₗ barDiffN k V n hn b = 0 := by
  unfold barDiffN
  rw [← LinearMap.comp_assoc, hG.zero_left ⟨0, by omega⟩ (by simp), LinearMap.zero_comp]

theorem comp_dn (G : TCoalg k V n →ₗ[k] TCoalg k V n) (hG : Low k V n 1 G)
    (b : ⨂[k]^n V →ₗ[k] ⨂[k]^1 V) : barDiffN k V n hn b ∘ₗ G = 0 := by
  unfold barDiffN
  simp only [LinearMap.comp_assoc, hG.zero_right ⟨n - 1, by omega⟩ (by simp; omega),
    LinearMap.comp_zero]

theorem comm_iff (G : TCoalg k V n →ₗ[k] TCoalg k V n) (hG : Low k V n 1 G)
    (b b' : ⨂[k]^n V →ₗ[k] ⨂[k]^1 V) :
    (LinearMap.id + G) ∘ₗ (barDiff2 k V n σ b₂ + barDiffN k V n hn b) =
      (barDiff2 k V n σ b₂ + barDiffN k V n hn b') ∘ₗ (LinearMap.id + G) ↔
    G ∘ₗ barDiff2 k V n σ b₂ - barDiff2 k V n σ b₂ ∘ₗ G =
      barDiffN k V n hn b' - barDiffN k V n hn b := by
  simp only [LinearMap.add_comp, LinearMap.comp_add, dn_comp hn G hG, comp_dn hn G hG,
    LinearMap.id_comp, LinearMap.comp_id, add_zero]
  constructor <;> intro h
  · rw [← sub_eq_zero] at h ⊢; rw [← h]; abel
  · rw [← sub_eq_zero] at h ⊢; rw [← h]; abel

theorem low_eq (X Y : TCoalg k V n →ₗ[k] TCoalg k V n) (hX : Low k V n (n - 1) X)
    (hY : Low k V n (n - 1) Y)
    (h : proj k V n ⟨0, by omega⟩ ∘ₗ X ∘ₗ incl k V n ⟨n - 2 + 1, by omega⟩ =
      proj k V n ⟨0, by omega⟩ ∘ₗ Y ∘ₗ incl k V n ⟨n - 2 + 1, by omega⟩) : X = Y := by
  apply ext_src; intro j; apply ext_tgt; intro i
  rw [← LinearMap.comp_assoc, ← LinearMap.comp_assoc]
  by_cases hij : j.1 < i.1 + (n - 1)
  · simp only [LinearMap.comp_assoc]; rw [hX i j hij, hY i j hij]
  · obtain ⟨i, hi⟩ := i; obtain ⟨j, hj⟩ := j
    simp only at hij
    obtain rfl : i = 0 := by omega
    obtain rfl : j = n - 2 + 1 := by omega
    simp only [LinearMap.comp_assoc]; exact h

theorem p0_dn (b : ⨂[k]^n V →ₗ[k] ⨂[k]^1 V) :
    proj k V n ⟨0, by omega⟩ ∘ₗ barDiffN k V n hn b ∘ₗ incl k V n ⟨n - 2 + 1, by omega⟩ =
      b ∘ₗ (TensorPower.cast k V (show n - 2 + 1 + 1 = n by omega)).toLinearMap := by
  unfold barDiffN
  simp only [LinearMap.comp_assoc]
  rw [pi_cast (n - 1) (n - 2 + 1) (by omega), ← LinearMap.comp_assoc, pi_self, LinearMap.id_comp]
  congr 1; ext x; simp [TensorPower.cast_cast]

/-- comparison of the top component of commutators with D2 -/
theorem cmp_top (X Y : TCoalg k V n →ₗ[k] TCoalg k V n)
    (h0 : proj k V n ⟨0, by omega⟩ ∘ₗ X ∘ₗ incl k V n ⟨n - 2, by omega⟩ =
      proj k V n ⟨0, by omega⟩ ∘ₗ Y ∘ₗ incl k V n ⟨n - 2, by omega⟩)
    (h1 : proj k V n ⟨1, by omega⟩ ∘ₗ X ∘ₗ incl k V n ⟨n - 2 + 1, by omega⟩ =
      proj k V n ⟨1, by omega⟩ ∘ₗ Y ∘ₗ incl k V n ⟨n - 2 + 1, by omega⟩) :
    proj k V n ⟨0, by omega⟩ ∘ₗ (X ∘ₗ barDiff2 k V n σ b₂ - barDiff2 k V n σ b₂ ∘ₗ X) ∘ₗ
        incl k V n ⟨n - 2 + 1, by omega⟩ =
      proj k V n ⟨0, by omega⟩ ∘ₗ (Y ∘ₗ barDiff2 k V n σ b₂ - barDiff2 k V n σ b₂ ∘ₗ Y) ∘ₗ
        incl k V n ⟨n - 2 + 1, by omega⟩ := by
  simp only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_assoc]
  rw [d2_incl σ b₂ (n - 2) (by omega)]
  simp only [← LinearMap.comp_assoc, proj0_d2 σ b₂ (show 1 < n by omega)]
  simp only [LinearMap.comp_assoc]
  have e : ∀ Z : TCoalg k V n →ₗ[k] TCoalg k V n,
      proj k V n ⟨0, by omega⟩ ∘ₗ Z ∘ₗ incl k V n ⟨n - 2, by omega⟩ ∘ₗ barDiff2Step k V σ b₂ (n - 2)
        ∘ₗ (TensorPower.cast k V (show n - 2 + 1 + 1 = n - 2 + 2 by omega)).toLinearMap =
      (proj k V n ⟨0, by omega⟩ ∘ₗ Z ∘ₗ incl k V n ⟨n - 2, by omega⟩) ∘ₗ
        barDiff2Step k V σ b₂ (n - 2) ∘ₗ
          (TensorPower.cast k V (show n - 2 + 1 + 1 = n - 2 + 2 by omega)).toLinearMap := by
    intro Z; simp only [LinearMap.comp_assoc]
  rw [e X, e Y, h0, h1]

omit σ b₂ in
theorem cdz (R : TCoalg k V n →ₗ[k] TCoalg k V n)
    (hR : deconcat k V n ∘ₗ R = (R.rTensor (TCoalg k V n) + R.lTensor (TCoalg k V n)) ∘ₗ deconcat k V n)
    (h0 : ∀ m : Fin n, m.1 = n - 2 → proj k V n ⟨0, by omega⟩ ∘ₗ R ∘ₗ incl k V n m = 0) :
    proj k V n ⟨1, by omega⟩ ∘ₗ R ∘ₗ incl k V n ⟨n - 2 + 1, by omega⟩ = 0 := by
  obtain ⟨S, hS, hP⟩ := p00 (k := k) (V := V) (n := n) (show 1 < n by omega)
  have key : S ∘ₗ (proj k V n ⟨1, by omega⟩ ∘ₗ R ∘ₗ incl k V n ⟨n - 2 + 1, by omega⟩) = 0 := by
    rw [← LinearMap.comp_assoc, ← hP, LinearMap.comp_assoc,
      ← LinearMap.comp_assoc (incl k V n _) R (deconcat k V n), hR, LinearMap.comp_assoc, dec_incl,
      comp_sum', comp_sum']
    apply Finset.sum_eq_zero; intro i _
    rw [rl_map', ← LinearMap.comp_assoc, LinearMap.comp_add, ← TensorProduct.map_comp,
      ← TensorProduct.map_comp]
    have := i.2
    simp only at this
    have t1 : TensorProduct.map (proj k V n ⟨0, by omega⟩ ∘ₗ R ∘ₗ incl k V n ⟨i.1, by omega⟩)
        (proj k V n ⟨0, by omega⟩ ∘ₗ incl k V n ⟨n - 2 + 1 - 1 - i.1, by omega⟩) = 0 := by
      by_cases hi : i.1 = n - 2
      · rw [h0 _ hi]; simp
      · rw [pi_ne ⟨0, by omega⟩ ⟨n - 2 + 1 - 1 - i.1, by omega⟩ (by
          intro e; rw [Fin.ext_iff] at e; simp at e; omega)]
        simp
    have t2 : TensorProduct.map (proj k V n ⟨0, by omega⟩ ∘ₗ incl k V n ⟨i.1, by omega⟩)
        (proj k V n ⟨0, by omega⟩ ∘ₗ R ∘ₗ incl k V n ⟨n - 2 + 1 - 1 - i.1, by omega⟩) = 0 := by
      by_cases hi : i.1 = 0
      · rw [h0 _ (by simp; omega)]; simp
      · rw [pi_ne ⟨0, by omega⟩ ⟨i.1, by omega⟩ (by
          intro e; rw [Fin.ext_iff] at e; simp at e; omega)]
        simp
    simp only [LinearMap.comp_assoc] at t1 t2
    rw [t1, t2]; simp
  apply LinearMap.ext; intro x
  apply hS
  have := LinearMap.congr_fun key x
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at this ⊢
  rw [this, map_zero]

end ops


open scoped IsMulCommutative in
theorem lg_comm {A : Type} [Ring A] [Algebra k A] [Algebra ℚ k] (x y : A) (hxy : Commute x y)
    (N : ℕ) (hx : x ^ N = 0) (hy : y ^ N = 0) :
    ∑ i ∈ Finset.range (2 * N), algebraMap ℚ k ((-1) ^ i / (i + 1)) • (x + y + x * y) ^ (i + 1) =
      ∑ i ∈ Finset.range (2 * N), algebraMap ℚ k ((-1) ^ i / (i + 1)) • x ^ (i + 1) +
      ∑ i ∈ Finset.range (2 * N), algebraMap ℚ k ((-1) ^ i / (i + 1)) • y ^ (i + 1) := by
  have hcomm : ∀ a ∈ ({x, y} : Set A), ∀ b ∈ ({x, y} : Set A), a * b = b * a := by
    rintro a (rfl | rfl) b (rfl | rfl)
    all_goals first | rfl | exact hxy.eq | exact hxy.eq.symm
  have := Algebra.isMulCommutative_adjoin k hcomm
  let S := Algebra.adjoin k ({x, y} : Set A)
  letI : CommRing S := inferInstance
  letI : Algebra ℚ S := ((algebraMap k S).comp (algebraMap ℚ k)).toAlgebra
  have hsm : ∀ (q : ℚ) (z : S), ((q • z : S) : A) = algebraMap ℚ k q • (z : A) := by
    intro q z; rw [Algebra.smul_def, Algebra.smul_def (algebraMap ℚ k q)]; rfl
  let x' : S := ⟨x, Algebra.subset_adjoin (by simp)⟩
  let y' : S := ⟨y, Algebra.subset_adjoin (by simp)⟩
  have hx' : x' ^ N = 0 := Subtype.ext (by simp [x', hx])
  have hy' : y' ^ N = 0 := Subtype.ext (by simp [y', hy])
  have h := lg_id N x' y' hx' hy'
  have h2 := congrArg (fun z : S => (z : A)) h
  simp only [lg, Subalgebra.coe_add, AddSubmonoidClass.coe_finset_sum, hsm,
    SubmonoidClass.coe_pow, Subalgebra.coe_mul] at h2
  exact h2

theorem Low.sum {r : ℕ} {ι : Type} (s : Finset ι) (f : ι → TCoalg k V n →ₗ[k] TCoalg k V n)
    (hf : ∀ i ∈ s, Low k V n r (f i)) : Low k V n r (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro i j _; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem log_coder [Algebra ℚ k] (F : TCoalg k V n →ₗ[k] TCoalg k V n)
    (hF : deconcat k V n ∘ₗ F = TensorProduct.map F F ∘ₗ deconcat k V n)
    (hG : Low k V n 1 (F - LinearMap.id)) :
    let L := ∑ i ∈ Finset.range n, algebraMap ℚ k ((-1) ^ i / (i + 1)) • (F - LinearMap.id) ^ (i + 1)
    deconcat k V n ∘ₗ L = (L.rTensor (TCoalg k V n) + L.lTensor (TCoalg k V n)) ∘ₗ deconcat k V n := by
  intro L
  set G := F - LinearMap.id with hGdef
  have hF' : F = LinearMap.id + G := by rw [hGdef]; abel
  set C : Module.End k (TCoalg k V n ⊗[k] TCoalg k V n) := G.rTensor (TCoalg k V n)
  set B : Module.End k (TCoalg k V n ⊗[k] TCoalg k V n) := G.lTensor (TCoalg k V n)
  have hCB : Commute C B := by
    show C * B = B * C
    simp only [Module.End.mul_eq_comp, C, B, LinearMap.rTensor_comp_lTensor,
      LinearMap.lTensor_comp_rTensor]
  have hmap : TensorProduct.map F F = 1 + (C + B + C * B) := by
    rw [hF', ← LinearMap.rTensor_comp_lTensor, LinearMap.rTensor_add, LinearMap.lTensor_add,
      LinearMap.rTensor_id, LinearMap.lTensor_id, ← Module.End.mul_eq_comp]
    simp only [C, B, ← Module.End.one_eq_id]
    noncomm_ring
  have hG1 : deconcat k V n ∘ₗ G = (C + B + C * B) ∘ₗ deconcat k V n := by
    have : deconcat k V n ∘ₗ G = deconcat k V n ∘ₗ F - deconcat k V n := by
      rw [hGdef, LinearMap.comp_sub, LinearMap.comp_id]
    rw [this, hF, hmap, LinearMap.add_comp, Module.End.one_eq_id, LinearMap.id_comp]; abel
  have hGm : ∀ m : ℕ, deconcat k V n ∘ₗ (G ^ m) = ((C + B + C * B) ^ m) ∘ₗ deconcat k V n := by
    intro m
    induction m with
    | zero => simp [Module.End.one_eq_id]
    | succ m ih =>
      rw [pow_succ, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, ih, LinearMap.comp_assoc, hG1,
        ← LinearMap.comp_assoc, ← Module.End.mul_eq_comp, ← pow_succ]
  have hGn : G ^ n = 0 := by
    have := hG.pow n; rw [one_mul] at this; exact this.eq_zero
  have hCn : C ^ n = 0 := by
    simp only [C, LinearMap.rTensor_pow, hGn, LinearMap.rTensor_zero]
  have hBn : B ^ n = 0 := by
    simp only [B, LinearMap.lTensor_pow, hGn, LinearMap.lTensor_zero]
  have key := lg_comm (k := k) C B hCB n hCn hBn
  -- extend the sum defining L to range (2 n)
  have hW : ∀ i, n ≤ i + 1 → ((C + B + C * B) ^ (i + 1)) ∘ₗ deconcat k V n = 0 := by
    intro i hi
    rw [← hGm, pow_eq_zero_of_le hi hGn, LinearMap.comp_zero]
  have hL2 : deconcat k V n ∘ₗ L = (∑ i ∈ Finset.range (2 * n),
      algebraMap ℚ k ((-1) ^ i / (i + 1)) • (C + B + C * B) ^ (i + 1)) ∘ₗ deconcat k V n := by
    simp only [L, comp_sum', sum_comp', LinearMap.comp_smul, LinearMap.smul_comp]
    rw [← hGdef]; simp only [hGm]
    rw [← Finset.sum_range_add_sum_Ico _ (show n ≤ 2 * n by omega)]
    rw [Finset.sum_eq_zero (s := Finset.Ico n (2 * n)) (fun i hi => by
      rw [hW i (by simp at hi; omega), smul_zero]), add_zero]
  rw [hL2, key]
  have e1 : ∀ X : Module.End k (TCoalg k V n ⊗[k] TCoalg k V n), X ^ n = 0 →
      ∑ i ∈ Finset.range (2 * n), algebraMap ℚ k ((-1) ^ i / (i + 1)) • X ^ (i + 1) =
      ∑ i ∈ Finset.range n, algebraMap ℚ k ((-1) ^ i / (i + 1)) • X ^ (i + 1) := by
    intro X hX
    rw [← Finset.sum_range_add_sum_Ico _ (show n ≤ 2 * n by omega)]
    rw [Finset.sum_eq_zero (s := Finset.Ico n (2 * n)) (fun i hi => by
      rw [pow_eq_zero_of_le (by simp at hi; omega) hX, smul_zero]), add_zero]
  rw [e1 C hCn, e1 B hBn]
  simp only [L, LinearMap.rTensor_pow, LinearMap.lTensor_pow, C, B]
  rw [← hGdef]
  have hr : ∀ (s : Finset ℕ) (f : ℕ → Module.End k (TCoalg k V n)),
      (∑ i ∈ s, f i).rTensor (TCoalg k V n) = ∑ i ∈ s, (f i).rTensor (TCoalg k V n) :=
    fun s f => map_sum (LinearMap.rTensorHom (TCoalg k V n)) f s
  have hl : ∀ (s : Finset ℕ) (f : ℕ → Module.End k (TCoalg k V n)),
      (∑ i ∈ s, f i).lTensor (TCoalg k V n) = ∑ i ∈ s, (f i).lTensor (TCoalg k V n) :=
    fun s f => map_sum (LinearMap.lTensorHom (TCoalg k V n)) f s
  simp only [hr, hl, LinearMap.rTensor_smul, LinearMap.lTensor_smul]


theorem low1_of_auto (F : TCoalg k V n →ₗ[k] TCoalg k V n) (hF : IsBarCoalgAuto k V n F) :
    Low k V n 1 (F - LinearMap.id) := by
  intro i j hij
  rw [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.id_comp]
  by_cases h : j.1 < i.1
  · rw [hF.2.1 i j h, pi_ne i j (fun e => by rw [e] at h; exact lt_irrefl _ h), sub_zero]
  · obtain rfl : j = i := Fin.ext (by omega)
    rw [hF.2.2 j, pi_self, sub_self]

theorem gen_to_spec [Algebra ℚ k] (hn : 3 ≤ n) (σ : V →ₗ[k] V) (b₂ : ⨂[k]^2 V →ₗ[k] ⨂[k]^1 V)
    (b b' : ⨂[k]^n V →ₗ[k] ⨂[k]^1 V) (F : TCoalg k V n →ₗ[k] TCoalg k V n)
    (hF : IsBarCoalgAuto k V n F)
    (hFD : F ∘ₗ (barDiff2 k V n σ b₂ + barDiffN k V n hn b) =
      (barDiff2 k V n σ b₂ + barDiffN k V n hn b') ∘ₗ F) :
    ∃ φ : ⨂[k]^(n - 1) V →ₗ[k] ⨂[k]^1 V,
      specCoderiv k V n hn φ ∘ₗ barDiff2 k V n σ b₂ - barDiff2 k V n σ b₂ ∘ₗ specCoderiv k V n hn φ =
        barDiffN k V n hn b' - barDiffN k V n hn b := by
  have hG := low1_of_auto F hF
  set G := F - LinearMap.id with hGdef
  have hF' : F = LinearMap.id + G := by rw [hGdef]; abel
  set D2 := barDiff2 k V n σ b₂ with hD2
  set Db := barDiffN k V n hn b' - barDiffN k V n hn b with hDb
  have hc : G ∘ₗ D2 - D2 ∘ₗ G = Db := (comm_iff hn σ b₂ G hG b b').mp (by rw [← hF']; exact hFD)
  have hGDb : G * Db = 0 := by
    rw [Module.End.mul_eq_comp, hDb, LinearMap.comp_sub, dn_comp hn G hG, dn_comp hn G hG, sub_zero]
  have hDbG : Db * G = 0 := by
    rw [Module.End.mul_eq_comp, hDb, LinearMap.sub_comp, comp_dn hn G hG, comp_dn hn G hG, sub_zero]
  have hc' : G * D2 - D2 * G = Db := by simpa [Module.End.mul_eq_comp] using hc
  have hpow : ∀ m : ℕ, G ^ (m + 2) * D2 - D2 * G ^ (m + 2) = 0 := by
    intro m
    induction m with
    | zero =>
      have : G ^ (0 + 2) * D2 - D2 * G ^ (0 + 2) = G * (G * D2 - D2 * G) + (G * D2 - D2 * G) * G := by
        rw [show 0 + 2 = 1 + 1 from rfl, pow_succ', pow_one]
        simp only [mul_sub, sub_mul, mul_assoc]; abel
      rw [this, hc', hGDb, hDbG, add_zero]
    | succ m ih =>
      have e1 : G ^ (m + 2) = G * G ^ (m + 1) := by rw [show m + 2 = m + 1 + 1 from rfl, pow_succ']
      have e2 : G ^ (m + 1 + 2) = G * (G * G ^ (m + 1)) := by
        rw [show m + 1 + 2 = m + 1 + 1 + 1 from rfl, pow_succ', pow_succ']
      have : G ^ (m + 1 + 2) * D2 - D2 * G ^ (m + 1 + 2) =
          G * (G ^ (m + 2) * D2 - D2 * G ^ (m + 2)) + (G * D2 - D2 * G) * G * G ^ (m + 1) := by
        rw [e2, e1]
        simp only [mul_sub, sub_mul, mul_assoc]; abel
      rw [this, ih, hc', hDbG]; simp
  set L := ∑ i ∈ Finset.range n, algebraMap ℚ k ((-1) ^ i / (i + 1)) • G ^ (i + 1) with hLdef
  have hLc : L * D2 - D2 * L = Db := by
    rw [hLdef, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single 0]
    · simp [hc']
    · intro i _ hi
      obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      rw [smul_mul_assoc, mul_smul_comm, sub_eq_zero, show m + 1 + 1 = m + 2 by ring,
        sub_eq_zero.mp (hpow m)]
    · intro h; simp at h; omega
  have hLlow : Low k V n 1 L := by
    apply Low.sum; intro i _
    apply Low.smul
    have := hG.pow (i + 1); rw [one_mul] at this
    exact this.mono (by omega)
  have hLcod := log_coder F hF.1 hG
  simp only at hLcod
  rw [← hGdef, ← hLdef] at hLcod
  set φ : ⨂[k]^(n - 1) V →ₗ[k] ⨂[k]^1 V := proj k V n ⟨0, by omega⟩ ∘ₗ L ∘ₗ incl k V n ⟨n - 2, by omega⟩
    ∘ₗ (TensorPower.cast k V (show n - 1 = n - 2 + 1 by omega)).toLinearMap with hφ
  refine ⟨φ, ?_⟩
  have h0 : proj k V n ⟨0, by omega⟩ ∘ₗ specCoderiv k V n hn φ ∘ₗ incl k V n ⟨n - 2, by omega⟩ =
      proj k V n ⟨0, by omega⟩ ∘ₗ L ∘ₗ incl k V n ⟨n - 2, by omega⟩ := by
    rw [theta_p0, hφ]
    apply LinearMap.ext; intro x
    simp [TensorPower.cast_cast]
  have hR : deconcat k V n ∘ₗ (L - specCoderiv k V n hn φ) =
      ((L - specCoderiv k V n hn φ).rTensor (TCoalg k V n) +
        (L - specCoderiv k V n hn φ).lTensor (TCoalg k V n)) ∘ₗ deconcat k V n := by
    rw [LinearMap.comp_sub, hLcod, theta_coder, LinearMap.rTensor_sub, LinearMap.lTensor_sub]
    simp only [LinearMap.add_comp, LinearMap.sub_comp]; abel
  have h1 := cdz hn (L - specCoderiv k V n hn φ) hR (by
    intro m hm
    obtain ⟨m, hm'⟩ := m; simp only at hm; subst hm
    rw [LinearMap.sub_comp, LinearMap.comp_sub, h0, sub_self])
  rw [LinearMap.sub_comp, LinearMap.comp_sub, sub_eq_zero] at h1
  have htop := cmp_top hn σ b₂ (specCoderiv k V n hn φ) L h0 h1.symm
  apply low_eq hn
  · have a1 := (theta_low hn φ).comp (d2_low σ b₂ (n := n))
    have a2 := (d2_low σ b₂ (n := n)).comp (theta_low hn φ)
    exact (a1.mono (by omega)).sub (a2.mono (by omega))
  · exact (dn_low hn b').sub (dn_low hn b)
  · rw [htop]
    have : L ∘ₗ D2 - D2 ∘ₗ L = Db := by simpa [Module.End.mul_eq_comp] using hLc
    rw [this]


theorem mul_left0 (a b : ℕ) (ha : a = 0) (e : Fin a → V) (y : ⨂[k]^b V) :
    (TensorPower.mulEquiv (R := k) (M := V) (n := a) (m := b)) (PiTensorProduct.tprod k e ⊗ₜ y) =
      TensorPower.cast k V (by omega) y := by
  subst ha
  have := TensorPower.one_mul (R := k) (M := V) y
  rw [TensorPower.gMul_def, TensorPower.gOne_def] at this
  rw [Subsingleton.elim e Fin.elim0]; conv_rhs => rw [← this]
  rw [TensorPower.cast_cast, cast_self']

theorem mul_right0 (a b : ℕ) (hb : b = 0) (e : Fin b → V) (y : ⨂[k]^a V) :
    (TensorPower.mulEquiv (R := k) (M := V) (n := a) (m := b)) (y ⊗ₜ PiTensorProduct.tprod k e) =
      TensorPower.cast k V (by omega) y := by
  subst hb
  have := TensorPower.mul_one (R := k) (M := V) y
  rw [TensorPower.gMul_def, TensorPower.gOne_def] at this
  rw [Subsingleton.elim e Fin.elim0]; conv_rhs => rw [← this]
  rw [TensorPower.cast_cast, cast_self']

theorem step0 (σ : V →ₗ[k] V) (b₂ : ⨂[k]^2 V →ₗ[k] ⨂[k]^1 V) (h : 1 + 1 = 0 + 2)
    (y : ⨂[k]^(1 + 1) V) : barDiff2Step k V σ b₂ 0 (TensorPower.cast k V h y) = b₂ y := by
  have : barDiff2Step k V σ b₂ 0 ∘ₗ (TensorPower.cast k V h).toLinearMap = b₂ := by
    apply PiTensorProduct.ext; apply MultilinearMap.ext; intro f
    unfold barDiff2Step tensorPowMap
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.sum_apply,
      Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, LinearMap.comp_apply,
      LinearEquiv.coe_coe, TensorPower.cast_tprod, mulEquiv_symm_tprod, TensorProduct.map_tmul,
      LinearMap.id_apply, PiTensorProduct.map_tprod]
    rw [mul_left0 _ _ (by simp), mul_right0 _ _ (by simp)]
    simp only [TensorPower.cast_cast]
    erw [cast_self']
    congr 2; funext i; simp only [Function.comp_apply]; congr 1; ext; simp <;> omega
  exact LinearMap.congr_fun this y


theorem hoch_top (hn : 3 ≤ n) (σ : V →ₗ[k] V) (b₂ : ⨂[k]^2 V →ₗ[k] ⨂[k]^1 V)
    (φ : ⨂[k]^(n - 1) V →ₗ[k] ⨂[k]^1 V) :
    proj k V n ⟨0, by omega⟩ ∘ₗ (specCoderiv k V n hn φ ∘ₗ barDiff2 k V n σ b₂ -
        barDiff2 k V n σ b₂ ∘ₗ specCoderiv k V n hn φ) ∘ₗ incl k V n ⟨n - 2 + 1, by omega⟩ =
      hochDiff k V n hn σ b₂ φ ∘ₗ
        (TensorPower.cast k V (show n - 2 + 1 + 1 = n by omega)).toLinearMap := by
  simp only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_assoc]
  rw [d2_incl σ b₂ (n - 2) (by omega), theta_incl_top hn φ ⟨n - 2 + 1, by omega⟩ (by simp; omega)]
  rw [← LinearMap.comp_assoc _ (incl k V n ⟨n - 2, by omega⟩) (specCoderiv k V n hn φ),
    theta_incl_a hn φ _ rfl]
  apply LinearMap.ext; intro x
  have hp := fun z => LinearMap.congr_fun (proj0_d2 σ b₂ (n := n) (by omega)) z
  simp only [LinearMap.comp_apply] at hp
  unfold hochDiff
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearEquiv.coe_coe, LinearMap.add_apply,
    map_add, hp, pi_self', step0]
  simp only [TensorPower.cast_cast]


theorem cancel_cast {a b : ℕ} (h : a = b) {W : Type} [AddCommGroup W] [Module k W]
    (f g : ⨂[k]^b V →ₗ[k] W) (H : f ∘ₗ (TensorPower.cast k V h).toLinearMap =
      g ∘ₗ (TensorPower.cast k V h).toLinearMap) : f = g := by
  apply LinearMap.ext; intro x
  have := LinearMap.congr_fun H ((TensorPower.cast k V h).symm x)
  simpa using this

theorem spec_iff_hoch (hn : 3 ≤ n) (σ : V →ₗ[k] V) (b₂ : ⨂[k]^2 V →ₗ[k] ⨂[k]^1 V)
    (b b' : ⨂[k]^n V →ₗ[k] ⨂[k]^1 V) (φ : ⨂[k]^(n - 1) V →ₗ[k] ⨂[k]^1 V) :
    (specBarAuto k V n hn φ).comp (barDiff2 k V n σ b₂ + barDiffN k V n hn b) =
      (barDiff2 k V n σ b₂ + barDiffN k V n hn b').comp (specBarAuto k V n hn φ) ↔
    b' - b = hochDiff k V n hn σ b₂ φ := by
  have hT : Low k V n 1 (specCoderiv k V n hn φ) := (theta_low hn φ).mono (by omega)
  have e := comm_iff hn σ b₂ (specCoderiv k V n hn φ) hT b b'
  unfold specBarAuto
  rw [e]
  have hdb : proj k V n ⟨0, by omega⟩ ∘ₗ (barDiffN k V n hn b' - barDiffN k V n hn b) ∘ₗ
      incl k V n ⟨n - 2 + 1, by omega⟩ = (b' - b) ∘ₗ
        (TensorPower.cast k V (show n - 2 + 1 + 1 = n by omega)).toLinearMap := by
    rw [LinearMap.sub_comp, LinearMap.comp_sub, p0_dn, p0_dn, LinearMap.sub_comp]
  constructor
  · intro h
    apply cancel_cast (show n - 2 + 1 + 1 = n by omega)
    rw [← hdb, ← hoch_top hn σ b₂ φ, h]
  · intro h
    apply low_eq hn
    · have a1 := (theta_low hn φ).comp (d2_low σ b₂ (n := n))
      have a2 := (d2_low σ b₂ (n := n)).comp (theta_low hn φ)
      exact (a1.mono (by omega)).sub (a2.mono (by omega))
    · exact (dn_low hn b').sub (dn_low hn b)
    · rw [hoch_top, hdb, h]

theorem part_one (k V : Type) [CommRing k] [Algebra ℚ k] [AddCommGroup V] [Module k V]
    (n : ℕ) (hn : 3 ≤ n) (σ : V →ₗ[k] V)
    (b₂ : ⨂[k]^2 V →ₗ[k] ⨂[k]^1 V)
    (bₙ bₙ' : ⨂[k]^n V →ₗ[k] ⨂[k]^1 V) :
      let D := barDiff2 k V n σ b₂ + barDiffN k V n hn bₙ
      let D' := barDiff2 k V n σ b₂ + barDiffN k V n hn bₙ'
      ((∃ F : TCoalg k V n →ₗ[k] TCoalg k V n,
          IsBarCoalgAuto k V n F ∧ F.comp D = D'.comp F) ↔
       (∃ φ : ⨂[k]^(n - 1) V →ₗ[k] ⨂[k]^1 V,
          IsBarCoalgAuto k V n (specBarAuto k V n hn φ) ∧
          (specBarAuto k V n hn φ).comp D = D'.comp (specBarAuto k V n hn φ))) ∧
      ((∃ F : TCoalg k V n →ₗ[k] TCoalg k V n,
          IsBarCoalgAuto k V n F ∧ F.comp D = D'.comp F) ↔
       (∃ φ : ⨂[k]^(n - 1) V →ₗ[k] ⨂[k]^1 V,
          bₙ' - bₙ = hochDiff k V n hn σ b₂ φ)) := by
  intro D D'
  have gs : (∃ F : TCoalg k V n →ₗ[k] TCoalg k V n,
          IsBarCoalgAuto k V n F ∧ F.comp D = D'.comp F) →
       (∃ φ : ⨂[k]^(n - 1) V →ₗ[k] ⨂[k]^1 V,
          IsBarCoalgAuto k V n (specBarAuto k V n hn φ) ∧
          (specBarAuto k V n hn φ).comp D = D'.comp (specBarAuto k V n hn φ)) := by
    rintro ⟨F, hF, hFD⟩
    obtain ⟨φ, hφ⟩ := gen_to_spec hn σ b₂ bₙ bₙ' F hF hFD
    refine ⟨φ, spec_auto hn φ, ?_⟩
    exact (comm_iff hn σ b₂ (specCoderiv k V n hn φ) ((theta_low hn φ).mono (by omega)) bₙ bₙ').mpr hφ
  have sg : (∃ φ : ⨂[k]^(n - 1) V →ₗ[k] ⨂[k]^1 V,
          IsBarCoalgAuto k V n (specBarAuto k V n hn φ) ∧
          (specBarAuto k V n hn φ).comp D = D'.comp (specBarAuto k V n hn φ)) →
      (∃ F : TCoalg k V n →ₗ[k] TCoalg k V n,
          IsBarCoalgAuto k V n F ∧ F.comp D = D'.comp F) := by
    rintro ⟨φ, h1, h2⟩; exact ⟨_, h1, h2⟩
  refine ⟨⟨gs, sg⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨φ, _, h2⟩ := gs h
    exact ⟨φ, (spec_iff_hoch hn σ b₂ bₙ bₙ' φ).mp h2⟩
  · obtain ⟨φ, hφ⟩ := h
    exact sg ⟨φ, spec_auto hn φ, (spec_iff_hoch hn σ b₂ bₙ bₙ' φ).mpr hφ⟩


/-- the binary operation induced by a bilinear map -/
noncomputable def mk2 (B : V →ₗ[k] V →ₗ[k] V) : ⨂[k]^2 V →ₗ[k] ⨂[k]^1 V :=
  (PiTensorProduct.subsingletonEquiv (R := k) (s := fun _ : Fin 1 => V) (0 : Fin 1)).symm.toLinearMap.comp
    ((TensorProduct.lift B).comp
      ((TensorProduct.map (PiTensorProduct.subsingletonEquiv (R := k) (s := fun _ : Fin 1 => V)
          (0 : Fin 1)).toLinearMap
        (PiTensorProduct.subsingletonEquiv (R := k) (s := fun _ : Fin 1 => V) (0 : Fin 1)).toLinearMap).comp
        (TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := 1)).symm.toLinearMap))

theorem mk2_tprod (B : V →ₗ[k] V →ₗ[k] V) (g : Fin 2 → V) :
    mk2 B (PiTensorProduct.tprod k g) = PiTensorProduct.tprod k (fun _ => B (g 0) (g 1)) := by
  unfold mk2
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [mulEquiv_symm_tprod 1 1 g]
  simp [PiTensorProduct.subsingletonEquiv_apply_tprod, PiTensorProduct.subsingletonEquiv_symm_apply']

theorem dualNumMul_tprod (g : Fin 2 → k × k) :
    dualNumMul k (PiTensorProduct.tprod k g) = PiTensorProduct.tprod k
      (fun _ => ((g 0).1 * (g 1).1, (g 0).1 * (g 1).2 + (g 0).2 * (g 1).1)) := by
  unfold dualNumMul
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [mulEquiv_symm_tprod 1 1 g]
  simp [PiTensorProduct.subsingletonEquiv_apply_tprod, PiTensorProduct.subsingletonEquiv_symm_apply']


section comps
variable (Ψ : ⨂[k]^2 V →ₗ[k] ⨂[k]^1 V)

noncomputable def c12 : ⨂[k]^3 V →ₗ[k] ⨂[k]^2 V :=
  (TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := 1)).toLinearMap ∘ₗ
    (TensorProduct.map Ψ LinearMap.id ∘ₗ
      (TensorPower.mulEquiv (R := k) (M := V) (n := 2) (m := 1)).symm.toLinearMap +
     TensorProduct.map LinearMap.id Ψ ∘ₗ
      (TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := 2)).symm.toLinearMap)

noncomputable def c23 : ⨂[k]^4 V →ₗ[k] ⨂[k]^3 V :=
  (TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := 2)).toLinearMap ∘ₗ
    (TensorProduct.map Ψ LinearMap.id ∘ₗ
      (TensorPower.mulEquiv (R := k) (M := V) (n := 2) (m := 2)).symm.toLinearMap +
     TensorProduct.map LinearMap.id
        ((TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := 1)).toLinearMap ∘ₗ
          TensorProduct.map Ψ LinearMap.id ∘ₗ
          (TensorPower.mulEquiv (R := k) (M := V) (n := 2) (m := 1)).symm.toLinearMap) ∘ₗ
      (TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := 3)).symm.toLinearMap) +
  (TensorPower.mulEquiv (R := k) (M := V) (n := 2) (m := 1)).toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id Ψ ∘ₗ
      (TensorPower.mulEquiv (R := k) (M := V) (n := 2) (m := 2)).symm.toLinearMap

noncomputable def q13 : ⨂[k]^4 V →ₗ[k] ⨂[k]^2 V :=
  (TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := 1)).toLinearMap ∘ₗ
    TensorProduct.map Ψ Ψ ∘ₗ
      (TensorPower.mulEquiv (R := k) (M := V) (n := 2) (m := 2)).symm.toLinearMap

/-- the non-identity part of the automorphism `(id, Ψ, 0)` on the length-4 truncation -/
noncomputable def GG : TCoalg k V 4 →ₗ[k] TCoalg k V 4 :=
  incl k V 4 ⟨0, by omega⟩ ∘ₗ (Ψ ∘ₗ proj k V 4 ⟨1, by omega⟩) +
  incl k V 4 ⟨1, by omega⟩ ∘ₗ (c12 Ψ ∘ₗ proj k V 4 ⟨2, by omega⟩) +
  incl k V 4 ⟨2, by omega⟩ ∘ₗ (c23 Ψ ∘ₗ proj k V 4 ⟨3, by omega⟩) +
  incl k V 4 ⟨1, by omega⟩ ∘ₗ (q13 Ψ ∘ₗ proj k V 4 ⟨3, by omega⟩)

end comps


section p2
variable (Ψ : ⨂[k]^2 V →ₗ[k] ⨂[k]^1 V)

theorem GG_app (a : ℕ) (ha : a < 4) (x : ⨂[k]^(a + 1) V) :
    GG Ψ (incl k V 4 ⟨a, ha⟩ x) =
      incl k V 4 ⟨0, by omega⟩ (Ψ (proj k V 4 ⟨1, by omega⟩ (incl k V 4 ⟨a, ha⟩ x))) +
      incl k V 4 ⟨1, by omega⟩ (c12 Ψ (proj k V 4 ⟨2, by omega⟩ (incl k V 4 ⟨a, ha⟩ x))) +
      incl k V 4 ⟨2, by omega⟩ (c23 Ψ (proj k V 4 ⟨3, by omega⟩ (incl k V 4 ⟨a, ha⟩ x))) +
      incl k V 4 ⟨1, by omega⟩ (q13 Ψ (proj k V 4 ⟨3, by omega⟩ (incl k V 4 ⟨a, ha⟩ x))) := rfl

theorem pi_lit_self (a : ℕ) (ha : a < 4) (x : ⨂[k]^(a + 1) V) :
    proj k V 4 ⟨a, ha⟩ (incl k V 4 ⟨a, ha⟩ x) = x := pi_self' (k := k) (V := V) ⟨a, ha⟩ x

theorem pi_lit_ne (a b : ℕ) (ha : a < 4) (hb : b < 4) (h : a ≠ b) (x : ⨂[k]^(b + 1) V) :
    proj k V 4 ⟨a, ha⟩ (incl k V 4 ⟨b, hb⟩ x) = 0 :=
  pi_ne' (k := k) (V := V) ⟨a, ha⟩ ⟨b, hb⟩ (fun e => h (Fin.mk.inj e)) x

theorem dec_app {n : ℕ} (m : Fin n) (x : ⨂[k]^(m.1 + 1) V) : deconcat k V n (incl k V n m x) =
    ∑ i : Fin m.1, TensorProduct.map
        (incl k V n ⟨i.1, Nat.lt_trans i.2 m.2⟩)
        (incl k V n ⟨m.1 - 1 - i.1, by omega⟩)
      ((TensorPower.mulEquiv (R := k) (M := V)
          (n := i.1 + 1) (m := m.1 - 1 - i.1 + 1)).symm
        (TensorPower.cast k V (show m.1 + 1 = (i.1 + 1) + (m.1 - 1 - i.1 + 1) by omega) x)) := by
  rw [← LinearMap.comp_apply (deconcat k V n), dec_incl]
  simp [LinearMap.sum_apply]

theorem test2 (B : V →ₗ[k] V →ₗ[k] V) : deconcat k V 4 ∘ₗ GG (mk2 B) ∘ₗ incl k V 4 ⟨2, by omega⟩ =
    ((GG (mk2 B)).rTensor _ + (GG (mk2 B)).lTensor _ + TensorProduct.map (GG (mk2 B)) (GG (mk2 B))) ∘ₗ
      deconcat k V 4 ∘ₗ incl k V 4 ⟨2, by omega⟩ := by
  dsimp only [Fin.val_mk]
  apply PiTensorProduct.ext; apply MultilinearMap.ext; intro f
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.add_apply, GG_app,
    pi_lit_self, pi_lit_ne _ _ _ _ (by decide : (1:ℕ) ≠ 2), pi_lit_ne _ _ _ _ (by decide : (3:ℕ) ≠ 2),
    map_zero, add_zero, zero_add]
  simp only [dec_app]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  try dsimp only [Fin.val_zero, Fin.val_succ, Nat.reduceSub, Nat.reduceAdd, Fin.val_mk]
  simp only [c12, LinearMap.comp_apply, LinearMap.add_apply, LinearEquiv.coe_coe,
    TensorPower.cast_tprod, mulEquiv_symm_tprod 1 1, mulEquiv_symm_tprod 1 2, mulEquiv_symm_tprod 2 1,
    mulEquiv_symm_tprod 1 3, mulEquiv_symm_tprod 2 2, mulEquiv_symm_tprod 3 1,
    TensorProduct.map_tmul, LinearMap.id_apply, mk2_tprod,
    mulEquiv_tprod 1 1, mulEquiv_tprod 1 2, mulEquiv_tprod 2 1, map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, GG_app, pi_lit_self,
    pi_lit_ne _ _ _ _ (by decide : (1:ℕ) ≠ 0), pi_lit_ne _ _ _ _ (by decide : (2:ℕ) ≠ 0),
    pi_lit_ne _ _ _ _ (by decide : (3:ℕ) ≠ 0), pi_lit_ne _ _ _ _ (by decide : (2:ℕ) ≠ 1),
    pi_lit_ne _ _ _ _ (by decide : (3:ℕ) ≠ 1), map_zero, add_zero, zero_add,
    TensorProduct.zero_tmul, TensorProduct.tmul_zero, -Nat.reduceAdd]
  congr 1 <;> congr 1 <;> congr 1 <;> congr 1 <;> funext i <;> fin_cases i <;> rfl

theorem perm7 {M : Type} [AddCommMonoid M] (x1 x2 x3 x4 x5 x6 x7 : M) :
    (((x1 + x2) + (x3 + x4)) + (x5 + x6)) + x7 = ((x1 + (x2 + x4)) + ((x3 + x5) + x6)) + x7 := by
  abel

theorem test3 (B : V →ₗ[k] V →ₗ[k] V) : deconcat k V 4 ∘ₗ GG (mk2 B) ∘ₗ incl k V 4 ⟨3, by omega⟩ =
    ((GG (mk2 B)).rTensor _ + (GG (mk2 B)).lTensor _ + TensorProduct.map (GG (mk2 B)) (GG (mk2 B))) ∘ₗ
      deconcat k V 4 ∘ₗ incl k V 4 ⟨3, by omega⟩ := by
  dsimp only [Fin.val_mk]
  apply PiTensorProduct.ext; apply MultilinearMap.ext; intro f
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.add_apply]
  simp only [c12, c23, q13, LinearMap.comp_apply, LinearMap.add_apply, LinearEquiv.coe_coe,
    TensorPower.cast_tprod, mulEquiv_symm_tprod 1 1, mulEquiv_symm_tprod 1 2, mulEquiv_symm_tprod 2 1,
    mulEquiv_symm_tprod 1 3, mulEquiv_symm_tprod 2 2, mulEquiv_symm_tprod 3 1,
    TensorProduct.map_tmul, LinearMap.id_apply, mk2_tprod, dec_app, Fin.sum_univ_succ, Fin.sum_univ_zero,
    mulEquiv_tprod 1 1, mulEquiv_tprod 1 2, mulEquiv_tprod 2 1, map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, GG_app, pi_lit_self,
    pi_lit_ne _ _ _ _ (by decide : (0:ℕ) ≠ 1), pi_lit_ne _ _ _ _ (by decide : (0:ℕ) ≠ 2), pi_lit_ne _ _ _ _ (by decide : (0:ℕ) ≠ 3), pi_lit_ne _ _ _ _ (by decide : (1:ℕ) ≠ 0), pi_lit_ne _ _ _ _ (by decide : (1:ℕ) ≠ 2), pi_lit_ne _ _ _ _ (by decide : (1:ℕ) ≠ 3), pi_lit_ne _ _ _ _ (by decide : (2:ℕ) ≠ 0), pi_lit_ne _ _ _ _ (by decide : (2:ℕ) ≠ 1), pi_lit_ne _ _ _ _ (by decide : (2:ℕ) ≠ 3), pi_lit_ne _ _ _ _ (by decide : (3:ℕ) ≠ 0), pi_lit_ne _ _ _ _ (by decide : (3:ℕ) ≠ 1), pi_lit_ne _ _ _ _ (by decide : (3:ℕ) ≠ 2), map_zero, add_zero, zero_add,
    TensorProduct.zero_tmul, TensorProduct.tmul_zero, TensorProduct.add_tmul, TensorProduct.tmul_add,
    -Nat.reduceAdd]
  try dsimp only [Fin.val_zero, Fin.val_succ, Nat.reduceSub, Nat.reduceAdd, Fin.val_mk]
  try simp only [c12, c23, q13, LinearMap.comp_apply, LinearMap.add_apply, LinearEquiv.coe_coe,
    TensorPower.cast_tprod, mulEquiv_symm_tprod 1 1, mulEquiv_symm_tprod 1 2, mulEquiv_symm_tprod 2 1,
    mulEquiv_symm_tprod 1 3, mulEquiv_symm_tprod 2 2, mulEquiv_symm_tprod 3 1,
    TensorProduct.map_tmul, LinearMap.id_apply, mk2_tprod, dec_app, Fin.sum_univ_succ, Fin.sum_univ_zero,
    mulEquiv_tprod 1 1, mulEquiv_tprod 1 2, mulEquiv_tprod 2 1, map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, GG_app, pi_lit_self,
    pi_lit_ne _ _ _ _ (by decide : (0:ℕ) ≠ 1), pi_lit_ne _ _ _ _ (by decide : (0:ℕ) ≠ 2), pi_lit_ne _ _ _ _ (by decide : (0:ℕ) ≠ 3), pi_lit_ne _ _ _ _ (by decide : (1:ℕ) ≠ 0), pi_lit_ne _ _ _ _ (by decide : (1:ℕ) ≠ 2), pi_lit_ne _ _ _ _ (by decide : (1:ℕ) ≠ 3), pi_lit_ne _ _ _ _ (by decide : (2:ℕ) ≠ 0), pi_lit_ne _ _ _ _ (by decide : (2:ℕ) ≠ 1), pi_lit_ne _ _ _ _ (by decide : (2:ℕ) ≠ 3), pi_lit_ne _ _ _ _ (by decide : (3:ℕ) ≠ 0), pi_lit_ne _ _ _ _ (by decide : (3:ℕ) ≠ 1), pi_lit_ne _ _ _ _ (by decide : (3:ℕ) ≠ 2), map_zero, add_zero, zero_add,
    TensorProduct.zero_tmul, TensorProduct.tmul_zero, TensorProduct.add_tmul, TensorProduct.tmul_add,
    -Nat.reduceAdd]
  try dsimp only [Fin.val_zero, Fin.val_succ, Nat.reduceSub, Nat.reduceAdd, Fin.val_mk]
  try simp only [c12, c23, q13, LinearMap.comp_apply, LinearMap.add_apply, LinearEquiv.coe_coe,
    TensorPower.cast_tprod, mulEquiv_symm_tprod 1 1, mulEquiv_symm_tprod 1 2, mulEquiv_symm_tprod 2 1,
    mulEquiv_symm_tprod 1 3, mulEquiv_symm_tprod 2 2, mulEquiv_symm_tprod 3 1,
    TensorProduct.map_tmul, LinearMap.id_apply, mk2_tprod, dec_app, Fin.sum_univ_succ, Fin.sum_univ_zero,
    mulEquiv_tprod 1 1, mulEquiv_tprod 1 2, mulEquiv_tprod 2 1, map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, GG_app, pi_lit_self,
    pi_lit_ne _ _ _ _ (by decide : (0:ℕ) ≠ 1), pi_lit_ne _ _ _ _ (by decide : (0:ℕ) ≠ 2), pi_lit_ne _ _ _ _ (by decide : (0:ℕ) ≠ 3), pi_lit_ne _ _ _ _ (by decide : (1:ℕ) ≠ 0), pi_lit_ne _ _ _ _ (by decide : (1:ℕ) ≠ 2), pi_lit_ne _ _ _ _ (by decide : (1:ℕ) ≠ 3), pi_lit_ne _ _ _ _ (by decide : (2:ℕ) ≠ 0), pi_lit_ne _ _ _ _ (by decide : (2:ℕ) ≠ 1), pi_lit_ne _ _ _ _ (by decide : (2:ℕ) ≠ 3), pi_lit_ne _ _ _ _ (by decide : (3:ℕ) ≠ 0), pi_lit_ne _ _ _ _ (by decide : (3:ℕ) ≠ 1), pi_lit_ne _ _ _ _ (by decide : (3:ℕ) ≠ 2), map_zero, add_zero, zero_add,
    TensorProduct.zero_tmul, TensorProduct.tmul_zero, TensorProduct.add_tmul, TensorProduct.tmul_add,
    -Nat.reduceAdd]
  conv_lhs => rw [perm7]
  iterate 10 (all_goals first | rfl | (funext i; fin_cases i <;> rfl) | congr 1)

theorem test0 : deconcat k V 4 ∘ₗ GG Ψ ∘ₗ incl k V 4 ⟨0, by omega⟩ =
    ((GG Ψ).rTensor _ + (GG Ψ).lTensor _ + TensorProduct.map (GG Ψ) (GG Ψ)) ∘ₗ
      deconcat k V 4 ∘ₗ incl k V 4 ⟨0, by omega⟩ := by
  apply LinearMap.ext; intro x
  simp only [LinearMap.comp_apply, GG_app, pi_lit_ne _ _ _ _ (by decide : (1:ℕ) ≠ 0),
    pi_lit_ne _ _ _ _ (by decide : (2:ℕ) ≠ 0), pi_lit_ne _ _ _ _ (by decide : (3:ℕ) ≠ 0),
    map_zero, add_zero, dec_app]
  simp

theorem GG0 : GG Ψ ∘ₗ incl k V 4 ⟨0, by omega⟩ = 0 := by
  apply LinearMap.ext; intro x
  simp only [LinearMap.comp_apply, GG_app, pi_lit_ne _ _ _ _ (by decide : (1:ℕ) ≠ 0),
    pi_lit_ne _ _ _ _ (by decide : (2:ℕ) ≠ 0), pi_lit_ne _ _ _ _ (by decide : (3:ℕ) ≠ 0),
    map_zero, add_zero, LinearMap.zero_apply]

theorem GG1 : GG Ψ ∘ₗ incl k V 4 ⟨1, by omega⟩ = incl k V 4 ⟨0, by omega⟩ ∘ₗ Ψ := by
  apply LinearMap.ext; intro x
  simp only [LinearMap.comp_apply, GG_app, pi_lit_ne _ _ _ _ (by decide : (2:ℕ) ≠ 1),
    pi_lit_ne _ _ _ _ (by decide : (3:ℕ) ≠ 1), pi_lit_self,
    map_zero, add_zero]

theorem test1 : deconcat k V 4 ∘ₗ GG Ψ ∘ₗ incl k V 4 ⟨1, by omega⟩ =
    ((GG Ψ).rTensor _ + (GG Ψ).lTensor _ + TensorProduct.map (GG Ψ) (GG Ψ)) ∘ₗ
      deconcat k V 4 ∘ₗ incl k V 4 ⟨1, by omega⟩ := by
  rw [GG1, ← LinearMap.comp_assoc, dec_incl0, LinearMap.zero_comp, dec_incl]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← LinearMap.comp_assoc]
  rw [LinearMap.rTensor, LinearMap.lTensor]
  simp only [LinearMap.add_comp, ← TensorProduct.map_comp, LinearMap.id_comp]
  have h0 : GG Ψ ∘ₗ incl k V 4 ⟨(0 : Fin 1).1, by simp⟩ = 0 := GG0 Ψ
  have h0' : GG Ψ ∘ₗ incl k V 4 ⟨1 - 1 - (0 : Fin 1).1, by simp⟩ = 0 := GG0 Ψ
  have h00 : GG Ψ ∘ₗ incl k V 4 0 = 0 := GG0 Ψ
  simp [h00]

theorem coalgG (B : V →ₗ[k] V →ₗ[k] V) : deconcat k V 4 ∘ₗ GG (mk2 B) =
    ((GG (mk2 B)).rTensor _ + (GG (mk2 B)).lTensor _ + TensorProduct.map (GG (mk2 B)) (GG (mk2 B))) ∘ₗ
      deconcat k V 4 := by
  apply ext_src; intro m
  obtain ⟨m, hm⟩ := m
  simp only [LinearMap.comp_assoc]
  interval_cases m
  · exact test0 _
  · exact test1 _
  · exact test2 B
  · exact test3 B

theorem GG_low : Low k V 4 1 (GG Ψ) := by
  intro i j hij
  obtain ⟨i, hi⟩ := i; obtain ⟨j, hj⟩ := j
  simp only at hij
  apply LinearMap.ext; intro x
  simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  interval_cases i <;> interval_cases j <;>
  simp only [GG_app, pi_lit_self, pi_lit_ne _ _ _ _ (by decide : (0:ℕ) ≠ 1), pi_lit_ne _ _ _ _ (by decide : (0:ℕ) ≠ 2), pi_lit_ne _ _ _ _ (by decide : (0:ℕ) ≠ 3), pi_lit_ne _ _ _ _ (by decide : (1:ℕ) ≠ 0), pi_lit_ne _ _ _ _ (by decide : (1:ℕ) ≠ 2), pi_lit_ne _ _ _ _ (by decide : (1:ℕ) ≠ 3), pi_lit_ne _ _ _ _ (by decide : (2:ℕ) ≠ 0), pi_lit_ne _ _ _ _ (by decide : (2:ℕ) ≠ 1), pi_lit_ne _ _ _ _ (by decide : (2:ℕ) ≠ 3), pi_lit_ne _ _ _ _ (by decide : (3:ℕ) ≠ 0), pi_lit_ne _ _ _ _ (by decide : (3:ℕ) ≠ 1), pi_lit_ne _ _ _ _ (by decide : (3:ℕ) ≠ 2), map_zero, add_zero, zero_add, map_add] <;> omega

theorem autoG (B : V →ₗ[k] V →ₗ[k] V) : IsBarCoalgAuto k V 4 (LinearMap.id + GG (mk2 B)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [LinearMap.comp_add, coalgG, TensorProduct.map_add_left, TensorProduct.map_add_right,
      TensorProduct.map_add_right, TensorProduct.map_id, LinearMap.rTensor, LinearMap.lTensor]
    simp only [LinearMap.comp_id, LinearMap.add_comp, LinearMap.id_comp]
    abel
  · intro i j hij
    rw [LinearMap.add_comp, LinearMap.comp_add, LinearMap.id_comp,
      pi_ne _ _ (fun e => by rw [e] at hij; exact lt_irrefl _ hij),
      GG_low _ i j (by omega), add_zero]
  · intro i
    rw [LinearMap.add_comp, LinearMap.comp_add, LinearMap.id_comp, pi_self,
      GG_low _ i i (by omega), add_zero]

end p2

open PiTensorProduct in
theorem step1_tprod (b₂ : ⨂[k]^2 V →ₗ[k] ⨂[k]^1 V) (μ : V → V → V)
    (hb : ∀ g : Fin 2 → V, b₂ (tprod k g) = tprod k (fun _ => μ (g 0) (g 1))) (f : Fin 3 → V) :
    barDiff2Step k V LinearMap.id b₂ 1 (tprod k f) =
      tprod k ![μ (f 0) (f 1), f 2] + tprod k ![f 0, μ (f 1) (f 2)] := by
  unfold barDiff2Step tensorPowMap
  simp only [LinearMap.sum_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, LinearMap.comp_apply, LinearMap.add_apply,
    LinearEquiv.coe_coe, TensorPower.cast_tprod]
  try dsimp only [Fin.val_zero, Fin.val_succ, Nat.reduceSub, Nat.reduceAdd, Fin.val_mk]
  simp only [LinearEquiv.coe_coe, mulEquiv_symm_tprod 2 1, mulEquiv_symm_tprod 3 0, mulEquiv_symm_tprod 0 2,
    mulEquiv_symm_tprod 1 2, TensorProduct.map_tmul, PiTensorProduct.map_tprod, LinearMap.id_apply, hb,
    mulEquiv_tprod 0 1, mulEquiv_tprod 1 1, mulEquiv_tprod 1 0, mulEquiv_tprod 2 0, TensorPower.cast_tprod, -Nat.reduceAdd]
  congr 1
  · congr 1; funext i; fin_cases i <;> rfl
  · congr 1; funext i; fin_cases i <;> rfl

open PiTensorProduct in
theorem step2_tprod (b₂ : ⨂[k]^2 V →ₗ[k] ⨂[k]^1 V) (μ : V → V → V)
    (hb : ∀ g : Fin 2 → V, b₂ (tprod k g) = tprod k (fun _ => μ (g 0) (g 1))) (f : Fin 4 → V) :
    barDiff2Step k V LinearMap.id b₂ 2 (tprod k f) =
      tprod k ![μ (f 0) (f 1), f 2, f 3] + tprod k ![f 0, μ (f 1) (f 2), f 3] +
        tprod k ![f 0, f 1, μ (f 2) (f 3)] := by
  unfold barDiff2Step tensorPowMap
  simp only [LinearMap.sum_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, LinearMap.comp_apply, LinearMap.add_apply,
    LinearEquiv.coe_coe, TensorPower.cast_tprod]
  try dsimp only [Fin.val_zero, Fin.val_succ, Nat.reduceSub, Nat.reduceAdd, Fin.val_mk]
  simp only [LinearEquiv.coe_coe, mulEquiv_symm_tprod 2 2, mulEquiv_symm_tprod 3 1, mulEquiv_symm_tprod 4 0,
    mulEquiv_symm_tprod 0 2, mulEquiv_symm_tprod 1 2, mulEquiv_symm_tprod 2 2,
    TensorProduct.map_tmul, PiTensorProduct.map_tprod, LinearMap.id_apply, hb,
    mulEquiv_tprod 0 1, mulEquiv_tprod 1 1, mulEquiv_tprod 2 1, mulEquiv_tprod 1 2, mulEquiv_tprod 2 1,
    mulEquiv_tprod 3 0, TensorPower.cast_tprod, -Nat.reduceAdd]
  rw [← add_assoc]
  congr 1; congr 1
  all_goals (congr 1; funext i; fin_cases i <;> rfl)

theorem d2_app (σ : V →ₗ[k] V) (b₂ : ⨂[k]^2 V →ₗ[k] ⨂[k]^1 V) (b : ℕ) (hb : b + 1 < n) (x) :
    barDiff2 k V n σ b₂ (incl k V n ⟨b + 1, hb⟩ x) =
      incl k V n ⟨b, by omega⟩ (barDiff2Step k V σ b₂ b
        (TensorPower.cast k V (show b + 1 + 1 = b + 2 by omega) x)) :=
  LinearMap.congr_fun (d2_incl σ b₂ b hb) x

theorem d2_app0 (σ : V →ₗ[k] V) (b₂ : ⨂[k]^2 V →ₗ[k] ⨂[k]^1 V) (h : 0 < n) (x) :
    barDiff2 k V n σ b₂ (incl k V n ⟨0, h⟩ x) = 0 := by
  have : barDiff2 k V n σ b₂ ∘ₗ incl k V n ⟨0, h⟩ = 0 := by
    apply ext_tgt; intro i
    rw [LinearMap.comp_zero, d2_exact σ b₂ i _ (by simp)]
  exact LinearMap.congr_fun this x

theorem t1 (v : V) : PiTensorProduct.tprod k (fun _ : Fin 1 => v) =
    (PiTensorProduct.subsingletonEquiv (R := k) (s := fun _ : Fin 1 => V) (0 : Fin 1)).symm v := by
  simp [PiTensorProduct.subsingletonEquiv_symm_apply']

end OMA.P455

namespace OMA.P455
open scoped TensorProduct TensorPower
open OMA.S_mo_455578

noncomputable def Bψ (K : Type) [CommRing K] : (K × K) →ₗ[K] (K × K) →ₗ[K] (K × K) :=
  LinearMap.mk₂ K (fun a b => (a.2 * b.2, 0))
    (fun x₁ x₂ y => by ext <;> simp <;> ring)
    (fun c x y => by ext <;> simp <;> ring)
    (fun x y₁ y₂ => by ext <;> simp <;> ring)
    (fun c x y => by ext <;> simp <;> ring)

theorem dnm' (K : Type) [CommRing K] (g : Fin (1 + 1) → K × K) :
    dualNumMul K (PiTensorProduct.tprod K g) = PiTensorProduct.tprod K
      (fun _ => ((g (Fin.castAdd 1 0)).1 * (g (Fin.natAdd 1 0)).1,
        (g (Fin.castAdd 1 0)).1 * (g (Fin.natAdd 1 0)).2 + (g (Fin.castAdd 1 0)).2 * (g (Fin.natAdd 1 0)).1)) :=
  dualNumMul_tprod g

theorem dnm2 (K : Type) [CommRing K] (u v : Fin 1 → K × K) :
    dualNumMul K (TensorPower.mulEquiv (R := K) (M := K × K) (n := 1) (m := 1)
      (PiTensorProduct.tprod K u ⊗ₜ PiTensorProduct.tprod K v)) = PiTensorProduct.tprod K
      (fun _ => ((u 0).1 * (v 0).1, (u 0).1 * (v 0).2 + (u 0).2 * (v 0).1)) := by
  rw [mulEquiv_tprod]; exact dualNumMul_tprod _

theorem fin_at {m : ℕ} {W : Type} (f : Fin m → W) (j : ℕ) (hj : j < m) (a : W) (ha : f ⟨j, hj⟩ = a)
    (i : Fin m) (h : i.val = j) : f i = a := by
  rw [← ha]; congr 1; ext; exact h

theorem c02 (K : Type) [CommRing K] [CharP K 2] :
    proj K (K × K) 4 ⟨0, by omega⟩ ∘ₗ (GG (mk2 (Bψ K)) ∘ₗ barDiff2 K (K × K) 4 LinearMap.id (dualNumMul K) -
      barDiff2 K (K × K) 4 LinearMap.id (dualNumMul K) ∘ₗ GG (mk2 (Bψ K))) ∘ₗ
        incl K (K × K) 4 ⟨2, by omega⟩ = 0 := by
  dsimp only [Fin.val_mk]
  apply PiTensorProduct.ext; apply MultilinearMap.ext; intro f
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.zero_apply, GG_app, pi_lit_self, pi_lit_ne _ _ _ _ (by decide : (1:ℕ) ≠ 2),
    pi_lit_ne _ _ _ _ (by decide : (3:ℕ) ≠ 2), map_zero, add_zero, zero_add]
  rw [d2_app _ _ 1 (by omega), d2_app _ _ 0 (by omega)]
  simp only [GG_app, pi_lit_self, pi_lit_ne _ _ _ _ (by decide : (2:ℕ) ≠ 1),
    pi_lit_ne _ _ _ _ (by decide : (3:ℕ) ≠ 1),     map_zero, add_zero, zero_add, step0, TensorPower.cast_tprod]
  rw [step1_tprod _ (fun a b => (a.1 * b.1, a.1 * b.2 + a.2 * b.1)) (dualNumMul_tprod (k := K))]
  simp only [c12, LinearMap.comp_apply, LinearMap.add_apply, LinearEquiv.coe_coe,
    mulEquiv_symm_tprod 1 2, mulEquiv_symm_tprod 2 1, TensorProduct.map_tmul, LinearMap.id_apply,
    mk2_tprod, map_add, dnm2, -Nat.reduceAdd]
  simp only [t1, Bψ, LinearMap.mk₂_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Function.comp_apply,
    Matrix.head_cons, dnm', Fin.append_left, Fin.append_right, map_add, map_sub, pi_lit_self]
  obtain ⟨a, ha⟩ : ∃ a, f ⟨0, by omega⟩ = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, f ⟨1, by omega⟩ = b := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, f ⟨2, by omega⟩ = c := ⟨_, rfl⟩
  simp only [fin_at f 0 _ a ha, fin_at f 1 _ b hb, fin_at f 2 _ c hc, Fin.coe_cast, Fin.coe_castAdd,
    Fin.coe_natAdd, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.add_zero, Nat.zero_add, Nat.reduceAdd]
  simp only [← map_add, ← map_sub, LinearEquiv.map_eq_zero_iff]
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  ext
  · simp only [Prod.fst_add, Prod.fst_sub, Prod.fst_zero]
    linear_combination (a.2 * b.1 * c.2) * h2
  · simp only [Prod.snd_add, Prod.snd_sub, Prod.snd_zero]
    linear_combination (-(a.2 * b.2 * c.2)) * h2

noncomputable def coefL (K : Type) [CommRing K] (i j : Fin 2) : ⨂[K]^2 (K × K) →ₗ[K] K :=
  Finsupp.lapply (i, j) ∘ₗ
    (((Module.Basis.finTwoProd K).tensorProduct (Module.Basis.finTwoProd K)).repr.toLinearMap ∘ₗ
      ((TensorProduct.congr (PiTensorProduct.subsingletonEquiv (R := K) (s := fun _ : Fin 1 => K × K) 0)
        (PiTensorProduct.subsingletonEquiv (R := K) (s := fun _ : Fin 1 => K × K) 0)).toLinearMap ∘ₗ
      (TensorPower.mulEquiv (R := K) (M := K × K) (n := 1) (m := 1)).symm.toLinearMap))

theorem inj2 (K : Type) [CommRing K] (x y : ⨂[K]^2 (K × K)) (h : ∀ i j, coefL K i j x = coefL K i j y) :
    x = y := by
  have : ((Module.Basis.finTwoProd K).tensorProduct (Module.Basis.finTwoProd K)).repr
      ((TensorProduct.congr (PiTensorProduct.subsingletonEquiv (R := K) (s := fun _ : Fin 1 => K × K) 0)
        (PiTensorProduct.subsingletonEquiv (R := K) (s := fun _ : Fin 1 => K × K) 0))
          ((TensorPower.mulEquiv (R := K) (M := K × K) (n := 1) (m := 1)).symm x)) =
    ((Module.Basis.finTwoProd K).tensorProduct (Module.Basis.finTwoProd K)).repr
      ((TensorProduct.congr (PiTensorProduct.subsingletonEquiv (R := K) (s := fun _ : Fin 1 => K × K) 0)
        (PiTensorProduct.subsingletonEquiv (R := K) (s := fun _ : Fin 1 => K × K) 0))
          ((TensorPower.mulEquiv (R := K) (M := K × K) (n := 1) (m := 1)).symm y)) := by
    ext ⟨i, j⟩; exact h i j
  simpa using this

theorem coef_m (K : Type) [CommRing K] (i j : Fin 2) (u v : Fin 1 → K × K) :
    coefL K i j (TensorPower.mulEquiv (R := K) (M := K × K) (n := 1) (m := 1)
      (PiTensorProduct.tprod K u ⊗ₜ PiTensorProduct.tprod K v)) =
      ![(u 0).1, (u 0).2] i * ![(v 0).1, (v 0).2] j := by
  simp [coefL, Module.Basis.tensorProduct_repr_tmul_apply, PiTensorProduct.subsingletonEquiv_apply_tprod,
    Module.Basis.coe_finTwoProd_repr]
  ring

theorem coef_t (K : Type) [CommRing K] (i j : Fin 2) (g : Fin 2 → K × K) :
    coefL K i j (PiTensorProduct.tprod K g) =
      ![(g 0).1, (g 0).2] i * ![(g 1).1, (g 1).2] j := by
  have := coef_m K i j (fun _ => g 0) (fun _ => g 1)
  rw [mulEquiv_tprod] at this
  convert this using 3
  funext x; fin_cases x <;> rfl

theorem c13 (K : Type) [CommRing K] [CharP K 2] :
    proj K (K × K) 4 ⟨1, by omega⟩ ∘ₗ (GG (mk2 (Bψ K)) ∘ₗ barDiff2 K (K × K) 4 LinearMap.id (dualNumMul K) -
      barDiff2 K (K × K) 4 LinearMap.id (dualNumMul K) ∘ₗ GG (mk2 (Bψ K))) ∘ₗ
        incl K (K × K) 4 ⟨3, by omega⟩ = 0 := by
  dsimp only [Fin.val_mk]
  apply PiTensorProduct.ext; apply MultilinearMap.ext; intro f
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.zero_apply, GG_app, pi_lit_self, pi_lit_ne _ _ _ _ (by decide : (1:ℕ) ≠ 3),
    pi_lit_ne _ _ _ _ (by decide : (2:ℕ) ≠ 3), map_zero, add_zero, zero_add, map_add]
  rw [d2_app _ _ 2 (by omega)]
  simp only [d2_app (n := 4) _ _ 1 (by omega), d2_app (n := 4) _ _ 0 (by omega), d2_app0, map_add, GG_app, pi_lit_self,
    pi_lit_ne _ _ _ _ (by decide : (1:ℕ) ≠ 2), pi_lit_ne _ _ _ _ (by decide : (3:ℕ) ≠ 2),
    pi_lit_ne _ _ _ _ (by decide : (1:ℕ) ≠ 0), pi_lit_ne _ _ _ _ (by decide : (0:ℕ) ≠ 1),
    map_zero, add_zero, zero_add, TensorPower.cast_tprod]
  rw [step2_tprod _ (fun a b => (a.1 * b.1, a.1 * b.2 + a.2 * b.1)) (dualNumMul_tprod (k := K))]
  simp only [c23, q13, LinearMap.comp_apply, LinearMap.add_apply, LinearEquiv.coe_coe,
    mulEquiv_symm_tprod 1 2, mulEquiv_symm_tprod 2 1, mulEquiv_symm_tprod 2 2, mulEquiv_symm_tprod 1 3,
    TensorProduct.map_tmul, LinearMap.id_apply,
    mk2_tprod, map_add, mulEquiv_tprod 1 2, mulEquiv_tprod 2 1, mulEquiv_tprod 1 1, TensorPower.cast_tprod, -Nat.reduceAdd]
  rw [step1_tprod _ (fun a b => (a.1 * b.1, a.1 * b.2 + a.2 * b.1)) (dualNumMul_tprod (k := K)),
    step1_tprod _ (fun a b => (a.1 * b.1, a.1 * b.2 + a.2 * b.1)) (dualNumMul_tprod (k := K)),
    step1_tprod _ (fun a b => (a.1 * b.1, a.1 * b.2 + a.2 * b.1)) (dualNumMul_tprod (k := K))]
  simp only [c12, LinearMap.comp_apply, LinearMap.add_apply, LinearEquiv.coe_coe,
    mulEquiv_symm_tprod 1 2, mulEquiv_symm_tprod 2 1, TensorProduct.map_tmul, LinearMap.id_apply,
    mk2_tprod, map_add, map_sub, pi_lit_self, pi_lit_ne _ _ _ _ (by decide : (1:ℕ) ≠ 0), map_zero, add_zero, sub_zero, -Nat.reduceAdd]
  have p10 : ∀ x, proj K (K × K) 4 1 (incl K (K × K) 4 0 x) = 0 := fun x => pi_ne' _ _ (by decide) x
  try simp only [p10, add_zero, sub_zero]
  apply inj2; intro i j
  simp only [map_add, map_sub, map_zero, coef_m, coef_t]
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  obtain ⟨a, ha⟩ : ∃ a, f ⟨0, by omega⟩ = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, f ⟨1, by omega⟩ = b := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, f ⟨2, by omega⟩ = c := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, f ⟨3, by omega⟩ = d := ⟨_, rfl⟩
  have h4 : (4 : K) = 0 := by linear_combination 2 * h2
  have v3 : ((3 : Fin (3 + 1)) : ℕ) = 3 := rfl
  have v1 : ∀ (m : ℕ) (i : Fin (m + 1)) (h : i ≠ Fin.last m), ((Fin.castPred i h) : ℕ) = i := fun m i h => rfl
  fin_cases i <;> fin_cases j <;> simp [Fin.append, Fin.addCases, Bψ, Fin.castPred_one] <;>
    simp only [fin_at f 0 _ a ha, fin_at f 1 _ b hb, fin_at f 2 _ c hc, fin_at f 3 _ d hd, Fin.coe_cast, Fin.coe_castAdd,
      Fin.coe_natAdd, Fin.val_zero, Fin.val_one, Fin.val_two, v3, v1, Fin.coe_castPred, Nat.add_zero, Nat.zero_add, Nat.reduceAdd] <;>
    first | ring1 | (ring_nf; simp [h2, h4])

noncomputable def XX (K : Type) [CommRing K] : TCoalg K (K × K) 4 →ₗ[K] TCoalg K (K × K) 4 :=
  GG (mk2 (Bψ K)) ∘ₗ barDiff2 K (K × K) 4 LinearMap.id (dualNumMul K) -
      barDiff2 K (K × K) 4 LinearMap.id (dualNumMul K) ∘ₗ GG (mk2 (Bψ K))

noncomputable def b4 (K : Type) [CommRing K] : ⨂[K]^4 (K × K) →ₗ[K] ⨂[K]^1 (K × K) :=
  (proj K (K × K) 4 ⟨0, by omega⟩ ∘ₗ XX K ∘ₗ incl K (K × K) 4 ⟨3, by omega⟩) ∘ₗ
    (TensorPower.cast K (K × K) (show 4 = 3 + 1 by omega)).toLinearMap

theorem XX_low (K : Type) [CommRing K] [CharP K 2] : Low K (K × K) 4 3 (XX K) := by
  intro i j hij
  have h2 : Low K (K × K) 4 2 (XX K) := by
    unfold XX
    exact ((GG_low _).comp (d2_low _ _)).sub ((d2_low _ _).comp (GG_low _))
  by_cases h : j.1 < i.1 + 2
  · exact h2 i j h
  · obtain ⟨i, hi⟩ := i; obtain ⟨j, hj⟩ := j
    simp only at hij h
    interval_cases i
    · obtain rfl : j = 2 := by omega
      exact c02 K
    · obtain rfl : j = 3 := by omega
      exact c13 K
    · omega
    · omega

theorem DN0 (K : Type) [CommRing K] (h : 3 ≤ 4) :
    barDiffN K (K × K) 4 h 0 = 0 := by
  unfold barDiffN; simp

theorem XX_eq (K : Type) [CommRing K] [CharP K 2] (h : 3 ≤ 4) :
    XX K = barDiffN K (K × K) 4 h (b4 K) := by
  apply low_eq h
  · exact XX_low K
  · exact dn_low h _
  · rw [p0_dn]
    apply LinearMap.ext; intro x
    simp only [b4, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorPower.cast_cast, cast_self']

theorem comm2 (K : Type) [CommRing K] [CharP K 2] (h : 3 ≤ 4) :
    (LinearMap.id + GG (mk2 (Bψ K))) ∘ₗ barDiff2 K (K × K) 4 LinearMap.id (dualNumMul K) =
      (barDiff2 K (K × K) 4 LinearMap.id (dualNumMul K) + barDiffN K (K × K) 4 h (b4 K)) ∘ₗ
        (LinearMap.id + GG (mk2 (Bψ K))) := by
  have e := comm_iff (n := 4) h LinearMap.id (dualNumMul K) (GG (mk2 (Bψ K))) (GG_low _) 0 (b4 K)
  rw [DN0, add_zero, sub_zero] at e
  exact e.mpr (XX_eq K h)

theorem b4_val (K : Type) [CommRing K] [CharP K 2] :
    b4 K (PiTensorProduct.tprod K (fun _ => ((0 : K), (1 : K)))) =
      -(PiTensorProduct.tprod K (fun _ => ((1 : K), (0 : K)))) := by
  simp only [b4, XX, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorPower.cast_tprod,
    LinearMap.sub_apply, GG_app, pi_lit_self, pi_lit_ne _ _ _ _ (by decide : (1:ℕ) ≠ 3),
    pi_lit_ne _ _ _ _ (by decide : (2:ℕ) ≠ 3), map_zero, add_zero, zero_add, map_add]
  rw [d2_app _ _ 2 (by omega)]
  simp only [d2_app (n := 4) _ _ 1 (by omega), d2_app (n := 4) _ _ 0 (by omega), d2_app0, map_add, GG_app,
    pi_lit_self, pi_lit_ne _ _ _ _ (by decide : (1:ℕ) ≠ 2), pi_lit_ne _ _ _ _ (by decide : (3:ℕ) ≠ 2),
    pi_lit_ne _ _ _ _ (by decide : (0:ℕ) ≠ 1), pi_lit_ne _ _ _ _ (by decide : (0:ℕ) ≠ 2),
    map_zero, add_zero, zero_add, step0, zero_sub]
  simp only [q13, LinearMap.comp_apply, LinearEquiv.coe_coe, mulEquiv_symm_tprod 2 2,
    TensorProduct.map_tmul, mk2_tprod, dnm2, -Nat.reduceAdd]
  simp only [map_sub, map_add, pi_lit_ne _ _ _ _ (by decide : (0:ℕ) ≠ 1), pi_lit_self, zero_sub, zero_add]
  simp [Bψ]

theorem hoch_val (K : Type) [CommRing K] [CharP K 2] (h : 3 ≤ 4)
    (φ : ⨂[K]^3 (K × K) →ₗ[K] ⨂[K]^1 (K × K)) :
    hochDiff K (K × K) 4 h LinearMap.id (dualNumMul K) φ
      (PiTensorProduct.tprod K (fun _ => ((0 : K), (1 : K)))) = 0 := by
  unfold hochDiff
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply, LinearEquiv.coe_coe,
    TensorPower.cast_tprod]
  try dsimp only [Nat.reduceSub, Nat.reduceAdd]
  rw [step2_tprod _ (fun a b => (a.1 * b.1, a.1 * b.2 + a.2 * b.1)) (dualNumMul_tprod (k := K))]
  have z0 : ∀ v w : K × K, PiTensorProduct.tprod K ![(0 : K × K), v, w] = 0 :=
    fun v w => (PiTensorProduct.tprod K).map_coord_zero 0 (by simp)
  have z1 : ∀ v w : K × K, PiTensorProduct.tprod K ![v, (0 : K × K), w] = 0 :=
    fun v w => (PiTensorProduct.tprod K).map_coord_zero 1 (by simp)
  have z2 : ∀ v w : K × K, PiTensorProduct.tprod K ![v, w, (0 : K × K)] = 0 :=
    fun v w => (PiTensorProduct.tprod K).map_coord_zero 2 (by simp)
  simp only [Function.comp_apply, mul_zero, mul_one, zero_mul, add_zero, Prod.mk_zero_zero, z0, z1, z2,
    map_zero, zero_sub, mulEquiv_symm_tprod 3 1, mulEquiv_symm_tprod 1 3, TensorProduct.map_tmul,
    LinearMap.id_apply, -Nat.reduceAdd]
  generalize φ (PiTensorProduct.tprod K fun _ => ((0 : K), (1 : K))) = y
  obtain ⟨v, rfl⟩ : ∃ v, PiTensorProduct.tprod K (fun _ : Fin 1 => v) = y :=
    ⟨PiTensorProduct.subsingletonEquiv (R := K) (s := fun _ : Fin 1 => K × K) 0 y, by rw [t1]; simp⟩
  simp only [map_add, dnm2]
  simp only [t1, ← map_add, neg_eq_zero, LinearEquiv.map_eq_zero_iff]
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  ext <;> simp <;> linear_combination v.1 * h2

theorem part_two (K : Type) [CommRing K] [Nontrivial K] [CharP K 2] :
    ∃ b₄' : ⨂[K]^4 (K × K) →ₗ[K] ⨂[K]^1 (K × K),
      (∃ F : TCoalg K (K × K) 4 →ₗ[K] TCoalg K (K × K) 4,
        IsBarCoalgAuto K (K × K) 4 F ∧
        F.comp (barDiff2 K (K × K) 4 LinearMap.id (dualNumMul K)) =
          (barDiff2 K (K × K) 4 LinearMap.id (dualNumMul K) +
            barDiffN K (K × K) 4 (by omega) b₄').comp F) ∧
      (∀ φ : ⨂[K]^3 (K × K) →ₗ[K] ⨂[K]^1 (K × K),
        b₄' ≠ hochDiff K (K × K) 4 (by omega) LinearMap.id (dualNumMul K) φ) := by
  refine ⟨b4 K, ⟨_, autoG (Bψ K), comm2 K _⟩, ?_⟩
  intro φ hφ
  have := LinearMap.congr_fun hφ (PiTensorProduct.tprod K fun _ => ((0 : K), (1 : K)))
  rw [b4_val, hoch_val, neg_eq_zero, t1, LinearEquiv.map_eq_zero_iff] at this
  simp at this

end OMA.P455

theorem OMA.solution : type_of% @OMA.S_mo_455578.main := ⟨OMA.P455.part_one, OMA.P455.part_two⟩
