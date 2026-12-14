import OMAStatements.S_mo_376699

open Matrix
open OMA.S_mo_376699

namespace OMA.P_mo_376699

noncomputable section

variable {n : ℕ}

abbrev Mt (n : ℕ) := Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ
abbrev Vt (n : ℕ) := Fin (2 * n) → ℂ

def ix (n : ℕ) (s : Fin 2) (a : Fin n) : Fin (2 * n) := finProdFinEquiv (s, a)

lemma ix_val (s : Fin 2) (a : Fin n) : ((ix n s a : Fin (2 * n)) : ℕ) = a + n * s := rfl

lemma ix_inj {s s' : Fin 2} {a b : Fin n} : ix n s a = ix n s' b ↔ s = s' ∧ a = b := by
  unfold ix
  rw [finProdFinEquiv.injective.eq_iff, Prod.mk.injEq]

lemma ix_surj (j : Fin (2 * n)) : ∃ s a, j = ix n s a := by
  obtain ⟨⟨s, a⟩, h⟩ := finProdFinEquiv.surjective j
  exact ⟨s, a, h.symm⟩

lemma fin2_cases (s : Fin 2) : s = 0 ∨ s = 1 := by fin_cases s <;> simp

def E (n : ℕ) (j : Fin (2 * n)) : Vt n := Pi.single j 1

lemma E_dot (j l : Fin (2 * n)) : E n j ⬝ᵥ E n l = if j = l then 1 else 0 := by
  simp only [E, single_one_dotProduct, Pi.single_apply]

def vp (n : ℕ) (a : Fin n) : Vt n := E n (ix n 0 a) + Complex.I • E n (ix n 1 a)
def vm (n : ℕ) (a : Fin n) : Vt n := E n (ix n 0 a) - Complex.I • E n (ix n 1 a)

lemma vp_vp (a b : Fin n) : vp n a ⬝ᵥ vp n b = 0 := by
  simp only [vp, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, E_dot, ix_inj,
    smul_eq_mul]
  by_cases h : a = b
  · simp [h]
  · simp [h]

lemma vm_vm (a b : Fin n) : vm n a ⬝ᵥ vm n b = 0 := by
  simp only [vm, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, E_dot, ix_inj,
    smul_eq_mul]
  by_cases h : a = b
  · simp [h]
  · simp [h]

lemma vp_vm (a b : Fin n) : vp n a ⬝ᵥ vm n b = if a = b then 2 else 0 := by
  simp only [vp, vm, add_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, E_dot,
    ix_inj, smul_eq_mul]
  by_cases h : a = b
  · simp [h]; norm_num
  · simp [h]

lemma vm_vp (a b : Fin n) : vm n a ⬝ᵥ vp n b = if a = b then 2 else 0 := by
  simp only [vp, vm, sub_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, E_dot,
    ix_inj, smul_eq_mul]
  by_cases h : a = b
  · simp [h]; norm_num
  · simp [h]

def W (u w : Vt n) : Mt n := vecMulVec u w - vecMulVec w u

lemma W_mulVec (u w z : Vt n) : W u w *ᵥ z = (w ⬝ᵥ z) • u - (u ⬝ᵥ z) • w := by
  simp [W, sub_mulVec, vecMulVec_mulVec]

lemma W_transpose (u w : Vt n) : (W u w)ᵀ = -W u w := by
  simp [W, transpose_sub, transpose_vecMulVec]

lemma W_mem (u w : Vt n) : W u w ∈ so2n n := by
  exact (LieAlgebra.Orthogonal.mem_so _ _ _).2 (W_transpose u w)

def T (z : Fin n → ℂ) : Mt n := ∑ a, (z a / 2) • W (vp n a) (vm n a)

lemma T_vp (z : Fin n → ℂ) (b : Fin n) : T z *ᵥ vp n b = z b • vp n b := by
  rw [T, sum_mulVec]
  simp only [smul_mulVec, W_mulVec, vm_vp, vp_vp, zero_smul, sub_zero, ite_smul, smul_ite,
    smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, smul_smul]
  congr 1
  ring

lemma T_vm (z : Fin n → ℂ) (b : Fin n) : T z *ᵥ vm n b = -(z b) • vm n b := by
  rw [T, sum_mulVec]
  simp only [smul_mulVec, W_mulVec, vm_vm, vp_vm, zero_smul, zero_sub, ite_smul, smul_ite,
    smul_zero, neg_ite, neg_zero, smul_neg, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    smul_smul, neg_smul]
  congr 2
  ring

lemma T_transpose (z : Fin n → ℂ) : (T z)ᵀ = -T z := by
  simp [T, transpose_sum, transpose_smul, W_transpose, Finset.sum_neg_distrib]

lemma T_mem (z : Fin n → ℂ) : T z ∈ so2n n := by
  exact (LieAlgebra.Orthogonal.mem_so _ _ _).2 (T_transpose z)

lemma T_add (z z' : Fin n → ℂ) : T (z + z') = T z + T z' := by
  simp [T, add_div, add_smul, Finset.sum_add_distrib]

lemma T_smul (c : ℂ) (z : Fin n → ℂ) : T (c • z) = c • T z := by
  simp [T, Finset.smul_sum, smul_smul, mul_div_assoc]

lemma T_zero : T (0 : Fin n → ℂ) = 0 := by simp [T]

lemma E0_eq (a : Fin n) : E n (ix n 0 a) = (1 / 2 : ℂ) • (vp n a + vm n a) := by
  ext j
  simp only [vp, vm, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma E1_eq (a : Fin n) : E n (ix n 1 a) = (-Complex.I / 2) • (vp n a - vm n a) := by
  ext j
  simp only [vp, vm, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (E n (ix n 1 a) j) * Complex.I_sq

lemma vec_eq_zero (v : Vt n) (hp : ∀ a, vp n a ⬝ᵥ v = 0) (hm : ∀ a, vm n a ⬝ᵥ v = 0) :
    v = 0 := by
  ext j
  obtain ⟨s, a, rfl⟩ := ix_surj j
  have key : v (ix n s a) = E n (ix n s a) ⬝ᵥ v := by simp [E]
  rw [key, Pi.zero_apply]
  rcases fin2_cases s with rfl | rfl
  · rw [E0_eq]; simp [add_dotProduct, smul_dotProduct, hp, hm]
  · rw [E1_eq]; simp [sub_dotProduct, smul_dotProduct, hp, hm]

lemma mat_eq_zero (C : Mt n) (hp : ∀ b, C *ᵥ vp n b = 0) (hm : ∀ b, C *ᵥ vm n b = 0) :
    C = 0 := by
  ext j l
  obtain ⟨s, a, rfl⟩ := ix_surj l
  have key : C j (ix n s a) = (C *ᵥ E n (ix n s a)) j := by
    simp [E, mulVec]
  rw [key, Matrix.zero_apply]
  rcases fin2_cases s with rfl | rfl
  · rw [E0_eq]; simp [mulVec_smul, mulVec_add, hp, hm]
  · rw [E1_eq]; simp [mulVec_smul, mulVec_sub, hp, hm]

lemma T_comm (z z' : Fin n → ℂ) : T z * T z' - T z' * T z = 0 := by
  apply mat_eq_zero
  · intro b
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, T_vp, T_vp, mulVec_smul, mulVec_smul,
      T_vp, T_vp, smul_smul, smul_smul, mul_comm (z' b) (z b), sub_self]
  · intro b
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, T_vm, T_vm, mulVec_smul, mulVec_smul,
      T_vm, T_vm, smul_smul, smul_smul, mul_comm (-z' b) (-z b), sub_self]

lemma cf_comm (x A : Mt n) (hA : Aᵀ = -A) (u w : Vt n) (l m : ℂ) (hu : A *ᵥ u = l • u)
    (hw : A *ᵥ w = m • w) :
    u ⬝ᵥ ((x * A - A * x) *ᵥ w) = (l + m) * (u ⬝ᵥ x *ᵥ w) := by
  rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hw, mulVec_smul, dotProduct_sub,
    dotProduct_smul, dotProduct_mulVec u A, ← mulVec_transpose, hA, neg_mulVec, hu,
    neg_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  ring

lemma cf_swap (x : Mt n) (hx : xᵀ = -x) (u w : Vt n) : u ⬝ᵥ x *ᵥ w = -(w ⬝ᵥ x *ᵥ u) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hx, neg_mulVec, neg_dotProduct, dotProduct_comm]

lemma cf_self (x : Mt n) (hx : xᵀ = -x) (u : Vt n) : u ⬝ᵥ x *ᵥ u = 0 := by
  have h := cf_swap x hx u u
  linear_combination h / 2

def hh (n : ℕ) : LieSubalgebra ℂ (so2n n) where
  carrier := {x | ∃ z : Fin n → ℂ, (x : Mt n) = T z}
  add_mem' := by
    rintro x y ⟨z, hz⟩ ⟨z', hz'⟩
    exact ⟨z + z', by simp [hz, hz', T_add]⟩
  zero_mem' := ⟨0, by simp [T_zero]⟩
  smul_mem' := by
    rintro c x ⟨z, hz⟩
    exact ⟨c • z, by simp [hz, T_smul]⟩
  lie_mem' := by
    rintro x y ⟨z, hz⟩ ⟨z', hz'⟩
    refine ⟨0, ?_⟩
    have hc : ((⁅x, y⁆ : so2n n) : Mt n) = (x : Mt n) * (y : Mt n) - (y : Mt n) * (x : Mt n) :=
      rfl
    rw [hc, hz, hz', T_zero]
    exact T_comm z z'

lemma hh_mem (x : so2n n) : x ∈ hh n ↔ ∃ z : Fin n → ℂ, (x : Mt n) = T z := Iff.rfl

def mkH (z : Fin n → ℂ) : hh n := ⟨⟨T z, T_mem z⟩, ⟨z, rfl⟩⟩

def eps (n : ℕ) (a : Fin n) : hh n →ₗ[ℂ] ℂ where
  toFun H := (vm n a ⬝ᵥ (((H : so2n n) : Mt n) *ᵥ vp n a)) / 2
  map_add' H H' := by simp [add_mulVec, dotProduct_add, add_div]
  map_smul' c H := by simp [smul_mulVec, dotProduct_smul, mul_div_assoc]

lemma eps_T (H : hh n) (z : Fin n → ℂ) (hz : ((H : so2n n) : Mt n) = T z) (a : Fin n) :
    eps n a H = z a := by
  simp only [eps, LinearMap.coe_mk, AddHom.coe_mk, hz, T_vp, dotProduct_smul, vm_vp, if_true,
    smul_eq_mul]
  ring

lemma H_vp (H : hh n) (a : Fin n) : ((H : so2n n) : Mt n) *ᵥ vp n a = eps n a H • vp n a := by
  obtain ⟨z, hz⟩ := (hh_mem _).1 H.2
  rw [hz, T_vp, eps_T H z hz]

lemma H_vm (H : hh n) (a : Fin n) : ((H : so2n n) : Mt n) *ᵥ vm n a = -(eps n a H) • vm n a := by
  obtain ⟨z, hz⟩ := (hh_mem _).1 H.2
  rw [hz, T_vm, eps_T H z hz]

lemma skew_of (x : so2n n) : (x : Mt n)ᵀ = -(x : Mt n) :=
  (LieAlgebra.Orthogonal.mem_so _ _ _).1 x.2


lemma coe_lie (x y : so2n n) :
    ((⁅x, y⁆ : so2n n) : Mt n) = (x : Mt n) * (y : Mt n) - (y : Mt n) * (x : Mt n) :=
  rfl

lemma coe_smul' (c : ℂ) (x : so2n n) : ((c • x : so2n n) : Mt n) = c • (x : Mt n) := rfl

lemma bracket_W (A : Mt n) (hA : Aᵀ = -A) (u w : Vt n) (l m : ℂ) (hu : A *ᵥ u = l • u)
    (hw : A *ᵥ w = m • w) : A * W u w - W u w * A = (l + m) • W u w := by
  have key : ∀ z : Vt n, (A * W u w - W u w * A - (l + m) • W u w) *ᵥ z = 0 := by
    intro z
    have h1 : w ⬝ᵥ A *ᵥ z = -(m * (w ⬝ᵥ z)) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hA, neg_mulVec, hw, neg_dotProduct,
        smul_dotProduct, smul_eq_mul]
    have h2 : u ⬝ᵥ A *ᵥ z = -(l * (u ⬝ᵥ z)) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hA, neg_mulVec, hu, neg_dotProduct,
        smul_dotProduct, smul_eq_mul]
    simp only [sub_mulVec, ← mulVec_mulVec, W_mulVec, smul_mulVec, mulVec_sub, mulVec_smul, hu,
      hw, h1, h2]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    ring
  have := mat_eq_zero _ (fun b => key _) (fun b => key _)
  exact sub_eq_zero.mp this

def epsN (n : ℕ) (j : ℕ) : hh n →ₗ[ℂ] ℂ := if h : j < n then eps n ⟨j, h⟩ else 0

lemma epsN_val (j : ℕ) (hj : j < n) : epsN n j = eps n ⟨j, hj⟩ := dif_pos hj

lemma epsN_eq (a : Fin n) : epsN n a = eps n a := dif_pos a.2

def D (f : ℕ → ℂ) (k : ℕ) : ℂ := if k = 0 then f 1 + f 0 else f k - f (k - 1)

def Dl (n : ℕ) (k : Fin n) : hh n →ₗ[ℂ] ℂ :=
  if (k : ℕ) = 0 then epsN n 1 + epsN n 0 else epsN n k - epsN n (k - 1)

lemma Dl_apply (k : Fin n) (H : hh n) : Dl n k H = D (fun j => epsN n j H) k := by
  unfold Dl D; split_ifs <;> simp

def ind (b d k : ℕ) : ℕ := if b < k ∧ k ≤ b + d then 1 else 0

lemma tele (f : ℕ → ℂ) (b : ℕ) : ∀ d : ℕ, b + d < n →
    ∑ k : Fin n, (ind b d k : ℂ) * D f k = f (b + d) - f b := by
  intro d
  induction d with
  | zero =>
    intro _
    rw [Finset.sum_eq_zero]
    · simp
    · intro k _
      unfold ind
      rw [if_neg (by omega)]
      simp
  | succ d ih =>
    intro hd
    have h1 := ih (by omega)
    have hsplit : ∀ k : Fin n, (ind b (d + 1) k : ℂ) * D f k =
        (ind b d k : ℂ) * D f k + (if (k : ℕ) = b + d + 1 then D f k else 0) := by
      intro k
      unfold ind
      by_cases h : (k : ℕ) = b + d + 1
      · rw [if_pos (by omega), if_neg (by omega), if_pos h]; simp
      · by_cases h' : b < (k : ℕ) ∧ (k : ℕ) ≤ b + d
        · rw [if_pos (by omega), if_pos h', if_neg h]; simp
        · rw [if_neg (by omega), if_neg h', if_neg h]; simp
    rw [Finset.sum_congr rfl (fun k _ => hsplit k), Finset.sum_add_distrib, h1,
      Finset.sum_eq_single (⟨b + d + 1, by omega⟩ : Fin n)]
    · simp only [if_true]
      unfold D
      rw [if_neg (show b + d + 1 ≠ 0 by omega), show b + d + 1 - 1 = b + d by omega,
        show b + (d + 1) = b + d + 1 by omega]
      ring
    · intro k _ hk
      rw [if_neg]
      intro h
      exact hk (Fin.ext h)
    · intro h
      exact absurd (Finset.mem_univ _) h

lemma pos_diff (a b : ℕ) (hab : b < a) (ha : a < n) :
    ∃ c : Fin n → ℕ, ∀ f : ℕ → ℂ, f a - f b = ∑ k : Fin n, (c k : ℂ) * D f k := by
  obtain ⟨d, rfl⟩ : ∃ d, a = b + d := ⟨a - b, by omega⟩
  exact ⟨fun k => ind b d k, fun f => (tele f b d ha).symm⟩

lemma pos_sum (a b : ℕ) (hab : b < a) (ha : a < n) :
    ∃ c : Fin n → ℕ, ∀ f : ℕ → ℂ, f a + f b = ∑ k : Fin n, (c k : ℂ) * D f k := by
  obtain ⟨d, rfl⟩ : ∃ d, a = 1 + d := ⟨a - 1, by omega⟩
  refine ⟨fun k => ind 1 d k + ind 0 b k + (if (k : ℕ) = 0 then 1 else 0), fun f => ?_⟩
  have h1 := tele f 1 d ha
  have h2 := tele (n := n) f 0 b (by omega)
  have h3 : ∑ k : Fin n, ((if (k : ℕ) = 0 then 1 else 0 : ℕ) : ℂ) * D f k = f 1 + f 0 := by
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)]
    · simp [D]
    · intro k _ hk
      have : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [Nat.zero_add] at h2
  simp only [Nat.cast_add, add_mul, Finset.sum_add_distrib]
  rw [h1, h2, h3]
  ring

lemma lin_comb (c : Fin n → ℕ) (L : hh n →ₗ[ℂ] ℂ)
    (h : ∀ H : hh n, L H = ∑ k : Fin n, (c k : ℂ) * D (fun j => epsN n j H) k) :
    L = ∑ k, c k • Dl n k := by
  ext H
  rw [h H, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, nsmul_eq_mul, Dl_apply]

lemma sum_case (a b : Fin n) (hne : a ≠ b) :
    ∃ c : Fin n → ℕ, eps n a + eps n b = ∑ k, c k • Dl n k := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
  · obtain ⟨c, hc⟩ := pos_sum (b : ℕ) a h b.2
    refine ⟨c, lin_comb c _ fun H => ?_⟩
    have := hc (fun j => epsN n j H)
    simp only [epsN_eq] at this
    rw [LinearMap.add_apply]
    linear_combination this
  · obtain ⟨c, hc⟩ := pos_sum (a : ℕ) b h a.2
    refine ⟨c, lin_comb c _ fun H => ?_⟩
    have := hc (fun j => epsN n j H)
    simp only [epsN_eq] at this
    rw [LinearMap.add_apply]
    linear_combination this

lemma diff_case (a b : Fin n) (hne : a ≠ b) :
    ∃ c : Fin n → ℕ, eps n a - eps n b = ∑ k, c k • Dl n k ∨
      eps n a - eps n b = -∑ k, c k • Dl n k := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
  · obtain ⟨c, hc⟩ := pos_diff (b : ℕ) a h b.2
    have hl := lin_comb c (eps n b - eps n a) fun H => by
      have := hc (fun j => epsN n j H)
      simp only [epsN_eq] at this
      rw [LinearMap.sub_apply]
      linear_combination this
    refine ⟨c, Or.inr ?_⟩
    rw [← hl]
    abel
  · obtain ⟨c, hc⟩ := pos_diff (a : ℕ) b h a.2
    refine ⟨c, Or.inl (lin_comb c _ fun H => ?_)⟩
    have := hc (fun j => epsN n j H)
    simp only [epsN_eq] at this
    rw [LinearMap.sub_apply]
    linear_combination this

lemma root_eq (α : hh n →ₗ[ℂ] ℂ) (x : so2n n) (hx : ∀ H : hh n, ⁅(H : so2n n), x⁆ = α H • x)
    (u w : Vt n) (lu lw : hh n →ₗ[ℂ] ℂ)
    (hu : ∀ H : hh n, ((H : so2n n) : Mt n) *ᵥ u = lu H • u)
    (hw : ∀ H : hh n, ((H : so2n n) : Mt n) *ᵥ w = lw H • w)
    (hc : u ⬝ᵥ (x : Mt n) *ᵥ w ≠ 0) : α = -(lu + lw) := by
  ext H
  have h1 := cf_comm (x : Mt n) ((H : so2n n) : Mt n) (skew_of _) u w (lu H) (lw H) (hu H) (hw H)
  have h2 := congrArg (fun y : so2n n => (y : Mt n)) (hx H)
  simp only [coe_lie, coe_smul'] at h2
  have h3 : (x : Mt n) * ((H : so2n n) : Mt n) - ((H : so2n n) : Mt n) * (x : Mt n) =
      -(α H • (x : Mt n)) := by
    rw [← h2]; abel
  rw [h3, neg_mulVec, smul_mulVec, dotProduct_neg, dotProduct_smul, smul_eq_mul] at h1
  simp only [LinearMap.neg_apply, LinearMap.add_apply]
  apply mul_right_cancel₀ hc
  linear_combination -h1

lemma base_decomp (α : hh n →ₗ[ℂ] ℂ) (hα : IsRoot (hh n) α) :
    ∃ c : Fin n → ℕ, α = ∑ i, c i • Dl n i ∨ α = -∑ i, c i • Dl n i := by
  obtain ⟨hα0, x, hx0, hx⟩ := hα
  have hsk := skew_of x
  have hvm : ∀ H : hh n, ∀ a, ((H : so2n n) : Mt n) *ᵥ vm n a = (-eps n a) H • vm n a := by
    intro H a
    rw [LinearMap.neg_apply]
    exact H_vm H a
  by_cases hpp : ∃ a b, vp n a ⬝ᵥ (x : Mt n) *ᵥ vp n b ≠ 0
  · obtain ⟨a, b, hab⟩ := hpp
    have e := root_eq α x hx _ _ _ _ (fun H => H_vp H a) (fun H => H_vp H b) hab
    have hne : a ≠ b := by
      rintro rfl
      exact hab (cf_self _ hsk _)
    obtain ⟨c, hc⟩ := sum_case a b hne
    exact ⟨c, Or.inr (by rw [e, hc])⟩
  by_cases hmm : ∃ a b, vm n a ⬝ᵥ (x : Mt n) *ᵥ vm n b ≠ 0
  · obtain ⟨a, b, hab⟩ := hmm
    have e := root_eq α x hx _ _ _ _ (fun H => hvm H a) (fun H => hvm H b) hab
    have hne : a ≠ b := by
      rintro rfl
      exact hab (cf_self _ hsk _)
    obtain ⟨c, hc⟩ := sum_case a b hne
    exact ⟨c, Or.inl (by rw [e, ← hc]; abel)⟩
  by_cases hpm : ∃ a b, vp n a ⬝ᵥ (x : Mt n) *ᵥ vm n b ≠ 0
  · obtain ⟨a, b, hab⟩ := hpm
    have e := root_eq α x hx _ _ _ _ (fun H => H_vp H a) (fun H => hvm H b) hab
    have hne : b ≠ a := by
      rintro rfl
      apply hα0
      rw [e]
      abel
    obtain ⟨c, hc⟩ := diff_case b a hne
    refine ⟨c, ?_⟩
    have : α = eps n b - eps n a := by rw [e]; abel
    rw [this]
    exact hc
  by_cases hmp : ∃ a b, vm n a ⬝ᵥ (x : Mt n) *ᵥ vp n b ≠ 0
  · obtain ⟨a, b, hab⟩ := hmp
    have e := root_eq α x hx _ _ _ _ (fun H => hvm H a) (fun H => H_vp H b) hab
    have hne : a ≠ b := by
      rintro rfl
      apply hα0
      rw [e]
      abel
    obtain ⟨c, hc⟩ := diff_case a b hne
    refine ⟨c, ?_⟩
    have : α = eps n a - eps n b := by rw [e]; abel
    rw [this]
    exact hc
  exfalso
  simp only [not_exists, ne_eq, not_not] at hpp hmm hpm hmp
  apply hx0
  apply Subtype.ext
  show (x : Mt n) = 0
  apply mat_eq_zero
  · intro b
    apply vec_eq_zero
    · intro a; exact hpp a b
    · intro a; exact hmp a b
  · intro b
    apply vec_eq_zero
    · intro a; exact hpm a b
    · intro a; exact hmm a b

def cw (k j : ℕ) : ℂ :=
  if k = 0 then 1 / 2 else if k = 1 then (if j = 0 then -1 / 2 else 1 / 2)
  else (if k ≤ j then 1 else 0)

lemma D_cw (k i : ℕ) : D (cw k) i = if i = k then 1 else 0 := by
  unfold D cw
  split_ifs <;> first | (exfalso; omega) | norm_num

lemma D_congr (f g : ℕ → ℂ) (i : ℕ) (h : ∀ j, j ≤ i ∨ j ≤ 1 → f j = g j) : D f i = D g i := by
  unfold D
  split_ifs
  · rw [h 1 (by omega), h 0 (by omega)]
  · rw [h i (by omega), h (i - 1) (by omega)]

lemma epsN_mkH (z : Fin n → ℂ) (j : ℕ) (hj : j < n) : epsN n j (mkH z) = z ⟨j, hj⟩ := by
  rw [epsN_val j hj]
  exact eps_T _ z rfl _

lemma Dl_mkH (hn : 2 ≤ n) (k i : Fin n) :
    Dl n i (mkH (fun j : Fin n => cw k j)) = if i = k then 1 else 0 := by
  rw [Dl_apply, D_congr _ (cw k) i (fun j hj => epsN_mkH _ j (by have := i.2; omega)), D_cw]
  simp [Fin.ext_iff]

lemma Dl_li (hn : 2 ≤ n) : LinearIndependent ℂ (Dl n) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  have h := congrArg (fun L : hh n →ₗ[ℂ] ℂ => L (mkH (fun j : Fin n => cw k j))) hg
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul,
    Dl_mkH hn] at h
  simpa using h

lemma hh_abelian : IsLieAbelian (hh n) := by
  constructor
  intro x y
  obtain ⟨z, hz⟩ := (hh_mem _).1 x.2
  obtain ⟨z', hz'⟩ := (hh_mem _).1 y.2
  apply Subtype.ext
  apply Subtype.ext
  show ((⁅(x : so2n n), (y : so2n n)⁆ : so2n n) : Mt n) = 0
  rw [coe_lie, hz, hz']
  exact T_comm z z'

lemma norm_key (x : so2n n) (hx : ∀ y : so2n n, y ∈ hh n → ⁅x, y⁆ ∈ hh n) (z0 : Fin n → ℂ)
    (u w : Vt n) (l m : ℂ) (hu : T z0 *ᵥ u = l • u) (hw : T z0 *ᵥ w = m • w) :
    ∃ z'' : Fin n → ℂ, (l + m) * (u ⬝ᵥ (x : Mt n) *ᵥ w) = u ⬝ᵥ T z'' *ᵥ w := by
  obtain ⟨z'', hz''⟩ := (hh_mem _).1 (hx ⟨T z0, T_mem z0⟩ ⟨z0, rfl⟩)
  refine ⟨z'', ?_⟩
  rw [← hz'', coe_lie]
  exact (cf_comm _ _ (T_transpose z0) u w l m hu hw).symm

lemma hh_cartan : (hh n).IsCartanSubalgebra := by
  have := hh_abelian (n := n)
  refine ⟨inferInstance, le_antisymm ?_ (LieSubalgebra.le_normalizer _)⟩
  intro x hx
  rw [LieSubalgebra.mem_normalizer_iff] at hx
  have hsk := skew_of x
  have cpp : ∀ a b, vp n a ⬝ᵥ (x : Mt n) *ᵥ vp n b = 0 := by
    intro a b
    obtain ⟨z'', h⟩ := norm_key x hx (fun _ => 1) (vp n a) (vp n b) 1 1 (T_vp _ _) (T_vp _ _)
    rw [T_vp, dotProduct_smul, vp_vp, smul_zero] at h
    linear_combination h / 2
  have cmm : ∀ a b, vm n a ⬝ᵥ (x : Mt n) *ᵥ vm n b = 0 := by
    intro a b
    obtain ⟨z'', h⟩ :=
      norm_key x hx (fun _ => 1) (vm n a) (vm n b) (-1) (-1) (T_vm _ _) (T_vm _ _)
    rw [T_vm, dotProduct_smul, vm_vm, smul_zero] at h
    linear_combination -h / 2
  have cpm : ∀ a b, a ≠ b → vp n a ⬝ᵥ (x : Mt n) *ᵥ vm n b = 0 := by
    intro a b hab
    obtain ⟨z'', h⟩ := norm_key x hx (fun j => if j = a then 1 else 0) (vp n a) (vm n b) 1 0
      (by simp [T_vp]) (by simp [T_vm, Ne.symm hab])
    rw [T_vm, dotProduct_smul, vp_vm, if_neg hab, smul_zero] at h
    linear_combination h
  have cmp : ∀ a b, a ≠ b → vm n a ⬝ᵥ (x : Mt n) *ᵥ vp n b = 0 := by
    intro a b hab
    obtain ⟨z'', h⟩ := norm_key x hx (fun j => if j = b then 1 else 0) (vm n a) (vp n b) 0 1
      (by simp [T_vm, hab]) (by simp [T_vp])
    rw [T_vp, dotProduct_smul, vm_vp, if_neg hab, smul_zero] at h
    linear_combination h
  refine (hh_mem x).2 ⟨fun a => (vm n a ⬝ᵥ (x : Mt n) *ᵥ vp n a) / 2, ?_⟩
  rw [← sub_eq_zero]
  apply mat_eq_zero
  · intro b
    apply vec_eq_zero
    · intro a
      rw [sub_mulVec, dotProduct_sub, T_vp, dotProduct_smul, vp_vp, smul_zero, sub_zero, cpp]
    · intro a
      rw [sub_mulVec, dotProduct_sub, T_vp, dotProduct_smul, vm_vp, smul_eq_mul]
      by_cases hab : a = b
      · subst hab
        simp only [if_true]
        ring
      · rw [if_neg hab, cmp a b hab]
        ring
  · intro b
    apply vec_eq_zero
    · intro a
      rw [sub_mulVec, dotProduct_sub, T_vm, dotProduct_smul, vp_vm, smul_eq_mul]
      by_cases hab : a = b
      · subst hab
        simp only [if_true]
        rw [cf_swap _ hsk (vp n a) (vm n a)]
        ring
      · rw [if_neg hab, cpm a b hab]
        ring
    · intro a
      rw [sub_mulVec, dotProduct_sub, T_vm, dotProduct_smul, vm_vm, smul_zero, sub_zero, cmm]

def i0 (hn : 2 ≤ n) : Fin n := ⟨0, by omega⟩
def i1 (hn : 2 ≤ n) : Fin n := ⟨1, by omega⟩

def eM (hn : 2 ≤ n) (k : Fin n) : Mt n :=
  if (k : ℕ) = 0 then W (vp n (i1 hn)) (vp n (i0 hn))
  else if (k : ℕ) = 1 then W (vp n (i1 hn)) (-vm n (i0 hn))
  else W (vp n k) (vm n ⟨(k : ℕ) - 1, by have := k.2; omega⟩)

def ee (hn : 2 ≤ n) (k : Fin n) : so2n n :=
  ⟨eM hn k, by unfold eM; split_ifs <;> exact W_mem _ _⟩

lemma ee_root (hn : 2 ≤ n) (k : Fin n) (H : hh n) :
    ⁅(H : so2n n), ee hn k⁆ = Dl n k H • ee hn k := by
  apply Subtype.ext
  rw [coe_lie, coe_smul']
  show _ * eM hn k - eM hn k * _ = Dl n k H • eM hn k
  rw [Dl_apply]
  have hneg : ((H : so2n n) : Mt n) *ᵥ (-vm n (i0 hn)) =
      (-(eps n (i0 hn) H)) • (-vm n (i0 hn)) := by
    rw [mulVec_neg, H_vm, smul_neg]
  unfold eM D
  by_cases h0 : (k : ℕ) = 0
  · rw [if_pos h0, if_pos h0, bracket_W _ (skew_of _) _ _ _ _ (H_vp H _) (H_vp H _)]
    beta_reduce
    rw [epsN_val 1 (show 1 < n by omega), epsN_val 0 (show 0 < n by omega)]
    rfl
  · by_cases h1 : (k : ℕ) = 1
    · rw [if_neg h0, if_pos h1, if_neg h0, bracket_W _ (skew_of _) _ _ _ _ (H_vp H _) hneg, h1]
      beta_reduce
      rw [Nat.sub_self, epsN_val 1 (show 1 < n by omega), epsN_val 0 (show 0 < n by omega),
        sub_eq_add_neg]
      rfl
    · rw [if_neg h0, if_neg h1, if_neg h0,
        bracket_W _ (skew_of _) _ _ _ _ (H_vp H _) (H_vm H _)]
      beta_reduce
      rw [epsN_eq, epsN_val ((k : ℕ) - 1) (show (k : ℕ) - 1 < n by have := k.2; omega)]
      congr 1

lemma vp_ix0 (a b : Fin n) : vp n a (ix n 0 b) = if b = a then 1 else 0 := by
  simp [vp, E, Pi.single_apply, ix_inj]

lemma vm_ix0 (a b : Fin n) : vm n a (ix n 0 b) = if b = a then 1 else 0 := by
  simp [vm, E, Pi.single_apply, ix_inj]

lemma W_apply (u w : Vt n) (i j : Fin (2 * n)) : W u w i j = u i * w j - w i * u j := by
  simp [W, vecMulVec_apply]

lemma ee_ne (hn : 2 ≤ n) (k : Fin n) : ee hn k ≠ 0 := by
  intro h
  have h' : eM hn k = 0 := congrArg (fun y : so2n n => (y : Mt n)) h
  unfold eM at h'
  have h01 : i0 hn ≠ i1 hn := by simp [i0, i1, Fin.ext_iff]
  by_cases h0 : (k : ℕ) = 0
  · rw [if_pos h0] at h'
    have := congrFun (congrFun h' (ix n 0 (i1 hn))) (ix n 0 (i0 hn))
    simp [W_apply, vp_ix0, h01, Ne.symm h01] at this
  · by_cases h1 : (k : ℕ) = 1
    · rw [if_neg h0, if_pos h1] at h'
      have := congrFun (congrFun h' (ix n 0 (i1 hn))) (ix n 0 (i0 hn))
      simp [W_apply, vp_ix0, vm_ix0, h01, Ne.symm h01] at this
    · rw [if_neg h0, if_neg h1] at h'
      set k' : Fin n := ⟨(k : ℕ) - 1, by have := k.2; omega⟩ with hk'
      have hkk : k' ≠ k := by
        intro hh'
        have := congrArg Fin.val hh'
        simp [hk'] at this
        omega
      have := congrFun (congrFun h' (ix n 0 k)) (ix n 0 k')
      simp [W_apply, vp_ix0, vm_ix0, hkk, Ne.symm hkk] at this

lemma X_E (j : Fin (2 * n)) : X n *ᵥ E n j = (if (j : ℕ) = 0 then -1 else 1) • E n j := by
  ext i
  simp only [X, E, mulVec_diagonal, Pi.smul_apply, Pi.single_apply]
  split_ifs <;> simp_all

lemma X_vp (b : Fin n) : X n *ᵥ vp n b = if (b : ℕ) = 0 then -vm n b else vp n b := by
  have h1 : ((ix n 1 b : Fin (2 * n)) : ℕ) ≠ 0 := by
    rw [ix_val]; have := b.2; simp; omega
  have h0 : ((ix n 0 b : Fin (2 * n)) : ℕ) = b := by rw [ix_val]; simp
  rw [vp, mulVec_add, mulVec_smul, X_E, X_E, if_neg h1, h0]
  split_ifs with hb
  · ext j; simp [vm]; ring
  · simp

lemma X_vm (b : Fin n) : X n *ᵥ vm n b = if (b : ℕ) = 0 then -vp n b else vm n b := by
  have h1 : ((ix n 1 b : Fin (2 * n)) : ℕ) ≠ 0 := by
    rw [ix_val]; have := b.2; simp; omega
  have h0 : ((ix n 0 b : Fin (2 * n)) : ℕ) = b := by rw [ix_val]; simp
  rw [vm, mulVec_sub, mulVec_smul, X_E, X_E, if_neg h1, h0]
  split_ifs with hb
  · ext j; simp [vp]; ring
  · simp

lemma sigma_T (z : Fin n → ℂ) :
    sigma n (T z) = T (fun a => if (a : ℕ) = 0 then -z a else z a) := by
  rw [← sub_eq_zero]
  apply mat_eq_zero
  · intro b
    by_cases hb : (b : ℕ) = 0 <;>
      simp [hb, sigma, sub_mulVec, ← mulVec_mulVec, X_vp, X_vm, T_vp, T_vm, mulVec_neg,
        mulVec_smul]
  · intro b
    by_cases hb : (b : ℕ) = 0 <;>
      simp [hb, sigma, sub_mulVec, ← mulVec_mulVec, X_vp, X_vm, T_vp, T_vm, mulVec_neg,
        mulVec_smul]

lemma sigma_W (u w : Vt n) : sigma n (W u w) = W (X n *ᵥ u) (X n *ᵥ w) := by
  ext i j
  simp only [sigma, X, mul_diagonal, diagonal_mul, mulVec_diagonal, W_apply]
  ring

lemma X_sq : X n * X n = 1 := by
  rw [X, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  ext i
  split_ifs <;> norm_num

lemma X_tr : (X n)ᵀ = X n := diagonal_transpose _

lemma sigma_SO : ∀ A ∈ SO n, sigma n A ∈ SO n := by
  rintro A ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · simp only [sigma, transpose_mul, X_tr, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (X n) (X n), X_sq, Matrix.one_mul, ← Matrix.mul_assoc Aᵀ A, h1,
      Matrix.one_mul, X_sq]
  · have hX := congrArg det (X_sq (n := n))
    rw [det_mul, det_one] at hX
    rw [sigma, det_mul, det_mul, h2]
    linear_combination hX

lemma sigma_mul (A B : Mt n) : sigma n (A * B) = sigma n A * sigma n B := by
  simp only [sigma, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (X n) (X n), X_sq, Matrix.one_mul]

lemma sigma_sigma (A : Mt n) : sigma n (sigma n A) = A := by
  simp only [sigma, ← Matrix.mul_assoc]
  rw [X_sq, Matrix.one_mul, Matrix.mul_assoc, X_sq, Matrix.mul_one]

end

end OMA.P_mo_376699

open OMA.P_mo_376699 in
theorem OMA.solution : type_of% @OMA.S_mo_376699.main := by
  intro n hn
  refine ⟨sigma_SO, sigma_mul, sigma_sigma, hh n, Dl n, ee hn,
    ⟨hh_cartan, ⟨fun i => ⟨(Dl_li hn).ne_zero i, ee hn i, ee_ne hn i, ee_root hn i⟩, Dl_li hn,
      fun α hα => base_decomp α hα⟩, fun i => ⟨ee_ne hn i, ee_root hn i⟩⟩, ?_,
    Equiv.swap (i0 hn) (i1 hn), ?_, ?_⟩
  · intro H
    obtain ⟨z, hz⟩ := (hh_mem _).1 H.2
    exact ⟨mkH _, by rw [hz, sigma_T]; rfl⟩
  · intro h
    have := congrArg (fun p : Equiv.Perm (Fin n) => p (i0 hn)) h
    simp [Equiv.swap_apply_left, i0, i1, Fin.ext_iff] at this
  · intro i
    show sigma n (eM hn i) = eM hn (Equiv.swap (i0 hn) (i1 hn) i)
    by_cases h0 : (i : ℕ) = 0
    · have hi : i = i0 hn := Fin.ext h0
      subst hi
      rw [Equiv.swap_apply_left]
      simp [eM, i0, i1, sigma_W, X_vp]
    · by_cases h1 : (i : ℕ) = 1
      · have hi : i = i1 hn := Fin.ext h1
        subst hi
        rw [Equiv.swap_apply_right]
        simp [eM, i0, i1, sigma_W, X_vp, X_vm, mulVec_neg]
      · have hi0 : i ≠ i0 hn := fun h => h0 (congrArg Fin.val h)
        have hi1 : i ≠ i1 hn := fun h => h1 (congrArg Fin.val h)
        rw [Equiv.swap_apply_of_ne_of_ne hi0 hi1]
        have hk : (i : ℕ) - 1 ≠ 0 := by omega
        simp only [eM, if_neg h0, if_neg h1, sigma_W, X_vp, X_vm, if_neg hk]
