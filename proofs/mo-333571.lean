import OMAStatements.S_mo_333571
import Mathlib
-- Credit: @pankajarm

namespace X211W4F

open OMA.S_mo_333571

instance qadd (V : QVec) : Add V.Carrier := ⟨V.add⟩
instance qzero (V : QVec) : Zero V.Carrier := ⟨V.zero⟩
instance qneg (V : QVec) : Neg V.Carrier := ⟨V.neg⟩

instance qacg (V : QVec) : AddCommGroup V.Carrier where
  add_assoc := V.add_assoc
  zero_add := V.zero_add
  add_zero := fun a => by
    show V.add a V.zero = a
    rw [V.add_comm]; exact V.zero_add a
  neg_add_cancel := V.add_left_neg
  add_comm := V.add_comm
  nsmul := nsmulRec
  zsmul := zsmulRec

instance qmod (V : QVec) : Module ℚ V.Carrier where
  smul := V.smul
  one_smul := V.one_smul
  mul_smul := V.mul_smul
  smul_zero := V.smul_zero
  smul_add := V.smul_add
  add_smul := V.add_smul
  zero_smul := V.zero_smul

theorem add_def (V : QVec) (a b : V.Carrier) : V.add a b = a + b := rfl
theorem zero_def (V : QVec) : V.zero = (0 : V.Carrier) := rfl
theorem neg_def (V : QVec) (a : V.Carrier) : V.neg a = -a := rfl
theorem smul_def (V : QVec) (r : ℚ) (a : V.Carrier) : V.smul r a = r • a := rfl

/-- linear map of a LinEnd -/
def toL {V : QVec} (A : LinEnd V) : Module.End ℚ V.Carrier where
  toFun := A.fn
  map_add' := A.map_add
  map_smul' := A.map_smul

theorem toL_apply {V : QVec} (A : LinEnd V) (v : V.Carrier) : toL A v = A.fn v := rfl

theorem iter_eq {V : QVec} (x : LinEnd V) (n : ℕ) (v : V.Carrier) :
    iterEnd x n v = (toL x ^ n) v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Module.End.mul_apply, ← ih]; rfl

theorem ratPow_eq (t : ℚ) (n : ℕ) : ratPow t n = t ^ n := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [pow_succ', ← ih]; rfl

theorem fact_eq (n : ℕ) : fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ← ih]; rfl

/-- exponential coefficient -/
def ec (t : ℚ) (j : ℕ) : ℚ := t ^ j * ((j.factorial : ℚ))⁻¹

/-- truncated exponential with operator -/
def expS {V : QVec} (X : Module.End ℚ V.Carrier) (t : ℚ) (n : ℕ) (v : V.Carrier) : V.Carrier :=
  ∑ j ∈ Finset.range n, ec t j • (X ^ j) v

theorem trunc_eq {V : QVec} (x : LinEnd V) (t : ℚ) (n : ℕ) (v : V.Carrier) :
    truncExp x t n v = expS (toL x) t n v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [expS, Finset.sum_range_succ, ← expS, ← ih]
    show V.add _ _ = _
    rw [add_def, smul_def, iter_eq, ratPow_eq, fact_eq]
    rfl

/-- relational exp for operators -/
def IsExp' {V : QVec} (X : Module.End ℚ V.Carrier) (t : ℚ) (v w : V.Carrier) : Prop :=
  ∃ n : ℕ, (X ^ n) v = 0 ∧ w = expS X t n v

theorem isExp_iff {V : QVec} (x : LinEnd V) (t : ℚ) (v w : V.Carrier) :
    IsExp x t v w ↔ IsExp' (toL x) t v w := by
  unfold IsExp IsExp'
  simp only [iter_eq, trunc_eq, zero_def]

theorem pow_zero_mono {V : QVec} (X : Module.End ℚ V.Carrier) (v : V.Carrier) (n m : ℕ)
    (h : (X ^ n) v = 0) (hnm : n ≤ m) : (X ^ m) v = 0 := by
  rw [show m = (m - n) + n by omega, pow_add, Module.End.mul_apply, h, map_zero]

theorem expS_stable {V : QVec} (X : Module.End ℚ V.Carrier) (t : ℚ) (v : V.Carrier) (n m : ℕ)
    (h : (X ^ n) v = 0) (hnm : n ≤ m) : expS X t m v = expS X t n v := by
  unfold expS
  symm
  apply Finset.sum_subset (Finset.range_subset_range.mpr hnm)
  intro j hj hjn
  simp only [Finset.mem_range] at hj hjn
  rw [pow_zero_mono X v n j h (by omega), smul_zero]

theorem expS_zero_vec {V : QVec} (X : Module.End ℚ V.Carrier) (t : ℚ) (n : ℕ) :
    expS X t n 0 = 0 := by
  unfold expS; simp

theorem exp_unique {V : QVec} (X : Module.End ℚ V.Carrier) (t : ℚ) (v w₁ w₂ : V.Carrier)
    (h1 : IsExp' X t v w₁) (h2 : IsExp' X t v w₂) : w₁ = w₂ := by
  obtain ⟨n1, hn1, rfl⟩ := h1
  obtain ⟨n2, hn2, rfl⟩ := h2
  rw [← expS_stable X t v n1 (n1 + n2) hn1 (by omega),
    ← expS_stable X t v n2 (n1 + n2) hn2 (by omega)]

theorem exp_zero_t {V : QVec} (X : Module.End ℚ V.Carrier) (v : V.Carrier) (n : ℕ) :
    expS X 0 (n + 1) v = v := by
  unfold expS
  rw [Finset.sum_range_succ']
  simp [ec]

theorem binom_ec (s t : ℚ) (k : ℕ) :
    ec (s + t) k = ∑ j ∈ Finset.range (k + 1), ec s j * ec t (k - j) := by
  unfold ec
  rw [add_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Nat.cast_choose ℚ hjk]
  have h1 : (j.factorial : ℚ) ≠ 0 := by positivity
  have h2 : ((k - j).factorial : ℚ) ≠ 0 := by positivity
  have h3 : (k.factorial : ℚ) ≠ 0 := by positivity
  field_simp

theorem trunc_sum {M : Type} [AddCommMonoid M] (G : ℕ → ℕ → M) (N : ℕ)
    (hG : ∀ a b, N ≤ a + b → G a b = 0) :
    ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, G a b =
      ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range (N - a), G a b := by
  refine Finset.sum_congr rfl fun a ha => ?_
  symm
  apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
  intro b hb hb'
  simp only [Finset.mem_range] at hb hb'
  exact hG a b (by omega)

theorem cauchy {V : QVec} (X : Module.End ℚ V.Carrier) (s t : ℚ) (v : V.Carrier) (K N : ℕ)
    (hK : (X ^ K) v = 0) (hKN : K ≤ N) :
    expS X s N (expS X t N v) = expS X (s + t) N v := by
  have hL : expS X s N (expS X t N v) =
      ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, (ec s a * ec t b) • (X ^ (a + b)) v := by
    unfold expS
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, smul_smul, pow_add, Module.End.mul_apply]
  have hR : expS X (s + t) N v =
      ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (k + 1),
        (ec s j * ec t (k - j)) • (X ^ (j + (k - j))) v := by
    unfold expS
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [binom_ec, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have : j + (k - j) = k := by
      have := Finset.mem_range.mp hj; omega
    rw [this]
  rw [hL, hR, Finset.sum_range_diag_flip N (fun a b => (ec s a * ec t b) • (X ^ (a + b)) v)]
  apply trunc_sum
  intro a b hab
  rw [pow_zero_mono X v K (a + b) hK (by omega), smul_zero]

end X211W4F

namespace X211W4F

open OMA.S_mo_333571

theorem part1 :
    (∀ (V : QVec) (x : LinEnd V), IsLocNilp x →
      (∀ t v, ∃ w, IsExp x t v w) ∧
      (∀ t v w₁ w₂, IsExp x t v w₁ → IsExp x t v w₂ → w₁ = w₂) ∧
      (∀ v, IsExp x 0 v v) ∧
      (∀ s t v w u, IsExp x t v w → IsExp x s w u → IsExp x (s + t) v u)) := by
  intro V x hx
  refine ⟨fun t v => ?_, fun t v w₁ w₂ h1 h2 => ?_, fun v => ?_, fun s t v w u h1 h2 => ?_⟩
  · obtain ⟨n, hn⟩ := hx v
    exact ⟨truncExp x t n v, n, hn, rfl⟩
  · rw [isExp_iff] at h1 h2
    exact exp_unique _ t v w₁ w₂ h1 h2
  · obtain ⟨n, hn⟩ := hx v
    rw [iter_eq] at hn
    rw [isExp_iff]
    exact ⟨n + 1, pow_zero_mono _ v n (n + 1) hn (by omega), (exp_zero_t _ v n).symm⟩
  · rw [isExp_iff] at h1 h2 ⊢
    obtain ⟨n1, hn1, rfl⟩ := h1
    obtain ⟨n2, hn2, rfl⟩ := h2
    refine ⟨n1 + n2, pow_zero_mono _ v n1 _ hn1 (by omega), ?_⟩
    rw [← expS_stable _ s _ n2 (n1 + n2) hn2 (by omega),
      ← expS_stable _ t v n1 (n1 + n2) hn1 (by omega)]
    exact cauchy _ s t v n1 (n1 + n2) hn1 (by omega)

section Ad

variable {W : Type} [AddCommGroup W] [Module ℚ W]

/-- adjoint on operators -/
def adO (X : Module.End ℚ W) : Module.End ℚ (Module.End ℚ W) :=
  LinearMap.mulLeft ℚ X - LinearMap.mulRight ℚ X

theorem adO_apply (X Y : Module.End ℚ W) : adO X Y = X * Y - Y * X := rfl

theorem leibniz (X Y : Module.End ℚ W) (a : ℕ) :
    X ^ a * Y = ∑ n ∈ Finset.range (a + 1), (a.choose n) • (((adO X) ^ n) Y * X ^ (a - n)) := by
  have hc : Commute (adO X) (LinearMap.mulRight ℚ X) :=
    (LinearMap.commute_mulLeft_right X X).sub_left (Commute.refl _)
  have hL : LinearMap.mulLeft ℚ X = adO X + LinearMap.mulRight ℚ X := (sub_add_cancel _ _).symm
  calc X ^ a * Y = (LinearMap.mulLeft ℚ X ^ a) Y := by
        rw [LinearMap.pow_mulLeft, LinearMap.mulLeft_apply]
    _ = ((adO X + LinearMap.mulRight ℚ X) ^ a) Y := by rw [← hL]
    _ = _ := by
      rw [hc.add_pow, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Module.End.mul_apply, Module.End.natCast_apply, Module.End.mul_apply, map_nsmul,
        map_nsmul, ← Module.End.mul_apply, (hc.pow_pow n (a - n)).eq, Module.End.mul_apply,
        LinearMap.pow_mulRight, LinearMap.mulRight_apply]

theorem adO_pow_zero_mono (X Y : Module.End ℚ W) (N n : ℕ) (h : ((adO X) ^ N) Y = 0)
    (hn : N ≤ n) : ((adO X) ^ n) Y = 0 := by
  rw [show n = (n - N) + N by omega, pow_add, Module.End.mul_apply, h, map_zero]

theorem pzm (X : Module.End ℚ W) (v : W) (n m : ℕ)
    (h : (X ^ n) v = 0) (hnm : n ≤ m) : (X ^ m) v = 0 := by
  rw [show m = (m - n) + n by omega, pow_add, Module.End.mul_apply, h, map_zero]

theorem trunc2 {M : Type} [AddCommMonoid M] (G : ℕ → ℕ → M) (N K : ℕ)
    (hz : ∀ n b, N ≤ n ∨ K ≤ b → G n b = 0) :
    ∑ n ∈ Finset.range (N + K), ∑ b ∈ Finset.range (N + K - n), G n b =
      ∑ n ∈ Finset.range N, ∑ b ∈ Finset.range K, G n b := by
  have e1 : ∑ n ∈ Finset.range (N + K), ∑ b ∈ Finset.range (N + K - n), G n b =
      ∑ n ∈ Finset.range (N + K), ∑ b ∈ Finset.range K, G n b := by
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hn : n < N
    · symm
      apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
      intro b _ hb
      simp only [Finset.mem_range] at hb
      exact hz n b (Or.inr (by omega))
    · rw [Finset.sum_eq_zero (fun b _ => hz n b (Or.inl (by omega))),
        Finset.sum_eq_zero (fun b _ => hz n b (Or.inl (by omega)))]
  rw [e1]
  symm
  apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
  intro n _ hn
  simp only [Finset.mem_range] at hn
  exact Finset.sum_eq_zero (fun b _ => hz n b (Or.inl (by omega)))

theorem ec_choose (t : ℚ) (a n : ℕ) (hn : n ≤ a) :
    ec t a * (a.choose n : ℚ) = ec t n * ec t (a - n) := by
  unfold ec
  rw [Nat.cast_choose ℚ hn]
  have h1 : (n.factorial : ℚ) ≠ 0 := by positivity
  have h2 : ((a - n).factorial : ℚ) ≠ 0 := by positivity
  have h3 : (a.factorial : ℚ) ≠ 0 := by positivity
  have ht : t ^ a = t ^ n * t ^ (a - n) := by rw [← pow_add, Nat.add_sub_cancel' hn]
  rw [ht]
  field_simp

theorem ad_exp (X Y : Module.End ℚ W) (t : ℚ) (N : ℕ) (hN : ((adO X) ^ N) Y = 0) (v : W)
    (K : ℕ) (hK : (X ^ K) v = 0) :
    (X ^ (N + K)) (Y v) = 0 ∧
      ∑ a ∈ Finset.range (N + K), ec t a • (X ^ a) (Y v) =
        (∑ n ∈ Finset.range N, ec t n • ((adO X) ^ n) Y)
          (∑ b ∈ Finset.range K, ec t b • (X ^ b) v) := by
  have hL : ∀ a, (X ^ a) (Y v) =
      ∑ n ∈ Finset.range (a + 1), (a.choose n) • (((adO X) ^ n) Y) ((X ^ (a - n)) v) := by
    intro a
    rw [← Module.End.mul_apply, leibniz, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [LinearMap.smul_apply, Module.End.mul_apply]
  refine ⟨?_, ?_⟩
  · rw [hL]
    apply Finset.sum_eq_zero
    intro n hn
    simp only [Finset.mem_range] at hn
    by_cases hnN : n < N
    · rw [pzm X v K _ hK (by omega), map_zero, smul_zero]
    · rw [adO_pow_zero_mono X Y N n hN (by omega), LinearMap.zero_apply, smul_zero]
  · set G : ℕ → ℕ → W := fun n b => (ec t n * ec t b) • (((adO X) ^ n) Y) ((X ^ b) v)
    have hz : ∀ n b, N ≤ n ∨ K ≤ b → G n b = 0 := by
      intro n b h
      rcases h with h | h
      · simp only [G]; rw [adO_pow_zero_mono X Y N n hN h, LinearMap.zero_apply, smul_zero]
      · simp only [G]; rw [pzm X v K b hK h, map_zero, smul_zero]
    have hLHS : ∑ a ∈ Finset.range (N + K), ec t a • (X ^ a) (Y v) =
        ∑ a ∈ Finset.range (N + K), ∑ n ∈ Finset.range (a + 1), G n (a - n) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hL, Finset.smul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hna : n ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      simp only [G]
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, ec_choose t a n hna]
    have hRHS : (∑ n ∈ Finset.range N, ec t n • ((adO X) ^ n) Y)
          (∑ b ∈ Finset.range K, ec t b • (X ^ b) v) =
        ∑ n ∈ Finset.range N, ∑ b ∈ Finset.range K, G n b := by
      rw [LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [LinearMap.smul_apply, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [G]
      rw [map_smul, smul_smul]
    rw [hLHS, hRHS, Finset.sum_range_diag_flip (N + K) G]
    exact trunc2 G N K hz

end Ad

theorem step {V : QVec} (X Z Z' : Module.End ℚ V.Carrier) (t : ℚ) (N : ℕ)
    (hN : ((adO X) ^ N) Z = 0)
    (hZ' : ∑ n ∈ Finset.range N, ec t n • ((adO X) ^ n) Z = Z')
    (v v1 : V.Carrier) (h : IsExp' X t v v1) : IsExp' X t (Z v) (Z' v1) := by
  obtain ⟨K, hK, rfl⟩ := h
  obtain ⟨h1, h2⟩ := ad_exp X Z t N hN v K hK
  exact ⟨N + K, h1, by unfold expS; rw [h2, hZ']⟩

end X211W4F

namespace X211W4F

open OMA.S_mo_333571

theorem ec0 (t : ℚ) : ec t 0 = 1 := by simp [ec]
theorem ec1 (t : ℚ) : ec t 1 = t := by simp [ec]
theorem ec2 (t : ℚ) : ec t 2 = t ^ 2 / 2 := by simp [ec, Nat.factorial]; ring

section Sl2

variable {W : Type} [AddCommGroup W] [Module ℚ W]

theorem ad_n1 (X Z : Module.End ℚ W) (t : ℚ) (h1 : adO X Z = 0) :
    ((adO X) ^ 1) Z = 0 ∧ ∑ n ∈ Finset.range 1, ec t n • ((adO X) ^ n) Z = Z := by
  refine ⟨by rw [pow_one, h1], ?_⟩
  simp [ec0]

theorem ad_n2 (X Z A1 : Module.End ℚ W) (t : ℚ) (h1 : adO X Z = A1) (h2 : adO X A1 = 0) :
    ((adO X) ^ 2) Z = 0 ∧ ∑ n ∈ Finset.range 2, ec t n • ((adO X) ^ n) Z = Z + t • A1 := by
  refine ⟨by rw [pow_two, Module.End.mul_apply, h1, h2], ?_⟩
  simp [Finset.sum_range_succ, ec0, ec1, h1]

theorem ad_n3 (X Z A1 A2 : Module.End ℚ W) (t : ℚ) (h1 : adO X Z = A1) (h2 : adO X A1 = A2)
    (h3 : adO X A2 = 0) :
    ((adO X) ^ 3) Z = 0 ∧
      ∑ n ∈ Finset.range 3, ec t n • ((adO X) ^ n) Z = Z + t • A1 + (t ^ 2 / 2) • A2 := by
  refine ⟨by rw [pow_succ, Module.End.mul_apply, pow_two, Module.End.mul_apply, h1, h2, h3], ?_⟩
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ec0, ec1, ec2, pow_zero,
    pow_one, Module.End.one_apply, one_smul, h1, pow_two, Module.End.mul_apply, h2]

end Sl2

theorem part2 :
    (∀ (V : QVec) (e f h : LinEnd V),
      IsSl2Triple e f h → IsLocNilp e → IsLocNilp f →
      (∀ v, ∃ w, IsWeyl e f v w) ∧
      (∀ v w, IsWeyl e f v w →
        IsWeyl e f (e.fn v) ((negEnd f).fn w) ∧
        IsWeyl e f (f.fn v) ((negEnd e).fn w) ∧
        IsWeyl e f (h.fn v) ((negEnd h).fn w))) := by
  intro V e f h hs he hf
  set E := toL e
  set F := toL f
  set H := toL h
  have hHE : H * E - E * H = (2 : ℚ) • E := LinearMap.ext fun v => hs.1 v
  have hHF : H * F - F * H = (-2 : ℚ) • F := LinearMap.ext fun v => hs.2.1 v
  have hEF : E * F - F * E = H := LinearMap.ext fun v => hs.2.2 v
  have adEE : adO E E = 0 := by rw [adO_apply, sub_self]
  have adFF : adO F F = 0 := by rw [adO_apply, sub_self]
  have adEF : adO E F = H := by rw [adO_apply, hEF]
  have adFE : adO F E = -H := by rw [adO_apply, ← hEF, neg_sub]
  have adEH : adO E H = -((2 : ℚ) • E) := by rw [adO_apply, ← hHE, neg_sub]
  have adFH : adO F H = (2 : ℚ) • F := by
    rw [adO_apply, ← neg_sub, hHF]; module
  refine ⟨fun v => ?_, fun v w hw => ?_⟩
  · obtain ⟨v1, h1⟩ := ((part1 V f hf).1 1 v)
    obtain ⟨v2, h2⟩ := ((part1 V e he).1 (-1) v1)
    obtain ⟨w, h3⟩ := ((part1 V f hf).1 1 v2)
    exact ⟨w, v1, v2, h1, h2, h3⟩
  obtain ⟨v1, v2, h1, h2, h3⟩ := hw
  rw [isExp_iff] at h1 h2 h3
  refine ⟨?_, ?_, ?_⟩
  · -- e
    obtain ⟨a3, a3s⟩ := ad_n3 F E (-H) (-((2 : ℚ) • F)) 1 adFE
      (by rw [map_neg, adFH]) (by rw [map_neg, map_smul, adFF, smul_zero, neg_zero])
    obtain ⟨b3, b3s⟩ := ad_n3 E (E + (1 : ℚ) • -H + ((1 : ℚ) ^ 2 / 2) • -((2 : ℚ) • F))
      ((2 : ℚ) • E - H) ((2 : ℚ) • E) (-1)
      (by simp only [map_add, map_neg, map_smul, adEE, adEH, adEF]; module)
      (by simp only [map_sub, map_smul, adEE, adEH]; module)
      (by simp only [map_smul, adEE, smul_zero])
    obtain ⟨c1, c1s⟩ := ad_n1 F (-F) 1 (by rw [map_neg, adFF, neg_zero])
    refine ⟨_, _, (isExp_iff _ _ _ _).mpr (step F E _ 1 3 a3 a3s v v1 h1),
      (isExp_iff _ _ _ _).mpr (step E _ (-F) (-1) 3 b3 (by rw [b3s]; module) v1 v2 h2),
      (isExp_iff _ _ _ _).mpr (step F (-F) (-F) 1 1 c1 c1s v2 w h3)⟩
  · -- f
    obtain ⟨a1, a1s⟩ := ad_n1 F F 1 adFF
    obtain ⟨b3, b3s⟩ := ad_n3 E F H (-((2 : ℚ) • E)) (-1) adEF adEH
      (by rw [map_neg, map_smul, adEE, smul_zero, neg_zero])
    obtain ⟨c3, c3s⟩ := ad_n3 F (F + (-1 : ℚ) • H + ((-1) ^ 2 / 2 : ℚ) • -((2 : ℚ) • E))
      (H - (2 : ℚ) • F) ((2 : ℚ) • F) 1
      (by simp only [map_add, map_neg, map_smul, adFF, adFH, adFE]; module)
      (by simp only [map_sub, map_smul, adFF, adFH]; module)
      (by simp only [map_smul, adFF, smul_zero])
    refine ⟨_, _, (isExp_iff _ _ _ _).mpr (step F F F 1 1 a1 a1s v v1 h1),
      (isExp_iff _ _ _ _).mpr (step E F _ (-1) 3 b3 b3s v1 v2 h2),
      (isExp_iff _ _ _ _).mpr (step F _ (-E) 1 3 c3 (by rw [c3s]; module) v2 w h3)⟩
  · -- h
    obtain ⟨a2, a2s⟩ := ad_n2 F H ((2 : ℚ) • F) 1 adFH (by rw [map_smul, adFF, smul_zero])
    obtain ⟨b3, b3s⟩ := ad_n3 E (H + (1 : ℚ) • (2 : ℚ) • F)
      ((2 : ℚ) • H - (2 : ℚ) • E) (-((4 : ℚ) • E)) (-1)
      (by simp only [map_add, map_smul, adEH, adEF]; module)
      (by simp only [map_sub, map_smul, adEH, adEE]; module)
      (by simp only [map_neg, map_smul, adEE, smul_zero, neg_zero])
    obtain ⟨c2, c2s⟩ := ad_n2 F ((2 : ℚ) • F - H) (-((2 : ℚ) • F)) 1
      (by simp only [map_sub, map_smul, adFF, adFH]; module)
      (by simp only [map_neg, map_smul, adFF, smul_zero, neg_zero])
    refine ⟨_, _, (isExp_iff _ _ _ _).mpr (step F H _ 1 2 a2 a2s v v1 h1),
      (isExp_iff _ _ _ _).mpr (step E _ ((2 : ℚ) • F - H) (-1) 3 b3 (by rw [b3s]; module) v1 v2 h2),
      (isExp_iff _ _ _ _).mpr (step F _ (-H) 1 2 c2 (by rw [c2s]; module) v2 w h3)⟩

end X211W4F

namespace X211W4F

open OMA.S_mo_333571

section P3

variable (K : KacMoodyData) (V : QVec) (ρ : QLieRep K.g V)

/-- the representation as a linear map into operators -/
def rhoL : K.g.vec.Carrier →ₗ[ℚ] Module.End ℚ V.Carrier where
  toFun x := toL (ρ.act x)
  map_add' x y := LinearMap.ext fun v => ρ.map_add x y v
  map_smul' c x := LinearMap.ext fun v => ρ.map_smul c x v

theorem rhoL_apply (x : K.g.vec.Carrier) : rhoL K V ρ x = toL (ρ.act x) := rfl

theorem rhoL_br (a z : K.g.vec.Carrier) :
    rhoL K V ρ (K.g.br a z) = adO (rhoL K V ρ a) (rhoL K V ρ z) :=
  LinearMap.ext fun v => ρ.map_br a z v

theorem rhoL_pow (a z : K.g.vec.Carrier) (n : ℕ) :
    rhoL K V ρ (((toL (adEnd K.g a)) ^ n) z) = ((adO (rhoL K V ρ a)) ^ n) (rhoL K V ρ z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ← ih]
    exact rhoL_br K V ρ a _

theorem locNilp_iff' {W : QVec} (x : LinEnd W) :
    IsLocNilp x ↔ ∀ v, ∃ n, ((toL x) ^ n) v = 0 := by
  unfold IsLocNilp
  simp only [iter_eq, zero_def]

theorem conj_step (a y y' : K.g.vec.Carrier) (c : ℚ)
    (ha : IsLocNilp (ρ.act a)) (hy : IsLocNilp (ρ.act y))
    (hexp : IsExp (adEnd K.g a) c y y') : IsLocNilp (ρ.act y') := by
  rw [isExp_iff] at hexp
  obtain ⟨n, hn, rfl⟩ := hexp
  set X := rhoL K V ρ a
  set Y := rhoL K V ρ y
  have hN : ((adO X) ^ n) Y = 0 := by
    rw [← rhoL_pow, hn, map_zero]
  have hY' : ∑ k ∈ Finset.range n, ec c k • ((adO X) ^ k) Y =
      rhoL K V ρ (expS (toL (adEnd K.g a)) c n y) := by
    unfold expS
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, rhoL_pow]
  set Y' := rhoL K V ρ (expS (toL (adEnd K.g a)) c n y)
  have P1 := part1 V (ρ.act a) ha
  rw [locNilp_iff']
  intro u
  obtain ⟨v, hv⟩ := P1.1 (-c) u
  obtain ⟨w, hw⟩ := P1.1 c v
  have hwu : w = u := by
    have h1 := P1.2.2.2 c (-c) u v w hv hw
    rw [add_neg_cancel] at h1
    exact P1.2.1 0 u w u h1 (P1.2.2.1 u)
  rw [hwu, isExp_iff] at hw
  have hind : ∀ m, IsExp' X c ((Y ^ m) v) ((Y' ^ m) u) := by
    intro m
    induction m with
    | zero => rw [pow_zero, pow_zero]; exact hw
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
      exact step X Y Y' c n hN hY' _ _ ih
  rw [locNilp_iff'] at hy
  obtain ⟨m, hm⟩ := hy v
  refine ⟨m, ?_⟩
  obtain ⟨K', _, hK'⟩ := hind m
  show (Y' ^ m) u = 0
  rw [hK']
  change expS X c K' ((toL (ρ.act y) ^ m) v) = 0
  rw [hm, expS_zero_vec]

theorem weyl_step (i : K.I) (y z : K.g.vec.Carrier)
    (he : IsLocNilp (ρ.act (K.e i))) (hf : IsLocNilp (ρ.act (K.f i)))
    (hy : IsLocNilp (ρ.act y))
    (hw : IsWeyl (adEnd K.g (K.e i)) (adEnd K.g (K.f i)) y z) : IsLocNilp (ρ.act z) := by
  obtain ⟨y1, y2, h1, h2, h3⟩ := hw
  have n1 := conj_step K V ρ (K.f i) y y1 1 hf hy h1
  have n2 := conj_step K V ρ (K.e i) y1 y2 (-1) he n1 h2
  exact conj_step K V ρ (K.f i) y2 z 1 hf n2 h3

theorem word_step (H : ∀ i : K.I, IsLocNilp (ρ.act (K.e i)) ∧ IsLocNilp (ρ.act (K.f i)))
    (w : List K.I) : ∀ z x, IsLocNilp (ρ.act z) → IsWeylWordAct K w z x → IsLocNilp (ρ.act x) := by
  induction w with
  | nil => intro z x hz hx; rw [IsWeylWordAct] at hx; rw [hx]; exact hz
  | cons i w ih =>
    intro z x hz hx
    rw [IsWeylWordAct] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    exact weyl_step K V ρ i y x (H i).1 (H i).2 (ih z y hz hy) hyx

end P3

theorem part3 :
    (∀ (K : KacMoodyData) (V : QVec) (ρ : QLieRep K.g V),
      (∀ i : K.I, IsLocNilp (ρ.act (K.e i)) ∧ IsLocNilp (ρ.act (K.f i))) ↔
      (∀ (w : List K.I) (j : K.I) (x y : K.g.vec.Carrier),
        IsWeylWordAct K w (K.e j) x → IsWeylWordAct K w (K.f j) y →
        IsLocNilp (ρ.act x) ∧ IsLocNilp (ρ.act y))) := by
  intro K V ρ
  constructor
  · intro H w j x y hx hy
    exact ⟨word_step K V ρ H w _ x (H j).1 hx, word_step K V ρ H w _ y (H j).2 hy⟩
  · intro H i
    exact H [] i (K.e i) (K.f i) rfl rfl

end X211W4F

namespace X211W4F

open OMA.S_mo_333571

/-- the plane over the rationals -/
def V2 : QVec where
  Carrier := ℚ × ℚ
  zero := 0
  add := fun a b => a + b
  neg := fun a => -a
  smul := fun r a => r • a
  add_assoc := add_assoc
  zero_add := zero_add
  add_comm := add_comm
  add_left_neg := neg_add_cancel
  smul_zero := smul_zero
  zero_smul := zero_smul ℚ
  one_smul := one_smul ℚ
  smul_add := smul_add
  add_smul := add_smul
  mul_smul := mul_smul

/-- raising operator -/
def opE : LinEnd V2 where
  fn := fun p : ℚ × ℚ => (p.2, 0)
  map_zero := rfl
  map_add := fun (a b : ℚ × ℚ) => by
    show (((a + b : ℚ × ℚ)).2, (0 : ℚ)) = ((a.2, (0 : ℚ)) + (b.2, (0 : ℚ)) : ℚ × ℚ)
    ext <;> simp
  map_smul := fun r (a : ℚ × ℚ) => by
    show (((r • a : ℚ × ℚ)).2, (0 : ℚ)) = (r • (a.2, (0 : ℚ)) : ℚ × ℚ)
    ext <;> simp

/-- lowering operator -/
def opF : LinEnd V2 where
  fn := fun p : ℚ × ℚ => (0, p.1)
  map_zero := rfl
  map_add := fun (a b : ℚ × ℚ) => by
    show ((0 : ℚ), ((a + b : ℚ × ℚ)).1) = (((0 : ℚ), a.1) + ((0 : ℚ), b.1) : ℚ × ℚ)
    ext <;> simp
  map_smul := fun r (a : ℚ × ℚ) => by
    show ((0 : ℚ), ((r • a : ℚ × ℚ)).1) = (r • ((0 : ℚ), a.1) : ℚ × ℚ)
    ext <;> simp

/-- Cartan operator -/
def opH : LinEnd V2 where
  fn := fun p : ℚ × ℚ => (p.1, -p.2)
  map_zero := by
    show (((0 : ℚ × ℚ)).1, -((0 : ℚ × ℚ)).2) = (0 : ℚ × ℚ)
    ext <;> simp
  map_add := fun (a b : ℚ × ℚ) => by
    show (((a + b : ℚ × ℚ)).1, -((a + b : ℚ × ℚ)).2) = ((a.1, -a.2) + (b.1, -b.2) : ℚ × ℚ)
    ext <;> simp; ring
  map_smul := fun r (a : ℚ × ℚ) => by
    show (((r • a : ℚ × ℚ)).1, -((r • a : ℚ × ℚ)).2) = (r • (a.1, -a.2) : ℚ × ℚ)
    ext <;> simp

/-- identity operator -/
def opI : LinEnd V2 where
  fn := fun p => p
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

theorem fixed_not_nilp (A : LinEnd V2) (v : V2.Carrier) (hv : v ≠ V2.zero) (hA : A.fn v = v) :
    ∀ n, iterEnd A n v ≠ V2.zero := by
  have : ∀ n, iterEnd A n v = v := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => show A.fn (iterEnd A n v) = v; rw [ih, hA]
  intro n
  rw [this n]
  exact hv

theorem sq_nilp (A : LinEnd V2) (hA : ∀ p, A.fn (A.fn p) = V2.zero) : IsLocNilp A :=
  fun v => ⟨2, hA v⟩

theorem part4 :
    (∃ (V : QVec) (e₀ f₀ h₀ e₁ f₁ h₁ T : LinEnd V) (eReal : Int → LinEnd V),
      IsSl2Triple e₀ f₀ h₀ ∧ IsSl2Triple e₁ f₁ h₁ ∧
      (∀ v, (commEnd h₁ e₀).fn v = (smulEnd (-2) e₀).fn v) ∧
      (∀ v, (commEnd h₀ e₁).fn v = (smulEnd (-2) e₁).fn v) ∧
      (∀ v, (commEnd e₁ f₀).fn v = V.zero) ∧
      (∀ v, (commEnd e₀ f₁).fn v = V.zero) ∧
      (∀ v, e₀.fn v = (compEnd T f₁).fn v) ∧
      (∀ v, (compEnd T f₀).fn v = e₁.fn v) ∧
      (∀ v, (commEnd T e₁).fn v = V.zero) ∧
      (∀ v, (eReal 0).fn v = e₁.fn v) ∧
      (∀ n v, (eReal (n + 1)).fn v = (compEnd T (eReal n)).fn v) ∧
      IsLocNilp e₀ ∧ IsLocNilp f₀ ∧ IsLocNilp e₁ ∧ IsLocNilp f₁ ∧
      ¬IsLocNilp h₀ ∧ ¬IsLocNilp h₁ ∧
      (∀ n : Int, IsLocNilp (eReal n) ∧ ∃ v, (eReal n).fn v ≠ V.zero) ∧
      (∃ v : V.Carrier, v ≠ V.zero ∧ ∀ n : Nat, iterEnd T n v ≠ V.zero)) := by
  refine ⟨V2, opF, opE, negEnd opH, opE, opF, opH, opI, fun _ => opE, ?_⟩
  have hE : ∀ p, opE.fn (opE.fn p) = V2.zero := fun p => rfl
  have hF : ∀ p, opF.fn (opF.fn p) = V2.zero := fun p => rfl
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sq_nilp _ hF,
    sq_nilp _ hE, sq_nilp _ hE, sq_nilp _ hF, ?_, ?_, ?_, ?_⟩
  all_goals try (intro p; obtain ⟨a, b⟩ := p; apply Prod.ext <;>
    simp [commEnd, addEnd, negEnd, compEnd, smulEnd, opE, opF, opH, opI, V2] <;> ring)
  · intro n v; rfl
  · intro H
    obtain ⟨n, hn⟩ := H ((0, 1) : ℚ × ℚ)
    exact fixed_not_nilp _ ((0, 1) : ℚ × ℚ) (by
      intro h; have := congrArg Prod.snd h; simp [V2] at this)
      (by apply Prod.ext <;> simp [negEnd, opH, V2]) n hn
  · intro H
    obtain ⟨n, hn⟩ := H ((1, 0) : ℚ × ℚ)
    exact fixed_not_nilp _ ((1, 0) : ℚ × ℚ) (by
      intro h; have := congrArg Prod.fst h; simp [V2] at this)
      (by apply Prod.ext <;> simp [opH]) n hn
  · intro n
    refine ⟨sq_nilp _ hE, ((0, 1) : ℚ × ℚ), ?_⟩
    intro h; have := congrArg Prod.fst h; simp [opE, V2] at this
  · refine ⟨((1, 0) : ℚ × ℚ), ?_, fixed_not_nilp _ _ ?_ rfl⟩
    all_goals (intro h; have := congrArg Prod.fst h; simp [V2] at this)

end X211W4F

theorem OMA.solution : type_of% @OMA.S_mo_333571.main :=
  ⟨X211W4F.part1, X211W4F.part2, X211W4F.part3, X211W4F.part4⟩
