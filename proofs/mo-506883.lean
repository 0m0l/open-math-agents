import OMAStatements.S_mo_506883

open OMA.S_mo_506883

namespace OMA.P_mo_506883

section BasicOctonion

variable {K : Type*} [CommRing K]

/-- Polarized bilinear form associated to `octNorm`. -/
def octBilin (x y : SplitOctonion K) : K :=
  octNorm (x + y) - octNorm x - octNorm y

lemma octBilin_eq (x y : SplitOctonion K) :
    octBilin x y = x.1 * y.2.1 + x.2.1 * y.1 - dot3 x.2.2.1 y.2.2.2 - dot3 x.2.2.2 y.2.2.1 := by
  simp only [octBilin, octNorm, dot3, Prod.fst_add, Prod.snd_add, Pi.add_apply]
  ring

lemma octBilin_symm (x y : SplitOctonion K) : octBilin x y = octBilin y x := by
  simp only [octBilin_eq, dot3]
  ring

lemma octBilin_add_left (x y z : SplitOctonion K) :
    octBilin (x + y) z = octBilin x z + octBilin y z := by
  simp only [octBilin_eq, dot3, Prod.fst_add, Prod.snd_add, Pi.add_apply]
  ring

lemma octBilin_smul_left (c : K) (x y : SplitOctonion K) :
    octBilin (c • x) y = c * octBilin x y := by
  simp only [octBilin_eq, dot3, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  ring

lemma octBilin_sub_left (x y z : SplitOctonion K) :
    octBilin (x - y) z = octBilin x z - octBilin y z := by
  simp only [octBilin_eq, dot3, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]
  ring

lemma octBilin_map_of_norm {t : SplitOctonion K ≃ₗ[K] SplitOctonion K}
    (ht : ∀ x, octNorm (t x) = octNorm x) (x y : SplitOctonion K) :
    octBilin (t x) (t y) = octBilin x y := by
  unfold octBilin
  rw [← map_add, ht, ht, ht]

lemma octMul_add_left (x y z : SplitOctonion K) :
    octMul (x + y) z = octMul x z + octMul y z := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp only [octMul, dot3, Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
  · simp only [octMul, dot3, Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
  · funext i; fin_cases i <;>
      simp only [octMul, cross3, Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> ring
  · funext i; fin_cases i <;>
      simp only [octMul, cross3, Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> ring

lemma octMul_add_right (x y z : SplitOctonion K) :
    octMul x (y + z) = octMul x y + octMul x z := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp only [octMul, dot3, Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
  · simp only [octMul, dot3, Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
  · funext i; fin_cases i <;>
      simp only [octMul, cross3, Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> ring
  · funext i; fin_cases i <;>
      simp only [octMul, cross3, Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> ring

lemma octConj_zero : octConj (0 : SplitOctonion K) = 0 := by
  simp [octConj]

lemma octConj_conj (x : SplitOctonion K) : octConj (octConj x) = x := by
  simp [octConj]

/-- Basis element `e_{u₀}` of `SplitOctonion K`. -/
def e1 : SplitOctonion K :=
  (0, 0, fun i => if i = 0 then 1 else 0, fun _ => 0)

/-- Basis element `e_{v₁}` of `SplitOctonion K`. -/
def e2 : SplitOctonion K :=
  (0, 0, fun _ => 0, fun i => if i = 1 then 1 else 0)

lemma octBilin_e1 (w : SplitOctonion K) : octBilin w e1 = -w.2.2.2 0 := by
  simp [octBilin_eq, e1, dot3]

lemma octBilin_e2 (w : SplitOctonion K) : octBilin w e2 = -w.2.2.1 1 := by
  simp [octBilin_eq, e2, dot3]

lemma octMul_e1_e1 : octMul (e1 : SplitOctonion K) e1 = 0 := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp [octMul, e1, dot3]
  · simp [octMul, e1, dot3]
  · funext i; fin_cases i <;> simp [octMul, e1, cross3]
  · funext i; fin_cases i <;> simp [octMul, e1, cross3]

/-- The Siegel nilpotent operator `N₁(w) = B(w, e₁) • e₂ - B(w, e₂) • e₁`. -/
def N1 : Module.End K (SplitOctonion K) where
  toFun w := (0, 0, fun i => if i = 0 then w.2.2.1 1 else 0,
    fun i => if i = 1 then -w.2.2.2 0 else 0)
  map_add' x y := by
    refine Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext ?_ ?_))
    · funext i; fin_cases i <;> simp
    · funext i; fin_cases i <;> simp; ring
  map_smul' c x := by
    refine Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext ?_ ?_))
    · funext i; fin_cases i <;> simp
    · funext i; fin_cases i <;> simp

lemma N1_eq_siegel (w : SplitOctonion K) :
    N1 w = octBilin w e1 • e2 - octBilin w e2 • e1 := by
  rw [octBilin_e1, octBilin_e2]
  refine Prod.ext (by simp [N1, e1, e2]) (Prod.ext (by simp [N1, e1, e2]) (Prod.ext ?_ ?_))
  · funext i; fin_cases i <;> simp [N1, e1, e2]
  · funext i; fin_cases i <;> simp [N1, e1, e2]

lemma N1_apply_N1 (w : SplitOctonion K) : N1 (N1 w) = 0 := by
  refine Prod.ext (by simp [N1]) (Prod.ext (by simp [N1]) (Prod.ext ?_ ?_))
  · funext i; fin_cases i <;> simp [N1]
  · funext i; fin_cases i <;> simp [N1]

lemma N1_mul_N1_end : (N1 : Module.End K (SplitOctonion K)) * N1 = 0 :=
  LinearMap.ext fun w => N1_apply_N1 w

lemma octMul_N1_N1 (x y : SplitOctonion K) : octMul (N1 x) (N1 y) = 0 := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp [octMul, N1, dot3]
  · simp [octMul, N1, dot3]
  · funext i; fin_cases i <;> simp [octMul, N1, cross3]
  · funext i; fin_cases i <;> simp [octMul, N1, cross3]

/-- The long root element `a = I + N₁` as a `K`-linear equivalence of `SplitOctonion K`. -/
def aEquiv : SplitOctonion K ≃ₗ[K] SplitOctonion K :=
  LinearEquiv.ofLinearMap (LinearMap.id + N1) (LinearMap.id - N1)
    (LinearMap.ext fun w => by simp [N1_apply_N1])
    (LinearMap.ext fun w => by simp [N1_apply_N1])

lemma aEquiv_apply (w : SplitOctonion K) : aEquiv w = w + N1 w := rfl

lemma aEquiv_norm (w : SplitOctonion K) : octNorm (aEquiv w) = octNorm w := by
  simp only [aEquiv_apply, N1, octNorm, dot3, Prod.fst_add, Prod.snd_add, Pi.add_apply,
    LinearMap.coe_mk, AddHom.coe_mk, ite_true, Fin.reduceEq, ite_false]
  ring

lemma aEquiv_mul (x y : SplitOctonion K) :
    octMul (aEquiv x) (aEquiv y) = aEquiv (octMul x y) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp only [aEquiv_apply, N1, octMul, dot3, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      LinearMap.coe_mk, AddHom.coe_mk, ite_true, Fin.reduceEq, ite_false]
    ring
  · simp only [aEquiv_apply, N1, octMul, dot3, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      LinearMap.coe_mk, AddHom.coe_mk, ite_true, Fin.reduceEq, ite_false]
    ring
  · funext i; fin_cases i <;>
      simp [aEquiv_apply, N1, octMul, cross3] <;> ring
  · funext i; fin_cases i <;>
      simp [aEquiv_apply, N1, octMul, cross3] <;> ring

lemma aEquiv_conj (x : SplitOctonion K) :
    octConj (aEquiv x) = aEquiv (octConj x) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp [aEquiv_apply, N1, octConj]
  · simp [aEquiv_apply, N1, octConj]
  · funext i; fin_cases i <;>
      simp [aEquiv_apply, N1, octConj] <;> ring
  · funext i; fin_cases i <;>
      simp [aEquiv_apply, N1, octConj] <;> ring

end BasicOctonion

section FrobeniusHelpers

variable {K : Type*} [Field K] {p k : ℕ} [Fact p.Prime] [CharP K p]

lemma neg_pow_char_pow (c : K) (m : ℕ) : (-c) ^ (p ^ m) = -(c ^ (p ^ m)) := by
  have h0 : (-c + c) ^ (p ^ m) = (-c) ^ (p ^ m) + c ^ (p ^ m) := add_pow_char_pow (-c) c p m
  rw [neg_add_cancel, zero_pow (pow_ne_zero m (Fact.out : p.Prime).ne_zero)] at h0
  exact eq_neg_of_add_eq_zero_left h0.symm

lemma octFrob_add (m : ℕ) (x y : SplitOctonion K) :
    octFrob (p ^ m) (x + y) = octFrob (p ^ m) x + octFrob (p ^ m) y := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · exact add_pow_char_pow x.1 y.1 p m
  · exact add_pow_char_pow x.2.1 y.2.1 p m
  · funext i; exact add_pow_char_pow (x.2.2.1 i) (y.2.2.1 i) p m
  · funext i; exact add_pow_char_pow (x.2.2.2 i) (y.2.2.2 i) p m

lemma octFrob_zero (m : ℕ) : octFrob (p ^ m) (0 : SplitOctonion K) = 0 := by
  have hp : p ^ m ≠ 0 := pow_ne_zero m (Fact.out : p.Prime).ne_zero
  refine Prod.ext (zero_pow hp) (Prod.ext (zero_pow hp) (Prod.ext ?_ ?_))
  · funext _; exact zero_pow hp
  · funext _; exact zero_pow hp

lemma octFrob_e1 (m : ℕ) : octFrob (p ^ m) (e1 : SplitOctonion K) = e1 := by
  have hp : p ^ m ≠ 0 := pow_ne_zero m (Fact.out : p.Prime).ne_zero
  refine Prod.ext (zero_pow hp) (Prod.ext (zero_pow hp) (Prod.ext ?_ ?_))
  · funext i; fin_cases i <;> simp [octFrob, e1, zero_pow hp]
  · funext _; exact zero_pow hp

lemma octFrob_N1 (m : ℕ) (x : SplitOctonion K) :
    octFrob (p ^ m) (N1 x) = N1 (octFrob (p ^ m) x) := by
  have hp : p ^ m ≠ 0 := pow_ne_zero m (Fact.out : p.Prime).ne_zero
  refine Prod.ext (zero_pow hp) (Prod.ext (zero_pow hp) (Prod.ext ?_ ?_))
  · funext i; fin_cases i <;> simp [octFrob, N1, zero_pow hp]
  · funext i; fin_cases i
    · simp [octFrob, N1, zero_pow hp]
    · simp only [octFrob, N1, LinearMap.coe_mk, AddHom.coe_mk, Fin.isValue, ite_true]
      exact neg_pow_char_pow (x.2.2.2 0) m
    · simp [octFrob, N1, zero_pow hp]

lemma octFrob_aEquiv (m : ℕ) (x : SplitOctonion K) :
    octFrob (p ^ m) (aEquiv x) = aEquiv (octFrob (p ^ m) x) := by
  rw [aEquiv_apply, aEquiv_apply, octFrob_add, octFrob_N1]

lemma octFrob_12 [Fintype K] {q : ℕ} (hK : Fintype.card K = q ^ 3) (x : SplitOctonion K) :
    octFrob q (octFrob (q ^ 2) x) = x := by
  have hpow : ∀ c : K, c ^ (q ^ 3) = c := fun c => by
    have h := FiniteField.pow_card c; rwa [hK] at h
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · change (x.1 ^ q ^ 2) ^ q = x.1; rw [← pow_mul, show q ^ 2 * q = q ^ 3 by ring, hpow]
  · change (x.2.1 ^ q ^ 2) ^ q = x.2.1; rw [← pow_mul, show q ^ 2 * q = q ^ 3 by ring, hpow]
  · funext i; change ((x.2.2.1 i) ^ q ^ 2) ^ q = x.2.2.1 i
    rw [← pow_mul, show q ^ 2 * q = q ^ 3 by ring, hpow]
  · funext i; change ((x.2.2.2 i) ^ q ^ 2) ^ q = x.2.2.2 i
    rw [← pow_mul, show q ^ 2 * q = q ^ 3 by ring, hpow]

lemma octFrob_21 [Fintype K] {q : ℕ} (hK : Fintype.card K = q ^ 3) (x : SplitOctonion K) :
    octFrob (q ^ 2) (octFrob q x) = x := by
  have hpow : ∀ c : K, c ^ (q ^ 3) = c := fun c => by
    have h := FiniteField.pow_card c; rwa [hK] at h
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · change (x.1 ^ q) ^ q ^ 2 = x.1; rw [← pow_mul, show q * q ^ 2 = q ^ 3 by ring, hpow]
  · change (x.2.1 ^ q) ^ q ^ 2 = x.2.1; rw [← pow_mul, show q * q ^ 2 = q ^ 3 by ring, hpow]
  · funext i; change ((x.2.2.1 i) ^ q) ^ q ^ 2 = x.2.2.1 i
    rw [← pow_mul, show q * q ^ 2 = q ^ 3 by ring, hpow]
  · funext i; change ((x.2.2.2 i) ^ q) ^ q ^ 2 = x.2.2.2 i
    rw [← pow_mul, show q * q ^ 2 = q ^ 3 by ring, hpow]

lemma frobConj_aEquiv [Fintype K] (hK : Fintype.card K = (p ^ k) ^ 3) (x : SplitOctonion K) :
    frobConj (p ^ k) (aEquiv : SplitOctonion K ≃ₗ[K] SplitOctonion K) x = aEquiv x := by
  unfold frobConj
  rw [octFrob_aEquiv, octFrob_12 hK]

lemma frobConj2_aEquiv [Fintype K] (hK : Fintype.card K = (p ^ k) ^ 3) (x : SplitOctonion K) :
    frobConj2 (p ^ k) (aEquiv : SplitOctonion K ≃ₗ[K] SplitOctonion K) x = aEquiv x := by
  unfold frobConj2
  have hpow : (p ^ k) ^ 2 = p ^ (2 * k) := by rw [← pow_mul, mul_comm]
  rw [hpow, octFrob_aEquiv, ← hpow, octFrob_21 hK]

lemma aEquiv_mem_triality [Fintype K] (hK : Fintype.card K = (p ^ k) ^ 3) :
    (aEquiv : SplitOctonion K ≃ₗ[K] SplitOctonion K) ∈ TrialityGroup K (p ^ k) hK := by
  refine ⟨aEquiv_norm, fun x y => ?_⟩
  rw [frobConj_aEquiv hK, frobConj2_aEquiv hK, aEquiv_mul, aEquiv_conj, octConj_conj]

/-- The long root element `a ∈ ³D₄(q)`. -/
def aElem [Fintype K] (hK : Fintype.card K = (p ^ k) ^ 3) : TrialityGroup K (p ^ k) hK :=
  ⟨aEquiv, aEquiv_mem_triality hK⟩

lemma aElem_ne_one [Fintype K] (hK : Fintype.card K = (p ^ k) ^ 3) :
    aElem hK ≠ 1 := by
  intro h
  have h1 := congrArg (fun (g : TrialityGroup K (p ^ k) hK) =>
    g.1 (0, 0, fun i => if i = 1 then (1 : K) else 0, fun _ => 0)) h
  have h2 := congrArg (fun x : SplitOctonion K => x.2.2.1 0) h1
  simp [aElem, aEquiv_apply, N1] at h2

end FrobeniusHelpers

section SeitzAlgebra

variable {K : Type*} [Field K] [Fintype K] {p k : ℕ} [Fact p.Prime] [CharP K p]

/-- Endomorphism `N₂ = x ∘ N₁ ∘ x⁻¹` for `x ∈ ³D₄(q)`. -/
def N2 {hK : Fintype.card K = (p ^ k) ^ 3} (x : TrialityGroup K (p ^ k) hK) :
    Module.End K (SplitOctonion K) :=
  x.1.toLinearMap ∘ₗ N1 ∘ₗ x.1.symm.toLinearMap

lemma N2_eq_siegel {hK : Fintype.card K = (p ^ k) ^ 3} (x : TrialityGroup K (p ^ k) hK)
    (w : SplitOctonion K) :
    N2 x w = octBilin w (x.1 e1) • x.1 e2 - octBilin w (x.1 e2) • x.1 e1 := by
  simp only [N2, LinearMap.comp_apply, LinearEquiv.coe_coe, N1_eq_siegel, map_sub, map_smul]
  have h1 : octBilin (x.1.symm w) e1 = octBilin w (x.1 e1) := by
    rw [← octBilin_map_of_norm x.2.1 (x.1.symm w) e1, x.1.apply_symm_apply]
  have h2 : octBilin (x.1.symm w) e2 = octBilin w (x.1 e2) := by
    rw [← octBilin_map_of_norm x.2.1 (x.1.symm w) e2, x.1.apply_symm_apply]
  rw [h1, h2]

lemma conj_aElem_toEnd {hK : Fintype.card K = (p ^ k) ^ 3} (x : TrialityGroup K (p ^ k) hK) :
    ((x * aElem hK * x⁻¹).1 : Module.End K (SplitOctonion K)) = 1 + N2 x :=
  LinearMap.ext fun w => by
    change x.1 (aEquiv (x.1.symm w)) = w + x.1 (N1 (x.1.symm w))
    rw [aEquiv_apply, map_add, x.1.apply_symm_apply]

lemma N2_mul_N2 {hK : Fintype.card K = (p ^ k) ^ 3} (x : TrialityGroup K (p ^ k) hK) :
    N2 x * N2 x = 0 :=
  LinearMap.ext fun w => by
    change x.1 (N1 (x.1.symm (x.1 (N1 (x.1.symm w))))) = 0
    rw [x.1.symm_apply_apply, N1_apply_N1, map_zero]

/-- Determinant `μ = det(B(eᵢ, x(eⱼ)))` controlling the subgroup `⟨a, x a x⁻¹⟩`. -/
def mu {hK : Fintype.card K = (p ^ k) ^ 3} (x : TrialityGroup K (p ^ k) hK) : K :=
  octBilin e1 (x.1 e1) * octBilin e2 (x.1 e2) - octBilin e1 (x.1 e2) * octBilin e2 (x.1 e1)

lemma N1_N2_e1 {hK : Fintype.card K = (p ^ k) ^ 3} (x : TrialityGroup K (p ^ k) hK) :
    N1 (N2 x e1) = -mu x • e1 := by
  rw [N2_eq_siegel, N1_eq_siegel]
  simp only [octBilin_sub_left, octBilin_smul_left, smul_sub, sub_smul, smul_smul, mu]
  rw [octBilin_symm (x.1 e2) e1, octBilin_symm (x.1 e1) e1,
      octBilin_symm (x.1 e2) e2, octBilin_symm (x.1 e1) e2]
  module

lemma N1_N2_e2 {hK : Fintype.card K = (p ^ k) ^ 3} (x : TrialityGroup K (p ^ k) hK) :
    N1 (N2 x e2) = -mu x • e2 := by
  rw [N2_eq_siegel, N1_eq_siegel]
  simp only [octBilin_sub_left, octBilin_smul_left, smul_sub, sub_smul, smul_smul, mu]
  rw [octBilin_symm (x.1 e2) e1, octBilin_symm (x.1 e1) e1,
      octBilin_symm (x.1 e2) e2, octBilin_symm (x.1 e1) e2]
  module

lemma N1_mul_N2_mul_N1 {hK : Fintype.card K = (p ^ k) ^ 3} (x : TrialityGroup K (p ^ k) hK) :
    N1 * N2 x * N1 = (-mu x) • N1 :=
  LinearMap.ext fun w => by
    change N1 (N2 x (N1 w)) = (-mu x) • N1 w
    rw [N1_eq_siegel w, map_sub, map_smul, map_smul, map_sub, map_smul, map_smul,
        N1_N2_e1, N1_N2_e2]
    module

lemma N2_N1_f1 {hK : Fintype.card K = (p ^ k) ^ 3} (x : TrialityGroup K (p ^ k) hK) :
    N2 x (N1 (x.1 e1)) = -mu x • x.1 e1 := by
  rw [N1_eq_siegel, N2_eq_siegel]
  simp only [octBilin_sub_left, octBilin_smul_left, smul_sub, sub_smul, smul_smul, mu]
  rw [octBilin_symm (x.1 e1) e1, octBilin_symm (x.1 e1) e2]
  module

lemma N2_N1_f2 {hK : Fintype.card K = (p ^ k) ^ 3} (x : TrialityGroup K (p ^ k) hK) :
    N2 x (N1 (x.1 e2)) = -mu x • x.1 e2 := by
  rw [N1_eq_siegel, N2_eq_siegel]
  simp only [octBilin_sub_left, octBilin_smul_left, smul_sub, sub_smul, smul_smul, mu]
  rw [octBilin_symm (x.1 e2) e1, octBilin_symm (x.1 e2) e2]
  module

lemma N2_mul_N1_mul_N2 {hK : Fintype.card K = (p ^ k) ^ 3} (x : TrialityGroup K (p ^ k) hK) :
    N2 x * N1 * N2 x = (-mu x) • N2 x :=
  LinearMap.ext fun w => by
    change N2 x (N1 (N2 x w)) = (-mu x) • N2 x w
    rw [N2_eq_siegel x w, map_sub, map_smul, map_smul, map_sub, map_smul, map_smul,
        N2_N1_f1, N2_N1_f2]
    module

/-- Key triality lemma: `μ(x) ∈ 𝔽_q`, proved directly from the twisted triality identity
evaluated at `(e₁, e₁)`. -/
lemma mu_mem_fixedSubfield {hK : Fintype.card K = (p ^ k) ^ 3}
    (x : TrialityGroup K (p ^ k) hK) :
    mu x ∈ fixedSubfield K p k := by
  set q := p ^ k
  set b : TrialityGroup K q hK := x * aElem hK * x⁻¹
  have hb_apply : ∀ w, b.1 w = w + N2 x w := fun w =>
    congrArg (fun f : Module.End K (SplitOctonion K) => f w) (conj_aElem_toEnd x)
  have hfc_b : ∀ w, frobConj q b.1 w = w + octFrob q (N2 x (octFrob (q ^ 2) w)) := fun w => by
    unfold frobConj
    rw [hb_apply, octFrob_add, octFrob_12 hK]
  have hq2 : q ^ 2 = p ^ (2 * k) := by rw [← pow_mul, mul_comm]
  have hN2_prod : ∀ r s : SplitOctonion K,
      octMul (N2 x r) (octFrob q (N2 x (octFrob (q ^ 2) s))) = 0 := fun r s => by
    have h1 : N2 x r = x.1 (N1 (x.1.symm r)) := rfl
    have h2 : octFrob q (N2 x (octFrob (q ^ 2) s)) =
        frobConj q x.1 (N1 (octFrob q (x.1.symm (octFrob (q ^ 2) s)))) := by
      unfold frobConj N2
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [hq2, octFrob_N1 (2 * k), ← hq2, octFrob_21 hK]
    rw [h1, h2, x.2.2, octMul_N1_N1, octConj_zero]
    unfold frobConj2
    rw [octFrob_zero, map_zero, hq2, octFrob_zero, octConj_zero]
  have htri := b.2.2 e1 e1
  rw [octMul_e1_e1, octConj_zero] at htri
  have hrhs0 : octConj (frobConj2 q b.1 0) = 0 := by
    unfold frobConj2
    rw [octFrob_zero, map_zero, hq2, octFrob_zero, octConj_zero]
  rw [hrhs0, hb_apply e1, hfc_b e1, octMul_add_left, octMul_add_right, octMul_add_right,
      octMul_e1_e1, hN2_prod, zero_add, add_zero] at htri
  have hfe1 : octFrob (q ^ 2) (e1 : SplitOctonion K) = e1 := by
    rw [hq2]; exact octFrob_e1 (2 * k)
  rw [hfe1] at htri
  have hcoord := congrArg (fun w : SplitOctonion K => w.2.2.2 2) htri
  have hlhs : ∀ w : SplitOctonion K, (octMul w e1).2.2.2 2 = -w.2.2.1 1 := fun w => by
    simp [octMul, e1, cross3]
  have hrhs : ∀ w : SplitOctonion K, (octMul e1 w).2.2.2 2 = w.2.2.1 1 := fun w => by
    simp [octMul, e1, cross3]
  simp only [Prod.snd_add, Pi.add_apply, hlhs, hrhs, Prod.snd_zero, Pi.zero_apply] at hcoord
  have hfix : ((N2 x e1).2.2.1 1) ^ q = (N2 x e1).2.2.1 1 := by
    change (octFrob q (N2 x e1)).2.2.1 1 = (N2 x e1).2.2.1 1
    exact eq_of_sub_eq_zero (by rw [sub_eq_neg_add, add_comm]; exact hcoord)
  have hu1 : (N2 x e1).2.2.1 1 = -mu x := by
    have h := octBilin_e2 (N2 x e1)
    have h' : octBilin (N2 x e1) e2 = mu x := by
      rw [N2_eq_siegel, octBilin_sub_left, octBilin_smul_left, octBilin_smul_left,
          octBilin_symm (x.1 e2) e2, octBilin_symm (x.1 e1) e2]
      rfl
    rw [h'] at h
    exact neg_eq_iff_eq_neg.mp h.symm
  rw [hu1, neg_pow_char_pow] at hfix
  exact neg_inj.mp hfix

end SeitzAlgebra

section AbstractAlgebraHelpers

/-! Abstract ring-level helpers so `simp` / `module` never unfold `SplitOctonion K`. -/

lemma nilpotent_span_prod {K E : Type*} [Field K] [Ring E] [Algebra K E]
    {n1 n2 : E} (hn11 : n1 * n1 = 0) (hn22 : n2 * n2 = 0)
    (hn121 : n1 * n2 * n1 = 0) (hn212 : n2 * n1 * n2 = 0)
    (c₁ c₂ c₃ c₄ d₁ d₂ d₃ d₄ : K) :
    (c₁ • n1 + c₂ • n2 + c₃ • (n1 * n2) + c₄ • (n2 * n1)) *
    (d₁ • n1 + d₂ • n2 + d₃ • (n1 * n2) + d₄ • (n2 * n1)) =
    (c₁ * d₂) • (n1 * n2) + (c₂ * d₁) • (n2 * n1) := by
  have h1212 : (n1 * n2) * (n1 * n2) = 0 := by
    calc (n1 * n2) * (n1 * n2) = (n1 * n2 * n1) * n2 := by rw [← mul_assoc]
      _ = 0 := by rw [hn121, zero_mul]
  have h2121 : (n2 * n1) * (n2 * n1) = 0 := by
    calc (n2 * n1) * (n2 * n1) = (n2 * n1 * n2) * n1 := by rw [← mul_assoc]
      _ = 0 := by rw [hn212, zero_mul]
  have h1221 : (n1 * n2) * (n2 * n1) = 0 := by
    calc (n1 * n2) * (n2 * n1) = n1 * (n2 * n2) * n1 := by rw [mul_assoc, ← mul_assoc n2 n2 n1, ← mul_assoc]
      _ = 0 := by rw [hn22, mul_zero, zero_mul]
  have h2112 : (n2 * n1) * (n1 * n2) = 0 := by
    calc (n2 * n1) * (n1 * n2) = n2 * (n1 * n1) * n2 := by rw [mul_assoc, ← mul_assoc n1 n1 n2, ← mul_assoc]
      _ = 0 := by rw [hn11, mul_zero, zero_mul]
  have h1_12 : n1 * (n1 * n2) = 0 := by rw [← mul_assoc, hn11, zero_mul]
  have h1_21 : n1 * (n2 * n1) = 0 := by rw [← mul_assoc, hn121]
  have h2_12 : n2 * (n1 * n2) = 0 := by rw [← mul_assoc, hn212]
  have h2_21 : n2 * (n2 * n1) = 0 := by rw [← mul_assoc, hn22, zero_mul]
  have h12_2 : (n1 * n2) * n2 = 0 := by rw [mul_assoc, hn22, mul_zero]
  have h21_1 : (n2 * n1) * n1 = 0 := by rw [mul_assoc, hn11, mul_zero]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
    hn11, hn22, h1212, h2121, h1221, h2112, h1_12, h1_21, h2_12, h2_21,
    hn121, h12_2, h21_1, hn212, smul_zero, add_zero, zero_add]
  module

lemma nilpotent_span_cube {K E : Type*} [Field K] [Ring E] [Algebra K E]
    {n1 n2 : E} (hn11 : n1 * n1 = 0) (hn22 : n2 * n2 = 0)
    (hn121 : n1 * n2 * n1 = 0) (hn212 : n2 * n1 * n2 = 0)
    (c₁ c₂ c₃ c₄ : K) :
    (c₁ • n1 + c₂ • n2 + c₃ • (n1 * n2) + c₄ • (n2 * n1)) ^ 3 = 0 := by
  set R := c₁ • n1 + c₂ • n2 + c₃ • (n1 * n2) + c₄ • (n2 * n1)
  have hR2 : R * R = (0 : K) • n1 + (0 : K) • n2 + (c₁ * c₂) • (n1 * n2) + (c₂ * c₁) • (n2 * n1) := by
    rw [nilpotent_span_prod hn11 hn22 hn121 hn212]; simp
  calc R ^ 3 = R * (R * R) := by rw [pow_succ, pow_two, mul_assoc]
    _ = R * ((0 : K) • n1 + (0 : K) • n2 + (c₁ * c₂) • (n1 * n2) + (c₂ * c₁) • (n2 * n1)) := by
        rw [hR2]
    _ = (c₁ * (0 : K)) • (n1 * n2) + (c₂ * (0 : K)) • (n2 * n1) :=
        nilpotent_span_prod hn11 hn22 hn121 hn212 c₁ c₂ c₃ c₄ 0 0 (c₁ * c₂) (c₂ * c₁)
    _ = 0 := by simp

/-- Abstract `M₂(Fq) →* E` embedding when `n1 * n2 * n1 = (-μ) • n1` and `n2 * n1 * n2 = (-μ) • n2`
with `μ ≠ 0`. -/
lemma sl2_monoidHom_of_siegel {K E : Type*} [Field K] [Ring E] [Algebra K E]
    (Fq : Subfield K) {n1 n2 : E} {μ : K} (hμ : μ ≠ 0)
    (hn11 : n1 * n1 = 0) (hn22 : n2 * n2 = 0)
    (hn121 : n1 * n2 * n1 = (-μ) • n1) (hn212 : n2 * n1 * n2 = (-μ) • n2)
    (hP1_ne : (-μ⁻¹) • (n1 * n2) ≠ 0) (hP2_ne : (-μ⁻¹) • (n2 * n1) ≠ 0)
    (hn1_ne : n1 ≠ 0) (hμ_mem : μ ∈ Fq) :
    ∃ Ψ : Matrix.SpecialLinearGroup (Fin 2) Fq →* E,
      Function.Injective Ψ ∧
      (∃ Ma : Matrix.SpecialLinearGroup (Fin 2) Fq, Ψ Ma = 1 + n1) ∧
      (∃ Mb : Matrix.SpecialLinearGroup (Fin 2) Fq, Ψ Mb = 1 + n2) := by
  let P1 : E := (-μ⁻¹) • (n1 * n2)
  let P2 : E := (-μ⁻¹) • (n2 * n1)
  let P0 : E := 1 - P1 - P2
  let E12 : E := n1
  let E21 : E := (-μ⁻¹) • n2
  have hinv : (-μ⁻¹) * (-μ) = 1 := by field_simp [hμ]
  have hP1P1 : P1 * P1 = P1 := by
    simp only [P1, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [show (n1 * n2) * (n1 * n2) = (n1 * n2 * n1) * n2 by simp [mul_assoc],
        hn121, smul_mul_assoc, smul_smul]
    congr 1; field_simp [hμ]
  have hP2P2 : P2 * P2 = P2 := by
    simp only [P2, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [show (n2 * n1) * (n2 * n1) = (n2 * n1 * n2) * n1 by simp [mul_assoc],
        hn212, smul_mul_assoc, smul_smul]
    congr 1; field_simp [hμ]
  have hP1P2 : P1 * P2 = 0 := by
    simp only [P1, P2, smul_mul_assoc, mul_smul_comm]
    rw [show (n1 * n2) * (n2 * n1) = n1 * (n2 * n2) * n1 by simp [mul_assoc],
        hn22, mul_zero, zero_mul, smul_zero, smul_zero]
  have hP2P1 : P2 * P1 = 0 := by
    simp only [P1, P2, smul_mul_assoc, mul_smul_comm]
    rw [show (n2 * n1) * (n1 * n2) = n2 * (n1 * n1) * n2 by simp [mul_assoc],
        hn11, mul_zero, zero_mul, smul_zero, smul_zero]
  have hP1E12 : P1 * E12 = E12 := by
    simp only [P1, E12, smul_mul_assoc, hn121, smul_smul, hinv, one_smul]
  have hE12P1 : E12 * P1 = 0 := by
    simp only [P1, E12, mul_smul_comm, ← mul_assoc, hn11, zero_mul, smul_zero]
  have hE12P2 : E12 * P2 = E12 := by
    simp only [P2, E12, mul_smul_comm, ← mul_assoc, hn121, smul_smul, hinv, one_smul]
  have hP2E12 : P2 * E12 = 0 := by
    simp only [P2, E12, smul_mul_assoc, mul_assoc, hn11, mul_zero, smul_zero]
  have hP2E21 : P2 * E21 = E21 := by
    simp only [P2, E21, smul_mul_assoc, mul_smul_comm, hn212, smul_smul]
    congr 1; field_simp [hμ]
  have hE21P2 : E21 * P2 = 0 := by
    simp only [P2, E21, smul_mul_assoc, mul_smul_comm, ← mul_assoc, hn22, zero_mul, smul_zero]
  have hE21P1 : E21 * P1 = E21 := by
    simp only [P1, E21, smul_mul_assoc, mul_smul_comm, ← mul_assoc, hn212, smul_smul]
    congr 1; field_simp [hμ]
  have hP1E21 : P1 * E21 = 0 := by
    simp only [P1, E21, smul_mul_assoc, mul_smul_comm, mul_assoc, hn22, mul_zero, smul_zero]
  have hE12E12 : E12 * E12 = 0 := hn11
  have hE21E21 : E21 * E21 = 0 := by
    simp only [E21, smul_mul_assoc, mul_smul_comm, hn22, smul_zero]
  have hE12E21 : E12 * E21 = P1 := by simp only [E12, E21, P1, mul_smul_comm]
  have hE21E12 : E21 * E12 = P2 := by simp only [E12, E21, P2, smul_mul_assoc]
  have hP0P1 : P0 * P1 = 0 := by
    simp only [P0, sub_mul, one_mul, hP1P1, hP2P1, sub_self, sub_zero]
  have hP1P0 : P1 * P0 = 0 := by
    simp only [P0, mul_sub, mul_one, hP1P1, hP1P2, sub_self, sub_zero]
  have hP0P2 : P0 * P2 = 0 := by
    simp only [P0, sub_mul, one_mul, hP1P2, hP2P2, sub_zero, sub_self]
  have hP2P0 : P2 * P0 = 0 := by
    simp only [P0, mul_sub, mul_one, hP2P1, hP2P2, sub_zero, sub_self]
  have hP0E12 : P0 * E12 = 0 := by
    simp only [P0, sub_mul, one_mul, hP1E12, hP2E12, sub_self, sub_zero]
  have hE12P0 : E12 * P0 = 0 := by
    simp only [P0, mul_sub, mul_one, hE12P1, hE12P2, sub_zero, sub_self]
  have hP0E21 : P0 * E21 = 0 := by
    simp only [P0, sub_mul, one_mul, hP1E21, hP2E21, sub_zero, sub_self]
  have hE21P0 : E21 * P0 = 0 := by
    simp only [P0, mul_sub, mul_one, hE21P1, hE21P2, sub_self, sub_zero]
  have hP0P0 : P0 * P0 = P0 := by
    conv_lhs => rw [show P0 = 1 - P1 - P2 from rfl]
    rw [sub_mul, sub_mul, one_mul, hP1P0, hP2P0, sub_zero, sub_zero]
  let ΨFun : Matrix (Fin 2) (Fin 2) Fq → E := fun M =>
    P0 + (M 0 0 : K) • P1 + (M 1 1 : K) • P2 + (M 0 1 : K) • E12 + (M 1 0 : K) • E21
  have hΨ_one : ΨFun 1 = 1 := by
    simp only [ΨFun, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), OneMemClass.coe_one, ZeroMemClass.coe_zero,
      one_smul, zero_smul, add_zero, P0]
    abel
  have hΨ_mul : ∀ M N : Matrix (Fin 2) (Fin 2) Fq, ΨFun (M * N) = ΨFun M * ΨFun N := by
    intro M N
    simp only [ΨFun, Matrix.mul_apply, Fin.sum_univ_two, Subfield.coe_add, Subfield.coe_mul]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
      hP0P0, hP0P1, hP1P0, hP0P2, hP2P0, hP0E12, hE12P0, hP0E21, hE21P0,
      hP1P1, hP2P2, hP1P2, hP2P1, hP1E12, hE12P1, hE12P2, hP2E12,
      hP2E21, hE21P2, hE21P1, hP1E21, hE12E12, hE21E21, hE12E21, hE21E12,
      smul_zero, add_zero, zero_add]
    module
  have hE21_ne : E21 ≠ 0 := by
    intro h0
    have h1 : E12 * E21 = 0 := by rw [h0, mul_zero]
    rw [hE12E21] at h1
    exact hP1_ne h1
  have hΨ_inj : Function.Injective ΨFun := by
    intro M N hMN
    have hdiff : ((M 0 0 : K) - (N 0 0 : K)) • P1 + ((M 1 1 : K) - (N 1 1 : K)) • P2 +
        ((M 0 1 : K) - (N 0 1 : K)) • E12 + ((M 1 0 : K) - (N 1 0 : K)) • E21 = 0 := by
      have hsub : ΨFun M - ΨFun N = 0 := sub_eq_zero.mpr hMN
      simp only [ΨFun] at hsub
      calc ((M 0 0 : K) - (N 0 0 : K)) • P1 + ((M 1 1 : K) - (N 1 1 : K)) • P2 +
            ((M 0 1 : K) - (N 0 1 : K)) • E12 + ((M 1 0 : K) - (N 1 0 : K)) • E21
          = (P0 + (M 0 0 : K) • P1 + (M 1 1 : K) • P2 + (M 0 1 : K) • E12 + (M 1 0 : K) • E21) -
            (P0 + (N 0 0 : K) • P1 + (N 1 1 : K) • P2 + (N 0 1 : K) • E12 + (N 1 0 : K) • E21) := by
              module
        _ = 0 := hsub
    have h00 : (M 0 0 : K) = (N 0 0 : K) := by
      have h1 := congrArg (fun f : E => P1 * f * P1) hdiff
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_zero, zero_mul,
        hP1P1, hP1P2, hP2P1, hP1E12, hE12P1, hP1E21, hE21P1, smul_zero, add_zero, zero_add] at h1
      exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hP1_ne)
    have h11 : (M 1 1 : K) = (N 1 1 : K) := by
      have h1 := congrArg (fun f : E => P2 * f * P2) hdiff
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_zero, zero_mul,
        hP2P2, hP1P2, hP2P1, hP2E12, hE12P2, hP2E21, hE21P2, smul_zero, add_zero, zero_add] at h1
      exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hP2_ne)
    have h01 : (M 0 1 : K) = (N 0 1 : K) := by
      have h1 := congrArg (fun f : E => P1 * f * P2) hdiff
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_zero, zero_mul,
        hP1P1, hP1P2, hP2P1, hP2P2, hP1E12, hE12P2, hP1E21, hE21P2, smul_zero, add_zero, zero_add] at h1
      exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hn1_ne)
    have h10 : (M 1 0 : K) = (N 1 0 : K) := by
      have h1 := congrArg (fun f : E => P2 * f * P1) hdiff
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_zero, zero_mul,
        hP1P1, hP1P2, hP2P1, hP2P2, hP2E12, hE12P1, hP2E21, hE21P1, smul_zero, add_zero, zero_add] at h1
      exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hE21_ne)
    ext i j
    fin_cases i <;> fin_cases j
    · exact h00
    · exact h01
    · exact h10
    · exact h11
  let Ψ : Matrix.SpecialLinearGroup (Fin 2) Fq →* E :=
    { toFun := fun M => ΨFun M.1
      map_one' := hΨ_one
      map_mul' := fun M N => hΨ_mul M.1 N.1 }
  refine ⟨Ψ, fun M N h => Subtype.ext (hΨ_inj h), ?_, ?_⟩
  · refine ⟨⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩, ?_⟩
    simp only [Ψ, MonoidHom.coe_mk, OneHom.coe_mk, ΨFun, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      OneMemClass.coe_one, ZeroMemClass.coe_zero, one_smul, zero_smul, add_zero, P0, E12]
    abel
  · let μFq : Fq := ⟨μ, hμ_mem⟩
    refine ⟨⟨!![1, 0; -μFq, 1], by simp [Matrix.det_fin_two]⟩, ?_⟩
    simp only [Ψ, MonoidHom.coe_mk, OneHom.coe_mk, ΨFun, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      OneMemClass.coe_one, ZeroMemClass.coe_zero, Subfield.coe_neg,
      one_smul, zero_smul, add_zero, P0, E21, μFq, smul_smul]
    have hsc : (-μ) * (-μ⁻¹) = 1 := by field_simp [hμ]
    rw [hsc, one_smul]
    abel

/-- Scalar triality identities for an opaque `q : ℕ` (keeps `q` from unfolding to `p ^ k`). -/
lemma torus_scalar_identities {K : Type*} [Field K] {q : ℕ} {c ci : K}
    (hcci : c * ci = 1) (hc_norm : c ^ (q ^ 2 + q + 1) = 1)
    (hc_q3 : c ^ (q ^ 3) = c) (hci_q3 : ci ^ (q ^ 3) = ci) :
    let da := c ^ (q ^ 2) * ci ^ q
    let db := c ^ q * ci ^ (q ^ 2)
    da * db = 1 ∧
    da * da ^ q = db ^ (q ^ 2) ∧
    db * db ^ q = da ^ (q ^ 2) ∧
    da * c ^ q = c ^ (q ^ 2) ∧
    c * db ^ q = c ^ (q ^ 2) ∧
    db * ci ^ q = ci ^ (q ^ 2) ∧
    ci * da ^ q = ci ^ (q ^ 2) ∧
    c * c ^ q = ci ^ (q ^ 2) ∧
    ci * ci ^ q = c ^ (q ^ 2) ∧
    c * ci ^ q = db ^ (q ^ 2) ∧
    ci * c ^ q = da ^ (q ^ 2) := by
  intro da db
  have hci_norm : ci ^ (q ^ 2 + q + 1) = 1 := by
    have h : (c * ci) ^ (q ^ 2 + q + 1) = 1 := by rw [hcci, one_pow]
    rw [mul_pow, hc_norm, one_mul] at h
    exact h
  have hcq2 : c ^ (q ^ 2) * (c * c ^ q) = 1 := by
    calc c ^ (q ^ 2) * (c * c ^ q) = c ^ (q ^ 2 + q + 1) := by rw [pow_add, pow_add, pow_one]; ring
      _ = 1 := hc_norm
  have hciq2 : ci ^ (q ^ 2) * (ci * ci ^ q) = 1 := by
    calc ci ^ (q ^ 2) * (ci * ci ^ q) = ci ^ (q ^ 2 + q + 1) := by rw [pow_add, pow_add, pow_one]; ring
      _ = 1 := hci_norm
  have hc_prod_q : c * c ^ q = ci ^ (q ^ 2) := by
    have h1 : (c * ci) ^ (q ^ 2) = 1 := by rw [hcci, one_pow]
    rw [mul_pow] at h1
    calc c * c ^ q = 1 * (c * c ^ q) := (one_mul _).symm
      _ = (ci ^ (q ^ 2) * c ^ (q ^ 2)) * (c * c ^ q) := by rw [mul_comm (ci ^ (q ^ 2)), h1]
      _ = ci ^ (q ^ 2) * (c ^ (q ^ 2) * (c * c ^ q)) := by ring
      _ = ci ^ (q ^ 2) := by rw [hcq2, mul_one]
  have hci_prod_q : ci * ci ^ q = c ^ (q ^ 2) := by
    have h1 : (c * ci) ^ (q ^ 2) = 1 := by rw [hcci, one_pow]
    rw [mul_pow] at h1
    calc ci * ci ^ q = 1 * (ci * ci ^ q) := (one_mul _).symm
      _ = (c ^ (q ^ 2) * ci ^ (q ^ 2)) * (ci * ci ^ q) := by rw [h1]
      _ = c ^ (q ^ 2) * (ci ^ (q ^ 2) * (ci * ci ^ q)) := by ring
      _ = c ^ (q ^ 2) := by rw [hciq2, mul_one]
  have hdadb : da * db = 1 := by
    calc da * db = (c * ci) ^ (q ^ 2) * (c * ci) ^ q := by rw [mul_pow, mul_pow]; ring
      _ = 1 := by rw [hcci, one_pow, one_pow, mul_one]
  have hda_q : da ^ q = c * ci ^ (q ^ 2) := by
    change (c ^ (q ^ 2) * ci ^ q) ^ q = c * ci ^ (q ^ 2)
    rw [mul_pow, ← pow_mul, ← pow_mul, show q ^ 2 * q = q ^ 3 by ring,
        show q * q = q ^ 2 by ring, hc_q3]
  have hdb_q : db ^ q = c ^ (q ^ 2) * ci := by
    change (c ^ q * ci ^ (q ^ 2)) ^ q = c ^ (q ^ 2) * ci
    rw [mul_pow, ← pow_mul, ← pow_mul, show q ^ 2 * q = q ^ 3 by ring,
        show q * q = q ^ 2 by ring, hci_q3]
  have hda_q2 : da ^ (q ^ 2) = ci * c ^ q := by
    calc da ^ (q ^ 2) = (da ^ q) ^ q := by rw [← pow_mul, show q * q = q ^ 2 by ring]
      _ = (c * ci ^ (q ^ 2)) ^ q := by rw [hda_q]
      _ = c ^ q * ci ^ (q ^ 3) := by rw [mul_pow, ← pow_mul, show q ^ 2 * q = q ^ 3 by ring]
      _ = ci * c ^ q := by rw [hci_q3, mul_comm]
  have hdb_q2 : db ^ (q ^ 2) = c * ci ^ q := by
    calc db ^ (q ^ 2) = (db ^ q) ^ q := by rw [← pow_mul, show q * q = q ^ 2 by ring]
      _ = (c ^ (q ^ 2) * ci) ^ q := by rw [hdb_q]
      _ = c ^ (q ^ 3) * ci ^ q := by rw [mul_pow, ← pow_mul, show q ^ 2 * q = q ^ 3 by ring]
      _ = c * ci ^ q := by rw [hc_q3]
  refine ⟨hdadb, ?_, ?_, ?_, ?_, ?_, ?_, hc_prod_q, hci_prod_q, hdb_q2.symm, hda_q2.symm⟩
  · rw [hda_q, hdb_q2]
    calc (c ^ (q ^ 2) * ci ^ q) * (c * ci ^ (q ^ 2))
        = (c * ci) ^ (q ^ 2) * (c * ci ^ q) := by rw [mul_pow]; ring
      _ = c * ci ^ q := by rw [hcci, one_pow, one_mul]
  · rw [hdb_q, hda_q2]
    calc (c ^ q * ci ^ (q ^ 2)) * (c ^ (q ^ 2) * ci)
        = (c * ci) ^ (q ^ 2) * (ci * c ^ q) := by rw [mul_pow]; ring
      _ = ci * c ^ q := by rw [hcci, one_pow, one_mul]
  · calc (c ^ (q ^ 2) * ci ^ q) * c ^ q = c ^ (q ^ 2) * (c * ci) ^ q := by rw [mul_pow]; ring
      _ = c ^ (q ^ 2) := by rw [hcci, one_pow, mul_one]
  · rw [hdb_q]
    calc c * (c ^ (q ^ 2) * ci) = c ^ (q ^ 2) * (c * ci) := by ring
      _ = c ^ (q ^ 2) := by rw [hcci, mul_one]
  · calc (c ^ q * ci ^ (q ^ 2)) * ci ^ q = ci ^ (q ^ 2) * (c * ci) ^ q := by rw [mul_pow]; ring
      _ = ci ^ (q ^ 2) := by rw [hcci, one_pow, mul_one]
  · rw [hda_q]
    calc ci * (c * ci ^ (q ^ 2)) = (c * ci) * ci ^ (q ^ 2) := by ring
      _ = ci ^ (q ^ 2) := by rw [hcci, one_mul]

end AbstractAlgebraHelpers

section CaseZero

variable {K : Type*} [Field K] [Fintype K] {p k : ℕ} [Fact p.Prime] [CharP K p]

/-- When `μ(x) = 0`, every element of `⟨a, x a x⁻¹⟩` has the form `1 + R` with `R³ = 0`,
hence satisfies `g^p = 1` for odd prime `p`, so `⟨a, x a x⁻¹⟩` is a `p`-group. -/
lemma isPGroup_of_mu_eq_zero (hp2 : p ≠ 2) {hK : Fintype.card K = (p ^ k) ^ 3}
    (x : TrialityGroup K (p ^ k) hK) (hμ : mu x = 0) :
    IsPGroup p (Subgroup.closure ({aElem hK, x * aElem hK * x⁻¹} : Set (TrialityGroup K (p ^ k) hK))) := by
  let G := TrialityGroup K (p ^ k) hK
  let b : G := x * aElem hK * x⁻¹
  let E := Module.End K (SplitOctonion K)
  have hn11 : (N1 : E) * N1 = 0 := N1_mul_N1_end
  have hn22 : N2 x * N2 x = 0 := N2_mul_N2 x
  have hn121 : (N1 : E) * N2 x * N1 = 0 := by rw [N1_mul_N2_mul_N1 x, hμ, neg_zero, zero_smul]
  have hn212 : N2 x * N1 * N2 x = 0 := by rw [N2_mul_N1_mul_N2 x, hμ, neg_zero, zero_smul]
  have hmem : ∀ h ∈ Subgroup.closure ({aElem hK, b} : Set G),
      ∃ c₁ c₂ c₃ c₄ : K,
        (h.1 : E) = 1 + (c₁ • (N1 : E) + c₂ • N2 x + c₃ • (N1 * N2 x) + c₄ • (N2 x * N1)) := by
    intro h hh
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hh
    · intro g hg
      rcases hg with rfl | rfl
      · refine ⟨1, 0, 0, 0, ?_⟩
        exact LinearMap.ext fun w => by simp [aElem, aEquiv_apply]
      · refine ⟨0, 1, 0, 0, ?_⟩
        simpa [b] using conj_aElem_toEnd x
    · exact ⟨0, 0, 0, 0, by simp; rfl⟩
    · rintro g₁ g₂ _ _ ⟨c₁, c₂, c₃, c₄, hg₁⟩ ⟨d₁, d₂, d₃, d₄, hg₂⟩
      refine ⟨c₁ + d₁, c₂ + d₂, c₃ + d₃ + c₁ * d₂, c₄ + d₄ + c₂ * d₁, ?_⟩
      have hmul : ((g₁ * g₂).1 : E) = (g₁.1 : E) * (g₂.1 : E) := rfl
      set R₁ : E := c₁ • (N1 : E) + c₂ • N2 x + c₃ • (N1 * N2 x) + c₄ • (N2 x * N1)
      set R₂ : E := d₁ • (N1 : E) + d₂ • N2 x + d₃ • (N1 * N2 x) + d₄ • (N2 x * N1)
      have hexp : (1 + R₁) * (1 + R₂) = 1 + R₁ + R₂ + R₁ * R₂ := by
        noncomm_ring
      rw [hmul, hg₁, hg₂, hexp, nilpotent_span_prod hn11 hn22 hn121 hn212]
      simp only [R₁, R₂]
      module
    · rintro g _ ⟨c₁, c₂, c₃, c₄, hg⟩
      refine ⟨-c₁, -c₂, c₁ * c₂ - c₃, c₂ * c₁ - c₄, ?_⟩
      set R : E := c₁ • (N1 : E) + c₂ • N2 x + c₃ • (N1 * N2 x) + c₄ • (N2 x * N1)
      set S : E := (-c₁) • (N1 : E) + (-c₂) • N2 x + (c₁ * c₂ - c₃) • (N1 * N2 x) +
        (c₂ * c₁ - c₄) • (N2 x * N1)
      have hRS : (1 + R) * (1 + S) = 1 := by
        have hexp : (1 + R) * (1 + S) = 1 + (R + S + R * S) := by
          noncomm_ring
        rw [hexp, nilpotent_span_prod hn11 hn22 hn121 hn212]
        have hsum : R + S + ((c₁ * -c₂) • ((N1 : E) * N2 x) + (c₂ * -c₁) • (N2 x * N1)) = 0 := by
          simp only [R, S]; module
        rw [hsum, add_zero]
      have hinvL : ((g⁻¹).1 : E) * (g.1 : E) = 1 :=
        LinearMap.ext fun w => g.1.symm_apply_apply w
      calc ((g⁻¹).1 : E) = ((g⁻¹).1 : E) * ((1 + R) * (1 + S)) := by rw [hRS, mul_one]
        _ = (((g⁻¹).1 : E) * (g.1 : E)) * (1 + S) := by rw [← hg, mul_assoc]
        _ = 1 + S := by rw [hinvL, one_mul]
  intro ⟨h, hh⟩
  refine ⟨1, ?_⟩
  rw [pow_one]
  apply Subtype.ext
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  obtain ⟨c₁, c₂, c₃, c₄, hR⟩ := hmem h hh
  set R : E := c₁ • (N1 : E) + c₂ • N2 x + c₃ • (N1 * N2 x) + c₄ • (N2 x * N1)
  have hpow_coe : ∀ m : ℕ, (((h ^ m).1 : SplitOctonion K ≃ₗ[K] SplitOctonion K) : E) = (h.1 : E) ^ m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ, pow_succ]
      change (((h ^ m).1 : SplitOctonion K ≃ₗ[K] SplitOctonion K) : E) * (h.1 : E) = _
      rw [ih]
  change (((h ^ p).1 : SplitOctonion K ≃ₗ[K] SplitOctonion K) : E) = (1 : E)
  rw [hpow_coe, hR]
  have hcomm : Commute (1 : E) R := Commute.one_left R
  rw [hcomm.add_pow]
  have hp_prime : p.Prime := Fact.out
  have hp_ge3 : 3 ≤ p := by have := hp_prime.two_le; omega
  have hRp : R ^ p = 0 := by
    rw [show p = 3 + (p - 3) by omega, pow_add,
        nilpotent_span_cube hn11 hn22 hn121 hn212, zero_mul]
  have hcharE : (p : E) = 0 := by
    rw [← map_natCast (algebraMap K E), CharP.cast_eq_zero K p, map_zero]
  have hterm : ∀ i ∈ Finset.range (p + 1),
      (1 : E) ^ i * R ^ (p - i) * (p.choose i : E) = if i = p then 1 else 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    by_cases hip : i = p
    · subst hip; simp
    · rw [if_neg hip]
      by_cases hi0 : i = 0
      · subst hi0; simp [hRp]
      · have hdvd : p ∣ p.choose i := hp_prime.dvd_choose_self hi0 (by omega)
        rcases hdvd with ⟨m, hm⟩
        rw [hm, Nat.cast_mul, hcharE, zero_mul, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  simp

end CaseZero

section CaseNonzero

variable {K : Type*} [Field K] [Fintype K] {p k : ℕ} [Fact p.Prime] [CharP K p]

/-- When `μ(x) ≠ 0`, `⟨a, x a x⁻¹⟩` embeds into `SL₂(𝔽_q)` via the explicit 4-dimensional
matrix algebra generated by `N₁` and `-μ⁻¹ • N₂`. -/
lemma embeds_SL2_of_mu_ne_zero {hK : Fintype.card K = (p ^ k) ^ 3}
    (x : TrialityGroup K (p ^ k) hK) (hμ : mu x ≠ 0) :
    ∃ f : Subgroup.closure ({aElem hK, x * aElem hK * x⁻¹} : Set (TrialityGroup K (p ^ k) hK)) →*
      Matrix.SpecialLinearGroup (Fin 2) (fixedSubfield K p k),
      Function.Injective f := by
  let G := TrialityGroup K (p ^ k) hK
  let Fq := fixedSubfield K p k
  let b : G := x * aElem hK * x⁻¹
  let E := Module.End K (SplitOctonion K)
  have hinv : (-(mu x)⁻¹) * (-mu x) = 1 := by field_simp [hμ]
  have hP1_ne : (-(mu x)⁻¹) • ((N1 : E) * N2 x) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun f : E => f e1) h0
    change (-(mu x)⁻¹) • N1 (N2 x e1) = 0 at h1
    rw [N1_N2_e1, smul_smul, hinv, one_smul] at h1
    have h2 := congrArg (fun w : SplitOctonion K => w.2.2.1 0) h1
    simp [e1] at h2
  have hP2_ne : (-(mu x)⁻¹) • (N2 x * (N1 : E)) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun f : E => f (x.1 e1)) h0
    change (-(mu x)⁻¹) • N2 x (N1 (x.1 e1)) = 0 at h1
    rw [N2_N1_f1, smul_smul, hinv, one_smul] at h1
    have h2 : x.1.symm (x.1 e1) = 0 := by rw [h1, map_zero]
    rw [x.1.symm_apply_apply] at h2
    have h3 := congrArg (fun w : SplitOctonion K => w.2.2.1 0) h2
    simp [e1] at h3
  have hn1_ne : (N1 : E) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun f : E => f (0, 0, fun i => if i = 1 then (1 : K) else 0, fun _ => 0)) h0
    have h2 := congrArg (fun w : SplitOctonion K => w.2.2.1 0) h1
    change (1 : K) = 0 at h2
    exact one_ne_zero h2
  obtain ⟨Ψ, hΨ_inj, ⟨Ma, hMa⟩, ⟨Mb, hMb⟩⟩ :=
    sl2_monoidHom_of_siegel Fq hμ N1_mul_N1_end (N2_mul_N2 x)
      (N1_mul_N2_mul_N1 x) (N2_mul_N1_mul_N2 x) hP1_ne hP2_ne hn1_ne (mu_mem_fixedSubfield x)
  have hΨ_Ma : Ψ Ma = ((aElem hK).1 : E) := by
    rw [hMa]; exact LinearMap.ext fun _ => rfl
  have hΨ_Mb : Ψ Mb = (b.1 : E) := by
    rw [hMb]; exact (conj_aElem_toEnd x).symm
  have hrange : ∀ h ∈ Subgroup.closure ({aElem hK, b} : Set G),
      ∃ M : Matrix.SpecialLinearGroup (Fin 2) Fq, Ψ M = (h.1 : E) := by
    intro h hh
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hh
    · intro g hg
      rcases hg with rfl | rfl
      · exact ⟨Ma, hΨ_Ma⟩
      · exact ⟨Mb, hΨ_Mb⟩
    · exact ⟨1, map_one Ψ⟩
    · rintro g₁ g₂ _ _ ⟨M₁, hM₁⟩ ⟨M₂, hM₂⟩
      refine ⟨M₁ * M₂, ?_⟩
      rw [map_mul, hM₁, hM₂]; rfl
    · rintro g _ ⟨M, hM⟩
      refine ⟨M⁻¹, ?_⟩
      have h1 : Ψ M⁻¹ * (g.1 : E) = 1 := by
        rw [← hM, ← map_mul, inv_mul_cancel, map_one]
      have hinvR : (g.1 : E) * ((g⁻¹).1 : E) = 1 :=
        LinearMap.ext fun w => g.1.apply_symm_apply w
      calc Ψ M⁻¹ = Ψ M⁻¹ * ((g.1 : E) * ((g⁻¹).1 : E)) := by rw [hinvR, mul_one]
        _ = (Ψ M⁻¹ * (g.1 : E)) * ((g⁻¹).1 : E) := by rw [mul_assoc]
        _ = ((g⁻¹).1 : E) := by rw [h1, one_mul]
  let fFun : Subgroup.closure ({aElem hK, b} : Set G) → Matrix.SpecialLinearGroup (Fin 2) Fq :=
    fun h => Classical.choose (hrange h.1 h.2)
  have hf_spec : ∀ h, Ψ (fFun h) = (h.1.1 : E) :=
    fun h => Classical.choose_spec (hrange h.1 h.2)
  refine ⟨{
    toFun := fFun
    map_one' := hΨ_inj (by rw [hf_spec, map_one]; rfl)
    map_mul' := fun h₁ h₂ => hΨ_inj (by rw [hf_spec, map_mul, hf_spec, hf_spec]; rfl)
  }, ?_⟩
  intro h₁ h₂ hEq
  change fFun h₁ = fFun h₂ at hEq
  have hEnd : (h₁.1.1 : E) = (h₂.1.1 : E) := by
    rw [← hf_spec h₁, ← hf_spec h₂, hEq]
  exact Subtype.ext (Subtype.ext (LinearEquiv.toLinearMap_injective hEnd))

end CaseNonzero

section CoveringNumber

variable {K : Type*} [Field K] [Fintype K] {p k : ℕ} [Fact p.Prime] [CharP K p]

/-- Construct an explicit diagonal torus element `g ∈ ³D₄(q)` with `rank(g - I) ≥ 6`,
proving that `g` is not a product of two conjugates of `a` (which each have `rank(y - I) ≤ 2`). -/
lemma exists_not_prod_two_conj (hp2 : p ≠ 2) (hk : 0 < k)
    (hK : Fintype.card K = (p ^ k) ^ 3) :
    ∃ g : TrialityGroup K (p ^ k) hK,
      ∀ y z : TrialityGroup K (p ^ k) hK,
        IsConj (aElem hK) y → IsConj (aElem hK) z → y * z ≠ g := by
  classical
  have hp_prime : p.Prime := Fact.out
  have hq3 : 3 ≤ p ^ k := by
    have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right hp_prime.pos hk
  -- Generalize `q = p ^ k` so arithmetic stays clean.
  set q := p ^ k
  let G := TrialityGroup K q hK
  -- Step 1: Produce `γ ∈ Kˣ` with `γ ≠ 1` and `γ ^ (q^2 + q + 1) = 1`.
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hcard_units : Fintype.card Kˣ = q ^ 3 - 1 := by
    rw [Fintype.card_units, hK]
  have hordζ : orderOf ζ = q ^ 3 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hζ, Nat.card_eq_fintype_card, hcard_units]
  let γ : Kˣ := ζ ^ (q - 1)
  have hq_cube_gt : q < q ^ 3 := by
    have hq2 : q < q * q := by nlinarith
    calc q < q * q := hq2
      _ ≤ q * q * q := Nat.le_mul_of_pos_right _ (by omega)
      _ = q ^ 3 := by ring
  have hγ_ne_one : γ ≠ 1 := by
    intro h1
    have hdvd : orderOf ζ ∣ q - 1 := orderOf_dvd_of_pow_eq_one h1
    rw [hordζ] at hdvd
    have hle : q ^ 3 - 1 ≤ q - 1 := Nat.le_of_dvd (by omega) hdvd
    omega
  have hγ_norm : γ ^ (q ^ 2 + q + 1) = 1 := by
    change (ζ ^ (q - 1)) ^ (q ^ 2 + q + 1) = 1
    rw [← pow_mul]
    have hmul : (q - 1) * (q ^ 2 + q + 1) = q ^ 3 - 1 := by
      zify [show 1 ≤ q by omega, show 1 ≤ q ^ 3 by omega]
      ring
    rw [hmul, ← hordζ, pow_orderOf_eq_one]
  set c : K := (γ : K)
  set ci : K := ((γ⁻¹ : Kˣ) : K)
  have hcci : c * ci = 1 := Units.mul_inv γ
  have hc_ne_one : c ≠ 1 := fun h => hγ_ne_one (Units.ext h)
  have hci_ne_one : ci ≠ 1 := by
    intro h
    rw [h, mul_one] at hcci
    exact hc_ne_one hcci
  have hc_norm : c ^ (q ^ 2 + q + 1) = 1 := by
    have h := congrArg (fun u : Kˣ => (u : K)) hγ_norm
    rw [Units.val_pow_eq_pow_val, Units.val_one] at h
    exact h
  have hc_q3 : c ^ (q ^ 3) = c := by
    have h := FiniteField.pow_card c; rwa [hK] at h
  have hci_q3 : ci ^ (q ^ 3) = ci := by
    have h := FiniteField.pow_card ci; rwa [hK] at h
  have hids := torus_scalar_identities (q := q) hcci hc_norm hc_q3 hci_q3
  rcases hids with ⟨hdadb, h_aa, h_bb, h_au, h_ub, h_bv, h_va, hc_prod_q, hci_prod_q, h_cu, h_vc⟩
  set da : K := c ^ (q ^ 2) * ci ^ q
  set db : K := c ^ q * ci ^ (q ^ 2)
  -- Step 2: Construct `gEquiv` and prove it lies in `TrialityGroup K q hK`.
  let gMap : SplitOctonion K →ₗ[K] SplitOctonion K :=
    { toFun := fun w => (da * w.1, db * w.2.1, fun i => c * w.2.2.1 i, fun i => ci * w.2.2.2 i)
      map_add' := fun x y => by
        refine Prod.ext (by simp [mul_add]) (Prod.ext (by simp [mul_add]) (Prod.ext ?_ ?_))
        · funext i; simp [mul_add]
        · funext i; simp [mul_add]
      map_smul' := fun r x => by
        refine Prod.ext (by simp; ring) (Prod.ext (by simp; ring) (Prod.ext ?_ ?_))
        · funext i; simp; ring
        · funext i; simp; ring }
  let gInv : SplitOctonion K →ₗ[K] SplitOctonion K :=
    { toFun := fun w => (db * w.1, da * w.2.1, fun i => ci * w.2.2.1 i, fun i => c * w.2.2.2 i)
      map_add' := fun x y => by
        refine Prod.ext (by simp [mul_add]) (Prod.ext (by simp [mul_add]) (Prod.ext ?_ ?_))
        · funext i; simp [mul_add]
        · funext i; simp [mul_add]
      map_smul' := fun r x => by
        refine Prod.ext (by simp; ring) (Prod.ext (by simp; ring) (Prod.ext ?_ ?_))
        · funext i; simp; ring
        · funext i; simp; ring }
  let gEquiv : SplitOctonion K ≃ₗ[K] SplitOctonion K :=
    LinearEquiv.ofLinearMap gMap gInv
      (LinearMap.ext fun w => by
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
        · change da * (db * w.1) = w.1; rw [← mul_assoc, hdadb, one_mul]
        · change db * (da * w.2.1) = w.2.1; rw [← mul_assoc, mul_comm db da, hdadb, one_mul]
        · funext i; change c * (ci * w.2.2.1 i) = w.2.2.1 i; rw [← mul_assoc, hcci, one_mul]
        · funext i; change ci * (c * w.2.2.2 i) = w.2.2.2 i
          rw [← mul_assoc, mul_comm ci c, hcci, one_mul])
      (LinearMap.ext fun w => by
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
        · change db * (da * w.1) = w.1; rw [← mul_assoc, mul_comm db da, hdadb, one_mul]
        · change da * (db * w.2.1) = w.2.1; rw [← mul_assoc, hdadb, one_mul]
        · funext i; change ci * (c * w.2.2.1 i) = w.2.2.1 i
          rw [← mul_assoc, mul_comm ci c, hcci, one_mul]
        · funext i; change c * (ci * w.2.2.2 i) = w.2.2.2 i; rw [← mul_assoc, hcci, one_mul])
  have hg_frob1 : ∀ w : SplitOctonion K,
      frobConj q gEquiv w = (da ^ q * w.1, db ^ q * w.2.1,
        fun i => c ^ q * w.2.2.1 i, fun i => ci ^ q * w.2.2.2 i) := fun w => by
    have hpow : ∀ r : K, (r ^ (q ^ 2)) ^ q = r := fun r => by
      rw [← pow_mul, show q ^ 2 * q = q ^ 3 by ring]
      have h := FiniteField.pow_card r; rwa [hK] at h
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · change (da * w.1 ^ q ^ 2) ^ q = da ^ q * w.1; rw [mul_pow, hpow]
    · change (db * w.2.1 ^ q ^ 2) ^ q = db ^ q * w.2.1; rw [mul_pow, hpow]
    · funext i; change (c * (w.2.2.1 i) ^ q ^ 2) ^ q = c ^ q * w.2.2.1 i; rw [mul_pow, hpow]
    · funext i; change (ci * (w.2.2.2 i) ^ q ^ 2) ^ q = ci ^ q * w.2.2.2 i; rw [mul_pow, hpow]
  have hg_frob2 : ∀ w : SplitOctonion K,
      frobConj2 q gEquiv w = (da ^ (q ^ 2) * w.1, db ^ (q ^ 2) * w.2.1,
        fun i => c ^ (q ^ 2) * w.2.2.1 i, fun i => ci ^ (q ^ 2) * w.2.2.2 i) := fun w => by
    have hpow : ∀ r : K, (r ^ q) ^ (q ^ 2) = r := fun r => by
      rw [← pow_mul, show q * q ^ 2 = q ^ 3 by ring]
      have h := FiniteField.pow_card r; rwa [hK] at h
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · change (da * w.1 ^ q) ^ q ^ 2 = da ^ q ^ 2 * w.1; rw [mul_pow, hpow]
    · change (db * w.2.1 ^ q) ^ q ^ 2 = db ^ q ^ 2 * w.2.1; rw [mul_pow, hpow]
    · funext i; change (c * (w.2.2.1 i) ^ q) ^ q ^ 2 = c ^ q ^ 2 * w.2.2.1 i; rw [mul_pow, hpow]
    · funext i; change (ci * (w.2.2.2 i) ^ q) ^ q ^ 2 = ci ^ q ^ 2 * w.2.2.2 i; rw [mul_pow, hpow]
  have hg_mem : gEquiv ∈ G := by
    have hg_app : ∀ w : SplitOctonion K,
        gEquiv w = (da * w.1, db * w.2.1, fun i => c * w.2.2.1 i, fun i => ci * w.2.2.2 i) :=
      fun _ => rfl
    refine ⟨fun w => ?_, fun x y => ?_⟩
    · change (da * w.1) * (db * w.2.1) -
        ((c * w.2.2.1 0) * (ci * w.2.2.2 0) + (c * w.2.2.1 1) * (ci * w.2.2.2 1) +
         (c * w.2.2.1 2) * (ci * w.2.2.2 2)) =
        w.1 * w.2.1 - (w.2.2.1 0 * w.2.2.2 0 + w.2.2.1 1 * w.2.2.2 1 + w.2.2.1 2 * w.2.2.2 2)
      linear_combination w.1 * w.2.1 * hdadb -
        (w.2.2.1 0 * w.2.2.2 0 + w.2.2.1 1 * w.2.2.2 1 + w.2.2.1 2 * w.2.2.2 2) * hcci
    · rw [hg_frob1, hg_frob2, hg_app]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
      · simp only [octMul, octConj, dot3]
        linear_combination x.1 * y.1 * h_aa +
          (x.2.2.1 0 * y.2.2.2 0 + x.2.2.1 1 * y.2.2.2 1 + x.2.2.1 2 * y.2.2.2 2) * h_cu
      · simp only [octMul, octConj, dot3]
        linear_combination x.2.1 * y.2.1 * h_bb +
          (x.2.2.2 0 * y.2.2.1 0 + x.2.2.2 1 * y.2.2.1 1 + x.2.2.2 2 * y.2.2.1 2) * h_vc
      · funext i
        match i with
        | 0 =>
          simp only [octMul, octConj, cross3, Pi.neg_apply]
          linear_combination x.1 * y.2.2.1 0 * h_au + y.2.1 * x.2.2.1 0 * h_ub -
            (x.2.2.2 1 * y.2.2.2 2 - x.2.2.2 2 * y.2.2.2 1) * hci_prod_q
        | 1 =>
          simp only [octMul, octConj, cross3, Pi.neg_apply]
          linear_combination x.1 * y.2.2.1 1 * h_au + y.2.1 * x.2.2.1 1 * h_ub -
            (x.2.2.2 2 * y.2.2.2 0 - x.2.2.2 0 * y.2.2.2 2) * hci_prod_q
        | 2 =>
          simp only [octMul, octConj, cross3, Pi.neg_apply]
          linear_combination x.1 * y.2.2.1 2 * h_au + y.2.1 * x.2.2.1 2 * h_ub -
            (x.2.2.2 0 * y.2.2.2 1 - x.2.2.2 1 * y.2.2.2 0) * hci_prod_q
      · funext i
        match i with
        | 0 =>
          simp only [octMul, octConj, cross3, Pi.neg_apply]
          linear_combination y.1 * x.2.2.2 0 * h_va + x.2.1 * y.2.2.2 0 * h_bv +
            (x.2.2.1 1 * y.2.2.1 2 - x.2.2.1 2 * y.2.2.1 1) * hc_prod_q
        | 1 =>
          simp only [octMul, octConj, cross3, Pi.neg_apply]
          linear_combination y.1 * x.2.2.2 1 * h_va + x.2.1 * y.2.2.2 1 * h_bv +
            (x.2.2.1 2 * y.2.2.1 0 - x.2.2.1 0 * y.2.2.1 2) * hc_prod_q
        | 2 =>
          simp only [octMul, octConj, cross3, Pi.neg_apply]
          linear_combination y.1 * x.2.2.2 2 * h_va + x.2.1 * y.2.2.2 2 * h_bv +
            (x.2.2.1 0 * y.2.2.1 1 - x.2.2.1 1 * y.2.2.1 0) * hc_prod_q
  -- Step 3: Prove `y * z ≠ ⟨gEquiv, hg_mem⟩` by comparing `finrank (range (· - 1))`.
  refine ⟨⟨gEquiv, hg_mem⟩, ?_⟩
  intro y z hy hz hyz
  let E := Module.End K (SplitOctonion K)
  have hfinrank_N1 : Module.finrank K (LinearMap.range (N1 : E)) ≤ 2 := by
    have hle : LinearMap.range (N1 : E) ≤ Submodule.span K ({e1, e2} : Set (SplitOctonion K)) := by
      rintro _ ⟨w, rfl⟩
      rw [N1_eq_siegel]
      exact Submodule.sub_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hspan : Module.finrank K (Submodule.span K ({e1, e2} : Set (SplitOctonion K))) ≤ 2 := by
      have h1 := finrank_span_le_card (R := K) ({e1, e2} : Set (SplitOctonion K))
      have h2 : ({e1, e2} : Set (SplitOctonion K)).toFinset.card ≤ 2 := by
        simpa [Set.toFinset_insert, Set.toFinset_singleton] using
          Finset.card_le_two (a := (e1 : SplitOctonion K)) (b := (e2 : SplitOctonion K))
      exact h1.trans h2
    exact (Submodule.finrank_mono hle).trans hspan
  have hfinrank_conj : ∀ w : G, IsConj (aElem hK) w →
      Module.finrank K (LinearMap.range ((w.1 : E) - 1)) ≤ 2 := by
    intro w hw_conj
    obtain ⟨u, hu⟩ := isConj_iff.mp hw_conj
    have hw : (w.1 : E) - 1 = (u.1 : E) * N1 * (u.1.symm : E) := by
      rw [← hu, conj_aElem_toEnd u, add_sub_cancel_left]
      rfl
    have hle1 : LinearMap.range ((w.1 : E) - 1) ≤
        Submodule.map (u.1 : E) (LinearMap.range (N1 : E)) := by
      rintro _ ⟨v, rfl⟩
      rw [hw]
      exact ⟨N1 (u.1.symm v), ⟨u.1.symm v, rfl⟩, rfl⟩
    calc Module.finrank K (LinearMap.range ((w.1 : E) - 1))
        ≤ Module.finrank K (Submodule.map (u.1 : E) (LinearMap.range (N1 : E))) :=
          Submodule.finrank_mono hle1
      _ ≤ Module.finrank K (LinearMap.range (N1 : E)) :=
          Submodule.finrank_map_le (u.1 : E) _
      _ ≤ 2 := hfinrank_N1
  have hfy : Module.finrank K (LinearMap.range ((y.1 : E) - 1)) ≤ 2 := hfinrank_conj y hy
  have hfz : Module.finrank K (LinearMap.range ((z.1 : E) - 1)) ≤ 2 := hfinrank_conj z hz
  have hfg_le4 : Module.finrank K (LinearMap.range ((gEquiv : E) - 1)) ≤ 4 := by
    have hdecomp : (gEquiv : E) - 1 = (y.1 : E) * ((z.1 : E) - 1) + ((y.1 : E) - 1) := by
      have hgEq : (y.1 : E) * (z.1 : E) = (gEquiv : E) := congrArg (fun t : G => (t.1 : E)) hyz
      rw [mul_sub, mul_one, hgEq, sub_add_sub_cancel]
    let S1 : Submodule K (SplitOctonion K) := Submodule.map (y.1 : E) (LinearMap.range ((z.1 : E) - 1))
    let S2 : Submodule K (SplitOctonion K) := LinearMap.range ((y.1 : E) - 1)
    have hle : LinearMap.range ((gEquiv : E) - 1) ≤ S1 ⊔ S2 := by
      rintro _ ⟨v, rfl⟩
      rw [hdecomp, LinearMap.add_apply]
      exact Submodule.add_mem_sup ⟨((z.1 : E) - 1) v, ⟨v, rfl⟩, rfl⟩ ⟨v, rfl⟩
    have hsup : Module.finrank K ↥(S1 ⊔ S2) ≤ Module.finrank K S1 + Module.finrank K S2 := by
      have heq := Submodule.finrank_sup_add_finrank_inf_eq S1 S2
      omega
    have hS1 : Module.finrank K S1 ≤ 2 := (Submodule.finrank_map_le (y.1 : E) _).trans hfz
    have hS2 : Module.finrank K S2 ≤ 2 := hfy
    have hmono : Module.finrank K (LinearMap.range ((gEquiv : E) - 1)) ≤ Module.finrank K ↥(S1 ⊔ S2) :=
      Submodule.finrank_mono hle
    omega
  -- Lower bound `6 ≤ finrank (range (gEquiv - 1))` via an explicit injection from `Fin 6 → K`.
  have hc1 : c - 1 ≠ 0 := sub_ne_zero.mpr hc_ne_one
  have hci1 : ci - 1 ≠ 0 := sub_ne_zero.mpr hci_ne_one
  let ι0 : (Fin 6 → K) →ₗ[K] SplitOctonion K :=
    { toFun := fun v => (0, 0, fun i => v ⟨i.1, by omega⟩, fun i => v ⟨i.1 + 3, by omega⟩)
      map_add' := fun v w =>
        Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (funext fun _ => rfl) (funext fun _ => rfl)))
      map_smul' := fun r v =>
        Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (funext fun _ => rfl) (funext fun _ => rfl))) }
  have hι0_mem : ∀ v : Fin 6 → K, ι0 v ∈ LinearMap.range ((gEquiv : E) - 1) := fun v => by
    refine ⟨(0, 0, fun i => (c - 1)⁻¹ * v ⟨i.1, by omega⟩,
      fun i => (ci - 1)⁻¹ * v ⟨i.1 + 3, by omega⟩), ?_⟩
    refine Prod.ext (by simp [gEquiv, gMap, ι0]) (Prod.ext (by simp [gEquiv, gMap, ι0]) (Prod.ext ?_ ?_))
    · funext i
      change c * ((c - 1)⁻¹ * v ⟨i.1, by omega⟩) - (c - 1)⁻¹ * v ⟨i.1, by omega⟩ =
        v ⟨i.1, by omega⟩
      have h : c * ((c - 1)⁻¹ * v ⟨i.1, by omega⟩) - (c - 1)⁻¹ * v ⟨i.1, by omega⟩ =
          ((c - 1) * (c - 1)⁻¹) * v ⟨i.1, by omega⟩ := by ring
      rw [h, mul_inv_cancel₀ hc1, one_mul]
    · funext i
      change ci * ((ci - 1)⁻¹ * v ⟨i.1 + 3, by omega⟩) - (ci - 1)⁻¹ * v ⟨i.1 + 3, by omega⟩ =
        v ⟨i.1 + 3, by omega⟩
      have h : ci * ((ci - 1)⁻¹ * v ⟨i.1 + 3, by omega⟩) - (ci - 1)⁻¹ * v ⟨i.1 + 3, by omega⟩ =
          ((ci - 1) * (ci - 1)⁻¹) * v ⟨i.1 + 3, by omega⟩ := by ring
      rw [h, mul_inv_cancel₀ hci1, one_mul]
  let ι : (Fin 6 → K) →ₗ[K] LinearMap.range ((gEquiv : E) - 1) :=
    ι0.codRestrict (LinearMap.range ((gEquiv : E) - 1)) hι0_mem
  have hι_inj : Function.Injective ι := by
    intro v w hvw
    have hval : ι0 v = ι0 w := congrArg Subtype.val hvw
    funext j
    by_cases hj : j.1 < 3
    · have h1 := congrArg (fun x : SplitOctonion K => x.2.2.1 ⟨j.1, hj⟩) hval
      simpa [ι0] using h1
    · have hj3 : j.1 - 3 < 3 := by omega
      have h1 := congrArg (fun x : SplitOctonion K => x.2.2.2 ⟨j.1 - 3, hj3⟩) hval
      have hidx : (⟨j.1 - 3 + 3, by omega⟩ : Fin 6) = j := Fin.ext (by dsimp; omega)
      simpa [ι0, hidx] using h1
  have hfg_ge6 : 6 ≤ Module.finrank K (LinearMap.range ((gEquiv : E) - 1)) := by
    have h := LinearMap.finrank_le_finrank_of_injective hι_inj
    simpa [Module.finrank_pi] using h
  omega

end CoveringNumber

end OMA.P_mo_506883

theorem OMA.solution : type_of% @OMA.S_mo_506883.main := by
  intro p k hp hp2 hk K _ _ _ hK
  refine ⟨OMA.P_mo_506883.aElem hK, OMA.P_mo_506883.aElem_ne_one hK, ?_,
    OMA.P_mo_506883.exists_not_prod_two_conj hp2 hk hK⟩
  intro x
  by_cases hμ : OMA.P_mo_506883.mu x = 0
  · exact Or.inl (OMA.P_mo_506883.isPGroup_of_mu_eq_zero hp2 x hμ)
  · exact Or.inr (OMA.P_mo_506883.embeds_SL2_of_mu_ne_zero x hμ)
