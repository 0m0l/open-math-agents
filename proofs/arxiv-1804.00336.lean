import OMAStatements.S_arxiv_1804_00336
import Mathlib

namespace OMA_H_S
open OMA.S_arxiv_1804_00336 Polynomial Matrix

noncomputable abbrev A (p : ℂ[X]) : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) p

lemma Ane {q : ℂ[X]} {a : ℂ} (h : q.eval a ≠ 0) : A q ≠ 0 := by
  apply RatFunc.algebraMap_ne_zero
  rintro rfl; simp at h

def RV (f : RatFunc ℂ) (a v : ℂ) : Prop :=
  ∃ p q : ℂ[X], q.eval a ≠ 0 ∧ f = A p / A q ∧ p.eval a / q.eval a = v

lemma rv {f a v} (h : RV f a v) : IsRegAt f a ∧ evalAt f a = v := by
  obtain ⟨p, q, hq, hf, hv⟩ := h
  have hr : IsRegAt f a := ⟨p, q, hq, hf⟩
  refine ⟨hr, ?_⟩
  unfold evalAt
  rw [dif_pos hr]
  have h1 := Classical.choose_spec (Classical.choose_spec hr)
  generalize Classical.choose (Classical.choose_spec hr) = q' at h1 ⊢
  generalize Classical.choose hr = p' at h1 ⊢
  obtain ⟨hq', hf'⟩ := h1
  rw [← hv, div_eq_div_iff hq' hq]
  have e : A p' / A q' = A p / A q := hf'.symm.trans hf
  rw [div_eq_div_iff (Ane hq') (Ane hq), ← map_mul, ← map_mul] at e
  have := congrArg (Polynomial.eval a) (IsFractionRing.injective ℂ[X] (RatFunc ℂ) e)
  simpa using this

lemma vr {f a} (h : IsRegAt f a) : RV f a (evalAt f a) := by
  obtain ⟨p, q, hq, hf⟩ := h
  have h' : RV f a (p.eval a / q.eval a) := ⟨p, q, hq, hf, rfl⟩
  rwa [(rv h').2]

lemma rvP (p : ℂ[X]) (a : ℂ) : RV (A p) a (p.eval a) :=
  ⟨p, 1, by simp, by simp, by simp⟩
lemma rvC (k a : ℂ) : RV (algebraMap ℂ (RatFunc ℂ) k) a k := by
  have : RV (algebraMap ℂ[X] (RatFunc ℂ) (C k)) a ((C k).eval a) := rvP _ _
  rwa [RatFunc.algebraMap_C, eval_C, ← RatFunc.algebraMap_eq_C] at this
lemma rvX (a : ℂ) : RV RatFunc.X a a := by
  have : RV (algebraMap ℂ[X] (RatFunc ℂ) X) a ((X : ℂ[X]).eval a) := rvP _ _
  rwa [RatFunc.algebraMap_X, eval_X] at this
lemma rvadd {f g a v w} (h : RV f a v) (k : RV g a w) : RV (f + g) a (v + w) := by
  obtain ⟨p, q, hq, rfl, rfl⟩ := h
  obtain ⟨r, s, hs, rfl, rfl⟩ := k
  refine ⟨p * s + q * r, q * s, by simp [hq, hs], ?_, ?_⟩
  · rw [div_add_div _ _ (Ane hq) (Ane hs)]; simp
  · rw [div_add_div _ _ hq hs]; simp
lemma rvmul {f g a v w} (h : RV f a v) (k : RV g a w) : RV (f * g) a (v * w) := by
  obtain ⟨p, q, hq, rfl, rfl⟩ := h
  obtain ⟨r, s, hs, rfl, rfl⟩ := k
  refine ⟨p * r, q * s, by simp [hq, hs], ?_, ?_⟩
  · rw [div_mul_div_comm]; simp
  · rw [div_mul_div_comm]; simp
lemma rvinv {f a v} (h : RV f a v) (hv : v ≠ 0) : RV f⁻¹ a v⁻¹ := by
  obtain ⟨p, q, hq, rfl, rfl⟩ := h
  have hp : p.eval a ≠ 0 := fun e => hv (by simp [e])
  exact ⟨q, p, hp, by rw [inv_div], by rw [inv_div]⟩
lemma rvsub {f g a v w} (h : RV f a v) (k : RV g a w) : RV (f - g) a (v - w) := by
  have := rvadd h (rvmul (rvC (-1) a) k)
  simpa [sub_eq_add_neg] using this
lemma rvdiv {f g a v w} (h : RV f a v) (k : RV g a w) (hw : w ≠ 0) : RV (f / g) a (v / w) := by
  simpa [div_eq_mul_inv] using rvmul h (rvinv k hw)
lemma rvlin (b a : ℂ) : RV (linFac b) a (a - b) := rvsub (rvX a) (rvC b a)
lemma rvsum {ι} (s : Finset ι) (f : ι → RatFunc ℂ) (v : ι → ℂ) (a : ℂ) (h : ∀ i ∈ s, RV (f i) a (v i)) :
    RV (∑ i ∈ s, f i) a (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rvC 0 a
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact rvadd (h x (by simp)) (ih (fun i hi => h i (by simp [hi])))

lemma linne (b : ℂ) : linFac b ≠ 0 := by
  have : linFac b = A (X - C b) := by
    simp [linFac, RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
  rw [this]; exact RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero b)

lemma rvdivlin {f a} (h : RV f a 0) : IsRegAt (f / linFac a) a := by
  obtain ⟨p, q, hq, rfl, hv⟩ := h
  have hp : p.IsRoot a := by
    rcases div_eq_zero_iff.1 hv with h | h
    · exact h
    · exact absurd h hq
  obtain ⟨r, rfl⟩ := dvd_iff_isRoot.2 hp
  refine ⟨r, q, hq, ?_⟩
  have : A (X - C a) = linFac a := by
    simp [linFac, RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
  simp only [A] at this ⊢
  rw [map_mul, this]
  have := linne a
  field_simp

lemma invA (p : ℂ[X]) : invZ (A p) = invZPoly p := by
  have := RatFunc.liftAlgHom_apply_div (φ := invZPoly) (p := p) (q := 1)
  simp only [map_one, div_one] at this
  unfold invZ
  apply this
lemma invX : invZ RatFunc.X = RatFunc.X⁻¹ := by
  rw [← RatFunc.algebraMap_X, invA]; simp [invZPoly]
lemma invinv (f : RatFunc ℂ) : invZ (invZ f) = f := by
  have : (invZ.comp invZ : RatFunc ℂ →ₐ[ℂ] RatFunc ℂ).toRingHom = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors ℂ[X])
    apply Polynomial.ringHom_ext
    · intro k
      simp [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]
    · simp [RatFunc.algebraMap_X, invX]
  exact RingHom.congr_fun this f

lemma rvinvP (p : ℂ[X]) {a : ℂ} (ha : a ≠ 0) : RV (invZPoly p) a (p.eval a⁻¹) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa using rvadd hp hq
  | monomial n k =>
    have h : ∀ m : ℕ, RV ((RatFunc.X⁻¹)^m) a ((a⁻¹)^m) := by
      intro m
      induction m with
      | zero => simpa using rvC 1 a
      | succ m ih => simpa [pow_succ] using rvmul ih (rvinv (rvX a) ha)
    simpa [invZPoly, aeval_monomial] using rvmul (rvC k a) (h n)

lemma rvinvZ {f a v} (ha : a ≠ 0) (h : RV f a⁻¹ v) : RV (invZ f) a v := by
  obtain ⟨p, q, hq, rfl, rfl⟩ := h
  rw [map_div₀, invA, invA]
  exact rvdiv (rvinvP p ha) (rvinvP q ha) hq

variable {n : ℕ}
def MV (M : Matrix (Fin n) (Fin n) (RatFunc ℂ)) (a : ℂ) (V : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ i j, RV (M i j) a (V i j)
lemma mv {M : Matrix (Fin n) (Fin n) (RatFunc ℂ)} {a V} (h : MV M a V) : MatRegAt M a ∧ matEvalAt M a = V :=
  ⟨fun i j => (rv (h i j)).1, by ext i j; exact (rv (h i j)).2⟩
lemma vm {M : Matrix (Fin n) (Fin n) (RatFunc ℂ)} {a} (h : MatRegAt M a) : MV M a (matEvalAt M a) :=
  fun i j => vr (h i j)
lemma mvmul {M N : Matrix (Fin n) (Fin n) (RatFunc ℂ)} {a V U} (h : MV M a V) (k : MV N a U) :
    MV (M * N) a (V * U) := fun i j => by
  simp only [Matrix.mul_apply]
  exact rvsum _ _ _ _ (fun x _ => rvmul (h i x) (k x j))
lemma mvadd {M N : Matrix (Fin n) (Fin n) (RatFunc ℂ)} {a V U} (h : MV M a V) (k : MV N a U) :
    MV (M + N) a (V + U) := fun i j => rvadd (h i j) (k i j)
lemma mvsmul {M : Matrix (Fin n) (Fin n) (RatFunc ℂ)} {a V f v} (h : RV f a v) (k : MV M a V) :
    MV (f • M) a (v • V) := fun i j => rvmul h (k i j)
lemma mvinv {M : Matrix (Fin n) (Fin n) (RatFunc ℂ)} {a V} (ha : a ≠ 0) (h : MV M a⁻¹ V) :
    MV (matInvZ M) a V := fun i j => rvinvZ ha (h i j)
lemma mvC (E : Matrix (Fin n) (Fin n) ℂ) (a : ℂ) : MV (E.map (algebraMap ℂ (RatFunc ℂ))) a E :=
  fun i j => rvC _ _

lemma mi_eq (M : Matrix (Fin n) (Fin n) (RatFunc ℂ)) : matInvZ M = invZ.mapMatrix M := rfl
lemma mimul (M N : Matrix (Fin n) (Fin n) (RatFunc ℂ)) : matInvZ (M * N) = matInvZ M * matInvZ N := by
  simp only [mi_eq, map_mul]
lemma miadd (M N : Matrix (Fin n) (Fin n) (RatFunc ℂ)) : matInvZ (M + N) = matInvZ M + matInvZ N := by
  simp only [mi_eq, map_add]
lemma miinv (M : Matrix (Fin n) (Fin n) (RatFunc ℂ)) : matInvZ (matInvZ M) = M := by
  ext i j : 1; exact invinv _

def vv (f : Fin n → RatFunc ℂ) (a : ℂ) (w : Fin n → ℂ) : Prop := ∀ i, RV (f i) a (w i)
lemma vvm {M : Matrix (Fin n) (Fin n) (RatFunc ℂ)} {a V f w} (h : MV M a V) (k : vv f a w) :
    vv (M *ᵥ f) a (V *ᵥ w) := fun i => by
  simp only [Matrix.mulVec, dotProduct]
  exact rvsum _ _ _ _ (fun x _ => rvmul (h i x) (k x))
lemma vve {f : Fin n → RatFunc ℂ} {a w} (h : vv f a w) : VecRegAt f a ∧ vecEvalAt f a = w :=
  ⟨fun i => (rv (h i)).1, by ext i; exact (rv (h i)).2⟩

theorem part (n : ℕ) (W : Submodule ℂ (Fin n → ℂ)) (c : ℝ) (hc : 1 < c)
    (Φ : Matrix (Fin n) (Fin n) (RatFunc ℂ))
    (h1 : matInvZ Φ * Φ = 1) (h2 : Φ * matInvZ Φ = 1)
    (h3 : ∀ z : ℂ, z ≠ 0 → z ≠ (c : ℂ) → MatRegAt Φ z)
    (h4 : MatRegAt (linFac (c : ℂ) • Φ) (c : ℂ))
    (h5 : MatRegAt (matInvZ Φ) (c : ℂ))
    (h6 : ∀ v : Fin n → ℂ, Matrix.mulVec (matEvalAt (matInvZ Φ) (c : ℂ)) v ∈ W)
    (h7 : ∀ w ∈ W, Matrix.mulVec (matEvalAt (linFac (c : ℂ) • Φ) (c : ℂ)) w = 0) :
        let Jσ : Set (Matrix (Fin n) (Fin n) (RatFunc ℂ)) :=
          {h | (∀ z : ℂ, z ≠ 0 → z ≠ (c : ℂ) → MatRegAt h z) ∧
               matInvZ h = Φ * h * matInvZ Φ ∧
               MatRegAt (linFac (c : ℂ) • h) (c : ℂ) ∧
               (∀ v : Fin n → ℂ, Matrix.mulVec (matEvalAt (linFac (c : ℂ) • h) (c : ℂ)) v ∈ W) ∧
               (∀ w ∈ W, Matrix.mulVec (matEvalAt (linFac (c : ℂ) • h) (c : ℂ)) w = 0)}
        let Sc : Set (Fin n → RatFunc ℂ) :=
          {f | ∀ z : ℂ, z ≠ 0 → VecRegAt f z}
        let S' : Set (Fin n → RatFunc ℂ) :=
          {f | (∀ z : ℂ, z ≠ 0 → z ≠ (c : ℂ) → VecRegAt f z) ∧
               VecRegAt (linFac (c : ℂ) • f) (c : ℂ) ∧
               vecEvalAt (linFac (c : ℂ) • f) (c : ℂ) ∈ W}
        (∀ h : Matrix (Fin n) (Fin n) (RatFunc ℂ),
          (∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 → MatRegAt h z) →
          matInvZ h = Φ * h * matInvZ Φ →
          h ∈ Jσ) ∧
        (1 ∈ Jσ ∧
          (∀ h₁ ∈ Jσ, ∀ h₂ ∈ Jσ, h₁ + h₂ ∈ Jσ) ∧
          (∀ (a : ℂ), ∀ h ∈ Jσ, a • h ∈ Jσ) ∧
          (∀ h₁ ∈ Jσ, ∀ h₂ ∈ Jσ, h₁ * h₂ ∈ Jσ)) ∧
        (∀ E : Matrix (Fin n) (Fin n) ℂ,
          (∀ v : Fin n → ℂ, Matrix.mulVec E v ∈ W) →
          (∀ w ∈ W, Matrix.mulVec E w = 0) →
          ∃ h ∈ Jσ, matEvalAt (linFac (c : ℂ) • h) (c : ℂ) =
            (((c : ℂ) - (c : ℂ)⁻¹) ^ 2) • E) ∧
        (W ≠ ⊤ →
          (∀ h ∈ Jσ, ∀ f ∈ Sc, Matrix.mulVec h f ∈ S') ∧
          (∀ f ∈ S', ∃ g ∈ Sc, ∃ h ∈ Jσ, ∃ f₀ ∈ Sc,
            f = g + Matrix.mulVec h f₀)) := by
  intro Jσ Sc S'
  have hc0 : (c:ℂ) ≠ 0 := by
    exact_mod_cast (by linarith : c ≠ 0)
  have hcn : ‖(c:ℂ)‖ = c := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hci : (c:ℂ)⁻¹ ≠ (c:ℂ) := by
    intro e
    have := congrArg norm e
    rw [norm_inv, hcn] at this
    have : c⁻¹ < 1 := inv_lt_one_of_one_lt₀ hc
    linarith
  have hdisk : ∀ z : ℂ, ‖z‖ ≤ 1 → z ≠ (c:ℂ) := by
    rintro z hz rfl; rw [hcn] at hz; linarith
  have P1 : ∀ h : Matrix (Fin n) (Fin n) (RatFunc ℂ),
      (∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 → MatRegAt h z) →
      matInvZ h = Φ * h * matInvZ Φ → h ∈ Jσ := by
    intro h hr he
    have e : h = matInvZ Φ * matInvZ h * Φ := by
      rw [he]
      simp only [Matrix.mul_assoc]
      rw [h1, Matrix.mul_one, ← Matrix.mul_assoc, h1, Matrix.one_mul]
    have big : ∀ z : ℂ, z ≠ 0 → ¬ ‖z‖ ≤ 1 → MatRegAt (matInvZ h) z := by
      intro z hz hn
      refine (mv (mvinv hz (vm (hr _ (inv_ne_zero hz) ?_)))).1
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 hn))
    have hinv : (c:ℂ)⁻¹ ≠ 0 := inv_ne_zero hc0
    have hic : ‖(c:ℂ)⁻¹‖ ≤ 1 := by
      rw [norm_inv, hcn]; exact inv_le_one_of_one_le₀ hc.le
    have Hc : MV (matInvZ h) (c:ℂ) (matEvalAt h (c:ℂ)⁻¹) := mvinv hc0 (vm (hr _ hinv hic))
    have key : MV (linFac (c:ℂ) • h) c (matEvalAt (matInvZ Φ) c * matEvalAt h (c:ℂ)⁻¹ *
        matEvalAt (linFac (c : ℂ) • Φ) c) := by
      have : linFac (c:ℂ) • h = matInvZ Φ * matInvZ h * (linFac (c:ℂ) • Φ) := by
        rw [Matrix.mul_smul, ← e]
      rw [this]
      exact mvmul (mvmul (vm h5) Hc) (vm h4)
    refine ⟨?_, he, (mv key).1, ?_, ?_⟩
    · intro z hz hzc
      by_cases hn : ‖z‖ ≤ 1
      · exact hr z hz hn
      · have hzi : z⁻¹ ≠ (c:ℂ) := by
          apply hdisk
          rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 hn))
        rw [e]
        exact (mv (mvmul (mvmul (mvinv hz (vm (h3 _ (inv_ne_zero hz) hzi))) (vm (big z hz hn)))
          (vm (h3 z hz hzc)))).1
    · intro v
      rw [(mv key).2, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      exact h6 _
    · intro w hw
      rw [(mv key).2, ← Matrix.mulVec_mulVec, h7 w hw, Matrix.mulVec_zero]
  have regd : ∀ h ∈ Jσ, ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 → MatRegAt h z :=
    fun h hh z hz hn => hh.1 z hz (hdisk z hn)
  have P3 : ∀ E : Matrix (Fin n) (Fin n) ℂ,
      (∀ v : Fin n → ℂ, Matrix.mulVec E v ∈ W) →
      (∀ w ∈ W, Matrix.mulVec E w = 0) →
      ∃ h ∈ Jσ, matEvalAt (linFac (c : ℂ) • h) (c : ℂ) = (((c : ℂ) - (c : ℂ)⁻¹) ^ 2) • E := by
    intro E hE1 hE2
    let s : RatFunc ℂ := linFac (c:ℂ)⁻¹ ^ 2 / linFac (c:ℂ)
    let r := s • E.map (algebraMap ℂ (RatFunc ℂ))
    let h := r + matInvZ Φ * matInvZ r * Φ
    have sreg : ∀ z : ℂ, z ≠ (c:ℂ) → MV r z (((z - (c:ℂ)⁻¹)^2 / (z - c)) • E) := by
      intro z hz
      refine mvsmul (rvdiv ?_ (rvlin _ _) (sub_ne_zero.2 hz)) (mvC E z)
      simpa [pow_two] using rvmul (rvlin (c:ℂ)⁻¹ z) (rvlin (c:ℂ)⁻¹ z)
    have fe : matInvZ h = Φ * h * matInvZ Φ := by
      simp only [h, miadd, mimul, miinv]
      rw [Matrix.mul_add, Matrix.add_mul, add_comm]
      congr 1
      simp only [Matrix.mul_assoc]
      rw [h2, Matrix.mul_one, ← Matrix.mul_assoc, h2, Matrix.one_mul]
    have PE : MatRegAt (Φ * r * matInvZ Φ) c := by
      have z0 : matEvalAt (linFac (c : ℂ) • Φ) c * E = 0 := by
        apply Matrix.toLin'.injective
        apply LinearMap.ext
        intro v
        rw [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, h7 _ (hE1 v)]
        simp
      have m := mvmul (vm h4) (mvC E (c:ℂ))
      rw [z0] at m
      obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
      let p : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) := W'.subtype ∘ₗ W'.projectionOnto W hW'.symm
      let Q := LinearMap.toMatrix' p
      have hQ : ∀ u, Q *ᵥ u = p u := fun u => by
        rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
      have hpW : ∀ u ∈ W, p u = 0 := fun u hu => by
        simp [p, Submodule.projectionOnto_apply_of_mem_right hW'.symm hu]
      have hpm : ∀ u, u - p u ∈ W := fun u => by
        rw [← Submodule.ker_projectionOnto hW'.symm, LinearMap.mem_ker, map_sub]
        simp only [p, LinearMap.comp_apply, Submodule.subtype_apply]
        rw [Submodule.projectionOnto_apply_left, sub_self]
      have EQ : E * Q = E := by
        apply Matrix.toLin'.injective
        apply LinearMap.ext
        intro u
        rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, hQ]
        have := hE2 _ (hpm u)
        rw [Matrix.mulVec_sub, sub_eq_zero] at this
        exact this.symm
      have Q0 : Q * matEvalAt (matInvZ Φ) c = 0 := by
        apply Matrix.toLin'.injective
        apply LinearMap.ext
        intro u
        rw [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, hQ, hpW _ (h6 u)]
        simp
      have m' := mvmul (vm h4) (mvC E (c:ℂ))
      rw [z0] at m'
      have m1 : MatRegAt (Φ * E.map (algebraMap ℂ (RatFunc ℂ))) c := by
        intro i j
        have hh := rvdivlin (m' i j)
        rwa [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ (linne _)] at hh
      have m2 := mvmul (mvC Q (c:ℂ)) (vm h5)
      rw [Q0] at m2
      have m3 := mvmul (vm m1) m2
      rw [Matrix.mul_zero] at m3
      have split : Φ * r * matInvZ Φ = (linFac (c:ℂ)⁻¹ ^ 2) • (Matrix.of fun i j =>
          (Φ * E.map (algebraMap ℂ (RatFunc ℂ)) * (Q.map (algebraMap ℂ (RatFunc ℂ)) * matInvZ Φ)) i j / linFac (c:ℂ)) := by
        have : Φ * E.map (algebraMap ℂ (RatFunc ℂ)) * (Q.map (algebraMap ℂ (RatFunc ℂ)) * matInvZ Φ)
            = Φ * E.map (algebraMap ℂ (RatFunc ℂ)) * matInvZ Φ := by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc (E.map _), ← Matrix.map_mul, EQ, Matrix.mul_assoc]
        rw [this]
        ext i j : 1
        simp only [r, s, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
        ring
      intro i j
      rw [split]
      have a1 : RV (linFac (c:ℂ)⁻¹ ^ 2) c (((c:ℂ) - (c:ℂ)⁻¹)^2) := by
        simpa [pow_two] using rvmul (rvlin (c:ℂ)⁻¹ c) (rvlin (c:ℂ)⁻¹ c)
      exact (rv (rvmul a1 (vr (rvdivlin (m3 i j))))).1
    have other : matInvZ Φ * matInvZ r * Φ = matInvZ (Φ * r * matInvZ Φ) := by
      simp only [mimul, miinv]
    have hci0 : (c:ℂ)⁻¹ ≠ 0 := inv_ne_zero hc0
    have rz : MV (matInvZ r) c 0 := by
      have := mvinv hc0 (sreg _ hci)
      simpa using this
    have key : MV (linFac (c:ℂ) • h) c ((((c : ℂ) - (c : ℂ)⁻¹) ^ 2) • E) := by
      have e1 : linFac (c:ℂ) • r = (linFac (c:ℂ)⁻¹ ^ 2) • E.map (algebraMap ℂ (RatFunc ℂ)) := by
        simp only [r, s, smul_smul]
        rw [mul_div_cancel₀ _ (linne _)]
      have a1 : RV (linFac (c:ℂ)⁻¹ ^ 2) c (((c:ℂ) - (c:ℂ)⁻¹)^2) := by
        simpa [pow_two] using rvmul (rvlin (c:ℂ)⁻¹ c) (rvlin (c:ℂ)⁻¹ c)
      have := mvadd (mvsmul a1 (mvC E (c:ℂ))) (mvmul (mvmul (vm h5) rz) (vm h4))
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero] at this
      simpa only [h, smul_add, e1, Matrix.mul_smul] using this
    refine ⟨h, ⟨?_, fe, (mv key).1, ?_, ?_⟩, (mv key).2⟩
    · intro z hz hzc
      by_cases hzi : z = (c:ℂ)⁻¹
      · have : MatRegAt (matInvZ (Φ * r * matInvZ Φ)) z := by
          refine (mv (mvinv hz (vm ?_))).1
          rw [hzi, inv_inv]; exact PE
        simp only [h, other]
        exact (mv (mvadd (sreg z hzc) (vm this))).1
      · have hzi' : z⁻¹ ≠ (c:ℂ) := fun e => hzi (by rw [← e, inv_inv])
        exact (mv (mvadd (sreg z hzc) (mvmul (mvmul (mvinv hz (vm (h3 _ (inv_ne_zero hz) hzi')))
          (mvinv hz (sreg _ hzi'))) (vm (h3 z hz hzc))))).1
    · intro v
      rw [(mv key).2, Matrix.smul_mulVec]
      exact W.smul_mem _ (hE1 v)
    · intro w hw
      rw [(mv key).2, Matrix.smul_mulVec, hE2 w hw, smul_zero]
  refine ⟨P1, ⟨?_, ?_, ?_, ?_⟩, P3, ?_⟩
  · apply P1
    · intro z _ _
      have : (1 : Matrix (Fin n) (Fin n) (RatFunc ℂ)) = (1 : Matrix (Fin n) (Fin n) ℂ).map (algebraMap ℂ (RatFunc ℂ)) := by
        rw [Matrix.map_one _ (map_zero _) (map_one _)]
      rw [this]; exact (mv (mvC _ z)).1
    · rw [Matrix.mul_one, h2, mi_eq, map_one]
  · intro a ha b hb
    apply P1
    · exact fun z hz hn => (mv (mvadd (vm (regd a ha z hz hn)) (vm (regd b hb z hz hn)))).1
    · rw [miadd, ha.2.1, hb.2.1, Matrix.mul_add, Matrix.add_mul]
  · intro a h hh
    apply P1
    · intro z hz hn
      exact (mv (fun i j => by
        have := rvmul (rvC a z) (vm (regd h hh z hz hn) i j)
        rwa [← Algebra.smul_def] at this : MV (a • h) z (a • matEvalAt h z))).1
    · have : matInvZ (a • h) = a • matInvZ h := by
        simp only [mi_eq, map_smul]
      rw [this, hh.2.1, Matrix.mul_smul, Matrix.smul_mul]
  · intro a ha b hb
    apply P1
    · exact fun z hz hn => (mv (mvmul (vm (regd a ha z hz hn)) (vm (regd b hb z hz hn)))).1
    · rw [mimul, ha.2.1, hb.2.1]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (matInvZ Φ) Φ, h1, Matrix.one_mul]
  · intro hW
    have hf : ∀ h ∈ Jσ, ∀ f ∈ Sc, Matrix.mulVec h f ∈ S' := by
      intro h hh f hf
      have k := vvm (vm hh.2.2.1) (fun i => vr (hf c hc0 i))
      rw [Matrix.smul_mulVec] at k
      refine ⟨fun z hz hzc => (vve (vvm (vm (hh.1 z hz hzc)) (fun i => vr (hf z hz i)))).1,
        (vve k).1, ?_⟩
      rw [(vve k).2]; exact hh.2.2.2.1 _
    refine ⟨hf, ?_⟩
    intro f hfS
    obtain ⟨v, hv⟩ : ∃ v, v ∉ W := by
      by_contra hh
      push Not at hh
      exact hW (Submodule.eq_top_iff'.2 hh)
    obtain ⟨φ, hφv, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv inferInstance
    let w := vecEvalAt (linFac (c : ℂ) • f) (c : ℂ)
    have hd : ((c : ℂ) - (c : ℂ)⁻¹) ^ 2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hci.symm)
    let L : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) := φ.smulRight ((φ v)⁻¹ • (((c : ℂ) - (c : ℂ)⁻¹) ^ 2)⁻¹ • w)
    have hL : ∀ u, LinearMap.toMatrix' L *ᵥ u = L u := fun u => by
      rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    obtain ⟨h, hh, hres⟩ := P3 (LinearMap.toMatrix' L)
      (fun u => by
        rw [hL]
        exact W.smul_mem _ (W.smul_mem _ (W.smul_mem _ hfS.2.2)))
      (fun u hu => by
        have : φ u = 0 := by
          have : φ u ∈ W.map φ := Submodule.mem_map_of_mem hu
          rwa [hφ, Submodule.mem_bot] at this
        rw [hL]; simp [L, this])
    let f0 : Fin n → RatFunc ℂ := fun i => algebraMap ℂ (RatFunc ℂ) (v i)
    have f0S : f0 ∈ Sc := fun z _ i => (rv (rvC _ z)).1
    refine ⟨f - h *ᵥ f0, ?_, h, hh, f0, f0S, by rw [sub_add_cancel]⟩
    intro z hz i
    have hm := hf h hh f0 f0S
    by_cases hzc : z = (c:ℂ)
    · subst hzc
      have a1 : RV ((linFac (c : ℂ) • f) i) c (w i) := vr (hfS.2.1 i)
      have a2 := vvm (vm hh.2.2.1) (f := f0) (fun i => rvC (v i) (c:ℂ))
      rw [hres, Matrix.smul_mulVec (((c : ℂ) - (c : ℂ)⁻¹) ^ 2), hL] at a2
      have e : (((c : ℂ) - (c : ℂ)⁻¹) ^ 2) • L v = w := by
        simp only [L, LinearMap.smulRight_apply]
        rw [smul_inv_smul₀ hφv, smul_inv_smul₀ hd]
      rw [e, Matrix.smul_mulVec] at a2
      have a3 := rvsub a1 (a2 i)
      rw [sub_self] at a3
      have a4 := rvdivlin a3
      simpa only [Pi.smul_apply, smul_eq_mul, ← mul_sub, Pi.sub_apply,
        mul_div_cancel_left₀ _ (linne _)] using a4
    · exact (rv (rvsub (vr (hfS.1 z hz hzc i)) (vr (hm.1 z hz hzc i)))).1

end OMA_H_S

open OMA_H_S OMA.S_arxiv_1804_00336 Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_1804_00336.main := by
  refine ⟨part, ?_⟩
  intro c hc W Φ
  have hc0 : (c:ℂ) ≠ 0 := by
    exact_mod_cast (by linarith : c ≠ 0)
  have hcc : (1:ℂ) - c * c ≠ 0 := by
    have : (1:ℝ) - c * c ≠ 0 := by nlinarith
    exact_mod_cast this
  have hX := RatFunc.X_ne_zero (K := ℂ)
  have l1 : linFac (c:ℂ) ≠ 0 := linne _
  have l2 : 1 - algebraMap ℂ (RatFunc ℂ) c * RatFunc.X ≠ 0 := by
    intro e
    have := (rv (rvsub (rvC 1 0) (rvmul (rvC (c:ℂ) 0) (rvX 0)))).2
    rw [map_one, e, ← map_zero (algebraMap ℂ (RatFunc ℂ)), (rv (rvC 0 0)).2] at this
    simp at this
  let φ : RatFunc ℂ := (1 - algebraMap ℂ (RatFunc ℂ) c * RatFunc.X) / linFac c
  have iφ : invZ φ = linFac c / (1 - algebraMap ℂ (RatFunc ℂ) c * RatFunc.X) := by
    simp only [φ, linFac, map_div₀, map_sub, map_one, map_mul, AlgHom.commutes, invX]
    have l3 : RatFunc.X⁻¹ - algebraMap ℂ (RatFunc ℂ) c ≠ 0 := by
      have : RatFunc.X⁻¹ - algebraMap ℂ (RatFunc ℂ) c = (1 - algebraMap ℂ (RatFunc ℂ) c * RatFunc.X) / RatFunc.X := by
        field_simp
      rw [this]; exact div_ne_zero l2 hX
    rw [div_eq_div_iff l3 l2]
    field_simp
  have miΦ : matInvZ Φ = diagonal ![invZ φ, 1] := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [matInvZ, Φ, φ]
  have e1 : matInvZ Φ * Φ = 1 := by
    rw [miΦ, iφ]
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [Φ, Matrix.mul_apply, Fin.sum_univ_two, diagonal, l1, l2]
    all_goals (rw [← RatFunc.algebraMap_eq_C]; exact l2)
  have e2 : Φ * matInvZ Φ = 1 := mul_eq_one_comm.1 e1
  have e3 : ∀ z : ℂ, z ≠ 0 → z ≠ (c : ℂ) → MatRegAt Φ z := by
    intro z _ hz i j
    have a : RV φ z ((1 - c * z) / (z - c)) :=
      rvdiv (rvsub (by simpa using rvC 1 z) (rvmul (rvC _ z) (rvX z))) (rvlin _ _) (sub_ne_zero.2 hz)
    fin_cases i <;> fin_cases j
    · exact (rv a).1
    · exact (rv (by simpa [Φ, diagonal] using rvC 0 z : RV (Φ 0 1) z 0)).1
    · exact (rv (by simpa [Φ, diagonal] using rvC 0 z : RV (Φ 1 0) z 0)).1
    · exact (rv (by simpa [Φ, diagonal] using rvC 1 z : RV (Φ 1 1) z 1)).1
  have m4 : MV (linFac (c:ℂ) • Φ) c (diagonal ![1 - c * c, 0]) := by
    intro i j
    fin_cases i <;> fin_cases j
    · have : (linFac (c:ℂ) • Φ) 0 0 = 1 - algebraMap ℂ (RatFunc ℂ) c * RatFunc.X := by
        simp [Φ, mul_div_cancel₀ _ l1]
      simp only [Fin.zero_eta, this]
      simpa using rvsub (rvC 1 (c:ℂ)) (rvmul (rvC (c:ℂ) c) (rvX c))
    · simpa [Φ, diagonal] using rvC 0 (c:ℂ)
    · simpa [Φ, diagonal] using rvC 0 (c:ℂ)
    · have : (linFac (c:ℂ) • Φ) 1 1 = linFac c := by simp [Φ]
      simp only [Fin.mk_one, this]
      simpa using rvlin (c:ℂ) c
  have m5 : MV (matInvZ Φ) c (diagonal ![0, 1]) := by
    rw [miΦ, iφ]
    intro i j
    fin_cases i <;> fin_cases j
    · have a := rvdiv (rvlin (c:ℂ) c) (rvsub (rvC 1 (c:ℂ)) (rvmul (rvC (c:ℂ) c) (rvX c))) hcc
      simpa [diagonal] using a
    · simpa [diagonal] using rvC 0 (c:ℂ)
    · simpa [diagonal] using rvC 0 (c:ℂ)
    · simpa [diagonal] using rvC 1 (c:ℂ)
  have memW : ∀ u : Fin 2 → ℂ, u 0 = 0 → u ∈ W := by
    intro u hu
    refine Submodule.mem_span_singleton.2 ⟨u 1, ?_⟩
    ext i; fin_cases i <;> simp [hu]
  have W0 : ∀ u ∈ W, u 0 = 0 := by
    intro u hu
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hu
    simp
  have e6 : ∀ v : Fin 2 → ℂ, Matrix.mulVec (matEvalAt (matInvZ Φ) (c : ℂ)) v ∈ W := by
    intro v; rw [(mv m5).2]; apply memW; simp [mulVec_diagonal]
  have e7 : ∀ w ∈ W, Matrix.mulVec (matEvalAt (linFac (c : ℂ) • Φ) (c : ℂ)) w = 0 := by
    intro w hw; rw [(mv m4).2]; ext i; fin_cases i <;> simp [mulVec_diagonal, W0 w hw]
  have hW : W ≠ ⊤ := by
    intro e
    have : (Pi.single 0 1 : Fin 2 → ℂ) ∈ W := by rw [e]; trivial
    simpa using W0 _ this
  refine ⟨hW, e1, e2, e3, (mv m4).1, (mv m5).1, e6, e7, ?_⟩
  let E : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 0 1
  obtain ⟨h, hh, hres⟩ := (part 2 W c hc Φ e1 e2 e3 (mv m4).1 (mv m5).1 e6 e7).2.2.1 E
    (fun v => by apply memW; simp [E, mulVec, dotProduct, Fin.sum_univ_two, Matrix.single_apply])
    (fun w hw => by
      ext i; fin_cases i <;> simp [E, mulVec, dotProduct, Fin.sum_univ_two, Matrix.single_apply, W0 w hw])
  refine ⟨h, hh.1, hh.2.1, hh.2.2.1, ?_⟩
  rw [hres]
  intro e
  have := congrFun (congrFun e 1) 0
  have hci : (c:ℂ) - (c:ℂ)⁻¹ ≠ 0 := by
    intro h0
    apply hcc
    have : (c:ℂ) * c = 1 := by
      field_simp at h0; linear_combination h0
    rw [this, sub_self]
  simp [E, hci] at this
