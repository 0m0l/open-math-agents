import OMAStatements.S_mo_67948
import Mathlib

open OMA.S_mo_67948

theorem OMA.solution : type_of% @OMA.S_mo_67948.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R A _ _ _ inv h1 hmul hinv hfix
    have hinv_u : ∀ x : Aˣ, (x : A) * inv (x : A) =
        algebraMap R A (1 : R) → inv (x : A) * (x : A) = 1 := fun x hx ↦ by
      rw [map_one] at hx
      have hleft : inv (x : A) = ↑x⁻¹ := by
        calc inv (x : A) = (↑x⁻¹ * (x : A)) * inv (x : A) := by simp
          _ = ↑x⁻¹ * ((x : A) * inv (x : A)) := by rw [mul_assoc]
          _ = ↑x⁻¹ := by rw [hx, mul_one]
      rw [hleft, Units.inv_mul]
    have hmul_mem : ∀ {x y : Aˣ}, x ∈ GU R A inv → y ∈ GU R A inv → x * y ∈ GU R A inv := by
      rintro x y ⟨cx, hx⟩ ⟨cy, hy⟩
      refine ⟨cx * cy, ?_⟩
      push_cast
      rw [hmul, mul_assoc, ← mul_assoc (y : A), hy,
        Algebra.commutes (cy : R) (inv (x : A)), ← mul_assoc, hx, ← map_mul]
    have hinv_mem : ∀ {x : Aˣ}, x ∈ GU R A inv → x⁻¹ ∈ GU R A inv := by
      rintro x ⟨c, hx⟩
      refine ⟨c⁻¹, ?_⟩
      have hright : (x : A) * (inv (x : A) * algebraMap R A (c⁻¹ : Rˣ)) = 1 := by
        rw [← mul_assoc, hx, ← map_mul, Units.mul_inv, map_one]
      have hxi : (↑x⁻¹ : A) = inv (x : A) * algebraMap R A (c⁻¹ : Rˣ) := by
        calc (↑x⁻¹ : A) = (↑x⁻¹ : A) * ((x : A) * (inv (x : A) * algebraMap R A (c⁻¹ : Rˣ))) := by
                rw [hright, mul_one]
          _ = ((↑x⁻¹ : A) * (x : A)) * (inv (x : A) * algebraMap R A (c⁻¹ : Rˣ)) := by rw [mul_assoc]
          _ = inv (x : A) * algebraMap R A (c⁻¹ : Rˣ) := by simp
      rw [hxi, hmul, hfix, hinv, Algebra.commutes ((c⁻¹ : Rˣ) : R) (x : A), mul_assoc,
        ← mul_assoc (inv (x : A))]
      have h2' : inv (x : A) * (algebraMap R A (c⁻¹ : Rˣ) * (x : A)) = 1 := by
        calc inv (x : A) * (algebraMap R A (c⁻¹ : Rˣ) * (x : A))
            = (inv (x : A) * algebraMap R A (c⁻¹ : Rˣ)) * (x : A) := (mul_assoc _ _ _).symm
          _ = (↑x⁻¹ : A) * (x : A) := by rw [← hxi]
          _ = 1 := Units.inv_mul x
      calc inv (x : A) * algebraMap R A (c⁻¹ : Rˣ) * ((x : A) * algebraMap R A (c⁻¹ : Rˣ))
          = (inv (x : A) * (algebraMap R A (c⁻¹ : Rˣ) * (x : A))) * algebraMap R A (c⁻¹ : Rˣ) := by
              simp only [mul_assoc]
        _ = 1 * algebraMap R A (c⁻¹ : Rˣ) := by rw [h2']
        _ = algebraMap R A (c⁻¹ : Rˣ) := one_mul _
    let G : Subgroup Aˣ :=
      { carrier := GU R A inv
        one_mem' := ⟨1, by simp [h1]⟩
        mul_mem' := hmul_mem
        inv_mem' := hinv_mem }
    refine ⟨G, rfl, fun hinj ↦ ?_⟩
    have huniq : ∀ (x : G) (c1 c2 : Rˣ),
        ((x : Aˣ) : A) * inv ((x : Aˣ) : A) = algebraMap R A (c1 : R) →
        ((x : Aˣ) : A) * inv ((x : Aˣ) : A) = algebraMap R A (c2 : R) →
        c1 = c2 := fun _ _ _ h1' h2' ↦ Units.ext (hinj (h1'.symm.trans h2'))
    let νfun : G → Rˣ := fun x ↦ Classical.choose x.2
    have hνspec : ∀ x : G, ((x : Aˣ) : A) * inv ((x : Aˣ) : A) = algebraMap R A (νfun x : R) :=
      fun x ↦ Classical.choose_spec x.2
    let ν : G →* Rˣ :=
      { toFun := νfun
        map_one' := huniq 1 (νfun 1) 1 (hνspec 1) (by simp [h1])
        map_mul' := fun x y ↦ huniq (x * y) (νfun (x * y)) (νfun x * νfun y) (hνspec (x * y)) (by
          push_cast
          rw [hmul, mul_assoc, ← mul_assoc ((y : Aˣ) : A), hνspec y,
            Algebra.commutes (νfun y : R) (inv ((x : Aˣ) : A)), ← mul_assoc, hνspec x, ← map_mul]) }
    refine ⟨ν, hνspec, fun x ↦ ?_⟩
    rw [MonoidHom.mem_ker]
    constructor
    · intro h1'; rw [hνspec x, show νfun x = 1 from h1']; simp
    · intro h1'; exact huniq x (ν x) 1 (hνspec x) (by simpa using h1')
  · intro M c hc hMM
    have hdet := congrArg Matrix.det hMM
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_smul, Fintype.card_fin,
      Matrix.det_one, mul_one] at hdet
    have hnsq : (Complex.normSq M.det : ℂ) = (c ^ 2 : ℂ) := by
      rw [← Complex.mul_conj, show star M.det = starRingEnd ℂ M.det from rfl] at *
      exact hdet
    have hreal : Complex.normSq M.det = c ^ 2 := by exact_mod_cast hnsq
    refine ⟨hreal, fun hc1 ↦ ?_⟩
    rw [hc1, one_pow] at hreal
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    have : M.det.re ^ 2 + M.det.im ^ 2 = 1 := by
      simpa [Complex.normSq_apply, sq] using hreal
    rw [this, Real.sqrt_one]
  · intro n a hn
    constructor
    · intro h; nlinarith
    · rintro rfl; simp
  · intro ι s n a
    rw [Finset.mul_sum]
