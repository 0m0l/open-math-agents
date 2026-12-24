import OMAStatements.S_arxiv_2406_14346
import Mathlib

namespace OMA.P2406

noncomputable def φ : FreeGroup (Fin 2) →* Multiplicative ℤ :=
  FreeGroup.lift (fun _ : Fin 2 => Multiplicative.ofAdd (1 : ℤ))

def H : Subgroup (FreeGroup (Fin 2)) :=
  Subgroup.closure (Set.range fun n : ℤ =>
    (FreeGroup.of (0 : Fin 2)) ^ n * (FreeGroup.of (1 : Fin 2)) ^ (-n))

lemma gen_mem (n : ℤ) :
    (FreeGroup.of (0 : Fin 2)) ^ n * (FreeGroup.of (1 : Fin 2)) ^ (-n) ∈ H :=
  Subgroup.subset_closure ⟨n, rfl⟩

lemma conj_y (h : FreeGroup (Fin 2)) (hh : h ∈ H) :
    FreeGroup.of 1 * h * (FreeGroup.of 1)⁻¹ ∈ H ∧
      (FreeGroup.of 1)⁻¹ * h * FreeGroup.of 1 ∈ H := by
  induction hh using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨n, rfl⟩ := hg
    constructor
    · have e : FreeGroup.of (1 : Fin 2) * ((FreeGroup.of (0 : Fin 2)) ^ n *
          (FreeGroup.of (1 : Fin 2)) ^ (-n)) * (FreeGroup.of 1)⁻¹ =
          ((FreeGroup.of (0 : Fin 2)) ^ (1 : ℤ) * (FreeGroup.of (1 : Fin 2)) ^ (-(1 : ℤ)))⁻¹ *
          ((FreeGroup.of (0 : Fin 2)) ^ (n + 1) * (FreeGroup.of (1 : Fin 2)) ^ (-(n + 1))) := by
        group
      rw [e]
      exact H.mul_mem (H.inv_mem (gen_mem 1)) (gen_mem (n + 1))
    · have e : (FreeGroup.of (1 : Fin 2))⁻¹ * ((FreeGroup.of (0 : Fin 2)) ^ n *
          (FreeGroup.of (1 : Fin 2)) ^ (-n)) * FreeGroup.of 1 =
          ((FreeGroup.of (0 : Fin 2)) ^ (-1 : ℤ) * (FreeGroup.of (1 : Fin 2)) ^ (-(-1 : ℤ)))⁻¹ *
          ((FreeGroup.of (0 : Fin 2)) ^ (n - 1) * (FreeGroup.of (1 : Fin 2)) ^ (-(n - 1))) := by
        group
      rw [e]
      exact H.mul_mem (H.inv_mem (gen_mem (-1))) (gen_mem (n - 1))
  | one => simp [H.one_mem]
  | mul a b _ _ ha hb =>
    constructor
    · have e : FreeGroup.of (1 : Fin 2) * (a * b) * (FreeGroup.of 1)⁻¹ =
          (FreeGroup.of 1 * a * (FreeGroup.of 1)⁻¹) * (FreeGroup.of 1 * b * (FreeGroup.of 1)⁻¹) := by
        group
      rw [e]; exact H.mul_mem ha.1 hb.1
    · have e : (FreeGroup.of (1 : Fin 2))⁻¹ * (a * b) * FreeGroup.of 1 =
          ((FreeGroup.of 1)⁻¹ * a * FreeGroup.of 1) * ((FreeGroup.of 1)⁻¹ * b * FreeGroup.of 1) := by
        group
      rw [e]; exact H.mul_mem ha.2 hb.2
  | inv a _ ha =>
    constructor
    · have e : FreeGroup.of (1 : Fin 2) * a⁻¹ * (FreeGroup.of 1)⁻¹ =
          (FreeGroup.of 1 * a * (FreeGroup.of 1)⁻¹)⁻¹ := by group
      rw [e]; exact H.inv_mem ha.1
    · have e : (FreeGroup.of (1 : Fin 2))⁻¹ * a⁻¹ * FreeGroup.of 1 =
          ((FreeGroup.of 1)⁻¹ * a * FreeGroup.of 1)⁻¹ := by group
      rw [e]; exact H.inv_mem ha.2

lemma conj_pow (k : ℤ) : ∀ h ∈ H,
    (FreeGroup.of (1 : Fin 2)) ^ k * h * (FreeGroup.of 1) ^ (-k) ∈ H := by
  induction k using Int.induction_on with
  | zero => intro h hh; simp [hh]
  | succ k ih =>
    intro h hh
    have e : (FreeGroup.of (1 : Fin 2)) ^ ((k : ℤ) + 1) * h * (FreeGroup.of 1) ^ (-((k : ℤ) + 1)) =
        FreeGroup.of 1 * ((FreeGroup.of (1 : Fin 2)) ^ (k : ℤ) * h * (FreeGroup.of 1) ^ (-(k : ℤ))) *
          (FreeGroup.of 1)⁻¹ := by group
    rw [e]; exact (conj_y _ (ih h hh)).1
  | pred k ih =>
    intro h hh
    have e : (FreeGroup.of (1 : Fin 2)) ^ (-(k : ℤ) - 1) * h * (FreeGroup.of 1) ^ (-(-(k : ℤ) - 1)) =
        (FreeGroup.of 1)⁻¹ * ((FreeGroup.of (1 : Fin 2)) ^ (-(k : ℤ)) * h *
          (FreeGroup.of 1) ^ (-(-(k : ℤ)))) * FreeGroup.of 1 := by group
    rw [e]; exact (conj_y _ (ih h hh)).2

lemma key (w : FreeGroup (Fin 2)) : w * (FreeGroup.of (1 : Fin 2)) ^ (-(Multiplicative.toAdd (φ w))) ∈ H := by
  induction w using FreeGroup.induction_on with
  | C1 => simp [H.one_mem]
  | of i =>
    fin_cases i
    · simpa [φ] using gen_mem 1
    · simp [φ, H.one_mem]
  | inv_of i _ =>
    fin_cases i
    · simpa [φ] using gen_mem (-1)
    · simp [φ, H.one_mem]
  | mul u v hu hv =>
    have e : u * v * (FreeGroup.of (1 : Fin 2)) ^ (-(Multiplicative.toAdd (φ (u * v)))) =
        (u * (FreeGroup.of (1 : Fin 2)) ^ (-(Multiplicative.toAdd (φ u)))) *
        ((FreeGroup.of (1 : Fin 2)) ^ (Multiplicative.toAdd (φ u)) *
          (v * (FreeGroup.of (1 : Fin 2)) ^ (-(Multiplicative.toAdd (φ v)))) *
          (FreeGroup.of (1 : Fin 2)) ^ (-(Multiplicative.toAdd (φ u)))) := by
      rw [map_mul, toAdd_mul]
      group
    rw [e]
    exact H.mul_mem hu (conj_pow _ _ hv)

end OMA.P2406

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_14346.main := by
  apply le_antisymm
  · intro w hw
    have h := OMA.P2406.key w
    have h0 : Multiplicative.toAdd (OMA.P2406.φ w) = 0 := by
      rw [MonoidHom.mem_ker] at hw
      simp [OMA.P2406.φ, hw]
    rw [h0] at h
    simpa [OMA.P2406.H] using h
  · rw [Subgroup.closure_le]
    rintro _ ⟨n, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    simp
