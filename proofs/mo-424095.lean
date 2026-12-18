import OMAStatements.S_mo_424095
import Mathlib
-- Credit: @pankajarm

open scoped ComplexConjugate

namespace OMA.X424095

open OMA.S_mo_424095

theorem normD (x : D) : ‖x.val‖ ≤ 1 := by
  exact mem_closedBall_zero_iff.mp x.2

theorem normU (x : U) : ‖x.val‖ = 1 := by
  exact mem_sphere_zero_iff_norm.mp x.2

theorem memS3 (a b : ℂ) : (a, b) ∈ S3 ↔ max ‖a‖ ‖b‖ = 1 := by
  simp [Prod.norm_def]

theorem conj_mul_self_of_norm (z : ℂ) (h : ‖z‖ = 1) : conj z * z = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h]; simp

theorem mul_conj_self_of_norm (z : ℂ) (h : ‖z‖ = 1) : z * conj z = 1 := by
  rw [mul_comm]; exact conj_mul_self_of_norm z h

def fA (x : D × U) : S3 :=
  ⟨(x.1.val * conj x.2.val, x.2.val), by
    rw [memS3, norm_mul, Complex.norm_conj, normU, mul_one]
    exact max_eq_right (normD _)⟩

def fB (y : U × D) : S3 :=
  ⟨(y.1.val, conj y.1.val * y.2.val), by
    rw [memS3, norm_mul, Complex.norm_conj, normU, one_mul]
    exact max_eq_left (normD _)⟩

def fF : (D × U) ⊕ (U × D) → S3 := Sum.elim fA fB

theorem fF_cont : Continuous fF := by
  apply Continuous.sumElim
  · apply Continuous.subtype_mk
    fun_prop
  · apply Continuous.subtype_mk
    fun_prop

theorem fF_surj : Function.Surjective fF := by
  rintro ⟨⟨a, b⟩, hab⟩
  have h := (memS3 a b).mp hab
  have ha : ‖a‖ ≤ 1 := h ▸ le_max_left _ _
  have hb : ‖b‖ ≤ 1 := h ▸ le_max_right _ _
  by_cases hb1 : ‖b‖ = 1
  · refine ⟨.inl (⟨a * b, ?_⟩, ⟨b, ?_⟩), ?_⟩
    · simp [Metric.mem_closedBall, hb1, ha]
    · simpa [Metric.mem_sphere] using hb1
    · apply Subtype.ext
      simp only [fF, Sum.elim_inl, fA]
      rw [mul_assoc, mul_conj_self_of_norm b hb1, mul_one]
  · have ha1 : ‖a‖ = 1 := by
      rcases max_choice ‖a‖ ‖b‖ with h' | h'
      · rw [← h', h]
      · exact absurd (h' ▸ h) hb1
    refine ⟨.inr (⟨a, ?_⟩, ⟨a * b, ?_⟩), ?_⟩
    · simpa [Metric.mem_sphere] using ha1
    · simp [Metric.mem_closedBall, ha1, hb]
    · apply Subtype.ext
      simp only [fF, Sum.elim_inr, fB]
      rw [← mul_assoc, conj_mul_self_of_norm a ha1, one_mul]

theorem injA : Function.Injective (fun x => fF (.inl x)) := by
  rintro ⟨⟨x1, hx1⟩, ⟨x2, hx2⟩⟩ ⟨⟨y1, hy1⟩, ⟨y2, hy2⟩⟩ h
  simp only [fF, Sum.elim_inl, fA, Subtype.mk.injEq, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  subst h2
  have n2 : ‖x2‖ = 1 := by simpa [Metric.mem_sphere] using hx2
  have : x1 = y1 := by
    have := congrArg (· * x2) h1
    simp only [mul_assoc, conj_mul_self_of_norm x2 n2, mul_one] at this
    exact this
  subst this
  rfl

theorem injB : Function.Injective (fun y => fF (.inr y)) := by
  rintro ⟨⟨x1, hx1⟩, ⟨x2, hx2⟩⟩ ⟨⟨y1, hy1⟩, ⟨y2, hy2⟩⟩ h
  simp only [fF, Sum.elim_inr, fB, Subtype.mk.injEq, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  subst h1
  have n1 : ‖x1‖ = 1 := by simpa [Metric.mem_sphere] using hx1
  have : x2 = y2 := by
    have := congrArg (x1 * ·) h2
    simp only [← mul_assoc, mul_conj_self_of_norm x1 n1, one_mul] at this
    exact this
  subst this
  rfl

theorem glue (x : D × U) (y : U × D) :
    fF (.inl x) = fF (.inr y) ↔
      ‖x.1.val‖ = 1 ∧ y.1.val = x.1.val * conj x.2.val ∧ y.2.val = x.1.val := by
  obtain ⟨⟨x1, hx1⟩, ⟨x2, hx2⟩⟩ := x
  obtain ⟨⟨y1, hy1⟩, ⟨y2, hy2⟩⟩ := y
  have n2 : ‖x2‖ = 1 := by simpa [Metric.mem_sphere] using hx2
  have m1 : ‖y1‖ = 1 := by simpa [Metric.mem_sphere] using hy1
  simp only [fF, Sum.elim_inl, Sum.elim_inr, fA, fB, Subtype.mk.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    have nx1 : ‖x1‖ = 1 := by
      have := congrArg norm h1
      rwa [norm_mul, Complex.norm_conj, n2, mul_one, m1] at this
    refine ⟨nx1, h1.symm, ?_⟩
    have := congrArg (y1 * ·) h2
    simp only [← mul_assoc, mul_conj_self_of_norm y1 m1, one_mul] at this
    rw [← this, ← h1, mul_assoc, conj_mul_self_of_norm x2 n2, mul_one]
  · rintro ⟨nx1, h1, h2⟩
    subst y1; subst y2
    refine ⟨rfl, ?_⟩
    rw [map_mul, Complex.conj_conj, mul_comm (conj x1) x2, mul_assoc,
      conj_mul_self_of_norm x1 nx1, mul_one]

theorem sol :
    ∃ f : (D × U) ⊕ (U × D) → S3, Topology.IsQuotientMap f ∧
      Function.Injective (fun x => f (.inl x)) ∧
      Function.Injective (fun y => f (.inr y)) ∧
      ∀ (x : D × U) (y : U × D),
        f (.inl x) = f (.inr y) ↔
          ‖x.1.val‖ = 1 ∧ y.1.val = x.1.val * conj x.2.val ∧ y.2.val = x.1.val :=
  ⟨fF, Topology.IsQuotientMap.of_surjective_continuous fF_surj fF_cont, injA, injB, glue⟩

end OMA.X424095

theorem OMA.solution : type_of% @OMA.S_mo_424095.main := OMA.X424095.sol
