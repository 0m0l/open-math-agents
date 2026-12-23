import OMAStatements.S_mo_485479
import Mathlib

open OMA.S_mo_485479

theorem OMA.rot_symm {V : Type} (p δp : V → ℝ × ℝ) (v u : V) :
    rot p δp v u = rot p δp u v := by
  unfold rot cross normSq
  simp only [Prod.fst_sub, Prod.snd_sub]
  congr 1 <;> ring

theorem OMA.normSq_ne {a b : ℝ × ℝ} (h : a ≠ b) : normSq (b - a) ≠ 0 := by
  intro h0
  unfold normSq at h0
  simp only [Prod.fst_sub, Prod.snd_sub] at h0
  apply h
  have h1 : (b.1 - a.1) = 0 := by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
  have h2 : (b.2 - a.2) = 0 := by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
  exact Prod.ext (by linarith) (by linarith)

theorem OMA.main_aux :
    ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (p δp : V → ℝ × ℝ),
    G.Connected →
    (∃ v u, G.Adj v u) →
    (∀ v u, G.Adj v u → p v ≠ p u) →
    ((∀ v u w, G.Adj v u → G.Adj v w → rot p δp v u = rot p δp v w) ↔
      ∃ (ω : ℝ) (α : V → V → ℝ), ∀ v u, G.Adj v u →
        δp u - δp v = α v u • (p u - p v) + ω • J (p u - p v)) := by
  intro V _ _ G _ p δp hconn hedge hne
  constructor
  · intro hloc
    obtain ⟨v0, u0, h0⟩ := hedge
    set ω := rot p δp v0 u0 with hω
    let P : V → Prop := fun x => ∀ u, G.Adj x u → rot p δp x u = ω
    have hstep : ∀ a b (q : G.Walk a b), P a → P b := by
      intro a b q
      induction q with
      | nil => exact id
      | cons hac q ih =>
        intro ha
        apply ih
        intro w hw
        rw [hloc _ _ _ hw hac.symm, ← OMA.rot_symm]
        exact ha _ hac
    have hall : ∀ x, P x := by
      intro x
      obtain ⟨q⟩ := hconn.preconnected v0 x
      exact hstep _ _ q (fun u hu => hloc _ _ _ hu h0)
    refine ⟨ω, fun v u => ((p u - p v).1 * (δp u - δp v).1 + (p u - p v).2 * (δp u - δp v).2)
        / normSq (p u - p v), ?_⟩
    intro v u hvu
    have hN := OMA.normSq_ne (hne v u hvu)
    have hr := hall v u hvu
    rw [← hr]
    unfold rot cross J
    unfold normSq at hN ⊢
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, Prod.snd_sub, smul_eq_mul, Prod.smul_mk] at hN ⊢
      field_simp
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul, Prod.smul_mk] at hN ⊢
      field_simp
      ring
  · rintro ⟨ω, α, h⟩
    have key : ∀ v u, G.Adj v u → rot p δp v u = ω := by
      intro v u hvu
      have hN := OMA.normSq_ne (hne v u hvu)
      unfold rot
      rw [h v u hvu]
      unfold cross J
      unfold normSq at hN ⊢
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
        Prod.snd_sub, smul_eq_mul] at hN ⊢
      field_simp
      ring
    intro v u w hu hw
    rw [key _ _ hu, key _ _ hw]

theorem OMA.solution : type_of% @OMA.S_mo_485479.main := by
  exact OMA.main_aux
