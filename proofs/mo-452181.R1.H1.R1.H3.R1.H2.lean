import OMAReductions.R_mo_452181_R1_H1_R1_H3_R1
import Mathlib

-- Reused by lts-wiki: OMA.R_mo_452181_R1_H1_R1_H3_R1.H2 states the same proposition as OMA.R_wp_rokhlin_s_R1_H2_R1_H3_R1.H2,
-- solved in proofs/wp-rokhlin-s.R1.H2.R1.H3.R1.H2.lean (LTS 0517269). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0517269ada12b7b8d0fde78a23e18abf2bae9788/proofs/wp-rokhlin-s.R1.H2.R1.H3.R1.H2.lean (via LTS Wiki)

theorem OMA.solution : OMA.R_mo_452181_R1_H1_R1_H3_R1.H2 := by
  intro Ω A _ _ _ _ _ _ _ _ T a ha
  let e : Equiv.Perm Ω := T.toEquiv
  have hm : ∀ k : ℤ, Measurable (⇑(e ^ k)) := by
    intro k
    induction k using Int.induction_on with
    | zero => simpa using measurable_id
    | succ i ih =>
      rw [zpow_add_one, Equiv.Perm.coe_mul]
      exact ih.comp T.measurable
    | pred i ih =>
      rw [zpow_sub_one, Equiv.Perm.coe_mul]
      exact ih.comp T.symm.measurable
  let S : (ℤ → A) ≃ₜ (ℤ → A) :=
    { toFun := fun x k => x (k+1)
      invFun := fun x k => x (k-1)
      left_inv := fun x => by funext k; simp
      right_inv := fun x => by funext k; simp
      continuous_toFun := continuous_pi fun k => continuous_apply _
      continuous_invFun := continuous_pi fun k => continuous_apply _ }
  have hS : ∀ (n : ℕ) (x : ℤ → A) (k : ℤ), (S^[n]) x k = x (k + n) := by
    intro n
    induction n with
    | zero => intro x k; simp
    | succ n ih =>
      intro x k
      rw [Function.iterate_succ_apply', show (S (S^[n] x)) k = (S^[n] x) (k+1) from rfl, ih]
      push_cast; ring_nf
  refine ⟨S, fun x k => a ((e ^ k) x), ?_, ?_, ?_, fun x k => rfl⟩
  · exact measurable_pi_iff.mpr fun k => ha.comp (hm k)
  · intro x; simp
  · intro n x
    funext k
    rw [hS]
    show a ((e ^ k) (T^[n] x)) = a ((e ^ (k + n)) x)
    have : (T^[n]) x = (e ^ n) x := by
      rw [← Equiv.Perm.iterate_eq_pow]; rfl
    rw [this, zpow_add, zpow_natCast]; rfl
