import OMAStatements.S_mo_269150
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_269150.main := by
  intro C f hf hC ⟨M,hM⟩
  have hd := hf.deriv
  have hdd := hd.deriv
  let k := deriv (deriv f) 0
  have hk : ∀ z, deriv (deriv f) z = k := by
    intro z
    apply hdd.apply_eq_apply_of_bounded
    apply isBounded_iff_forall_norm_le.mpr
    exact ⟨M, fun _ ⟨x,hx⟩ => hx ▸ hM x⟩
  have hb (z : ℂ) : deriv f z = k*z + deriv f 0 := by
    have h (x : ℂ) : HasDerivAt (fun t => deriv f t - k*t) 0 x := by
      apply ((hd x).hasDerivAt.sub ((hasDerivAt_id' x).const_mul k)).congr_deriv
      simp [hk]
    have eq := is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt) (fun x => (h x).deriv) z 0
    linear_combination eq
  refine ⟨k/2, deriv f 0, f 0, ?_⟩
  rw [hC]
  have hh (x : ℂ) : HasDerivAt (fun t => f t - (k/2*t^2 + deriv f 0*t)) 0 x := by
    apply ((hf x).hasDerivAt.sub ((((hasDerivAt_id' x).pow 2).const_mul (k/2)).add ((hasDerivAt_id' x).const_mul (deriv f 0)))).congr_deriv
    rw [hb x]
    push_cast
    ring
  ext ⟨z,w⟩
  have eq := is_const_of_deriv_eq_zero (fun x => (hh x).differentiableAt) (fun x => (hh x).deriv) z 0
  have he : f z = k/2*z^2 + deriv f 0*z + f 0 := by linear_combination eq
  simp [he]
