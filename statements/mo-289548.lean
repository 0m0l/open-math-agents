import Mathlib

/-!
# The operator of an integer map on l^2(N): closability and norm
Source: https://mathoverflow.net/questions/289548

For `m : N -> N` let `M` be the densely defined operator on `l^2(N)` with domain `c00` (finitely
supported sequences) and `M e_r = e_{m r}`. The asker conjectures that `M` is closable if (and only
if?) all fibres `E_r = m^{-1}{r}` are finite, and that `M` is bounded iff the fibre sizes are uniformly
bounded (with `‖M‖^2 < k`).

Claim formalised: for every linear partial operator `M` on `l^2(N)` with domain `c00` and
`M e_r = e_{m r}` (such an `M` exists and is unique, since the `e_r` form a basis of `c00`):
* `M` is closable (the closure of its graph is a graph) iff every fibre of `m` is finite;
* for every `C >= 0`: `‖M x‖ <= C ‖x‖` on the domain iff every finite set of integers on which `m` is
  constant has at most `C^2` elements. So `M` is bounded iff the fibre sizes are uniformly bounded,
  and the optimal bound is `‖M‖^2 = sup_r |E_r|` (sharper than the asker's `‖M‖^2 < k`).
-/

namespace OMA.S_mo_289548

/-- The finitely supported sequences inside `l^2(N)`. -/
def c00 : Submodule ℂ (lp (fun _ : ℕ => ℂ) 2) where
  carrier := {x | (Function.support (fun i => x i)).Finite}
  add_mem' := by
    intro a b ha hb
    exact (ha.union hb).subset (Function.support_add _ _)
  zero_mem' := by simp
  smul_mem' := by
    intro c a ha
    exact ha.subset (Function.support_const_smul_subset c _)

theorem main : ∀ (m : ℕ → ℕ) (M : (lp (fun _ : ℕ => ℂ) 2) →ₗ.[ℂ] (lp (fun _ : ℕ => ℂ) 2)),
    M.domain = c00 →
    (∀ (r : ℕ) (h : lp.single 2 r (1 : ℂ) ∈ M.domain),
      M ⟨lp.single 2 r (1 : ℂ), h⟩ = lp.single 2 (m r) (1 : ℂ)) →
    ((M.IsClosable ↔ ∀ r : ℕ, (m ⁻¹' {r}).Finite) ∧
    ∀ C : ℝ, 0 ≤ C →
      ((∀ x : M.domain, ‖M x‖ ≤ C * ‖(x : lp (fun _ : ℕ => ℂ) 2)‖) ↔
        ∀ s : Finset ℕ, (∀ a ∈ s, ∀ b ∈ s, m a = m b) → (s.card : ℝ) ≤ C ^ 2)) := by
  sorry

end OMA.S_mo_289548
