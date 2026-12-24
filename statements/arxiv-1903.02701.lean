import Mathlib

/-!
# Kahler-Einstein metric on SU(6)/S(U(2)xU(2)xU(2))

Lei Ni and Fangyang Zheng, *Kahler manifolds and cross quadratic bisectional curvature*,
Section 4 (Kahler C-spaces), the example M^12 = (A_5, Phi) with Phi = {alpha_2, alpha_4}
used to prove Theorem 1.8.
https://arxiv.org/abs/1903.02701

Setup from the paper. For sl_6 the positive roots are alpha_kl, 1 <= k < l <= 6, and
Delta^+_Phi is the set of all of them except alpha_12, alpha_34, alpha_56 (12 roots, so
n = 12). With the Chevalley basis H_ij = E_ii - E_jj the Killing form (trace form) is
B(H_ij, H_kl) = delta_ik + delta_jl - delta_il - delta_jk. By the criterion the paper
quotes (Lohove, Section 3.2), the invariant metric is Einstein iff, up to scaling,
g_alpha = sum over beta in Delta^+_Phi of B(alpha, beta). The paper then states
g_13 = g_14 = g_23 = g_24 = 2, g_35 = g_36 = g_45 = g_46 = 2,
g_15 = g_16 = g_25 = g_26 = 4.

What is stated (indices shifted to 0..5):
1. Delta^+_Phi has 12 elements;
2. for every alpha_kl in Delta^+_Phi the Einstein sum equals 2 * g_kl with g the table above,
   i.e. the table is the Einstein metric up to the scaling factor 2;
3. the table is the invariant Kahler metric g_(c1,c2) with c1 = c2 = 2, i.e.
   g_kl = 2 * (n_2(alpha_kl) + n_4(alpha_kl)), where n_i(alpha_kl) = 1 iff k <= i < l.

Credit: @pankajarm
-/

namespace OMA.S_arxiv_1903_02701

/-- `alpha_kl` (0-indexed) lies in Delta^+_Phi for Phi = {alpha_2, alpha_4} in sl_6. -/
def inPhi (k l : Fin 6) : Bool :=
  decide (k < l) && !(decide ((k, l) = (0, 1)) || decide ((k, l) = (2, 3)) ||
    decide ((k, l) = (4, 5)))

/-- Killing form on the coroots: `B(H_ij, H_kl)`. -/
def killing (i j k l : Fin 6) : ℤ :=
  (if i = k then 1 else 0) + (if j = l then 1 else 0) - (if i = l then 1 else 0) -
    (if j = k then 1 else 0)

/-- The Einstein sum `sum over beta in Delta^+_Phi of B(alpha_kl, beta)`. -/
def einsteinSum (k l : Fin 6) : ℤ :=
  ∑ a : Fin 6, ∑ b : Fin 6, if inPhi a b then killing k l a b else 0

/-- The metric components listed in the paper. -/
def gTable (k l : Fin 6) : ℤ :=
  if k.val ≤ 1 ∧ 4 ≤ l.val then 4 else 2

theorem main :
    ((Finset.univ : Finset (Fin 6 × Fin 6)).filter (fun p => inPhi p.1 p.2)).card = 12 ∧
    (∀ k l : Fin 6, inPhi k l → einsteinSum k l = 2 * gTable k l) ∧
    (∀ k l : Fin 6, inPhi k l →
      gTable k l = 2 * ((if k.val ≤ 1 ∧ 2 ≤ l.val then 1 else 0) +
        (if k.val ≤ 3 ∧ 4 ≤ l.val then 1 else 0))) := by
  sorry

end OMA.S_arxiv_1903_02701
