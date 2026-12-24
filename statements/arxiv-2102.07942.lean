import Mathlib

/-!
# The special K-types and their Dirac signs for Sp(12, R), k = 2

Source: Chao-Ping Dong and Kayue Daniel Wong, *Dirac index of some unitary representations of
Sp(2n, R) and SO*(2n)*, https://arxiv.org/abs/2102.07942 , Example eg-sp12 and
Table table-sign-X-Sp12 (Section 3, unipotent modules X(r, s; epsilon, eta) of Sp(2n, R)).
Credit: @pankajarm

Setting (from the paper): n = 6, k = 2, infinitesimal character
Lambda = (4, 3, 2, 1, 0, -1), rho_c = (5/2, 3/2, 1/2, -1/2, -3/2, -5/2) (the paper's
rho_c = ((n-1)/2, ..., -(n-1)/2)), r + s = 4, u + v = 2. A special K-type is
tau = w Lambda - rho_c with w Lambda = (i_1, ..., i_u, 2, 1, 0, -1, -j_v, ..., -j_1), and the
paper defines, with j'_t = j_t - k,
  M(tau) = j'_1 + ... + j'_v + r (epsilon + v) + r (r-1)/2,
  N(tau) = j'_1 + ... + j'_v + s (eta + v) + s (s-1)/2 + n (n+1)/2;
the sign of E_tau is (-1)^M(tau) and that of E_(-w_0^K tau) is (-1)^N(tau).

What is stated: (1) the four displayed identities tau_i = w_i Lambda - rho_c, with
w_1 Lambda = (4,3,2,1,0,-1), w_2 Lambda = (3,2,1,0,-1,-4), w_3 Lambda = (4,2,1,0,-1,-3),
w_4 Lambda = (2,1,0,-1,-3,-4); (2) every entry of the sign table: for r = 4, 3, 2, 1, 0
(s = 4 - r) and epsilon, eta in {0, 1}, the parities of M(tau_1..tau_4) and of
N(tau_1..tau_4) are the table entries, where tau_1..tau_4 have
(v, sum of j') = (0, 0), (1, 2), (1, 1), (2, 3).
Reading choices: parities are compared as natural numbers mod 2; the table entry eps + 1
is read mod 2. r (r-1)/2 is exact natural division (r (r-1) is even).
Asks left out: the representation-theoretic meaning of the signs (taken from the paper).
How it is settled: proved by direct computation.
-/

namespace OMA.S_arxiv_2102_07942

/-- `M(tau)` for `tau` with `v` and `J = j'_1 + ... + j'_v`. -/
def M (r ε v J : ℕ) : ℕ := J + r * (ε + v) + r * (r - 1) / 2

/-- `N(tau)` for `tau` with `v` and `J = j'_1 + ... + j'_v`, for Sp(2n, R) with n = 6. -/
def N (s η v J : ℕ) : ℕ := J + s * (η + v) + s * (s - 1) / 2 + 6 * (6 + 1) / 2

/-- `rho_c` for Sp(12, R). -/
def rhoc : Fin 6 → ℚ := ![5/2, 3/2, 1/2, -1/2, -3/2, -5/2]

/-- The row of the table for `r` (and `s = 4 - r`): the parities of
`M(tau_1), ..., M(tau_4), N(tau_1), ..., N(tau_4)`. -/
def row (r ε η : ℕ) : List ℕ :=
  [M r ε 0 0, M r ε 1 2, M r ε 1 1, M r ε 2 3,
    N (4 - r) η 0 0, N (4 - r) η 1 2, N (4 - r) η 1 1, N (4 - r) η 2 3].map (· % 2)

theorem main :
    (![4, 3, 2, 1, 0, -1] - rhoc = ![3/2, 3/2, 3/2, 3/2, 3/2, 3/2] ∧
     ![3, 2, 1, 0, -1, -4] - rhoc = ![1/2, 1/2, 1/2, 1/2, 1/2, -3/2] ∧
     ![4, 2, 1, 0, -1, -3] - rhoc = ![3/2, 1/2, 1/2, 1/2, 1/2, -1/2] ∧
     ![2, 1, 0, -1, -3, -4] - rhoc = ![-1/2, -1/2, -1/2, -1/2, -3/2, -3/2]) ∧
    ∀ ε η : ℕ, ε ≤ 1 → η ≤ 1 →
      row 4 ε η = [0, 0, 1, 1, 1, 1, 0, 0] ∧
      row 3 ε η = [(ε + 1) % 2, ε, (ε + 1) % 2, ε, (η + 1) % 2, η, (η + 1) % 2, η] ∧
      row 2 ε η = [1, 1, 0, 0, 0, 0, 1, 1] ∧
      row 1 ε η = [ε, (ε + 1) % 2, ε, (ε + 1) % 2, η, (η + 1) % 2, η, (η + 1) % 2] ∧
      row 0 ε η = [0, 0, 1, 1, 1, 1, 0, 0] := by
  sorry

end OMA.S_arxiv_2102_07942
