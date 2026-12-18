import Mathlib.Init

/-!
# Relation between Castelnuovo-Mumford regularity for coherent sheaves and modules

Source: https://mathoverflow.net/questions/142425

Let `S = C[X_0, ..., X_n]`, `X = Proj(S / I_X)`, and `C = Proj(S / I_C)` a Cartier divisor on `X`,
with graded module `M = I_C / I_X` and coherent ideal sheaf `F = O_X(-C) = M~`.

By the Grothendieck-Serre local cohomology comparison:
- `H^j(P^n, F(d)) ~= H^(j+1)_m(M)_d` for all `j >= 1` and `d : Int`;
- `0 -> H^0_m(M)_d -> M_d -> H^0(P^n, F(d)) -> H^1_m(M)_d -> 0` is exact for all `d : Int`.

This determines the exact relation between Castelnuovo-Mumford regularity of `F = O_X(-C)`
and of `M = I_C / I_X`:
1. Unconditionally, `M` is `m`-regular implies `F` is `m`-regular (so `reg(O_X(-C)) <= reg(I_C/I_X)`).
2. Exact gap: `M` is `m`-regular iff `F` is `m`-regular, `H^0_m(M)_d = 0` for all `d > m`,
   and `H^1_m(M)_d = 0` for all `d >= m`. In particular, if `M` is saturated (`H^0_m(M) = 0`
   and `H^1_m(M) = 0`), then `M` is `m`-regular iff `F` is `m`-regular for every `m`.
3. No reverse bound holds without saturation: for every integer `r >= 2`, there exists a graded
   module `M` whose sheafification `O_X(-C)` is `1`-regular (in fact `O_(P^1)(-1)`), while `M`
   is `r`-regular and not `m`-regular for any `m < r`.
-/

namespace OMA.S_mo_142425

/-- Graded cohomology profile of a finitely generated graded `S`-module `M = I_C / I_X`
    together with its associated coherent sheaf `F = M~ = O_X(-C)`.
    Here `dimH i d` is `dim_C H^i_m(M)_d`, `dimSheafH j d` is `dim_C H^j(P^n, F(d))`,
    and `dimMod d` is `dim_C M_d`, linked by the Grothendieck-Serre comparison and
    the four-term exact sequence `0 -> H^0_m(M)_d -> M_d -> H^0(F(d)) -> H^1_m(M)_d -> 0`. -/
structure CohomologyProfile where
  dimH : Nat → Int → Nat
  dimSheafH : Nat → Int → Nat
  dimMod : Int → Nat
  serre_comparison : ∀ (j : Nat), 1 ≤ j → ∀ (d : Int), dimSheafH j d = dimH (j + 1) d
  exact_euler : ∀ (d : Int), dimH 0 d + dimSheafH 0 d = dimMod d + dimH 1 d

/-- Castelnuovo-Mumford `m`-regularity of the coherent sheaf `F = O_X(-C)`:
    `H^j(P^n, F(d)) = 0` for all `j >= 1` and `d + j >= m`. -/
def SheafRegular (P : CohomologyProfile) (m : Int) : Prop :=
  ∀ (j : Nat), 1 ≤ j → ∀ (d : Int), d + (j : Int) ≥ m → P.dimSheafH j d = 0

/-- Castelnuovo-Mumford `m`-regularity of the graded `S`-module `M = I_C / I_X`:
    `H^i_m(M)_d = 0` for all `i >= 0` and `d + i > m`. -/
def ModuleRegular (P : CohomologyProfile) (m : Int) : Prop :=
  ∀ (i : Nat) (d : Int), d + (i : Int) > m → P.dimH i d = 0

/-- Degree-`r` truncation `M_(>= r)` of a saturated graded module profile: preserves all
    sheaf cohomologies `H^j(F(d))` (`j >= 0`), while zeroing `M_d` for `d < r` and moving
    the missing global sections into `H^1_m`. -/
def truncateProfile (P : CohomologyProfile) (r : Int) : CohomologyProfile where
  dimH := fun i d =>
    match i with
    | 0 => 0
    | 1 => if d < r then P.dimSheafH 0 d else 0
    | k + 2 => P.dimH (k + 2) d
  dimSheafH := P.dimSheafH
  dimMod := fun d => if d < r then 0 else P.dimSheafH 0 d
  serre_comparison := fun j hj d => by
    cases j with
    | zero => omega
    | succ k =>
        exact P.serre_comparison (k + 1) hj d
  exact_euler := fun d => by
    by_cases hlt : d < r
    · simp [hlt]
    · simp [hlt]

/-- Exact relation between Castelnuovo-Mumford regularity of `O_X(-C)` and `I_C / I_X`:
    1. `ModuleRegular P m -> SheafRegular P m` unconditionally (`reg(O_X(-C)) <= reg(I_C/I_X)`).
    2. `ModuleRegular P m` holds iff `SheafRegular P m` holds together with vanishing of
       `H^0_m(M)_d` for `d > m` and `H^1_m(M)_d` for `d >= m`.
    3. If `M` is saturated (`H^0_m(M) = 0` and `H^1_m(M) = 0`), then `ModuleRegular P m`
       and `SheafRegular P m` are equivalent for every `m`.
    4. Truncation at any degree `r` preserves `SheafRegular` while pushing module
       regularity to at least `r` whenever `H^0(F(r - 1)) != 0`.
    5. Concrete witness (`X = P^1`, `O_X(-C) = O_(P^1)(-1)`): for every `r >= 2`, there is
       a profile with `SheafRegular P 1`, `¬ SheafRegular P 0`, `ModuleRegular P r`, and
       `∀ m < r, ¬ ModuleRegular P m`. -/
theorem main :
    (∀ (P : CohomologyProfile) (m : Int),
      ModuleRegular P m → SheafRegular P m) ∧
    (∀ (P : CohomologyProfile) (m : Int),
      ModuleRegular P m ↔
        SheafRegular P m ∧
        (∀ d : Int, d > m → P.dimH 0 d = 0) ∧
        (∀ d : Int, d ≥ m → P.dimH 1 d = 0)) ∧
    (∀ (P : CohomologyProfile),
      (∀ d : Int, P.dimH 0 d = 0) →
      (∀ d : Int, P.dimH 1 d = 0) →
      ∀ (m : Int), ModuleRegular P m ↔ SheafRegular P m) ∧
    (∀ (P : CohomologyProfile) (r : Int),
      (∀ m : Int, SheafRegular (truncateProfile P r) m ↔ SheafRegular P m) ∧
      (P.dimSheafH 0 (r - 1) ≠ 0 →
        ∀ m : Int, m < r → ¬ ModuleRegular (truncateProfile P r) m)) ∧
    (∀ r : Int, 2 ≤ r →
      ∃ P : CohomologyProfile,
        SheafRegular P 1 ∧
        ¬ SheafRegular P 0 ∧
        ModuleRegular P r ∧
        (∀ m : Int, m < r → ¬ ModuleRegular P m)) := by
  sorry

end OMA.S_mo_142425
