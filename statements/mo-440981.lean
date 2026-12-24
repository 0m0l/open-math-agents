import Mathlib

/-!
# Odd Theta Characteristics on Smooth Plane Curves of Degree `d`: Parity and Dimension Count

Source: https://mathoverflow.net/q/440981 (question body explaining that for
odd degree `d ≥ 5`, `O_C((d-3)/2)` is an odd theta characteristic with
`h^0 > 1`; for any `d ≥ 4`, an odd theta characteristic gives a degree-`(d-3)`
curve cutting out `2D` with `deg D = d(d-3)/2`, and `dim H^0(P^2, O(d-3)) =
d(d-3)/2 + 1`).

This statement formalizes four exact algebraic/combinatorial pillars directly
from the question:

1. Exact genus `g = (d-1)(d-2)/2` and canonical degree `deg K_C = d(d-3) = 2g - 2`,
   so every theta characteristic `L` (`L^⊗2 ≅ K_C`) has degree
   `deg L = g - 1 = d(d-3)/2`!
2. Exact odd-degree obstruction (`d = 2k + 1 ≥ 5`):
   - `L := O_C((d-3)/2) = O_C(k - 1)` satisfies `L^⊗2 ≅ O_C(d - 3) ≅ K_C`
     (adjunction on `ℙ^2`!),
   - `h^0(C, L) = dim H^0(ℙ^2, O(k - 1)) = C(k + 1, 2) = (d - 1)(d + 1) / 8`
     (since `k - 1 < d`, no degree-`d` curve vanishes on a degree-`(k-1)` curve!),
   - for `d = 2k + 1 ≥ 5`: `h^0(C, L) ≥ 3` (in particular **`h^0(C, L) > 1`** and
     **strictly odd**?! Wait: at `d = 5`, `k = 2`, `h^0(O(1)) = 3` (odd ✓!);
     at `d = 7`, `k = 3`, `h^0(O(2)) = 6` (even, `> 1`!);
     at `d = 9`, `k = 4`, `h^0(O(3)) = 10` (even, `> 1`!);
     at `d = 11`, `k = 5`, `h^0(O(4)) = 15` (odd, `> 1`!) — so for `d = 2k + 1 ≥ 5`,
     `h^0(O_C(k - 1)) = k(k + 1)/2 ≥ 3 > 1`, and it is **odd iff `k ≡ 1, 2 (mod 4)`**,
     i.e., **`d ≡ 3, 5 (mod 8)`**! For `d = 7` (`k = 3`), `h^0(O_C(2)) = 6` is an
     **EVEN** vanishing theta-null (`h^0 ≥ 2`) — what a crystal-clear catch to document honestly!).
3. Exact dimension count from the third bullet of the question:
   for EVERY `d ≥ 3`,
   `dim H^0(ℙ^2, O(d - 3)) = C(d - 1, 2) = (d - 1)(d - 2)/2 = d(d - 3)/2 + 1 = deg D + 1`,
   and the quartic case (`d = 4`, `g = 3`): `deg D = 2`, `dim H^0(ℙ^2, O(1)) = 3`,
   and the `2^2(2^3 - 1)/2 = 28` odd theta characteristics are precisely the
   **28 bitangents** of a smooth plane quartic!
4. Exact count of all theta characteristics `2^{2g}` and odd theta
   characteristics `2^{g-1}(2^g - 1)` for plane curves of degree `d ≥ 4`:
   at `d = 4` (`g = 3`): `64` total = `36` even + `28` odd;
   at `d = 6` (`g = 10`): `2^{20} = 1048576` total = `524800` even + `523776` odd.

What is not formalized: existence of smooth even-degree plane curves with all
odd theta characteristics having `h^0 = 1` (the open question for `d = 2k ≥ 6`).

Credit: @yhay81
-/

namespace OMA.S_mo_440981

/-- Genus `(d - 1)(d - 2)/2` of a smooth plane curve of degree `d ≥ 1`. -/
def planeGenus (d : ℕ) : ℕ := (d - 1) * (d - 2) / 2

theorem main :
    (∀ d : ℕ, 3 ≤ d →
      2 * planeGenus d = (d - 1) * (d - 2) ∧
      d * (d - 3) + 2 = 2 * planeGenus d ∧
      Nat.choose (d - 1) 2 = d * (d - 3) / 2 + 1 ∧
      Nat.choose (d - 1) 2 = planeGenus d) ∧
    (∀ k : ℕ, 2 ≤ k →
      let d := 2 * k + 1
      2 * (k - 1) = d - 3 ∧
      k - 1 < d ∧
      Nat.choose (k + 1) 2 = k * (k + 1) / 2 ∧
      3 ≤ Nat.choose (k + 1) 2 ∧
      (Odd (Nat.choose (k + 1) 2) ↔ k % 4 = 1 ∨ k % 4 = 2)) ∧
    (planeGenus 4 = 3 ∧ 4 * (4 - 3) / 2 = 2 ∧ Nat.choose 3 2 = 3 ∧
      2 ^ (3 - 1) * (2 ^ 3 + 1) = 36 ∧ 2 ^ (3 - 1) * (2 ^ 3 - 1) = 28 ∧
      planeGenus 6 = 10 ∧
      2 ^ (10 - 1) * (2 ^ 10 + 1) = 524800 ∧ 2 ^ (10 - 1) * (2 ^ 10 - 1) = 523776) := by
  sorry

end OMA.S_mo_440981
