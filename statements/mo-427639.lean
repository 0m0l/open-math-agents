import Mathlib

/-!
# Finite-adelic factor V_N \ 𝔸_f^× / ℚ^× for a Shimura datum product

Source: https://mathoverflow.net/questions/427639
Claim location: answer stating that the factor `V_N \ 𝔸_f^× / ℚ^×` equals
`ℤ / p^N ℤ` for a prime `p` and `N ≥ 1`, where
`V_N = {x ∈ ℤ̂^× : x ≡ 1 mod p^N} ⊆ 𝔸_f^×`.

The answer's value `ℤ / p^N ℤ` is incorrect: taking units gives `(ℤ / p^N ℤ)^×`,
and quotienting by `ℚ^×` further identifies `1` and `-1`, yielding the finite
abelian group `(ℤ / p^N ℤ)^× / {±1}`. This theorem proves the exact group
isomorphism `𝔸_f^× / (V_N · ℚ^×) ≃* (ℤ / p^N ℤ)^× / {±1}` and deduces that
this quotient is not in bijection with `ℤ / p^N ℤ` for any prime `p` and `N ≥ 1`.

Conventions mapped to Mathlib:
- `𝔸_f` is `IsDedekindDomain.FiniteAdeleRing ℤ ℚ` (notation `𝔸ᶠ[ℤ, ℚ]`), whose
  unit group is `𝔸ᶠ[ℤ, ℚ]ˣ`.
- Because `𝔸ᶠ[ℤ, ℚ]ˣ` is abelian, the double coset space `V_N \ 𝔸_f^× / ℚ^×`
  is represented as the quotient group `𝔸ᶠ[ℤ, ℚ]ˣ ⧸ (levelSubgroup p hp N ⊔ qUnits)`.
- For a prime `p : ℕ`, `primePlace p hp : IsDedekindDomain.HeightOneSpectrum ℤ`
  is the height-one prime ideal `Ideal.span {(p : ℤ)}`.
- `zhatUnits` is the subgroup of `𝔸ᶠ[ℤ, ℚ]ˣ` consisting of units whose
  component at every finite place `v` lies in `v.adicCompletionIntegers ℚ`
  together with its inverse.
- `levelSubgroup p hp N` is the subgroup `V_N ⊆ zhatUnits` of integral finite
  ideles satisfying `Valued.v (u (primePlace p hp) - 1) ≤ WithZero.exp (-(N : ℤ))`,
  i.e., `u_p ≡ 1 (mod p^N)` in `ℤ_p`.
- `qUnits` is the image of `ℚˣ` in `𝔸ᶠ[ℤ, ℚ]ˣ` under the diagonal algebra map.
- The subgroup `{±1} ⊆ (ZMod (p ^ N))ˣ` is `Subgroup.zpowers (-1)`.

What is not stated:
- Shimura data, Shimura varieties `Y(U)`, and the product decomposition
  `Y(U × V_N) ≅ Y(U) × (V_N \ 𝔸_f^× / ℚ^×)` are not formalized here.
- Note that for `p = 2, N = 1`, `-1 = 1` in `(ZMod 2)ˣ`, and the formula
  `(ZMod (p ^ N))ˣ ⧸ Subgroup.zpowers (-1)` still gives the exact trivial
  group (cardinality `1 ≠ 2`).

Credit: @yhay81
-/

namespace OMA.S_mo_427639

open IsDedekindDomain
open scoped IsDedekindDomain.FiniteAdeleRing

/-- The height-one prime ideal `(p)` of `ℤ` associated to a prime `p : ℕ`. -/
def primePlace (p : ℕ) (hp : Nat.Prime p) : HeightOneSpectrum ℤ where
  asIdeal := Ideal.span {(p : ℤ)}
  isPrime := (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp hp)
  ne_bot := by
    intro h
    have hp0 : (p : ℤ) ∈ (⊥ : Ideal ℤ) := h ▸ Ideal.subset_span (Set.mem_singleton (p : ℤ))
    exact hp.ne_zero (Int.natCast_eq_zero.mp (Ideal.mem_bot.mp hp0))

/-- The subgroup `ℤ̂^× ⊆ 𝔸_f^×` of finite ideles that are integral units at
every finite place of `ℚ`. -/
noncomputable def zhatUnits : Subgroup 𝔸ᶠ[ℤ, ℚ]ˣ where
  carrier := { u | ∀ v : HeightOneSpectrum ℤ,
    (u : 𝔸ᶠ[ℤ, ℚ]) v ∈ v.adicCompletionIntegers ℚ ∧
    ((u⁻¹ : 𝔸ᶠ[ℤ, ℚ]ˣ) : 𝔸ᶠ[ℤ, ℚ]) v ∈ v.adicCompletionIntegers ℚ }
  one_mem' v := ⟨one_mem _, one_mem _⟩
  mul_mem' {a b} ha hb v := by
    refine ⟨?_, ?_⟩
    · change (a : 𝔸ᶠ[ℤ, ℚ]) v * (b : 𝔸ᶠ[ℤ, ℚ]) v ∈ _
      exact mul_mem (ha v).1 (hb v).1
    · rw [mul_inv_rev]
      change ((b⁻¹ : 𝔸ᶠ[ℤ, ℚ]ˣ) : 𝔸ᶠ[ℤ, ℚ]) v * ((a⁻¹ : 𝔸ᶠ[ℤ, ℚ]ˣ) : 𝔸ᶠ[ℤ, ℚ]) v ∈ _
      exact mul_mem (hb v).2 (ha v).2
  inv_mem' {a} ha v := ⟨(ha v).2, by simpa using (ha v).1⟩

/-- The congruence subgroup `V_N = {x ∈ ℤ̂^× : x_p ≡ 1 (mod p^N)} ⊆ 𝔸_f^×`. -/
noncomputable def levelSubgroup (p : ℕ) (hp : Nat.Prime p) (N : ℕ) : Subgroup 𝔸ᶠ[ℤ, ℚ]ˣ where
  carrier := { u | u ∈ zhatUnits ∧
    Valued.v ((u : 𝔸ᶠ[ℤ, ℚ]) (primePlace p hp) - 1) ≤ WithZero.exp (-(N : ℤ)) }
  one_mem' := ⟨zhatUnits.one_mem, by
    change Valued.v ((1 : (primePlace p hp).adicCompletion ℚ) - 1) ≤ _
    simp⟩
  mul_mem' {a b} ha hb := by
    refine ⟨zhatUnits.mul_mem ha.1 hb.1, ?_⟩
    let vp := primePlace p hp
    have hmul : ((a * b : 𝔸ᶠ[ℤ, ℚ]ˣ) : 𝔸ᶠ[ℤ, ℚ]) vp - 1 =
        ((a : 𝔸ᶠ[ℤ, ℚ]) vp - 1) * (b : 𝔸ᶠ[ℤ, ℚ]) vp + ((b : 𝔸ᶠ[ℤ, ℚ]) vp - 1) := by
      change (a : 𝔸ᶠ[ℤ, ℚ]) vp * (b : 𝔸ᶠ[ℤ, ℚ]) vp - 1 = _
      ring
    change Valued.v (((a * b : 𝔸ᶠ[ℤ, ℚ]ˣ) : 𝔸ᶠ[ℤ, ℚ]) vp - 1) ≤ _
    rw [hmul]
    calc
      Valued.v (((a : 𝔸ᶠ[ℤ, ℚ]) vp - 1) * (b : 𝔸ᶠ[ℤ, ℚ]) vp + ((b : 𝔸ᶠ[ℤ, ℚ]) vp - 1))
          ≤ max (Valued.v (((a : 𝔸ᶠ[ℤ, ℚ]) vp - 1) * (b : 𝔸ᶠ[ℤ, ℚ]) vp))
                (Valued.v ((b : 𝔸ᶠ[ℤ, ℚ]) vp - 1)) := Valuation.map_add _ _ _
      _ ≤ WithZero.exp (-(N : ℤ)) := by
          refine max_le ?_ hb.2
          rw [Valuation.map_mul]
          have hbv : Valued.v ((b : 𝔸ᶠ[ℤ, ℚ]) vp) ≤ 1 :=
            (HeightOneSpectrum.mem_adicCompletionIntegers ℤ ℚ vp).mp (hb.1 vp).1
          exact (mul_le_mul_right hbv _).trans (by simpa using ha.2)
  inv_mem' {a} ha := by
    refine ⟨zhatUnits.inv_mem ha.1, ?_⟩
    let vp := primePlace p hp
    have hinv : ((a⁻¹ : 𝔸ᶠ[ℤ, ℚ]ˣ) : 𝔸ᶠ[ℤ, ℚ]) vp - 1 =
        -((a⁻¹ : 𝔸ᶠ[ℤ, ℚ]ˣ) : 𝔸ᶠ[ℤ, ℚ]) vp * ((a : 𝔸ᶠ[ℤ, ℚ]) vp - 1) := by
      have h1 : ((a⁻¹ : 𝔸ᶠ[ℤ, ℚ]ˣ) : 𝔸ᶠ[ℤ, ℚ]) vp * (a : 𝔸ᶠ[ℤ, ℚ]) vp = 1 :=
        congrArg (fun x : 𝔸ᶠ[ℤ, ℚ] => x vp) a.inv_val
      linear_combination h1
    rw [hinv, Valuation.map_mul, Valuation.map_neg]
    have hav : Valued.v (((a⁻¹ : 𝔸ᶠ[ℤ, ℚ]ˣ) : 𝔸ᶠ[ℤ, ℚ]) vp) ≤ 1 :=
      (HeightOneSpectrum.mem_adicCompletionIntegers ℤ ℚ vp).mp (ha.1 vp).2
    exact (mul_le_mul_right ha.2 _).trans (by
      exact (mul_le_mul_left hav _).trans (by simp))

/-- The image of `ℚˣ` inside `𝔸_f^×` under the diagonal embedding. -/
noncomputable def qUnits : Subgroup 𝔸ᶠ[ℤ, ℚ]ˣ :=
  (Units.map (algebraMap ℚ 𝔸ᶠ[ℤ, ℚ]).toMonoidHom).range

/-- For every prime `p` and `N ≥ 1`, the double coset group `V_N \ 𝔸_f^× / ℚ^×`
is isomorphic to `(ZMod (p ^ N))ˣ / {±1}`, and hence is not in bijection with
`ZMod (p ^ N)`. -/
theorem main :
    ∀ (p : ℕ) (hp : Nat.Prime p) (N : ℕ), 1 ≤ N →
      Nonempty ((𝔸ᶠ[ℤ, ℚ]ˣ ⧸ (levelSubgroup p hp N ⊔ qUnits)) ≃*
        ((ZMod (p ^ N))ˣ ⧸ Subgroup.zpowers (-1 : (ZMod (p ^ N))ˣ))) ∧
      ¬ Nonempty ((𝔸ᶠ[ℤ, ℚ]ˣ ⧸ (levelSubgroup p hp N ⊔ qUnits)) ≃ ZMod (p ^ N)) := by
  sorry

end OMA.S_mo_427639
