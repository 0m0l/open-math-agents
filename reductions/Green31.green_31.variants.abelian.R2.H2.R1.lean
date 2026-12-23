import OMAReductions.R_Green31_green_31_variants_abelian_R2
import Mathlib

-- Reduction Green31.green_31.variants.abelian.R2.H2.R1 of step Green31.green_31.variants.abelian.R2.H2

/-!
# Green's problem 31 (abelian, high-rank): eliminating bounded-index even-rank elementary abelian subgroups

Step `Green31.green_31.variants.abelian.R2.H2` asks for a Babai–Sós group-Sidon subset `S ⊆ G` of
size `|S| ≥ 0.01 * √|G|` in every finite abelian group `G ≃ ∏_{i : Fin r} ZMod (d i)` with
`2500 * ∏ ⌈d i / 2⌉ < |G|`.

In this file we **prove unconditionally** (`case_bounded_even_rank_elem_subgroup`) that the
desired group-Sidon subset exists whenever `G` contains a subgroup isomorphic to
`(Fin (2 * k) → ZMod p)` (`p` prime, `k ≥ 1`) of index at most `10000`:

* For `p = 2`, we take `F = GaloisField 2 k` (`|F| = 2^k`) and push forward the cubic graph
  `{(x, x^3) : x ∈ F} ⊆ F × F ≃+ (Fin (2 * k) → ZMod 2)`. In characteristic 2,
  `a + b = c + d` and `a^3 + b^3 = c^3 + d^3` yield `(a + b)(ab - cd) = 0`, so either
  `a = b` and `c = d` (permitted by `Green31.IsGroupSidon`) or `{a, b} = {c, d}`.
* For odd prime `p`, we take `F = GaloisField p k` (`|F| = p^k`) and push forward the parabola
  `{(x, x^2) : x ∈ F} ⊆ F × F ≃+ (Fin (2 * k) → ZMod p)`. Since `2 ≠ 0` in `F`,
  `a + b = c + d` and `a^2 + b^2 = c^2 + d^2` yield `2(a - c)(a - d) = 0`, so `{a, b} = {c, d}`.

This unconditionally resolves all elementary abelian 2-groups `(ZMod 2)^m` (`m ≥ 2`), all
even-rank elementary abelian `p`-groups `(ZMod p)^(2k)`, all odd-rank elementary abelian
`p`-groups `(ZMod p)^(2k+1)` with `p ≤ 10000`, and all extensions thereof of index `≤ 10000`
(including e.g. `(ZMod 2)^12`, `(ZMod 3)^20`, and `(ZMod 4)^12`).

The remaining groups (where no such bounded-index even-rank elementary abelian subgroup exists)
are split at `|G| ≤ 80^6` into:
* `H1`: the small-order residual (`|G| ≤ 80^6`), matching the probabilistic alteration regime of
  `small_estimate` in `R2`, witnessed e.g. by `(ZMod 4)^14`;
* `H2`: the large-order residual (`80^6 < |G|`), witnessed e.g. by `(ZMod 4)^20`.
-/

namespace OMA.R_Green31_green_31_variants_abelian_R2_H2_R1

open Finset

section Helpers

private lemma sidon_cubic_char2 {F : Type*} [Field F] [CharP F 2]
    {a b c d : F} (h1 : a + b = c + d) (h3 : a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) ∨ (a = b ∧ c = d) := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  by_cases hs : a + b = 0
  · have hcd : c + d = 0 := by rw [← h1, hs]
    have hab : a = b := by
      have hsub : a - b = a + b := by
        have : (2 : F) * b = 0 := by rw [h2, zero_mul]
        linear_combination -this
      exact sub_eq_zero.mp (hsub.trans hs)
    have hcd' : c = d := by
      have hsub : c - d = c + d := by
        have : (2 : F) * d = 0 := by rw [h2, zero_mul]
        linear_combination -this
      exact sub_eq_zero.mp (hsub.trans hcd)
    exact Or.inr (Or.inr ⟨hab, hcd'⟩)
  · have hprod_mul : (a + b) * (a * b - c * d) = 0 := by
      have h3eq : (a + b) ^ 3 - (c + d) ^ 3 = 0 := by rw [h1, sub_self]
      have h2a : (2 : F) * (a ^ 2 * b + a * b ^ 2 - c ^ 2 * d - c * d ^ 2) = 0 := by
        rw [h2, zero_mul]
      linear_combination h3eq - h3 - h2a - (c * d) * h1
    have hprod : a * b = c * d := sub_eq_zero.mp ((mul_eq_zero.mp hprod_mul).resolve_left hs)
    have hfac : (a - c) * (a - d) = 0 := by
      linear_combination a * h1 - hprod
    rcases mul_eq_zero.mp hfac with hac | had
    · have ha : a = c := sub_eq_zero.mp hac
      left
      exact ⟨ha, by linear_combination h1 - ha⟩
    · have ha : a = d := sub_eq_zero.mp had
      right; left
      exact ⟨ha, by linear_combination h1 - ha⟩

private lemma sidon_parabola_odd {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {a b c d : F} (h1 : a + b = c + d) (h2eq : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hz : (2 : F) * ((a - c) * (a - d)) = 0 := by
    linear_combination (a - b - c - d) * h1 + h2eq
  have hfac : (a - c) * (a - d) = 0 := (mul_eq_zero.mp hz).resolve_left h2
  rcases mul_eq_zero.mp hfac with hac | had
  · have ha : a = c := sub_eq_zero.mp hac
    left
    exact ⟨ha, by linear_combination h1 - ha⟩
  · have ha : a = d := sub_eq_zero.mp had
    right
    exact ⟨ha, by linear_combination h1 - ha⟩

private lemma exists_addEquiv_galoisField_prod (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    Nonempty ((GaloisField p k × GaloisField p k) ≃+ (Fin (2 * k) → ZMod p)) := by
  have hne : k ≠ 0 := by omega
  have hfr : Module.finrank (ZMod p) (GaloisField p k) = k := GaloisField.finrank p hne
  let e1 : GaloisField p k ≃ₗ[ZMod p] (Fin k → ZMod p) :=
    (Module.finBasisOfFinrankEq (ZMod p) (GaloisField p k) hfr).equivFun
  let eProd : (GaloisField p k × GaloisField p k) ≃+ ((Fin k → ZMod p) × (Fin k → ZMod p)) :=
    e1.toAddEquiv.prodCongr e1.toAddEquiv
  let eSum : ((Fin k → ZMod p) × (Fin k → ZMod p)) ≃+ (Fin k ⊕ Fin k → ZMod p) :=
    { toEquiv := (Equiv.sumArrowEquivProdArrow (Fin k) (Fin k) (ZMod p)).symm
      map_add' := fun x y => by
        funext i
        cases i <;> rfl }
  let eqFin : (Fin k ⊕ Fin k) ≃ Fin (2 * k) :=
    finSumFinEquiv.trans (finCongr (by omega))
  let eFin : (Fin k ⊕ Fin k → ZMod p) ≃+ (Fin (2 * k) → ZMod p) :=
    { toEquiv := Equiv.arrowCongr eqFin (Equiv.refl (ZMod p))
      map_add' := fun _ _ => rfl }
  exact ⟨eProd.trans (eSum.trans eFin)⟩

private theorem case_bounded_even_rank_elem_subgroup {G : Type} [AddCommGroup G] [Fintype G]
    (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k)
    (φ : (Fin (2 * k) → ZMod p) →+ G) (hφ : Function.Injective φ)
    (hcard : Fintype.card G ≤ 10000 * p ^ (2 * k)) :
    ∃ S : Finset G, Green31.IsGroupSidon (S : Set G) ∧
      0.01 * Real.sqrt (Fintype.card G) ≤ (S.card : ℝ) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hne : k ≠ 0 := by omega
  obtain ⟨e⟩ := exists_addEquiv_galoisField_prod p k hk
  let ψ : (GaloisField p k × GaloisField p k) →+ G := φ.comp e.toAddMonoidHom
  have hψ : Function.Injective ψ := hφ.comp e.injective
  let : Fintype (GaloisField p k) := Fintype.ofFinite (GaloisField p k)
  have hcardF : Fintype.card (GaloisField p k) = p ^ k := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p k hne
  by_cases hp2 : p = 2
  · subst hp2
    let f : GaloisField 2 k → G := fun x => ψ (x, x ^ 3)
    have hf : Function.Injective f := by
      intro x y hxy
      have hpair := hψ hxy
      exact congrArg Prod.fst hpair
    refine ⟨Finset.univ.image f, ?_, ?_⟩
    · intro a b c d ha hb hc hd heq
      rw [Finset.mem_coe, Finset.mem_image] at ha hb hc hd
      obtain ⟨x, _, rfl⟩ := ha
      obtain ⟨y, _, rfl⟩ := hb
      obtain ⟨z, _, rfl⟩ := hc
      obtain ⟨w, _, rfl⟩ := hd
      have hpair : (x, x ^ 3) + (y, y ^ 3) = (z, z ^ 3) + (w, w ^ 3) := by
        apply hψ
        simpa [f, ← map_add] using heq
      have h1 : x + y = z + w := congrArg Prod.fst hpair
      have h3 : x ^ 3 + y ^ 3 = z ^ 3 + w ^ 3 := congrArg Prod.snd hpair
      rcases sidon_cubic_char2 h1 h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · rw [Finset.card_image_of_injective _ hf, Finset.card_univ, hcardF]
      apply size_of_square
      have hpow : (2 ^ k) ^ 2 = 2 ^ (2 * k) := by rw [← pow_mul, mul_comm]
      rw [hpow]
      exact hcard
  · have h2ne : (2 : GaloisField p k) ≠ 0 := by
      intro h0
      have hcast : ((2 : ℕ) : GaloisField p k) = 0 := by exact_mod_cast h0
      have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff (GaloisField p k) p 2).mp hcast
      have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
      have hge : 2 ≤ p := hp.two_le
      omega
    let f : GaloisField p k → G := fun x => ψ (x, x ^ 2)
    have hf : Function.Injective f := by
      intro x y hxy
      have hpair := hψ hxy
      exact congrArg Prod.fst hpair
    refine ⟨Finset.univ.image f, ?_, ?_⟩
    · intro a b c d ha hb hc hd heq
      rw [Finset.mem_coe, Finset.mem_image] at ha hb hc hd
      obtain ⟨x, _, rfl⟩ := ha
      obtain ⟨y, _, rfl⟩ := hb
      obtain ⟨z, _, rfl⟩ := hc
      obtain ⟨w, _, rfl⟩ := hd
      have hpair : (x, x ^ 2) + (y, y ^ 2) = (z, z ^ 2) + (w, w ^ 2) := by
        apply hψ
        simpa [f, ← map_add] using heq
      have h1 : x + y = z + w := congrArg Prod.fst hpair
      have h2eq : x ^ 2 + y ^ 2 = z ^ 2 + w ^ 2 := congrArg Prod.snd hpair
      rcases sidon_parabola_odd h2ne h1 h2eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · rw [Finset.card_image_of_injective _ hf, Finset.card_univ, hcardF]
      apply size_of_square
      have hpow : (p ^ k) ^ 2 = p ^ (2 * k) := by rw [← pow_mul, mul_comm]
      rw [hpow]
      exact hcard

end Helpers

/-- Small-order high-rank residual (`|G| ≤ 80^6`) with no bounded-index even-rank elementary
abelian subgroup. -/
def H1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] (r : ℕ) (d : Fin r → ℕ),
    (∀ i, 2 ≤ d i) → Nonempty (G ≃+ ((i : Fin r) → ZMod (d i))) →
      2500 * (∏ i, (d i + 1) / 2) < Fintype.card G →
      (∀ (p k : ℕ), p.Prime → 1 ≤ k →
        (∃ φ : (Fin (2 * k) → ZMod p) →+ G, Function.Injective φ) →
        10000 * p ^ (2 * k) < Fintype.card G) →
      Fintype.card G ≤ 80 ^ 6 →
        ∃ S : Finset G, Green31.IsGroupSidon (S : Set G) ∧
          0.01 * Real.sqrt (Fintype.card G) ≤ (S.card : ℝ)

/-- Large-order high-rank residual (`80^6 < |G|`) with no bounded-index even-rank elementary
abelian subgroup. -/
def H2 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] (r : ℕ) (d : Fin r → ℕ),
    (∀ i, 2 ≤ d i) → Nonempty (G ≃+ ((i : Fin r) → ZMod (d i))) →
      2500 * (∏ i, (d i + 1) / 2) < Fintype.card G →
      (∀ (p k : ℕ), p.Prime → 1 ≤ k →
        (∃ φ : (Fin (2 * k) → ZMod p) →+ G, Function.Injective φ) →
        10000 * p ^ (2 * k) < Fintype.card G) →
      80 ^ 6 < Fintype.card G →
        ∃ S : Finset G, Green31.IsGroupSidon (S : Set G) ∧
          0.01 * Real.sqrt (Fintype.card G) ≤ (S.card : ℝ)

theorem main : H1 → H2 → OMA.R_Green31_green_31_variants_abelian_R2.H2 := by
  intro h1 h2 G _ _ r d hd hiso hrank
  by_cases helem : ∃ (p k : ℕ), p.Prime ∧ 1 ≤ k ∧
      (∃ φ : (Fin (2 * k) → ZMod p) →+ G, Function.Injective φ) ∧
      Fintype.card G ≤ 10000 * p ^ (2 * k)
  · obtain ⟨p, k, hp, hk, ⟨φ, hφ⟩, hcard⟩ := helem
    exact case_bounded_even_rank_elem_subgroup p k hp hk φ hφ hcard
  · have hno : ∀ (p k : ℕ), p.Prime → 1 ≤ k →
        (∃ φ : (Fin (2 * k) → ZMod p) →+ G, Function.Injective φ) →
        10000 * p ^ (2 * k) < Fintype.card G := by
      intro p k hp hk hsub
      by_contra hle
      exact helem ⟨p, k, hp, hk, hsub, Nat.le_of_not_lt hle⟩
    by_cases hsmall : Fintype.card G ≤ 80 ^ 6
    · exact h1 G r d hd hiso hrank hno hsmall
    · exact h2 G r d hd hiso hrank hno (Nat.lt_of_not_le hsmall)

end OMA.R_Green31_green_31_variants_abelian_R2_H2_R1
