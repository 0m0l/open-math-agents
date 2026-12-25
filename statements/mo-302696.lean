import Mathlib

/-!
# Maximal Pro-`L` Quotient of the Kernel and Induced Split Exact Sequence

Source: https://mathoverflow.net/questions/302696

This file formalizes the exact group-theoretic construction stated at the start of
MathOverflow 302696:
Let `π : G →* Q` be a group homomorphism (representing `π₁(X) → π₁(S, s)`), let
`K := π.ker`, and let `L : Set ℕ` be a set of primes. Define an `L`-quotient of `K`
to be a normal subgroup `M ◁ K` such that `K ⧸ M` is finite and every prime factor of
`Nat.card (K ⧸ M)` belongs to `L`. Let `N_K(L)` be the intersection of all such `M`
(so `K ⧸ N_K(L)` is the maximal residually finite-`L` / pro-`L` quotient of `K`, with
`N_K(L)` the kernel of the canonical map `K → K^L` into the pro-`L` completion).

We prove:
1. `N_K(L)` is a characteristic subgroup of `K` (preserved by every automorphism
   `MulAut K`), and therefore its image `N := Subgroup.map K.subtype N_K(L)` is a
   normal subgroup of `G` contained in `K`.
2. Setting `G' := G ⧸ N`, there is a canonical induced short exact sequence
   `1 → K ⧸ N_K(L) → G' → Q → 1` (exact at `K ⧸ N_K(L)`, exact at `G'`, and
   surjective onto `Q` whenever `π` is surjective).
3. If `π` admits a section `s : Q →* G` (`π.comp s = MonoidHom.id Q`), then the
   induced map `π' : G' →* Q` admits the induced section `s' := (mk' N).comp s`, and
   `G'` is isomorphic to the semidirect product `(K ⧸ N_K(L)) ⋊[φ] Q` (with `Q` acting
   on `K ⧸ N_K(L)` by conjugation via `s`).
4. For any group `F` (representing `π₁(X_s)`) and homomorphism `ι : F →* G` with
   `π.comp ι = 1`, the composite `(mk' N).comp ι : F →* G'` factors uniquely through
   `K ⧸ N_K(L)`, kills `N_F(L)` (hence descends to the maximal residually-`L`
   quotient `F ⧸ N_F(L) →* G'`), and its composition with `π' : G' →* Q` is trivial.
5. Maximality / universality: for every normal subgroup `M ◁ K` with finite `L`-group
   quotient `K ⧸ M`, we have `N_K(L) ≤ M` (so `K ⧸ M` factors through `K ⧸ N_K(L)`),
   and `K ⧸ N_K(L)` embeds into the product `∏ M, K ⧸ M` of all finite `L`-quotients
   (hence is residually finite-`L`, and its topological closure in that product is the
   pro-`L` completion of `K`).

Conventions:
- Uses `Subgroup`, `Subgroup.Characteristic`, `QuotientGroup.mk'`, `SemidirectProduct`,
  and `MonoidHom.ker` from Mathlib.
- `IsResLGroup` is phrased purely algebraically via the family of finite `L`-quotients
  (`Nat.card (K ⧸ M)` finite and all its prime factors in `L`).

What is not stated:
- The étale fundamental group of schemes and the open question asking when
  `π₁(X_s)^L → π₁(X)'` is injective for an almost smooth family of curves over a
  noetherian base are not formalized here.

Credit: @yhay81
-/

namespace OMA.S_mo_302696

universe u

/-- A normal subgroup `M ◁ K` is a finite `L`-quotient subgroup if `K ⧸ M` is finite and
every prime dividing `Nat.card (K ⧸ M)` belongs to `L`. -/
def IsFiniteLNormal {K : Type u} [Group K] (L : Set ℕ) (M : Subgroup K) : Prop :=
  M.Normal ∧ Finite (K ⧸ M) ∧ ∀ p : ℕ, p.Prime → p ∣ Nat.card (K ⧸ M) → p ∈ L

/-- The kernel `N_K(L)` of the maximal residually finite-`L` quotient of `K`, defined as
the intersection of all normal subgroups `M ◁ K` with finite `L`-group quotient. -/
def proLKernel {K : Type u} [Group K] (L : Set ℕ) : Subgroup K :=
  ⨅ (M : { M : Subgroup K // IsFiniteLNormal L M }), M.1

/-- Every subgroup in the defining family of `proLKernel` is normal. -/
instance isFiniteLNormal_instNormal {K : Type u} [Group K] {L : Set ℕ}
    (M : { M : Subgroup K // IsFiniteLNormal L M }) : M.1.Normal :=
  M.2.1

/-- `proLKernel L` is a normal subgroup of `K`. -/
instance proLKernel_instNormal {K : Type u} [Group K] (L : Set ℕ) :
    (proLKernel (K := K) L).Normal :=
  ⟨fun x hx y => by
    unfold proLKernel at hx ⊢
    rw [Subgroup.mem_iInf] at hx ⊢
    intro ⟨M, hM⟩
    exact hM.1.conj_mem x (hx ⟨M, hM⟩) y⟩

/-- The image of `proLKernel L` of `π.ker` in `G` is normal in `G`. -/
instance map_proLKernel_instNormal {G Q : Type u} [Group G] [Group Q] (π : G →* Q) (L : Set ℕ) :
    (Subgroup.map π.ker.subtype (proLKernel (K := π.ker) L)).Normal :=
  ⟨fun _ hx g => by
    rcases hx with ⟨y, hy, rfl⟩
    let c : π.ker →* π.ker :=
      { toFun := fun z => ⟨g * z.1 * g⁻¹, (inferInstance : π.ker.Normal).conj_mem z.1 z.2 g⟩
        map_one' := Subtype.ext (by change g * 1 * g⁻¹ = 1; group)
        map_mul' := fun a b => Subtype.ext (by change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group) }
    refine ⟨c y, ?_, rfl⟩
    change c y ∈ proLKernel (K := π.ker) L
    change y ∈ proLKernel (K := π.ker) L at hy
    unfold proLKernel at hy ⊢
    rw [Subgroup.mem_iInf] at hy ⊢
    intro ⟨M, hM⟩
    have : M.Normal := hM.1
    have : (M.comap c).Normal := hM.1.comap c
    have : Finite (π.ker ⧸ M) := hM.2.1
    let gM : (π.ker ⧸ M.comap c) →* (π.ker ⧸ M) :=
      QuotientGroup.lift (M.comap c) ((QuotientGroup.mk' M).comp c) fun z hz =>
        (QuotientGroup.eq_one_iff (c z)).mpr hz
    have hginj : Function.Injective gM := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro q hq
      refine Quotient.inductionOn' q (fun z hz =>
        (QuotientGroup.eq_one_iff z).mpr ((QuotientGroup.eq_one_iff (c z)).mp hz)) hq
    have hfin : Finite (π.ker ⧸ M.comap c) := Finite.of_injective gM hginj
    have hdvd : Nat.card (π.ker ⧸ M.comap c) ∣ Nat.card (π.ker ⧸ M) := by
      have hc : Nat.card (π.ker ⧸ M.comap c) = Nat.card gM.range :=
        Nat.card_congr (Equiv.ofBijective (fun q : π.ker ⧸ M.comap c => (⟨gM q, q, rfl⟩ : gM.range))
          ⟨fun a b h => hginj (congrArg Subtype.val h), fun ⟨_, q, hq⟩ => ⟨q, Subtype.ext hq⟩⟩)
      rw [hc]
      exact Subgroup.card_subgroup_dvd_card gM.range
    exact hy ⟨M.comap c, hM.1.comap c, hfin, fun p hp hpd => hM.2.2 p hp (dvd_trans hpd hdvd)⟩⟩

/-- Characteristicity of `proLKernel`, normality in `G`, induced short exact sequence
`1 → K ⧸ N_K(L) → G ⧸ N → Q → 1`, semidirect product splitting from a section,
factorization of `F ⧸ N_F(L) →* G ⧸ N` with trivial composition to `Q`, and universal
property / residual finite-`L` embedding into `∏ M, K ⧸ M`. -/
theorem main : ∀ (G Q F : Type u) [Group G] [Group Q] [Group F] (π : G →* Q) (L : Set ℕ), let K := π.ker; let NK := proLKernel (K := K) L; let N := Subgroup.map K.subtype NK; let G' := G ⧸ N; NK.Characteristic ∧ N.Normal ∧ N ≤ K ∧ (∃ (i : (K ⧸ NK) →* G') (p : G' →* Q), Function.Injective i ∧ p.comp (QuotientGroup.mk' N) = π ∧ MonoidHom.ker p = i.range ∧ (Function.Surjective π → Function.Surjective p)) ∧ (∀ s : Q →* G, π.comp s = MonoidHom.id Q → ∃ (i : (K ⧸ NK) →* G') (p : G' →* Q) (s' : Q →* G') (φ : Q →* MulAut (K ⧸ NK)), p.comp (QuotientGroup.mk' N) = π ∧ p.comp s' = MonoidHom.id Q ∧ Nonempty (G' ≃* (K ⧸ NK) ⋊[φ] Q) ∧ (∀ x : K ⧸ NK, i x = (QuotientGroup.mk' N) (K.subtype (Quotient.out x))) ∧ (∀ (q : Q) (x : K ⧸ NK), i (φ q x) = s' q * i x * (s' q)⁻¹)) ∧ (∀ (ι : F →* G), π.comp ι = 1 → ∃ (j : (F ⧸ proLKernel (K := F) L) →* (K ⧸ NK)) (i : (K ⧸ NK) →* G') (p : G' →* Q), p.comp (QuotientGroup.mk' N) = π ∧ Function.Injective i ∧ (∀ x : F, i (j (QuotientGroup.mk' (proLKernel (K := F) L) x)) = QuotientGroup.mk' N (ι x)) ∧ p.comp (i.comp j) = 1) ∧ (∀ M : Subgroup K, IsFiniteLNormal L M → NK ≤ M) ∧ ∃ ψ : (K ⧸ NK) →* (∀ M : { M : Subgroup K // IsFiniteLNormal L M }, K ⧸ M.1), Function.Injective ψ ∧ ∀ (x : K) (M : { M : Subgroup K // IsFiniteLNormal L M }), ψ (QuotientGroup.mk' NK x) M = QuotientGroup.mk' M.1 x := by sorry

end OMA.S_mo_302696
