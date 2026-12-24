import Mathlib

/-!
# Spectral sequence from the stupid filtration on a resolution (hypercohomology of `RHom(P•, A)`)

Source: https://mathoverflow.net/q/379190 (question body and comments [2], [3], [4]).

Given a resolution `⋯ → P₂ → P₁ → P₀ → M → 0` (such as `⋯ → ℤ[ℝ²] → ℤ[ℝ] → ℝ → 0` in condensed
abelian groups) and an object `A`, comments [2], [3], and [4] explain that applying `RHom(-, A)`
and taking the stupid truncation filtration on `P•` gives a first-quadrant cohomological spectral
sequence with
- `E₁^{p,q} ≅ Ext^q(P_p, A)`,
- `d₁ : E₁^{p,q} → E₁^{p+1,q}` induced by `d_p : P_{p+1} → P_p`,
- `E₂^{p,q} = H^p(Ext^q(P•, A))`,
converging to `Ext^{p+q}(M, A)`. Comment [4] notes this reduces to `Hom(P•, A)` when each `P_p` is
projective, and comment [2] notes that for a 2-term resolution `0 → P₁ → P₀ → M → 0` it reduces to
the induced long exact sequence on `Ext^i(-, A)`.

We formalize this exact construction for resolutions of `R`-modules (`[CommRing R]`): given an
exact sequence `⋯ → P₂ → P₁ → P₀ → M → 0`, a compatible double complex `Q_{p,q}` of projective
`R`-modules resolving each `P_p`, and any target `R`-module `A`:
1. The total homological complex `TotQ` (`TotQ_n = ∏_{p+q=n} Q_{p,q}`, a finite direct sum)
   consists of projective `R`-modules and forms a projective resolution `TotQ → M → 0` of `M`.
2. Applying `Hom_R(-, A)` yields the cohomological double complex `K^{p,q} = (Q_{p,q} →ₗ[R] A)`
   and total cochain complex `TotK` (`dTotK² = 0`), canonically isomorphic as a cochain complex to
   `Hom_R(TotQ, A)` (hence `H^n(TotK) ≃ₗ[R] Ext^n_R(M, A)`).
3. The stupid filtration `F^r TotK^n = { f | ∀ p < r, f_{p,q} = 0 }` is a decreasing, exhaustive
   (`F^0 = ⊤`), degreewise-bounded (`F^{n+1} TotK^n = ⊥`) filtration by subcomplexes.
4. For every `p, q : ℕ`, the associated graded `gr^p TotK^{p+q} = F^p / F^{p+1}` is canonically
   `R`-linearly equivalent to `K^{p,q}`, intertwining the induced differential with
   `(-1)^p • dvK^{p,q}` (so `E₁^{p,q} ≃ₗ[R] H^q(Hom_R(Q_{p,•}, A)) = Ext^q_R(P_p, A)`).
5. The horizontal map `dhK^{p,q}` descends to `d₁ : Ext^q_R(P_p, A) →ₗ[R] Ext^q_R(P_{p+1}, A)`
   with `d₁² = 0`, defining the `E₂`-page `H^p(Ext^q_R(P•, A))`.
6. When every `P_p` is already projective (`Q_{p,q} = 0` for `q ≥ 1`), `E₁^{p,q} = 0` for `q ≥ 1`
   and `H^n(TotK) ≃ₗ[R] H^n(Hom_R(P•, A))`.
7. When `Q_{p,q} = 0` for `p ≥ 2` (2-term resolution `0 → P₁ → P₀ → M → 0`), there is an exact
   long exact sequence
   `0 → H^0(TotK) → E₁^{0,0} → E₁^{1,0} → H^1(TotK) → E₁^{0,1} → E₁^{1,1} → H^2(TotK) → ⋯`.

We do not formalize condensed abelian groups or the specific bar/free resolution of `ℝ` itself.

Credit: @yhay81
-/

namespace OMA.S_mo_379190

universe u

theorem main : ∀ (R : Type u) [CommRing R] (M A : Type u) [AddCommGroup M] [Module R M] [AddCommGroup A] [Module R A] (P : ℕ → Type u) [∀ p, AddCommGroup (P p)] [∀ p, Module R (P p)] (dP : ∀ p, P (p + 1) →ₗ[R] P p) (εP : P 0 →ₗ[R] M) (_hεP_surj : Function.Surjective εP) (_hP_exact0 : LinearMap.range (dP 0) = LinearMap.ker εP) (_hP_exact : ∀ p, LinearMap.range (dP (p + 1)) = LinearMap.ker (dP p)) (Q : ℕ → ℕ → Type u) [∀ p q, AddCommGroup (Q p q)] [∀ p q, Module R (Q p q)] (_hQ_proj : ∀ p q, Module.Projective R (Q p q)) (dh : ∀ p q, Q (p + 1) q →ₗ[R] Q p q) (dv : ∀ p q, Q p (q + 1) →ₗ[R] Q p q) (εQ : ∀ p, Q p 0 →ₗ[R] P p) (_hεQ_surj : ∀ p, Function.Surjective (εQ p)) (_hQ_exact0 : ∀ p, LinearMap.range (dv p 0) = LinearMap.ker (εQ p)) (_hQ_exact : ∀ p q, LinearMap.range (dv p (q + 1)) = LinearMap.ker (dv p q)) (_hdh2 : ∀ p q, (dh p q).comp (dh (p + 1) q) = 0) (_hdv2 : ∀ p q, (dv p q).comp (dv p (q + 1)) = 0) (_hcomm : ∀ p q, (dh p q).comp (dv (p + 1) q) = (dv p q).comp (dh p (q + 1))) (_hεQ_comm : ∀ p, (dP p).comp (εQ (p + 1)) = (εQ p).comp (dh p 0)), let dTotQ (n : ℕ) : (∀ s : { pq : ℕ × ℕ // pq.1 + pq.2 = n + 1 }, Q s.1.1 s.1.2) →ₗ[R] (∀ s : { pq : ℕ × ℕ // pq.1 + pq.2 = n }, Q s.1.1 s.1.2) := { toFun := fun x s => dh s.1.1 s.1.2 (x ⟨(s.1.1 + 1, s.1.2), by have := s.2; dsimp; omega⟩) + (-1 : R) ^ s.1.1 • dv s.1.1 s.1.2 (x ⟨(s.1.1, s.1.2 + 1), by have := s.2; dsimp; omega⟩), map_add' := fun x y => by funext s; simp only [Pi.add_apply, map_add, smul_add]; exact add_add_add_comm _ _ _ _, map_smul' := fun r x => by funext s; simp only [Pi.smul_apply, map_smul, smul_add, RingHom.id_apply, smul_comm ((-1 : R) ^ s.1.1) r] }; let εTot : (∀ s : { pq : ℕ × ℕ // pq.1 + pq.2 = 0 }, Q s.1.1 s.1.2) →ₗ[R] M := { toFun := fun x => εP (εQ 0 (x ⟨(0, 0), rfl⟩)), map_add' := fun x y => by simp only [Pi.add_apply, map_add], map_smul' := fun r x => by simp only [Pi.smul_apply, map_smul, RingHom.id_apply] }; let dvK (p q : ℕ) : (Q p q →ₗ[R] A) →ₗ[R] (Q p (q + 1) →ₗ[R] A) := { toFun := fun f => f.comp (dv p q), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }; let dhK (p q : ℕ) : (Q p q →ₗ[R] A) →ₗ[R] (Q (p + 1) q →ₗ[R] A) := { toFun := fun f => f.comp (dh p q), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }; let dTotK (n : ℕ) : (∀ s : { pq : ℕ × ℕ // pq.1 + pq.2 = n }, Q s.1.1 s.1.2 →ₗ[R] A) →ₗ[R] (∀ s : { pq : ℕ × ℕ // pq.1 + pq.2 = n + 1 }, Q s.1.1 s.1.2 →ₗ[R] A) := { toFun := fun f s => match s with | ⟨(0, 0), _⟩ => 0 | ⟨(0, q' + 1), hpq⟩ => (-1 : R) ^ 0 • dvK 0 q' (f ⟨(0, q'), by dsimp at hpq ⊢; omega⟩) | ⟨(p' + 1, 0), hpq⟩ => dhK p' 0 (f ⟨(p', 0), by dsimp at hpq ⊢; omega⟩) | ⟨(p' + 1, q' + 1), hpq⟩ => dhK p' (q' + 1) (f ⟨(p', q' + 1), by dsimp at hpq ⊢; omega⟩) + (-1 : R) ^ (p' + 1) • dvK (p' + 1) q' (f ⟨(p' + 1, q'), by dsimp at hpq ⊢; omega⟩), map_add' := fun f g => by funext ⟨⟨p, q⟩, hpq⟩; cases p <;> cases q <;> simp only [Pi.add_apply, map_add, smul_add, add_zero] <;> exact add_add_add_comm _ _ _ _, map_smul' := fun r f => by funext ⟨⟨p, q⟩, hpq⟩; cases p <;> cases q <;> simp only [Pi.smul_apply, map_smul, smul_add, smul_zero, RingHom.id_apply, smul_comm ((-1 : R) ^ _) r] }; let filt (r n : ℕ) : Submodule R (∀ s : { pq : ℕ × ℕ // pq.1 + pq.2 = n }, Q s.1.1 s.1.2 →ₗ[R] A) := { carrier := { f | ∀ s : { pq : ℕ × ℕ // pq.1 + pq.2 = n }, s.1.1 < r → f s = 0 }, add_mem' := fun ha hb s hp => by simp [ha s hp, hb s hp], zero_mem' := fun _ _ => rfl, smul_mem' := fun c _ ha s hp => by simp [ha s hp] }; let coh {U V W : Type u} [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] (f : U →ₗ[R] V) (g : V →ₗ[R] W) := LinearMap.ker g ⧸ Submodule.comap (LinearMap.ker g).subtype (LinearMap.range f); let Hcol0 (p : ℕ) := LinearMap.ker (dvK p 0); let HcolS (p q : ℕ) := coh (dvK p q) (dvK p (q + 1)); let HTot0 := LinearMap.ker (dTotK 0); let HTotS (n : ℕ) := coh (dTotK n) (dTotK (n + 1)); let dHomTot (n : ℕ) : ((∀ s : { pq : ℕ × ℕ // pq.1 + pq.2 = n }, Q s.1.1 s.1.2) →ₗ[R] A) →ₗ[R] ((∀ s : { pq : ℕ × ℕ // pq.1 + pq.2 = n + 1 }, Q s.1.1 s.1.2) →ₗ[R] A) := { toFun := fun φ => φ.comp (dTotQ n), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }; let HExtTot0 := LinearMap.ker (dHomTot 0); let HExtTotS (n : ℕ) := coh (dHomTot n) (dHomTot (n + 1)); (∀ n, Module.Projective R (∀ s : { pq : ℕ × ℕ // pq.1 + pq.2 = n }, Q s.1.1 s.1.2)) ∧ Function.Surjective εTot ∧ LinearMap.range (dTotQ 0) = LinearMap.ker εTot ∧ (∀ n, LinearMap.range (dTotQ (n + 1)) = LinearMap.ker (dTotQ n)) ∧ (∀ n, (dTotK (n + 1)).comp (dTotK n) = 0) ∧ (∀ n, ∃ e : (∀ s : { pq : ℕ × ℕ // pq.1 + pq.2 = n }, Q s.1.1 s.1.2 →ₗ[R] A) ≃ₗ[R] ((∀ s : { pq : ℕ × ℕ // pq.1 + pq.2 = n }, Q s.1.1 s.1.2) →ₗ[R] A), ∀ f x, e f x = ∑ i : Fin (n + 1), f ⟨(i.val, n - i.val), by dsimp; omega⟩ (x ⟨(i.val, n - i.val), by dsimp; omega⟩)) ∧ Nonempty (HTot0 ≃ₗ[R] HExtTot0) ∧ (∀ n, Nonempty (HTotS n ≃ₗ[R] HExtTotS n)) ∧ (∀ r n, filt (r + 1) n ≤ filt r n) ∧ (∀ n, filt 0 n = ⊤) ∧ (∀ n, filt (n + 1) n = ⊥) ∧ (∀ r n, (dTotK n) '' (filt r n : Set (∀ s : { pq : ℕ × ℕ // pq.1 + pq.2 = n }, Q s.1.1 s.1.2 →ₗ[R] A)) ⊆ (filt r (n + 1) : Set (∀ s : { pq : ℕ × ℕ // pq.1 + pq.2 = n + 1 }, Q s.1.1 s.1.2 →ₗ[R] A))) ∧ (∀ p q, ∃ egr : ((filt p (p + q)) ⧸ Submodule.comap (filt p (p + q)).subtype (filt (p + 1) (p + q))) ≃ₗ[R] (Q p q →ₗ[R] A), ∀ f : filt p (p + q), egr (Submodule.Quotient.mk f) = f.1 ⟨(p, q), rfl⟩) ∧ (∃ (d1_0 : ∀ p, Hcol0 p →ₗ[R] Hcol0 (p + 1)) (d1_S : ∀ p q, HcolS p q →ₗ[R] HcolS (p + 1) q), (∀ p, (d1_0 (p + 1)).comp (d1_0 p) = 0) ∧ (∀ p q, (d1_S (p + 1) q).comp (d1_S p q) = 0) ∧ (∀ p (f : Hcol0 p), (d1_0 p f).1 = dhK p 0 f.1) ∧ (∀ p q (f : LinearMap.ker (dvK p (q + 1))) (hf : dhK p (q + 1) f.1 ∈ LinearMap.ker (dvK (p + 1) (q + 1))), d1_S p q (Submodule.Quotient.mk f) = Submodule.Quotient.mk ⟨dhK p (q + 1) f.1, hf⟩)) ∧ ((∀ p q, Subsingleton (Q p (q + 1))) → (∀ p q, Subsingleton (HcolS p q)) ∧ (∃ e0 : HTot0 ≃ₗ[R] LinearMap.ker (dhK 0 0), ∀ z : HTot0, (e0 z).1 = z.1 ⟨(0, 0), rfl⟩) ∧ (∀ n, Nonempty (HTotS n ≃ₗ[R] coh (dhK n 0) (dhK (n + 1) 0)))) ∧ ((∀ p q, 2 ≤ p → Subsingleton (Q p q)) → ∃ (r0 : HTot0 →ₗ[R] Hcol0 0) (d0 : Hcol0 0 →ₗ[R] Hcol0 1) (δ0 : Hcol0 1 →ₗ[R] HTotS 0) (rS : ∀ q, HTotS q →ₗ[R] HcolS 0 q) (dq : ∀ q, HcolS 0 q →ₗ[R] HcolS 1 q) (δS : ∀ q, HcolS 1 q →ₗ[R] HTotS (q + 1)), Function.Injective r0 ∧ LinearMap.range r0 = LinearMap.ker d0 ∧ LinearMap.range d0 = LinearMap.ker δ0 ∧ LinearMap.range δ0 = LinearMap.ker (rS 0) ∧ (∀ q, LinearMap.range (rS q) = LinearMap.ker (dq q)) ∧ (∀ q, LinearMap.range (dq q) = LinearMap.ker (δS q)) ∧ (∀ q, LinearMap.range (δS q) = LinearMap.ker (rS (q + 1)))) := by sorry

end OMA.S_mo_379190
