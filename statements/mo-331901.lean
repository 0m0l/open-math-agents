import Mathlib

/-!
# Ramification of holomorphic maps is ramification of the maximal ideals of the stalks
Source: https://mathoverflow.net/questions/331901

The asker compares the ramification index `r` of a holomorphic map of Riemann surfaces at a point
(in local charts the map is `z ↦ z ^ r`) with the ramification index `e` of a prime in an extension
of number fields (`p O_L = P_1 ^ e_1 ⋯ P_n ^ e_n`). They propose to compare them through the stalk
map `O_{Y,y} → O_{X,x}` of the sheaves of holomorphic functions, but doubt it: the map sends `m_y`
into `m_x`, so they do not expect ramification behaviour of the form `m_y O_{X,x} = m_x ^ r`.

It does hold, and this is the precise connection. We work in a local chart: `O0` is the stalk at
`0` of the sheaf of holomorphic functions on `ℂ` (germs at `0` of functions analytic at `0`), `m0`
is its maximal ideal (germs vanishing at `0`), and a holomorphic germ `f` with `f 0 = 0` induces the
stalk map `pullback f : O0 →+* O0`, `g ↦ g ∘ f`. We prove:

* if `f` vanishes to order exactly `n` at `0` (the analytic ramification index of `f`), then the
  extended ideal `m0 O0 = Ideal.map (pullback f) m0` equals `m0 ^ n`, and `n` is exactly the largest
  `k` with `Ideal.map (pullback f) m0 ≤ m0 ^ k`, i.e. `n` is the ramification index of `m0` over
  `m0` in the sense of algebraic number theory (the classical `Ideal.ramificationIdx'`);
* in particular, for the asker's local normal form `z ↦ z ^ r` with `r ≥ 1`, the extended ideal
  is `m0 ^ r`.

So the two notions of ramification index coincide. This is the classical dictionary between
Riemann surfaces and Dedekind domains (see e.g. Forster, Lectures on Riemann Surfaces, and the
function-field analogy in Neukirch, Algebraic Number Theory).
-/

namespace OMA.S_mo_331901

open Filter Topology

/-- The stalk at `0` of the sheaf of holomorphic functions on `ℂ`: germs at `0` of functions that
are analytic at `0`. -/
def O0 : Subring (Germ (𝓝 (0 : ℂ)) ℂ) where
  carrier := {g | ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧ (h : Germ (𝓝 (0 : ℂ)) ℂ) = g}
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, ha.mul hb, rfl⟩
  one_mem' := ⟨fun _ => 1, analyticAt_const, rfl⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, ha.add hb, rfl⟩
  zero_mem' := ⟨fun _ => 0, analyticAt_const, rfl⟩
  neg_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨-a, ha.neg, rfl⟩

/-- The maximal ideal of the stalk `O0`: the germs whose value at `0` is `0`. -/
noncomputable def m0 : Ideal O0 := RingHom.ker ((Germ.valueRingHom : Germ (𝓝 (0 : ℂ)) ℂ →+* ℂ).comp O0.subtype)

/-- The stalk map `g ↦ g ∘ f` of a holomorphic germ `f` with `f 0 = 0`. -/
noncomputable def pullback (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0) : O0 →+* O0 :=
  have hT : Tendsto f (𝓝 0) (𝓝 0) := by
    have := hf.continuousAt.tendsto
    rwa [h0] at this
  { toFun := fun g => ⟨g.1.compTendsto f hT, by
      obtain ⟨h, hh, e⟩ := g.2
      refine ⟨h ∘ f, hh.comp_of_eq hf h0, ?_⟩
      rw [← e]
      rfl⟩
    map_one' := rfl
    map_mul' := fun a b => by
      apply Subtype.ext
      obtain ⟨p, -, ep⟩ := a.2
      obtain ⟨q, -, eq⟩ := b.2
      change (a.1 * b.1).compTendsto f hT = a.1.compTendsto f hT * b.1.compTendsto f hT
      rw [← ep, ← eq]
      rfl
    map_zero' := rfl
    map_add' := fun a b => by
      apply Subtype.ext
      obtain ⟨p, -, ep⟩ := a.2
      obtain ⟨q, -, eq⟩ := b.2
      change (a.1 + b.1).compTendsto f hT = a.1.compTendsto f hT + b.1.compTendsto f hT
      rw [← ep, ← eq]
      rfl }

/-- The analytic ramification index equals the ramification index of the extension of the maximal
ideals of the stalks: `m0 O0 = m0 ^ n` exactly, with `n` the largest such exponent; for the local
normal form `z ↦ z ^ r` this exponent is `r`. -/
theorem main :
    (∀ (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0) (n : ℕ),
      analyticOrderAt f 0 = n →
        Ideal.map (pullback f hf h0) m0 = m0 ^ n ∧
          ∀ k : ℕ, Ideal.map (pullback f hf h0) m0 ≤ m0 ^ k ↔ k ≤ n) ∧
    (∀ r : ℕ, 0 < r → ∀ (hf : AnalyticAt ℂ (fun z : ℂ => z ^ r) 0)
      (h0 : (fun z : ℂ => z ^ r) 0 = 0),
        Ideal.map (pullback (fun z : ℂ => z ^ r) hf h0) m0 = m0 ^ r) := by
  sorry

end OMA.S_mo_331901
