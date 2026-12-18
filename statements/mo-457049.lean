import Mathlib

/-!
# Fusion categories with PSU(2)_k fusion rules

Source: https://mathoverflow.net/questions/457049

Let `R_k` be the fusion ring with `SU(2)_k` (equivalently `A_{k+1}`) fusion rules on simple
objects `{0, 1, ..., k}`, and let `PSU(2)_k` be its even fusion subring `{a | a % 2 = 0}`.

The question asks two things for `PSU(2)_k` fusion categories:
1. Can every fusion category with `PSU(2)_k` fusion rules be obtained (up to gauge equivalence
   and fusion-ring automorphisms) by restricting the `F`-symbols of a fusion category with
   `SU(2)_k` fusion rules to even objects?
2. Does `#PSU(2)_k = #SU(2)_k / 2`, where `#` denotes the number of inequivalent fusion
   categories up to gauge equivalence and fusion-ring automorphisms?

Both claims fail at `k = 2`.
-/

namespace OMA.S_mo_457049

/-- Multiplicity-free `SU(2)_k` fusion rules on `{0, ..., k}`: `N k a b c` holds iff simple
object `c` appears in the tensor product `a ⊗ b`. -/
def N (k : ℕ) (a b c : Fin (k + 1)) : Prop :=
  (a.val + b.val + c.val) % 2 = 0 ∧
    a.val ≤ b.val + c.val ∧ b.val ≤ a.val + c.val ∧ c.val ≤ a.val + b.val ∧
    a.val + b.val + c.val ≤ 2 * k

instance instDecidableN (k : ℕ) (a b c : Fin (k + 1)) : Decidable (N k a b c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-- Even simple objects forming the `PSU(2)_k` fusion subring. -/
abbrev EvenObj (k : ℕ) : Type := {a : Fin (k + 1) // a.val % 2 = 0}

/-- The tensor unit `0` as an even object in `PSU(2)_k`. -/
def evenZero (k : ℕ) : EvenObj k := ⟨0, by simp⟩

/-- Restricted fusion rules on the even subring `PSU(2)_k`. -/
def N_even (k : ℕ) (a b c : EvenObj k) : Prop := N k a.1 b.1 c.1

instance instDecidableNEven (k : ℕ) (a b c : EvenObj k) : Decidable (N_even k a b c) :=
  inferInstanceAs (Decidable (N k a.1 b.1 c.1))

/-- Admissibility of a 6-tuple `(a, b, c, d, e, f)` for the associator `F^{a,b,c}_{d;e,f}`. -/
def Admissible {Obj : Type*} (R : Obj → Obj → Obj → Prop) (a b c d e f : Obj) : Prop :=
  R a b e ∧ R e c d ∧ R b c f ∧ R a f d

/-- Skeletal multiplicity-free `F`-symbol solution (unit-normalized associator satisfying the
pentagon equations) on a fusion ring `(Obj, R, unit)`. Non-admissible entries vanish so that
solutions depend only on their admissible `F`-symbols. -/
structure FSol (Obj : Type*) [Fintype Obj] [DecidableEq Obj]
    (R : Obj → Obj → Obj → Prop) [∀ a b c, Decidable (R a b c)] (unit : Obj) where
  F : Obj → Obj → Obj → Obj → Obj → Obj → ℂ
  vanish : ∀ a b c d e f, ¬ Admissible R a b c d e f → F a b c d e f = 0
  nonzero : ∀ a b c d e f, Admissible R a b c d e f → F a b c d e f ≠ 0
  unit_norm : ∀ a b c d e f, Admissible R a b c d e f →
    (a = unit ∨ b = unit ∨ c = unit) → F a b c d e f = 1
  pentagon : ∀ a b c d e h m k g,
    R a b e → R e c h → R h d m → R c d k → R e k m → R b k g → R a g m →
    (∑ f : Obj, if R b c f ∧ R a f h ∧ R f d g then
      F a b c h e f * F a f d m h g * F b c d g f k else 0) =
    F e c d m h k * F a b k m e g
  inv : ∀ a b c d : Obj, ∃ G : Obj → Obj → ℂ,
    ∀ e₁ e₂ : Obj, R a b e₁ → R e₁ c d → R a b e₂ → R e₂ c d →
      (∑ f : Obj, if R b c f ∧ R a f d then F a b c d e₁ f * G f e₂ else 0) =
        if e₁ = e₂ then 1 else 0

/-- Equivalence of `F`-symbol solutions up to gauge transformations and fusion-ring
automorphisms. -/
def FusionEquiv {Obj : Type*} [Fintype Obj] [DecidableEq Obj]
    (R : Obj → Obj → Obj → Prop) [∀ a b c, Decidable (R a b c)] {unit : Obj}
    (C₁ C₂ : FSol Obj R unit) : Prop :=
  ∃ (σ : Obj ≃ Obj) (g : Obj → Obj → Obj → ℂ),
    σ unit = unit ∧
    (∀ a b c, R (σ a) (σ b) (σ c) ↔ R a b c) ∧
    (∀ a b c, R a b c → g a b c ≠ 0) ∧
    (∀ a b c d e f, Admissible R a b c d e f →
      C₂.F (σ a) (σ b) (σ c) (σ d) (σ e) (σ f) * g a b e * g e c d =
        C₁.F a b c d e f * g b c f * g a f d)

/-- Setoid of equivalence up to gauge transformations and fusion-ring automorphisms. -/
def fusionSetoid (Obj : Type*) [Fintype Obj] [DecidableEq Obj]
    (R : Obj → Obj → Obj → Prop) [∀ a b c, Decidable (R a b c)] (unit : Obj) :
    Setoid (FSol Obj R unit) where
  r := FusionEquiv R
  iseqv :=
    { refl := fun C => ⟨Equiv.refl Obj, fun _ _ _ => 1, rfl, fun _ _ _ => Iff.rfl,
        fun _ _ _ _ => one_ne_zero, fun _ _ _ _ _ _ _ => by simp⟩
      symm := by
        rintro C₁ C₂ ⟨σ, g, hσu, hσR, hg0, hF⟩
        refine ⟨σ.symm, fun a b c => (g (σ.symm a) (σ.symm b) (σ.symm c))⁻¹,
          σ.symm_apply_eq.mpr hσu.symm, fun a b c => ?_, fun a b c h => ?_, fun a b c d e f had => ?_⟩
        · simpa using (hσR (σ.symm a) (σ.symm b) (σ.symm c)).symm
        · exact inv_ne_zero (hg0 _ _ _ ((hσR _ _ _).mp (by simpa using h)))
        · have had' : Admissible R (σ.symm a) (σ.symm b) (σ.symm c) (σ.symm d)
              (σ.symm e) (σ.symm f) := by
            refine ⟨(hσR _ _ _).mp (by simpa using had.1), (hσR _ _ _).mp (by simpa using had.2.1),
              (hσR _ _ _).mp (by simpa using had.2.2.1), (hσR _ _ _).mp (by simpa using had.2.2.2)⟩
          have h1 := hF _ _ _ _ _ _ had'
          simp only [Equiv.apply_symm_apply] at h1
          have hg1 : g (σ.symm a) (σ.symm b) (σ.symm e) ≠ 0 := hg0 _ _ _ had'.1
          have hg2 : g (σ.symm e) (σ.symm c) (σ.symm d) ≠ 0 := hg0 _ _ _ had'.2.1
          have hg3 : g (σ.symm b) (σ.symm c) (σ.symm f) ≠ 0 := hg0 _ _ _ had'.2.2.1
          have hg4 : g (σ.symm a) (σ.symm f) (σ.symm d) ≠ 0 := hg0 _ _ _ had'.2.2.2
          field_simp
          linear_combination -h1
      trans := by
        rintro C₁ C₂ C₃ ⟨σ₁, g₁, hσ1u, hσ1R, hg1, hF1⟩ ⟨σ₂, g₂, hσ2u, hσ2R, hg2, hF2⟩
        refine ⟨σ₁.trans σ₂, fun a b c => g₁ a b c * g₂ (σ₁ a) (σ₁ b) (σ₁ c),
          by simp [hσ1u, hσ2u], fun a b c => (hσ2R _ _ _).trans (hσ1R a b c),
          fun a b c h => mul_ne_zero (hg1 a b c h) (hg2 _ _ _ ((hσ1R a b c).mpr h)),
          fun a b c d e f had => ?_⟩
        have had1 : Admissible R (σ₁ a) (σ₁ b) (σ₁ c) (σ₁ d) (σ₁ e) (σ₁ f) :=
          ⟨(hσ1R a b e).mpr had.1, (hσ1R e c d).mpr had.2.1,
           (hσ1R b c f).mpr had.2.2.1, (hσ1R a f d).mpr had.2.2.2⟩
        have h1 := hF1 a b c d e f had
        have h2 := hF2 (σ₁ a) (σ₁ b) (σ₁ c) (σ₁ d) (σ₁ e) (σ₁ f) had1
        simp only [Equiv.trans_apply]
        calc C₃.F (σ₂ (σ₁ a)) (σ₂ (σ₁ b)) (σ₂ (σ₁ c)) (σ₂ (σ₁ d)) (σ₂ (σ₁ e)) (σ₂ (σ₁ f)) *
              (g₁ a b e * g₂ (σ₁ a) (σ₁ b) (σ₁ e)) * (g₁ e c d * g₂ (σ₁ e) (σ₁ c) (σ₁ d))
            = (C₃.F (σ₂ (σ₁ a)) (σ₂ (σ₁ b)) (σ₂ (σ₁ c)) (σ₂ (σ₁ d)) (σ₂ (σ₁ e)) (σ₂ (σ₁ f)) *
                g₂ (σ₁ a) (σ₁ b) (σ₁ e) * g₂ (σ₁ e) (σ₁ c) (σ₁ d)) * g₁ a b e * g₁ e c d := by ring
          _ = (C₂.F (σ₁ a) (σ₁ b) (σ₁ c) (σ₁ d) (σ₁ e) (σ₁ f) * g₂ (σ₁ b) (σ₁ c) (σ₁ f) *
                g₂ (σ₁ a) (σ₁ f) (σ₁ d)) * g₁ a b e * g₁ e c d := by rw [h2]
          _ = (C₂.F (σ₁ a) (σ₁ b) (σ₁ c) (σ₁ d) (σ₁ e) (σ₁ f) * g₁ a b e * g₁ e c d) *
                g₂ (σ₁ b) (σ₁ c) (σ₁ f) * g₂ (σ₁ a) (σ₁ f) (σ₁ d) := by ring
          _ = C₁.F a b c d e f * (g₁ b c f * g₂ (σ₁ b) (σ₁ c) (σ₁ f)) *
                (g₁ a f d * g₂ (σ₁ a) (σ₁ f) (σ₁ d)) := by rw [h1]; ring }

/-- Restrict an `SU(2)_k` `F`-symbol solution to the even subring `PSU(2)_k`. -/
def restrictEven (k : ℕ) (D : FSol (Fin (k + 1)) (N k) 0) :
    FSol (EvenObj k) (N_even k) (evenZero k) where
  F a b c d e f := D.F a.1 b.1 c.1 d.1 e.1 f.1
  vanish a b c d e f h := D.vanish a.1 b.1 c.1 d.1 e.1 f.1 h
  nonzero a b c d e f h := D.nonzero a.1 b.1 c.1 d.1 e.1 f.1 h
  unit_norm a b c d e f h hu := by
    apply D.unit_norm a.1 b.1 c.1 d.1 e.1 f.1 h
    rcases hu with rfl | rfl | rfl <;> simp [evenZero]
  pentagon a b c d e h m kg g ha hb hc hd he hf hg := by
    have hp := D.pentagon a.1 b.1 c.1 d.1 e.1 h.1 m.1 kg.1 g.1 ha hb hc hd he hf hg
    refine (Fintype.sum_of_injective (Subtype.val : EvenObj k → Fin (k + 1)) Subtype.val_injective
      (fun f : EvenObj k => if N_even k b c f ∧ N_even k a f h ∧ N_even k f d g then
        D.F a.1 b.1 c.1 h.1 e.1 f.1 * D.F a.1 f.1 d.1 m.1 h.1 g.1 * D.F b.1 c.1 d.1 g.1 f.1 kg.1 else 0)
      (fun f : Fin (k + 1) => if N k b.1 c.1 f ∧ N k a.1 f h.1 ∧ N k f d.1 g.1 then
        D.F a.1 b.1 c.1 h.1 e.1 f * D.F a.1 f d.1 m.1 h.1 g.1 * D.F b.1 c.1 d.1 g.1 f kg.1 else 0)
      (fun f hf => if_neg fun hN => hf ⟨⟨f, by have := b.2; have := c.2; have := hN.1.1; omega⟩, rfl⟩)
      (fun f => by
        by_cases hN : N k b.1 c.1 f.1 ∧ N k a.1 f.1 h.1 ∧ N k f.1 d.1 g.1
        · simp [N_even, hN]
        · simp [N_even, hN])).trans hp
  inv a b c d := by
    obtain ⟨G, hG⟩ := D.inv a.1 b.1 c.1 d.1
    refine ⟨fun f e₂ => G f.1 e₂.1, fun e₁ e₂ h1 h2 h3 h4 => ?_⟩
    have hp := hG e₁.1 e₂.1 h1 h2 h3 h4
    refine (Fintype.sum_of_injective (Subtype.val : EvenObj k → Fin (k + 1)) Subtype.val_injective
      (fun f : EvenObj k => if N_even k b c f ∧ N_even k a f d then
        D.F a.1 b.1 c.1 d.1 e₁.1 f.1 * G f.1 e₂.1 else 0)
      (fun f : Fin (k + 1) => if N k b.1 c.1 f ∧ N k a.1 f d then
        D.F a.1 b.1 c.1 d.1 e₁.1 f * G f e₂.1 else 0)
      (fun f hf => if_neg fun hN => hf ⟨⟨f, by have := b.2; have := c.2; have := hN.1.1; omega⟩, rfl⟩)
      (fun f => by
        by_cases hN : N k b.1 c.1 f.1 ∧ N k a.1 f.1 d.1
        · simp [N_even, hN]
        · simp [N_even, hN])).trans ?_
    simpa [Subtype.ext_iff] using hp

theorem main :
    (¬ ∀ k : ℕ, 1 ≤ k →
      ∀ C : FSol (EvenObj k) (N_even k) (evenZero k),
        ∃ D : FSol (Fin (k + 1)) (N k) 0,
          FusionEquiv (N_even k) C (restrictEven k D)) ∧
    (¬ ∀ k : ℕ, 1 ≤ k →
      2 * Nat.card (Quotient (fusionSetoid (EvenObj k) (N_even k) (evenZero k))) =
        Nat.card (Quotient (fusionSetoid (Fin (k + 1)) (N k) 0))) := by
  sorry

end OMA.S_mo_457049
