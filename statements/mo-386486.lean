import Mathlib

/-!
# Central mu_2-extensions via abelianization and double covers of GL_1 and U_1

Source: https://mathoverflow.net/questions/386486
Claim location: Comments [0] (reduction Ext(G, mu_2) ≃ Ext(G^ab, mu_2) and double covers of GL_1, U_1).

The comments reduce the classification of central extensions 1 -> mu_2 -> E~ -> G -> 1 to the
abelianization G^ab = G/[G, G] when [G, G] is simply connected (admits a splitting of every
central mu_2-cover), and identify the nontrivial double covers GL_1 ->[z |-> z^2] GL_1 and
U_1 ->[z |-> z^2] U_1 (distinct from the split covers mu_2 x GL_1 and mu_2 x U_1).

Conventions mapped to Mathlib:
- `mu2 := Multiplicative (ZMod 2)` models `μ_2 = {±1}` as a multiplicative abelian group of order 2.
- `CentExt2 G` bundles a central extension `1 → μ_2 → E → G → 1` (`ι` injective, `π` surjective,
  `ι.range = π.ker`, `ι` lands in the center of `E`).
- `ExtEquiv e1 e2` is equivalence of central `μ_2`-extensions (`φ : E1 ≃* E2` fixing `ι` and `π`),
  with setoid `extSetoid G` and quotient `Ext2 G := Quotient (extSetoid G)`.
- `pullExt f e` is the pullback `E ×_H G` along a group homomorphism `f : G →* H`.
- `IsMu2SC H` states that `H` is perfect (`commutator H = ⊤`) and every central `μ_2`-extension
  of `H` admits a splitting homomorphism `s : H →* E` with `π.comp s = id`.
- `splitExt G` is the trivial extension `μ_2 × G`.
- `sqExtC` is the squaring cover `ℂˣ →[z ↦ z²] ℂˣ` and `sqExtU` is `Circle →[z ↦ z²] Circle`.

What is formalized:
1. Pullback functoriality: `pullExt f` preserves `ExtEquiv` and induces `pullExtQ f : Ext2 H → Ext2 G`.
2. Abelianization reduction (comment [0]): for every group `G` whose commutator subgroup
   `commutator G` satisfies `IsMu2SC (commutator G)`:
   `pullExtQ (Abelianization.of : G →* Abelianization G) : Ext2 (Abelianization G) → Ext2 G`
   is bijective.
3. Determinant map for `GL_n(K)`: for every field `K` and `n ≥ 1`,
   `Matrix.GeneralLinearGroup.det : GL (Fin n) K →* Kˣ` is surjective with kernel
   `{g | g.det = 1}`.
4. Double covers of `GL_1(ℂ) = ℂˣ` and `U_1 = Circle`:
   - `sqExtC` and `sqExtU` are genuine central `μ_2`-extensions.
   - Neither `sqExtC` nor `sqExtU` is equivalent to the corresponding split extension in `Ext2`.
5. Every homomorphism `ℂˣ →* mu2` is trivial (since `ℂˣ` is `2`-divisible).

Not formalized: algebraic/étale group-scheme classification showing `|Ext_alg(GL_1, μ_2)| = 2`
and `|Ext_alg(U_1, μ_2)| = 2`, Galois cohomology `H^1(F, G~)` over local fields `F`, or
simply-connectedness of `SL_n` over nonarchimedean local fields.

Credit: @yhay81
-/

namespace OMA.S_mo_386486

/-- The multiplicative group `μ_2` modeled as `Multiplicative (ZMod 2)`. -/
abbrev mu2 : Type := Multiplicative (ZMod 2)

/-- A central extension `1 → μ_2 → E → G → 1` of a group `G`. -/
structure CentExt2 (G : Type) [Group G] : Type 1 where
  E : Type
  grp : Group E
  ι : @MonoidHom mu2 E _ grp.toMulOne
  π : @MonoidHom E G grp.toMulOne _
  ι_inj : Function.Injective ι
  π_surj : Function.Surjective π
  exact : ∀ e : E, π e = 1 ↔ ∃ z : mu2, ι z = e
  central : ∀ (z : mu2) (e : E), @HMul.hMul E E E (@instHMul E grp.toMul) (ι z) e = @HMul.hMul E E E (@instHMul E grp.toMul) e (ι z)

/-- Equivalence of central `μ_2`-extensions over `G`. -/
def ExtEquiv {G : Type} [Group G] (e1 e2 : CentExt2 G) : Prop :=
  ∃ φ : @MulEquiv e1.E e2.E e1.grp.toMul e2.grp.toMul,
    (∀ z : mu2, φ (e1.ι z) = e2.ι z) ∧ (∀ x : e1.E, e2.π (φ x) = e1.π x)

/-- Setoid of isomorphism classes of central `μ_2`-extensions of `G`. -/
def extSetoid (G : Type) [Group G] : Setoid (CentExt2 G) where
  r := ExtEquiv
  iseqv :=
    ⟨fun e => by
      letI := e.grp
      exact ⟨MulEquiv.refl e.E, fun _ => rfl, fun _ => rfl⟩,
     fun {e1 e2} ⟨φ, hι, hπ⟩ => by
      letI := e1.grp; letI := e2.grp
      exact ⟨φ.symm,
        fun z => by apply φ.injective; rw [φ.apply_symm_apply, hι z],
        fun y => by have := hπ (φ.symm y); rw [φ.apply_symm_apply] at this; exact this.symm⟩,
     fun {e1 e2 e3} ⟨φ, hι1, hπ1⟩ ⟨ψ, hι2, hπ2⟩ => by
      letI := e1.grp; letI := e2.grp; letI := e3.grp
      exact ⟨φ.trans ψ,
        fun z => (congrArg ψ (hι1 z)).trans (hι2 z),
        fun x => (hπ2 (φ x)).trans (hπ1 x)⟩⟩

/-- Set `Ext(G, μ_2)` of isomorphism classes of central `μ_2`-extensions of `G`. -/
def Ext2 (G : Type) [Group G] : Type 1 := Quotient (extSetoid G)

/-- A group `H` is perfect and every central `μ_2`-extension of `H` admits a splitting. -/
def IsMu2SC (H : Type) [Group H] : Prop :=
  commutator H = ⊤ ∧
  ∀ e : CentExt2 H, ∃ s : @MonoidHom H e.E _ e.grp.toMulOne, ∀ h : H, e.π (s h) = h

/-- Pullback of a central `μ_2`-extension along `f : G →* H`. -/
def pullExt {G H : Type} [Group G] [Group H] (f : G →* H) (e : CentExt2 H) : CentExt2 G :=
  letI := e.grp
  let P : Subgroup (e.E × G) :=
    { carrier := {p | e.π p.1 = f p.2}
      one_mem' := by change e.π 1 = f 1; rw [map_one, map_one]
      mul_mem' := fun {a b} ha hb => by
        change e.π (a.1 * b.1) = f (a.2 * b.2)
        rw [map_mul, map_mul, ha, hb]
      inv_mem' := fun {a} ha => by
        change e.π a.1⁻¹ = f a.2⁻¹
        rw [map_inv, map_inv, ha] }
  { E := P
    grp := inferInstance
    ι := { toFun := fun z => ⟨(e.ι z, 1), by change e.π (e.ι z) = f 1; rw [map_one, (e.exact _).mpr ⟨z, rfl⟩]⟩
           map_one' := Subtype.ext (Prod.ext (map_one e.ι) rfl)
           map_mul' := fun a b => Subtype.ext (Prod.ext (map_mul e.ι a b) (one_mul 1).symm) }
    π := { toFun := fun p => p.1.2
           map_one' := rfl
           map_mul' := fun _ _ => rfl }
    ι_inj := fun a b h => e.ι_inj (congrArg (fun p : P => p.1.1) h)
    π_surj := fun g => by
      obtain ⟨x, hx⟩ := e.π_surj (f g)
      exact ⟨⟨(x, g), hx⟩, rfl⟩
    exact := fun ⟨⟨x, g⟩, hxg⟩ => by
      constructor
      · intro hg; change g = 1 at hg; subst hg; change e.π x = f 1 at hxg; rw [map_one] at hxg
        obtain ⟨z, hz⟩ := (e.exact x).mp hxg
        exact ⟨z, Subtype.ext (Prod.ext hz rfl)⟩
      · rintro ⟨z, hz⟩; exact (congrArg (fun p : P => p.1.2) hz).symm
    central := fun z ⟨⟨x, g⟩, _⟩ => Subtype.ext (Prod.ext (e.central z x) (by simp)) }

/-- Pullback on `Ext2` induced by a group homomorphism `f : G →* H`. -/
def pullExtQ {G H : Type} [Group G] [Group H] (f : G →* H) : Ext2 H → Ext2 G :=
  Quotient.lift (fun e => Quotient.mk (extSetoid G) (pullExt f e)) fun e1 e2 ⟨φ, hι, hπ⟩ => by
    apply Quotient.sound
    letI := e1.grp; letI := e2.grp; letI := (pullExt f e1).grp; letI := (pullExt f e2).grp
    let ψ : (pullExt f e1).E ≃* (pullExt f e2).E :=
      { toFun := fun p => ⟨(φ p.1.1, p.1.2), by change e2.π (φ p.1.1) = f p.1.2; rw [hπ]; exact p.2⟩
        invFun := fun q => ⟨(φ.symm q.1.1, q.1.2), by
          change e1.π (φ.symm q.1.1) = f q.1.2
          have := hπ (φ.symm q.1.1); rw [φ.apply_symm_apply] at this; rw [← this]; exact q.2⟩
        left_inv := fun p => Subtype.ext (Prod.ext (φ.symm_apply_apply p.1.1) rfl)
        right_inv := fun q => Subtype.ext (Prod.ext (φ.apply_symm_apply q.1.1) rfl)
        map_mul' := fun a b => Subtype.ext (Prod.ext (map_mul φ a.1.1 b.1.1) rfl) }
    exact ⟨ψ, fun z => Subtype.ext (Prod.ext (hι z) rfl), fun _ => rfl⟩

/-- Split central `μ_2`-extension `μ_2 × G`. -/
def splitExt (G : Type) [Group G] : CentExt2 G :=
  { E := mu2 × G
    grp := inferInstance
    ι := MonoidHom.inl mu2 G
    π := MonoidHom.snd mu2 G
    ι_inj := fun _ _ h => congrArg Prod.fst h
    π_surj := fun g => ⟨(1, g), rfl⟩
    exact := fun ⟨z, g⟩ => ⟨fun hg => ⟨z, Prod.ext rfl hg.symm⟩, fun ⟨_, hz⟩ => (congrArg Prod.snd hz).symm⟩
    central := fun z ⟨w, g⟩ => Prod.ext (mul_comm z w) (by simp) }

/-- Squaring double cover `1 → μ_2 → ℂˣ →[z ↦ z²] ℂˣ → 1`. -/
noncomputable def sqExtC : CentExt2 ℂˣ :=
  { E := ℂˣ
    grp := inferInstance
    ι := { toFun := fun z => if Multiplicative.toAdd z = 0 then (1 : ℂˣ) else -1
           map_one' := by simp
           map_mul' := fun a b => by
             change (if Multiplicative.toAdd a + Multiplicative.toAdd b = 0 then (1 : ℂˣ) else -1) =
               (if Multiplicative.toAdd a = 0 then (1 : ℂˣ) else -1) *
               (if Multiplicative.toAdd b = 0 then (1 : ℂˣ) else -1)
             have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
             rcases hz2 (Multiplicative.toAdd a) with ha | ha <;>
               rcases hz2 (Multiplicative.toAdd b) with hb | hb <;>
               rw [ha, hb] <;> simp only [add_zero, zero_add, show (1 : ZMod 2) + 1 = 0 by decide, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, mul_one, one_mul]; exact Units.ext (by norm_num) }
    π := { toFun := fun u => u ^ 2
           map_one' := one_pow 2
           map_mul' := fun a b => mul_pow a b 2 }
    ι_inj := fun a b h => by
      have hne : (-1 : ℂˣ) ≠ 1 := fun heq => by have := congrArg Units.val heq; norm_num at this
      have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      apply Multiplicative.toAdd.injective
      change (if Multiplicative.toAdd a = 0 then (1 : ℂˣ) else -1) =
        (if Multiplicative.toAdd b = 0 then (1 : ℂˣ) else -1) at h
      rcases hz2 (Multiplicative.toAdd a) with ha | ha <;> rcases hz2 (Multiplicative.toAdd b) with hb | hb
      · rw [ha, hb]
      · rw [ha, hb] at h; simp only [show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte] at h; exact absurd h.symm hne
      · rw [ha, hb] at h; simp only [show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte] at h; exact absurd h hne
      · rw [ha, hb]
    π_surj := fun u => by
      obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (u : ℂ) (by decide : 0 < 2)
      have hne : w ≠ 0 := fun h0 => u.ne_zero (by rw [← hw, h0]; norm_num)
      exact ⟨Units.mk0 w hne, Units.ext (by simpa [pow_two] using hw)⟩
    exact := fun u => by
      constructor
      · intro hsq
        have hc : (u : ℂ) ^ 2 = 1 := congrArg Units.val hsq
        rcases sq_eq_one_iff.mp hc with h1 | hm1
        · exact ⟨1, Units.ext (by simp [h1])⟩
        · exact ⟨Multiplicative.ofAdd (1 : ZMod 2), Units.ext (by simp [show (1 : ZMod 2) ≠ 0 by decide, hm1])⟩
      · rintro ⟨z, rfl⟩
        apply Units.ext
        change ((if Multiplicative.toAdd z = 0 then (1 : ℂˣ) else -1 : ℂˣ) : ℂ) ^ 2 = 1
        split_ifs <;> norm_num
    central := fun _ _ => mul_comm _ _ }

/-- Squaring double cover `1 → μ_2 → U_1 →[z ↦ z²] U_1 → 1`. -/
noncomputable def sqExtU : CentExt2 Circle :=
  { E := Circle
    grp := inferInstance
    ι := { toFun := fun z => if Multiplicative.toAdd z = 0 then (1 : Circle) else -1
           map_one' := by simp
           map_mul' := fun a b => by
             change (if Multiplicative.toAdd a + Multiplicative.toAdd b = 0 then (1 : Circle) else -1) =
               (if Multiplicative.toAdd a = 0 then (1 : Circle) else -1) *
               (if Multiplicative.toAdd b = 0 then (1 : Circle) else -1)
             have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
             rcases hz2 (Multiplicative.toAdd a) with ha | ha <;>
               rcases hz2 (Multiplicative.toAdd b) with hb | hb <;>
               rw [ha, hb] <;>
               simp only [add_zero, zero_add, show (1 : ZMod 2) + 1 = 0 by decide,
                 show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, mul_one, one_mul]
             exact (Subtype.ext (by norm_num) : (1 : Circle) = (-1) * (-1)) }
    π := { toFun := fun u => u ^ 2
           map_one' := one_pow 2
           map_mul' := fun a b => mul_pow a b 2 }
    ι_inj := fun a b h => by
      have hne : (-1 : Circle) ≠ 1 := fun heq => by have := congrArg Subtype.val heq; norm_num at this
      have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      apply Multiplicative.toAdd.injective
      change (if Multiplicative.toAdd a = 0 then (1 : Circle) else -1) =
        (if Multiplicative.toAdd b = 0 then (1 : Circle) else -1) at h
      rcases hz2 (Multiplicative.toAdd a) with ha | ha <;> rcases hz2 (Multiplicative.toAdd b) with hb | hb
      · rw [ha, hb]
      · rw [ha, hb] at h; simp only [show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte] at h; exact absurd h.symm hne
      · rw [ha, hb] at h; simp only [show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte] at h; exact absurd h hne
      · rw [ha, hb]
    π_surj := fun u => by
      obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (u : ℂ) (by decide : 0 < 2)
      have hnorm : w ∈ Metric.sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm]
        have hu : ‖(u : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
        have hsq : ‖w‖ ^ 2 = 1 := by rw [← norm_pow, hw, hu]
        nlinarith [norm_nonneg w]
      exact ⟨⟨w, hnorm⟩, Subtype.ext hw⟩
    exact := fun u => by
      constructor
      · intro hsq
        have hc : (u : ℂ) ^ 2 = 1 := congrArg Subtype.val hsq
        rcases sq_eq_one_iff.mp hc with h1 | hm1
        · exact ⟨1, Subtype.ext (by simp [h1])⟩
        · exact ⟨Multiplicative.ofAdd (1 : ZMod 2), Subtype.ext (by simp [show (1 : ZMod 2) ≠ 0 by decide, hm1])⟩
      · rintro ⟨z, rfl⟩
        apply Subtype.ext
        change ((if Multiplicative.toAdd z = 0 then (1 : Circle) else -1 : Circle) : ℂ) ^ 2 = 1
        split_ifs <;> norm_num
    central := fun _ _ => mul_comm _ _ }

theorem main : (∀ (G H : Type) [Group G] [Group H] (f : G →* H) (e1 e2 : CentExt2 H), ExtEquiv e1 e2 → ExtEquiv (pullExt f e1) (pullExt f e2)) ∧ (∀ (G : Type) [Group G], IsMu2SC (commutator G) → Function.Bijective (pullExtQ (Abelianization.of : G →* Abelianization G))) ∧ (∀ (K : Type) [Field K] (n : ℕ), 1 ≤ n → Function.Surjective (Matrix.GeneralLinearGroup.det : Matrix.GeneralLinearGroup (Fin n) K →* Kˣ) ∧ ∀ g : Matrix.GeneralLinearGroup (Fin n) K, g ∈ (Matrix.GeneralLinearGroup.det : Matrix.GeneralLinearGroup (Fin n) K →* Kˣ).ker ↔ g.det = 1) ∧ ((¬ ExtEquiv sqExtC (splitExt ℂˣ)) ∧ (Quotient.mk (extSetoid ℂˣ) sqExtC ≠ Quotient.mk (extSetoid ℂˣ) (splitExt ℂˣ))) ∧ ((¬ ExtEquiv sqExtU (splitExt Circle)) ∧ (Quotient.mk (extSetoid Circle) sqExtU ≠ Quotient.mk (extSetoid Circle) (splitExt Circle))) ∧ (∀ φ : ℂˣ →* mu2, ∀ u : ℂˣ, φ u = 1) := by sorry

end OMA.S_mo_386486
