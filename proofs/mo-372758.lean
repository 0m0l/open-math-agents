import OMAStatements.S_mo_372758
import Mathlib
open OMA.S_mo_372758

namespace MO

abbrev SL5 := Matrix.SpecialLinearGroup (Fin 5) (ZMod 11)
abbrev P := SL5 × SL5
def zz : SL5 := ⟨Matrix.diagonal (fun _ => 3), by simp [Matrix.det_diagonal]; decide⟩
abbrev Om := AlgebraicClosure ℚ

theorem zz_comm (g : SL5) : zz * g = g * zz := by
  apply Subtype.ext
  show Matrix.diagonal (fun _ => (3 : ZMod 11)) * g.val = g.val * Matrix.diagonal (fun _ => (3 : ZMod 11))
  exact (Matrix.scalar_commute (3 : ZMod 11) (fun r => Commute.all _ _) g.val).eq

namespace H1

/-- Irreducible characters as functions on the group. -/
def Irr (k G : Type*) [Field k] [Group G] (f : G → k) : Prop :=
  ∃ (d : ℕ) (ρ : _root_.Representation k G (Fin d → k)),
    Representation.IsIrreducible ρ ∧ ∀ g, f g = Representation.character ρ g

theorem rep_mk {G : Type*} [Group G] (c : ConjClasses G) :
    ConjClasses.mk (representative c) = c :=
  Classical.choose_spec (ConjClasses.exists_rep c)

theorem irr_iff {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : _root_.Representation k G V) :
    Representation.IsIrreducible ρ ↔ Nontrivial V ∧
      ∀ W : Submodule k V, (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤ := by
  constructor
  · intro h
    refine ⟨?_, fun W hW => ?_⟩
    · obtain ⟨a, b, hab⟩ := h.toNontrivial.exists_pair_ne
      by_contra hV
      rw [not_nontrivial_iff_subsingleton] at hV
      haveI := (Submodule.subsingleton_iff k (M := V)).2 hV
      exact hab (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))
    · rcases h.eq_bot_or_eq_top ⟨W, fun g v hv => hW g v hv⟩ with h1 | h1
      · left; exact congrArg Subrepresentation.toSubmodule h1
      · right; exact congrArg Subrepresentation.toSubmodule h1
  · rintro ⟨hV, h⟩
    haveI : Nontrivial (Subrepresentation ρ) := ⟨⊥, ⊤, fun h =>
      bot_ne_top (α := Submodule k V) (congrArg Subrepresentation.toSubmodule h)⟩
    have key : ∀ U : Subrepresentation ρ, U = ⊥ ∨ U = ⊤ := fun U =>
      (h U.toSubmodule (fun g x hx => U.apply_mem_toSubmodule g hx)).imp
        (fun h => Subrepresentation.toSubmodule_injective h)
        (fun h => Subrepresentation.toSubmodule_injective h)
    exact { eq_bot_or_eq_top := key }

theorem irr_of_mat {k G : Type*} [Field k] [Group G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) k)ˣ) (h : IsIrreducible ρ) :
    Irr k G (fun g => Matrix.trace (ρ g).val) := by
  let r : _root_.Representation k G (Fin d → k) :=
    { toFun := fun g => Matrix.toLin' (ρ g).val
      map_one' := by simp; rfl
      map_mul' := fun a b => by simp [Matrix.toLin'_mul]; rfl }
  refine ⟨d, r, (irr_iff r).2 ⟨?_, fun W hW => ?_⟩, fun g => ?_⟩
  · haveI : Nonempty (Fin d) := ⟨⟨0, h.1⟩⟩
    infer_instance
  · refine h.2 W fun g x hx => ?_
    have := hW g x hx
    simpa [r, Matrix.toLin'_apply] using this
  · exact (Matrix.trace_toLin'_eq _).symm

theorem irr_of_rep {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ : _root_.Representation k G V)
    (h : Representation.IsIrreducible ρ) : Irr k G (Representation.character ρ) := by
  let e := (Module.finBasis k V).equivFun
  let r : _root_.Representation k G (Fin (Module.finrank k V) → k) :=
    { toFun := fun g => e.conj (ρ g)
      map_one' := by rw [map_one]; exact LinearEquiv.conj_id e
      map_mul' := fun a b => by rw [map_mul]; exact LinearEquiv.conj_comp e _ _ }
  obtain ⟨h1, h2⟩ := (irr_iff ρ).1 h
  refine ⟨_, r, (irr_iff r).2 ⟨e.symm.toEquiv.nontrivial, fun W hW => ?_⟩, fun g => ?_⟩
  · have hs : Function.Surjective e.toLinearMap := e.surjective
    rcases h2 (W.comap e.toLinearMap) (fun g x hx => by
      have := hW g (e x) hx
      simpa [r, LinearEquiv.conj_apply] using this) with h3 | h3
    · left
      apply Submodule.comap_injective_of_surjective hs
      rw [h3]; symm; exact LinearMap.ker_eq_bot.2 e.injective
    · right
      apply Submodule.comap_injective_of_surjective hs
      rw [h3]; rfl
  · exact (LinearMap.trace_conj' _ _).symm

theorem mem_rows {k G : Type*} [Field k] [Group G] (χ : ConjClasses G → k) :
    χ ∈ ordinaryRows k G ↔ Irr k G (fun g => χ (ConjClasses.mk g)) := by
  constructor
  · rintro ⟨d, ρ, hρ, h⟩
    convert irr_of_mat ρ hρ using 1
    funext g
    rw [h]
    have h1 : IsConj (representative (ConjClasses.mk g)) g :=
      ConjClasses.mk_eq_mk_iff_isConj.1 (rep_mk _)
    obtain ⟨c, hc⟩ := isConj_iff.1 h1
    have h2 : (ρ g).val = (ρ c).val * (ρ (representative (ConjClasses.mk g))).val * (ρ c)⁻¹.val := by
      rw [← map_inv, ← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, hc]
    rw [h2, Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]
  · rintro ⟨d, ρ, hρ, h⟩
    obtain ⟨h1, h2⟩ := (irr_iff ρ).1 hρ
    let m : G →* Matrix (Fin d) (Fin d) k :=
      { toFun := fun g => LinearMap.toMatrix' (ρ g)
        map_one' := by simp
        map_mul' := fun a b => by simp [LinearMap.toMatrix'_mul] }
    refine ⟨d, MonoidHom.toHomUnits m, ⟨?_, fun W hW => h2 W fun g x hx => ?_⟩, fun c => ?_⟩
    · rcases Nat.eq_zero_or_pos d with rfl | h0
      · exact absurd h1 (not_nontrivial _)
      · exact h0
    · have := hW g x hx
      simpa [m, LinearMap.toMatrix'_mulVec] using this
    · have := h (representative c)
      simp only [rep_mk] at this
      rw [this]
      show LinearMap.trace k _ _ = Matrix.trace (LinearMap.toMatrix' _)
      rw [← Matrix.trace_toLin'_eq, Matrix.toLin'_toMatrix']

theorem rows_li {k G : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G] :
    LinearIndependent k (fun χ : ordinaryRows k G => χ.val) := by
  classical
  haveI := Fintype.ofFinite G
  have hn : (Nat.card G : k) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  haveI := invertibleOfNonzero hn
  have key : ∀ χ ψ : ordinaryRows k G, (Nat.card G : k)⁻¹ *
      ∑ g : G, χ.val (ConjClasses.mk g) * ψ.val (ConjClasses.mk g⁻¹) = if χ = ψ then 1 else 0 := by
    intro χ ψ
    obtain ⟨d, ρ, hρ, h1⟩ := (mem_rows _).1 χ.2
    obtain ⟨e, σ, hσ, h2⟩ := (mem_rows _).1 ψ.2
    split_ifs with h
    · subst h
      simp only at h1
      simp_rw [h1]
      rw [Representation.char_orthonormal ρ ρ, if_pos ⟨Representation.Equiv.refl _⟩]
    · simp only at h1 h2
      simp_rw [h1, h2]
      rw [Representation.char_orthonormal ρ σ, if_neg]
      rintro ⟨φ⟩
      apply h; apply Subtype.ext; funext c
      rw [← rep_mk c, h1, h2, Representation.char_iso φ]
  rw [linearIndependent_iff']
  intro s c hc ψ hψ
  calc c ψ = ∑ χ ∈ s, c χ * (if χ = ψ then 1 else 0) := by simp [hψ]
    _ = (Nat.card G : k)⁻¹ * ∑ g : G, (∑ χ ∈ s, c χ * χ.val (ConjClasses.mk g)) *
          ψ.val (ConjClasses.mk g⁻¹) := by
        simp_rw [← key, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := by
        have h0 : ∀ g : G, ∑ χ ∈ s, c χ * χ.val (ConjClasses.mk g) = 0 := fun g => by
          have := congrFun hc (ConjClasses.mk g)
          simpa [Finset.sum_apply] using this
        simp [h0]

theorem op_zero.{u, v, w} {k : Type u} {G : Type v} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
    (f : G → k) (hf : ∀ g h, f (h * g * h⁻¹) = f g)
    (h0 : ∀ χ ∈ ordinaryRows k G, ∑ g, f g * χ (ConjClasses.mk g) = 0) (n : ℕ) :
    ∀ (V : Type w) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (ρ : _root_.Representation k G V), Module.finrank k V = n → ∑ g, f g • ρ g = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ ρ hV
  by_cases hρ : Representation.IsIrreducible ρ
  · have hcomm : ∀ h : G, (∑ g, f g • ρ g) ∘ₗ ρ h = ρ h ∘ₗ (∑ g, f g • ρ g) := by
      intro h
      show (∑ g, f g • ρ g) * ρ h = ρ h * (∑ g, f g • ρ g)
      rw [Finset.sum_mul, Finset.mul_sum]
      symm
      refine Fintype.sum_equiv (MulAut.conj h).toEquiv _ _ fun g => ?_
      show ρ h * f g • ρ g = f (h * g * h⁻¹) • ρ (h * g * h⁻¹) * ρ h
      rw [hf, mul_smul_comm, smul_mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel_right]
    obtain ⟨c, hc⟩ := (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := ρ)).2 ⟨∑ g, f g • ρ g, hcomm⟩
    have hT : ∑ g, f g • ρ g = c • (LinearMap.id : V →ₗ[k] V) := by
      have := congrArg Representation.IntertwiningMap.toLinearMap hc
      rw [Representation.IntertwiningMap.algebraMap_apply] at this
      exact this.symm
    have hcl : ∀ g, Representation.character ρ (representative (ConjClasses.mk g)) =
        Representation.character ρ g := by
      intro g
      obtain ⟨c, hc⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 (rep_mk (ConjClasses.mk g)))
      have h1 := Representation.char_conj ρ (representative (ConjClasses.mk g)) c
      rw [hc] at h1
      exact h1.symm
    have hI : Irr k G (fun g => Representation.character ρ (representative (ConjClasses.mk g))) := by
      have h1 := irr_of_rep ρ hρ
      have h2 : (fun g => Representation.character ρ (representative (ConjClasses.mk g))) =
        Representation.character ρ := funext hcl
      rw [h2]; exact h1
    have htr : ∑ g, f g * Representation.character ρ g = 0 := by
      have h1 := h0 _ ((mem_rows (fun c => Representation.character ρ (representative c))).2 hI)
      refine Eq.trans (Finset.sum_congr rfl fun g _ => ?_) h1
      show f g * Representation.character ρ g =
        f g * Representation.character ρ (representative (ConjClasses.mk g))
      rw [hcl]
    have h2 : LinearMap.trace k V (∑ g, f g • ρ g) = 0 := by
      rw [map_sum, ← htr]
      exact Finset.sum_congr rfl fun g _ => by rw [map_smul]; rfl
    haveI := ((irr_iff ρ).1 hρ).1
    have h3 : (Module.finrank k V : k) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
    rw [hT, map_smul, LinearMap.trace_id, smul_eq_mul, mul_eq_zero, or_iff_left h3] at h2
    rw [hT, h2, zero_smul]
  · by_cases hs : Subsingleton V
    · ext x; exact Subsingleton.elim _ _
    rw [not_subsingleton_iff_nontrivial] at hs
    rw [irr_iff] at hρ
    push Not at hρ
    obtain ⟨W, hW, hb, ht⟩ := hρ hs
    haveI : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
    have hss : Representation.IsSemisimpleRepresentation ρ := inferInstance
    let U : Subrepresentation ρ := ⟨W, fun g v hv => hW g v hv⟩
    obtain ⟨U', hU⟩ := hss.exists_isCompl U
    have hsup : W ⊔ U'.toSubmodule = ⊤ :=
      congrArg Subrepresentation.toSubmodule hU.sup_eq_top
    have hinf : W ⊓ U'.toSubmodule = ⊥ :=
      congrArg Subrepresentation.toSubmodule hU.inf_eq_bot
    have main : ∀ X : Subrepresentation ρ, X.toSubmodule ≠ ⊤ →
        ∀ x ∈ X.toSubmodule, (∑ g, f g • ρ g) x = 0 := by
      intro X hX x hx
      have h1 := ih (Module.finrank k X.toSubmodule)
        (by rw [← hV]; exact Submodule.finrank_lt hX) X.toSubmodule X.toRepresentation rfl
      have h2 := congrArg Subtype.val (LinearMap.congr_fun h1 ⟨x, hx⟩)
      rw [LinearMap.sum_apply] at h2 ⊢
      rw [Submodule.coe_sum] at h2
      exact h2
    ext x
    obtain ⟨w, hw, w', hw', rfl⟩ := Submodule.mem_sup.1 (show x ∈ W ⊔ U'.toSubmodule by rw [hsup]; exact Submodule.mem_top)
    rw [map_add, main U ht w hw, main U' (fun h => hb (by rw [h, inf_top_eq] at hinf; exact hinf)) w' hw']
    simp

theorem rows_span {k G : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G] :
    Submodule.span k (ordinaryRows k G) = ⊤ := by
  classical
  haveI := Fintype.ofFinite G
  haveI : Fintype (ConjClasses G) := Fintype.ofFinite _
  by_contra hne
  obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  let a : ConjClasses G → k := fun c => φ (fun j => if c = j then 1 else 0)
  have ha : ∀ F, φ F = ∑ c, F c * a c := fun F => LinearMap.pi_apply_eq_sum_univ φ F
  let N : ConjClasses G → ℕ := fun c => (Finset.univ.filter (fun g : G => ConjClasses.mk g = c)).card
  have hN : ∀ c, (N c : k) ≠ 0 := fun c => by
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep c
    exact Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨g, by simp⟩).ne'
  let f : G → k := fun g => a (ConjClasses.mk g) / N (ConjClasses.mk g)
  have h1 : ∀ χ ∈ ordinaryRows k G, ∑ g, f g * χ (ConjClasses.mk g) = 0 := by
    intro χ hχ
    have h2 : φ χ = 0 := hle (Submodule.subset_span hχ)
    rw [← h2, ha, ← Finset.sum_fiberwise Finset.univ (fun g : G => ConjClasses.mk g)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => a c / N c * χ c) (fun g hg => by
      rw [← (Finset.mem_filter.1 hg).2]), Finset.sum_const, nsmul_eq_mul]
    have := hN c
    show (N c : k) * (a c / N c * χ c) = _
    field_simp
  let r : _root_.Representation k G (G → k) :=
    { toFun := fun g => LinearMap.funLeft k k (fun x => x * g)
      map_one' := by ext; simp [LinearMap.funLeft]
      map_mul' := fun a b => by
        refine LinearMap.ext fun F => funext fun x => ?_
        show F (x * (a * b)) = F (x * a * b)
        rw [mul_assoc] }
  have h3 := op_zero f (fun g h => by
    have : ConjClasses.mk (h * g * h⁻¹) = ConjClasses.mk g :=
      ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨h⁻¹, by group⟩)
    simp only [f, this]) h1 _ (G → k) r rfl
  have h4 : ∀ h, f h = 0 := fun h => by
    have := congrFun (LinearMap.congr_fun h3 (Pi.single h 1)) 1
    simpa [LinearMap.sum_apply, r, LinearMap.funLeft_apply, Pi.single_apply] using this
  apply hφ
  refine LinearMap.ext fun F => ?_
  show φ F = 0
  rw [ha]
  refine Finset.sum_eq_zero fun c _ => ?_
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep c
  have h5 := h4 g
  simp only [f, div_eq_zero_iff, or_iff_left (hN _)] at h5
  change F (ConjClasses.mk g) * a (ConjClasses.mk g) = 0
  rw [h5, mul_zero]

theorem basis_algClosed {k G : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G] :
    ordinaryBasis k G := ⟨rows_li, rows_span⟩

theorem mem_of_span {k X : Type*} [Field k] {R T : Set (X → k)}
    (hR : LinearIndependent k (fun χ : R => χ.val)) (hT : T ⊆ R) {v : X → k} (hv : v ∈ R)
    (h : v ∈ Submodule.span k T) : v ∈ T := by
  have hR' : LinearIndepOn k id R := hR
  exact (hR'.mono hT).mem_span_iff_id.1 h (hR'.mono (Set.insert_subset hv hT))

theorem irr_comp {k Q G : Type*} [Field k] [Group Q] [Group G] (π : Q →* G)
    (hπ : Function.Surjective π) {f : G → k} (hf : Irr k G f) : Irr k Q (fun p => f (π p)) := by
  obtain ⟨d, ρ, hρ, h⟩ := hf
  obtain ⟨h1, h2⟩ := (irr_iff ρ).1 hρ
  let r : _root_.Representation k Q (Fin d → k) := MonoidHom.comp ρ π
  exact ⟨d, r, (irr_iff r).2 ⟨h1, fun W hW => h2 W fun g x hx => by
    obtain ⟨p, rfl⟩ := hπ g
    exact hW p x hx⟩, fun p => h (π p)⟩

theorem rows_inflate_iff {k Q G : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Group Q] [Group G]
    [Finite Q] [Finite G] (π : Q →* G) (hπ : Function.Surjective π) (χ : ConjClasses G → k) :
    χ ∈ ordinaryRows k G ↔ (fun c => χ (ConjClasses.map π c)) ∈ ordinaryRows k Q := by
  let I : (ConjClasses G → k) →ₗ[k] (ConjClasses Q → k) := LinearMap.funLeft k k (ConjClasses.map π)
  have hI : Function.Injective I := LinearMap.funLeft_injective_of_surjective k k _ (fun c => by
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep c
    obtain ⟨p, rfl⟩ := hπ g
    exact ⟨ConjClasses.mk p, rfl⟩)
  have h1 : ∀ ψ ∈ ordinaryRows k G, I ψ ∈ ordinaryRows k Q := fun ψ hψ =>
    (mem_rows _).2 (irr_comp π hπ ((mem_rows _).1 hψ))
  refine ⟨h1 χ, fun h => ?_⟩
  have h2 : I χ ∈ I '' ordinaryRows k G := by
    refine mem_of_span rows_li (T := I '' ordinaryRows k G) ?_ h ?_
    · rintro _ ⟨ψ, hψ, rfl⟩; exact h1 ψ hψ
    · rw [Submodule.span_image, rows_span]; exact Submodule.mem_map_of_mem Submodule.mem_top
  obtain ⟨ψ, hψ, he⟩ := h2
  rwa [← hI he]

theorem irr_of_finrank {k G V : Type*} [Field k] [CharZero k] [Group G] [Finite G] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] (ρ : _root_.Representation k G V)
    (h : Module.finrank k (Representation.IntertwiningMap ρ ρ) = 1) :
    Representation.IsIrreducible ρ := by
  have hne : (1 : Representation.IntertwiningMap ρ ρ) ≠ 0 := by
    intro h0
    have : Subsingleton (Representation.IntertwiningMap ρ ρ) :=
      ⟨fun a b => by rw [← mul_one a, ← mul_one b, h0, mul_zero, mul_zero]⟩
    rw [Module.finrank_zero_of_subsingleton] at h
    exact zero_ne_one h
  have hV : Nontrivial V := by
    by_contra hV
    rw [not_nontrivial_iff_subsingleton] at hV
    exact hne (Representation.IntertwiningMap.ext (LinearMap.ext fun x => Subsingleton.elim _ _))
  refine (irr_iff ρ).2 ⟨hV, fun W hW => ?_⟩
  haveI : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
  have hss : Representation.IsSemisimpleRepresentation ρ := inferInstance
  let U : Subrepresentation ρ := ⟨W, fun g v hv => hW g v hv⟩
  obtain ⟨U', hU⟩ := hss.exists_isCompl U
  have hsup : W ⊔ U'.toSubmodule = ⊤ := congrArg Subrepresentation.toSubmodule hU.sup_eq_top
  have hinf : W ⊓ U'.toSubmodule = ⊥ := congrArg Subrepresentation.toSubmodule hU.inf_eq_bot
  have hc : IsCompl W U'.toSubmodule := IsCompl.of_eq hinf hsup
  let p : V →ₗ[k] V := W.projection U'.toSubmodule hc
  have hp : ∀ w ∈ W, ∀ w' ∈ U'.toSubmodule, p (w + w') = w := by
    intro w hw w' hw'
    rw [map_add, Submodule.projection_apply_of_mem_left hc hw,
      Submodule.projection_apply_of_mem_right hc hw', add_zero]
  have hcomm : ∀ g, p ∘ₗ ρ g = ρ g ∘ₗ p := by
    intro g
    refine LinearMap.ext fun x => ?_
    obtain ⟨w, hw, w', hw', rfl⟩ := Submodule.mem_sup.1
      (show x ∈ W ⊔ U'.toSubmodule by rw [hsup]; exact Submodule.mem_top)
    show p (ρ g (w + w')) = ρ g (p (w + w'))
    rw [map_add, hp _ (hW g w hw) _ (U'.apply_mem_toSubmodule g hw'), hp w hw w' hw']
  obtain ⟨c, hc'⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 h ⟨p, hcomm⟩
  have hc2 : ∀ x, c • x = p x := fun x =>
    congrArg (fun q : Representation.IntertwiningMap ρ ρ => q.toLinearMap x) hc'
  by_cases hb : W = ⊥
  · left; exact hb
  right
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff W).1 hb
  have hc1 : c = 1 := by
    have h1 := hc2 w
    have h2 := hp w hw 0 (Submodule.zero_mem _)
    rw [add_zero] at h2
    rw [h2] at h1
    have h3 : (c - 1) • w = 0 := by rw [sub_smul, one_smul, h1, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_right hw0)
  refine eq_top_iff.2 fun x _ => ?_
  have h4 := hc2 x
  rw [hc1, one_smul] at h4
  rw [h4]
  exact Submodule.projection_apply_mem hc x

theorem norm_of_irr {k G : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
    {f : G → k} (hf : Irr k G f) : ∑ g, f g * f g⁻¹ = Fintype.card G := by
  have hn : (Nat.card G : k) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  haveI := invertibleOfNonzero hn
  obtain ⟨d, ρ, hρ, h⟩ := hf
  have h1 := Representation.char_orthonormal ρ ρ
  rw [if_pos ⟨Representation.Equiv.refl _⟩, inv_mul_eq_iff_eq_mul₀ hn, mul_one] at h1
  simp_rw [h]
  rw [h1, Nat.card_eq_fintype_card]

theorem irr_of_norm {k G V : Type*} [Field k] [CharZero k] [Group G] [Fintype G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] (ρ : _root_.Representation k G V)
    (h : ∑ g, Representation.character ρ g * Representation.character ρ g⁻¹ = Fintype.card G) :
    Representation.IsIrreducible ρ := by
  have hn : (Nat.card G : k) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  haveI := invertibleOfNonzero hn
  have h1 := Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρ ρ
  rw [h, ← Nat.card_eq_fintype_card, inv_mul_cancel₀ hn] at h1
  exact irr_of_finrank ρ (by exact_mod_cast h1.symm)

theorem irr_tensor {k S₁ S₂ : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Group S₁] [Group S₂]
    [Finite S₁] [Finite S₂] {f : S₁ → k} {g : S₂ → k} (hf : Irr k S₁ f) (hg : Irr k S₂ g) :
    Irr k (S₁ × S₂) (fun p => f p.1 * g p.2) := by
  haveI := Fintype.ofFinite S₁
  haveI := Fintype.ofFinite S₂
  have nf := norm_of_irr hf
  have ng := norm_of_irr hg
  obtain ⟨d, ρ, hρ, h1⟩ := hf
  obtain ⟨e, σ, hσ, h2⟩ := hg
  let ρ' : _root_.Representation k (S₁ × S₂) (Fin d → k) := MonoidHom.comp ρ (MonoidHom.fst S₁ S₂)
  let σ' : _root_.Representation k (S₁ × S₂) (Fin e → k) := MonoidHom.comp σ (MonoidHom.snd S₁ S₂)
  have hc : ∀ p, Representation.character (Representation.tprod ρ' σ') p = f p.1 * g p.2 := by
    intro p
    rw [Representation.char_tensor, Pi.mul_apply, h1, h2]
    rfl
  have h3 : Representation.IsIrreducible (Representation.tprod ρ' σ') := by
    refine irr_of_norm _ ?_
    simp_rw [hc]
    calc ∑ p : S₁ × S₂, (f p.1 * g p.2) * (f (p⁻¹).1 * g (p⁻¹).2)
        = ∑ a : S₁, ∑ b : S₂, (f a * f a⁻¹) * (g b * g b⁻¹) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          show (f a * g b) * (f a⁻¹ * g b⁻¹) = _
          ring
      _ = (∑ a : S₁, f a * f a⁻¹) * (∑ b : S₂, g b * g b⁻¹) := (Finset.sum_mul_sum _ _ _ _).symm
      _ = _ := by rw [nf, ng, Fintype.card_prod, Nat.cast_mul]
  have h4 := irr_of_rep _ h3
  rwa [show Representation.character (Representation.tprod ρ' σ') = fun p => f p.1 * g p.2 from
    funext hc] at h4

theorem mk_prod_iff {S₁ S₂ : Type*} [Group S₁] [Group S₂] (a a' : S₁) (b b' : S₂) :
    ConjClasses.mk (a, b) = ConjClasses.mk (a', b') ↔
      ConjClasses.mk a = ConjClasses.mk a' ∧ ConjClasses.mk b = ConjClasses.mk b' := by
  simp only [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
  constructor
  · rintro ⟨⟨c, d⟩, h⟩
    exact ⟨⟨c, congrArg Prod.fst h⟩, ⟨d, congrArg Prod.snd h⟩⟩
  · rintro ⟨⟨c, h1⟩, ⟨d, h2⟩⟩
    exact ⟨(c, d), Prod.ext h1 h2⟩

theorem prod_rows {k S₁ S₂ : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Group S₁] [Group S₂]
    [Finite S₁] [Finite S₂] {χ : ConjClasses (S₁ × S₂) → k} (h : χ ∈ ordinaryRows k (S₁ × S₂)) :
    ∃ α ∈ ordinaryRows k S₁, ∃ β ∈ ordinaryRows k S₂, ∀ a b,
      χ (ConjClasses.mk (a, b)) = α (ConjClasses.mk a) * β (ConjClasses.mk b) := by
  classical
  let q₁ : ConjClasses (S₁ × S₂) → ConjClasses S₁ := ConjClasses.map (MonoidHom.fst S₁ S₂)
  let q₂ : ConjClasses (S₁ × S₂) → ConjClasses S₂ := ConjClasses.map (MonoidHom.snd S₁ S₂)
  let t : (ConjClasses S₁ → k) →ₗ[k] (ConjClasses S₂ → k) →ₗ[k] (ConjClasses (S₁ × S₂) → k) :=
    LinearMap.mk₂ k (fun α β c => α (q₁ c) * β (q₂ c))
      (fun _ _ _ => funext fun _ => add_mul _ _ _) (fun _ _ _ => funext fun _ => mul_assoc _ _ _)
      (fun _ _ _ => funext fun _ => mul_add _ _ _) (fun _ _ _ => funext fun _ => mul_left_comm _ _ _)
  have hT : Set.image2 (fun α β => t α β) (ordinaryRows k S₁) (ordinaryRows k S₂) ⊆
      ordinaryRows k (S₁ × S₂) := by
    rintro _ ⟨α, hα, β, hβ, rfl⟩
    exact (mem_rows _).2 (irr_tensor ((mem_rows _).1 hα) ((mem_rows _).1 hβ))
  have hs : Submodule.span k (Set.image2 (fun α β => t α β) (ordinaryRows k S₁) (ordinaryRows k S₂)) = ⊤ := by
    rw [← Submodule.map₂_span_span, rows_span, rows_span, eq_top_iff]
    intro F _
    haveI : Fintype (ConjClasses (S₁ × S₂)) := Fintype.ofFinite _
    rw [pi_eq_sum_univ F]
    refine Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ ?_
    obtain ⟨⟨a, b⟩, rfl⟩ := ConjClasses.exists_rep c
    have h1 : (fun j => if ConjClasses.mk (a, b) = j then (1 : k) else 0) =
        t (fun j => if ConjClasses.mk a = j then 1 else 0) (fun j => if ConjClasses.mk b = j then 1 else 0) := by
      funext j
      obtain ⟨⟨a', b'⟩, rfl⟩ := ConjClasses.exists_rep j
      show _ = (if ConjClasses.mk a = ConjClasses.mk a' then (1 : k) else 0) *
        (if ConjClasses.mk b = ConjClasses.mk b' then 1 else 0)
      by_cases h2 : ConjClasses.mk a = ConjClasses.mk a' <;>
        by_cases h3 : ConjClasses.mk b = ConjClasses.mk b' <;> simp [mk_prod_iff, h2, h3]
    rw [h1]
    exact Submodule.apply_mem_map₂ _ Submodule.mem_top Submodule.mem_top
  obtain ⟨α, hα, β, hβ, he⟩ := mem_of_span rows_li hT h (by rw [hs]; exact Submodule.mem_top)
  exact ⟨α, hα, β, hβ, fun a b => (congrFun he (ConjClasses.mk (a, b))).symm⟩

theorem trace_pow_sigma {k V : Type*} [Field k] [IsAlgClosed k] [CharZero k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] (T : Module.End k V) (n : ℕ) (hn : n ≠ 0) (hT : T ^ n = 1)
    (m : ℕ) (σ : k →+* k) (hσ : ∀ ζ : k, ζ ^ n = 1 → σ ζ = ζ ^ m) :
    LinearMap.trace k V (T ^ m) = σ (LinearMap.trace k V T) := by
  classical
  have hss : T.IsSemisimple := Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (p := Polynomial.X ^ n - 1)
    (Polynomial.X_pow_sub_one_separable_iff.2 (Nat.cast_ne_zero.2 hn)).squarefree (by simp [hT])
  have hint : DirectSum.IsInternal (fun μ => Module.End.eigenspace T μ) :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
      ⟨Module.End.eigenspaces_iSupIndep T, hss.iSup_eigenspace_eq_top⟩
  have hfin := WellFoundedGT.finite_ne_bot_of_iSupIndep (Module.End.eigenspaces_iSupIndep T)
  have hact : ∀ j : ℕ, ∀ μ, ∀ x ∈ Module.End.eigenspace T μ, (T ^ j) x = μ ^ j • x := by
    intro j μ x hx
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, Module.End.mem_eigenspace_iff.1 hx,
        smul_smul, pow_succ]
  have htr : ∀ j, LinearMap.trace k V (T ^ j) =
      ∑ μ ∈ hfin.toFinset, μ ^ j * Module.finrank k (Module.End.eigenspace T μ) := by
    intro j
    have hm : ∀ μ, Set.MapsTo (T ^ j) (Module.End.eigenspace T μ) (Module.End.eigenspace T μ) :=
      fun μ x hx => by
        show (T ^ j) x ∈ Module.End.eigenspace T μ
        rw [hact j μ x hx]; exact Submodule.smul_mem _ _ hx
    rw [LinearMap.trace_eq_sum_trace_restrict' hint hfin hm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have : (T ^ j).restrict (hm μ) = μ ^ j • LinearMap.id :=
      LinearMap.ext fun x => Subtype.ext (hact j μ x x.2)
    rw [this, map_smul, LinearMap.trace_id, smul_eq_mul]
  have h1 := htr 1
  rw [pow_one] at h1
  rw [htr m, h1, map_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 (hfin.mem_toFinset.1 hμ)
  have h2 := hact n μ x hx
  rw [hT, Module.End.one_apply] at h2
  have h3 : (μ ^ n - 1) • x = 0 := by rw [sub_smul, one_smul, ← h2, sub_self]
  rw [map_mul, map_natCast, pow_one, hσ μ (sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_right hx0))]

theorem irr_twist {k S : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Group S] [Finite S] (m : ℕ)
    (σ : k ≃+* k) (hσ : ∀ ζ : k, ζ ^ Nat.card S = 1 → σ ζ = ζ ^ m) {f : S → k} (hf : Irr k S f) :
    Irr k S (fun g => f (g ^ m)) := by
  obtain ⟨d, ρ, hρ, h⟩ := hf
  obtain ⟨h1, h2⟩ := (irr_iff ρ).1 hρ
  let s : k →+* k := σ
  let M : S → Matrix (Fin d) (Fin d) k := fun g => LinearMap.toMatrix' (ρ g)
  have hM1 : M 1 = 1 := by simp [M]
  have hMm : ∀ a b, M (a * b) = M a * M b := fun a b => by simp [M, LinearMap.toMatrix'_mul]
  have hMv : ∀ g v, (M g).mulVec v = ρ g v := fun g v => LinearMap.toMatrix'_mulVec _ _
  let r : _root_.Representation k S (Fin d → k) :=
    { toFun := fun g => Matrix.toLin' ((M g).map s)
      map_one' := by rw [hM1, Matrix.map_one _ (map_zero s) (map_one s), Matrix.toLin'_one]; rfl
      map_mul' := fun a b => by rw [hMm, Matrix.map_mul, Matrix.toLin'_mul]; rfl }
  have hr : ∀ g (v : Fin d → k), r g (fun i => σ (v i)) = fun i => σ (ρ g v i) := by
    intro g v
    funext i
    have h3 := RingHom.map_mulVec s (M g) v i
    rw [hMv] at h3
    exact h3.symm
  refine ⟨d, r, (irr_iff r).2 ⟨h1, fun W hW => ?_⟩, fun g => ?_⟩
  · let W' : Submodule k (Fin d → k) :=
      { carrier := {v | (fun i => σ (v i)) ∈ W}
        zero_mem' := by
          show (fun i => σ ((0 : Fin d → k) i)) ∈ W
          have h3 : (fun i => σ ((0 : Fin d → k) i)) = 0 := by funext i; simp
          rw [h3]; exact W.zero_mem
        add_mem' := fun {a b} ha hb => by
          show (fun i => σ ((a + b) i)) ∈ W
          have h3 : (fun i => σ ((a + b) i)) = (fun i => σ (a i)) + (fun i => σ (b i)) := by
            funext i; simp
          rw [h3]; exact W.add_mem ha hb
        smul_mem' := fun c a ha => by
          show (fun i => σ ((c • a) i)) ∈ W
          have h3 : (fun i => σ ((c • a) i)) = σ c • (fun i => σ (a i)) := by funext i; simp
          rw [h3]; exact W.smul_mem _ ha }
    have hW' : ∀ v, v ∈ W' ↔ (fun i => σ (v i)) ∈ W := fun v => Iff.rfl
    have hinv : ∀ w : Fin d → k, (fun i => σ ((fun j => σ.symm (w j)) i)) = w := fun w => by
      funext i; simp
    rcases h2 W' (fun g x hx => by rw [hW', ← hr]; exact hW g _ hx) with h3 | h3
    · left
      refine (Submodule.eq_bot_iff W).2 fun w hw => ?_
      have h4 : (fun j => σ.symm (w j)) ∈ W' := by rw [hW', hinv]; exact hw
      rw [h3, Submodule.mem_bot] at h4
      rw [← hinv w, h4]; funext i; simp
    · right
      refine eq_top_iff.2 fun w _ => ?_
      have h4 : (fun j => σ.symm (w j)) ∈ W' := by rw [h3]; exact Submodule.mem_top
      rwa [hW', hinv] at h4
  · have h5 : Representation.character r g = s (Representation.character ρ g) := by
      have h6 : LinearMap.trace k _ (ρ g) = Matrix.trace (M g) := by
        rw [← Matrix.trace_toLin'_eq, Matrix.toLin'_toMatrix']
      show LinearMap.trace k _ (Matrix.toLin' ((M g).map s)) = s (LinearMap.trace k _ (ρ g))
      rw [Matrix.trace_toLin'_eq, h6]
      simp [Matrix.trace, map_sum]
    show f (g ^ m) = _
    rw [h, h5]
    show LinearMap.trace k _ (ρ (g ^ m)) = s (LinearMap.trace k _ (ρ g))
    rw [map_pow]
    exact trace_pow_sigma (ρ g) (Nat.card S) Nat.card_pos.ne'
      (by rw [← map_pow, pow_card_eq_one', map_one]) m s hσ

theorem normal_ac (F : Type*) [Field F] : Normal F (AlgebraicClosure F) :=
  IsAlgClosure.normal F (AlgebraicClosure F)

theorem normal_om (i : Algebra ℚ Om) : @Normal ℚ Om _ _ i := by
  have h : ∀ i j : Algebra ℚ Om, @Normal ℚ Om _ _ i → @Normal ℚ Om _ _ j := fun i j h => by
    rwa [Subsingleton.elim j i]
  exact h _ i (normal_ac ℚ)

theorem exists_sigma (n m : ℕ) (hn : n ≠ 0) (hm : m.Coprime n) :
    ∃ σ : Om ≃+* Om, ∀ ζ : Om, ζ ^ n = 1 → σ ζ = ζ ^ m := by
  haveI : NeZero n := ⟨hn⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Om n
  have hζ' := hζ.pow_of_coprime m hm
  have h : IsConjRoot ℚ (ζ ^ m) ζ := by
    rw [isConjRoot_def, ← Polynomial.cyclotomic_eq_minpoly_rat hζ' (Nat.pos_of_ne_zero hn),
      ← Polynomial.cyclotomic_eq_minpoly_rat hζ (Nat.pos_of_ne_zero hn)]
  haveI : Normal ℚ Om := normal_om _
  obtain ⟨σ, hσ⟩ := isConjRoot_iff_exists_algEquiv.1 h
  refine ⟨σ.toRingEquiv, fun ξ hξ => ?_⟩
  obtain ⟨i, _, rfl⟩ := hζ.eq_pow_of_pow_eq_one hξ
  show σ (ζ ^ i) = (ζ ^ i) ^ m
  rw [map_pow, hσ, ← pow_mul, ← pow_mul, mul_comm]

theorem transfer {S G H : Type*} [Group S] [Finite S] [Group G] [Group H] [Finite G] [Finite H]
    (π₁ : S × S →* G) (h₁ : Function.Surjective π₁) (π₂ : S × S →* H) (h₂ : Function.Surjective π₂)
    (m : ℕ) (hm : m.Coprime (Nat.card S)) (col : ConjClasses G → ConjClasses H)
    (hcol : ∀ a b, col (ConjClasses.mk (π₁ (a, b))) = ConjClasses.mk (π₂ (a, b ^ m)))
    (χ : ConjClasses H → Om) (hχ : χ ∈ ordinaryRows Om H) : χ ∘ col ∈ ordinaryRows Om G := by
  rw [rows_inflate_iff π₁ h₁]
  rw [rows_inflate_iff π₂ h₂] at hχ
  obtain ⟨α, hα, β, hβ, h⟩ := prod_rows hχ
  obtain ⟨σ, hσ⟩ := exists_sigma (Nat.card S) m Nat.card_pos.ne' hm
  rw [mem_rows]
  have h3 := irr_tensor ((mem_rows α).1 hα) (irr_twist m σ hσ ((mem_rows β).1 hβ))
  have h4 : (fun g : S × S => (fun c => (χ ∘ col) (ConjClasses.map π₁ c)) (ConjClasses.mk g)) =
      fun p => α (ConjClasses.mk p.1) * β (ConjClasses.mk (p.2 ^ m)) := by
    funext ⟨a, b⟩
    show χ (col (ConjClasses.mk (π₁ (a, b)))) = α (ConjClasses.mk a) * β (ConjClasses.mk (b ^ m))
    rw [hcol, ← h]; rfl
  rw [h4]; exact h3

theorem exists_col {S G H : Type*} [Group S] [Group G] [Group H]
    (π₁ : S × S →* G) (h₁ : Function.Surjective π₁) (π₂ : S × S →* H) (z u v : S)
    (hu : ∀ g, u * g = g * u) (hk₁ : π₁.ker = Subgroup.zpowers (z, u))
    (hk₂ : π₂.ker = Subgroup.zpowers (z, v)) (m : ℕ) (huv : u ^ m = v) :
    ∃ col : ConjClasses G → ConjClasses H,
      ∀ a b, col (ConjClasses.mk (π₁ (a, b))) = ConjClasses.mk (π₂ (a, b ^ m)) := by
  have key : ∀ a b a' b', IsConj (π₁ (a, b)) (π₁ (a', b')) →
      IsConj (π₂ (a, b ^ m)) (π₂ (a', b' ^ m)) := by
    intro a b a' b' h
    obtain ⟨c, hc⟩ := isConj_iff.1 h
    obtain ⟨⟨x, y⟩, rfl⟩ := h₁ c
    have h1 : ((x, y) * (a, b) * (x, y)⁻¹)⁻¹ * (a', b') ∈ π₁.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul, map_inv, hc, inv_mul_cancel]
    rw [hk₁] at h1
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 h1
    have ha : z ^ j = (x * a * x⁻¹)⁻¹ * a' := congrArg Prod.fst hj
    have hb : u ^ j = (y * b * y⁻¹)⁻¹ * b' := congrArg Prod.snd hj
    have ha' : a' = x * a * x⁻¹ * z ^ j := by rw [ha, mul_inv_cancel_left]
    have hb' : b' = y * b * y⁻¹ * u ^ j := by rw [hb, mul_inv_cancel_left]
    have hb'' : b' ^ m = y * b ^ m * y⁻¹ * v ^ j := by
      have hcm : Commute (y * b * y⁻¹) (u ^ j) :=
        (show Commute (y * b * y⁻¹) u from (hu _).symm).zpow_right j
      have h5 : (u ^ j) ^ m = v ^ j := by
        rw [← huv, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
      rw [hb', hcm.mul_pow, conj_pow, h5]
    have h2 : (a', b' ^ m) = (x, y) * (a, b ^ m) * (x, y)⁻¹ * (z, v) ^ j :=
      Prod.ext ha' hb''
    have h3 : π₂ ((z, v) ^ j) = 1 := by
      rw [← MonoidHom.mem_ker, hk₂]; exact Subgroup.zpow_mem_zpowers _ _
    refine isConj_iff.2 ⟨π₂ (x, y), ?_⟩
    rw [h2, map_mul, h3, mul_one, map_mul, map_mul, map_inv]
  choose s hs using h₁
  refine ⟨fun c => ConjClasses.mk (π₂ ((s (representative c)).1, (s (representative c)).2 ^ m)),
    fun a b => ConjClasses.mk_eq_mk_iff_isConj.2 (key _ _ _ _ ?_)⟩
  show IsConj (π₁ (s _)) _
  rw [hs]
  exact ConjClasses.mk_eq_mk_iff_isConj.1 (rep_mk _)

theorem ordinary_same_gen {S G H : Type*} [Group S] [Finite S] [Group G] [Group H] [Finite G]
    [Finite H] (z : S) (hz : ∀ g, z * g = g * z) (h5 : z ^ 5 = 1) (hd : 5 ∣ Nat.card S)
    (πG : S × S →* G) (hπG : Function.Surjective πG) (hkG : πG.ker = Subgroup.zpowers (z, z))
    (πH : S × S →* H) (hπH : Function.Surjective πH) (hkH : πH.ker = Subgroup.zpowers (z, z ^ 2)) :
    ∃ col : ConjClasses G ≃ ConjClasses H, ∀ χ : ConjClasses H → Om,
      χ ∈ ordinaryRows Om H ↔ χ ∘ col ∈ ordinaryRows Om G := by
  haveI : NeZero (Nat.card S) := ⟨Nat.card_pos.ne'⟩
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hd (ZMod.unitOfCoprime 2 (by norm_num : Nat.Coprime 2 5))
  obtain ⟨m, hm, hmu⟩ : ∃ m : ℕ, m.Coprime (Nat.card S) ∧ (m : ZMod (Nat.card S)) = u :=
    ⟨_, ZMod.val_coe_unit_coprime u, ZMod.natCast_zmod_val _⟩
  obtain ⟨m', hm', hmu'⟩ : ∃ m : ℕ, m.Coprime (Nat.card S) ∧
      (m : ZMod (Nat.card S)) = (u⁻¹ : (ZMod (Nat.card S))ˣ) :=
    ⟨_, ZMod.val_coe_unit_coprime u⁻¹, ZMod.natCast_zmod_val _⟩
  have hmod : m ≡ 2 [MOD 5] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    have h1 := congrArg Units.val hu
    rw [ZMod.unitsMap_val, ← hmu, ZMod.cast_natCast hd] at h1
    exact h1
  have hinv : m * m' ≡ 1 [MOD Nat.card S] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, hmu, hmu', Units.mul_inv, Nat.cast_one]
  have hpow : ∀ x : S, x ^ (m * m') = x := fun x => by
    have h1 : x ^ (m * m') = x ^ 1 := pow_eq_pow_iff_modEq.2 (hinv.of_dvd (orderOf_dvd_natCard x))
    rw [h1, pow_one]
  have hpow1 : ∀ x : S, (x ^ m) ^ m' = x := fun x => by rw [← pow_mul, hpow]
  have hpow2 : ∀ x : S, (x ^ m') ^ m = x := fun x => by rw [← pow_mul, mul_comm, hpow]
  have hz2 : z ^ m = z ^ 2 := pow_eq_pow_iff_modEq.2 (hmod.of_dvd (orderOf_dvd_of_pow_eq_one h5))
  have hz3 : (z ^ 2) ^ m' = z := by rw [← hz2, hpow1]
  have hzz : ∀ g, z ^ 2 * g = g * z ^ 2 := fun g =>
    ((show Commute z g from hz g).pow_left 2).eq
  obtain ⟨c₁, hc₁⟩ := exists_col πG hπG πH z z (z ^ 2) hz hkG hkH m hz2
  obtain ⟨c₂, hc₂⟩ := exists_col πH hπH πG z (z ^ 2) z hzz hkH hkG m' hz3
  have h12 : ∀ c, c₂ (c₁ c) = c := by
    intro c
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep c
    obtain ⟨⟨a, b⟩, rfl⟩ := hπG g
    rw [hc₁, hc₂, hpow1]
  have h21 : ∀ c, c₁ (c₂ c) = c := by
    intro c
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep c
    obtain ⟨⟨a, b⟩, rfl⟩ := hπH g
    rw [hc₂, hc₁, hpow2]
  refine ⟨⟨c₁, c₂, h12, h21⟩, fun χ => ⟨transfer πG hπG πH hπH m hm c₁ hc₁ χ, fun h => ?_⟩⟩
  have h1 : (χ ∘ c₁) ∘ c₂ ∈ ordinaryRows Om H := transfer πH hπH πG hπG m' hm' c₂ hc₂ _ h
  have h2 : (χ ∘ c₁) ∘ c₂ = χ := funext fun c => congrArg χ (h21 c)
  rw [h2] at h1
  exact h1

theorem zz_pow : zz ^ 5 = 1 := by
  apply Subtype.ext
  show (Matrix.diagonal (fun _ : Fin 5 => (3 : ZMod 11))) ^ 5 = 1
  rw [Matrix.diagonal_pow, ← Matrix.diagonal_one]
  congr 1

theorem zz_ne : zz ≠ 1 := by
  intro h
  have h1 : Matrix.diagonal (fun _ : Fin 5 => (3 : ZMod 11)) 0 0 =
      (1 : Matrix (Fin 5) (Fin 5) (ZMod 11)) 0 0 := congrArg (fun x : SL5 => x.val 0 0) h
  rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at h1
  exact absurd h1 (by decide)

theorem ordinary_same {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (πG : P →* G) (hπG : Function.Surjective πG) (hkG : πG.ker = Subgroup.zpowers (zz, zz))
    (πH : P →* H) (hπH : Function.Surjective πH) (hkH : πH.ker = Subgroup.zpowers (zz, zz ^ 2)) :
    ∃ col : ConjClasses G ≃ ConjClasses H, ∀ χ : ConjClasses H → Om,
      χ ∈ ordinaryRows Om H ↔ χ ∘ col ∈ ordinaryRows Om G := by
  haveI : Finite SL5 := Finite.of_injective (fun x : SL5 => x.val) Subtype.val_injective
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hd : 5 ∣ Nat.card SL5 := by
    rw [← orderOf_eq_prime zz_pow zz_ne]; exact orderOf_dvd_natCard zz
  exact ordinary_same_gen zz zz_comm zz_pow hd πG hπG hkG πH hπH hkH

end H1

namespace H2

open H1 (basis_algClosed)

theorem exists_lift {F E : Type*} [Field F] [Field E] [IsAlgClosed F] [IsAlgClosed E] [CharZero E]
    (p : ℕ) [CharP F p] (m : ℕ) (hm : 0 < m) (hcop : Nat.Coprime m p) :
    ∃ lift : F → E, rootsCompatible lift m := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero (m : F) := ⟨fun h =>
    CharP.char_ne_one F p (hcop.symm.eq_one_of_dvd ((CharP.cast_eq_zero_iff F p m).1 h))⟩
  have : NeZero (m : E) := ⟨Nat.cast_ne_zero.2 hm.ne'⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot F m
  obtain ⟨w, hw⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot E m
  obtain ⟨lift, key⟩ : ∃ lift : F → E, ∀ i, lift (z ^ i) = w ^ i := by
    refine ⟨fun α => if h : α ^ m = 1 then
      w ^ Classical.choose (hz.eq_pow_of_pow_eq_one h) else 0, fun i => ?_⟩
    have h : (z ^ i) ^ m = 1 := by rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
    have hc := Classical.choose_spec (hz.eq_pow_of_pow_eq_one h)
    have hzi : z ^ (i % m) = z ^ i := by
      have := pow_mod_orderOf z i
      rwa [← hz.eq_orderOf] at this
    have hwi : w ^ (i % m) = w ^ i := by
      have := pow_mod_orderOf w i
      rwa [← hw.eq_orderOf] at this
    have hj := hz.pow_inj hc.1 (Nat.mod_lt i hm) (hc.2.trans hzi.symm)
    simp only [dif_pos h]
    rw [hj, hwi]
  refine ⟨lift, by simpa using key 0, fun α β hα hβ => ?_⟩
  obtain ⟨i, hi, rfl⟩ := hz.eq_pow_of_pow_eq_one hα
  obtain ⟨j, hj, rfl⟩ := hz.eq_pow_of_pow_eq_one hβ
  refine ⟨by rw [key, ← pow_mul, mul_comm, pow_mul, hw.pow_eq_one, one_pow],
    by rw [← pow_add, key, key, key, pow_add], fun h => ?_⟩
  rw [key, key] at h
  rw [hw.pow_inj hi hj h]

def mapRep {K L G : Type*} [Field K] [Field L] [Group G] (ι : K →+* L) {d : ℕ}
    (ρ : Representation K G d) : Representation L G d :=
  (Units.map (ι.mapMatrix : Matrix (Fin d) (Fin d) K →+* Matrix (Fin d) (Fin d) L).toMonoidHom).comp ρ

theorem mapRep_val {K L G : Type*} [Field K] [Field L] [Group G] (ι : K →+* L) {d : ℕ}
    (ρ : Representation K G d) (g : G) : (mapRep ι ρ g).val = (ρ g).val.map ι := rfl

theorem mapRep_trace {K L G : Type*} [Field K] [Field L] [Group G] (ι : K →+* L) {d : ℕ}
    (ρ : Representation K G d) (g : G) :
    Matrix.trace (mapRep ι ρ g).val = ι (Matrix.trace (ρ g).val) := by
  rw [mapRep_val]; simp [Matrix.trace]

theorem span_down {X K L : Type*} [Finite X] [Field K] [Field L] (ι : K →+* L) (S : Set (X → K))
    (h : Submodule.span L ((fun f : X → K => (ι ∘ f : X → L)) '' S) = ⊤) :
    Submodule.span K S = ⊤ := by
  classical
  have := Fintype.ofFinite X
  by_contra hne
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  obtain ⟨v, rfl⟩ := (dotProductEquiv K X).surjective f
  have h1 : Submodule.span L ((fun f : X → K => (ι ∘ f : X → L)) '' S) ≤
      LinearMap.ker (dotProductEquiv L X (ι ∘ v)) := by
    rw [Submodule.span_le]
    rintro _ ⟨s, hs, rfl⟩
    have h2 : dotProduct v s = 0 := hf (Submodule.subset_span hs)
    show dotProduct (ι ∘ v) (ι ∘ s) = 0
    rw [← RingHom.map_dotProduct, h2, map_zero]
  rw [h] at h1
  have h3 : (ι ∘ v : X → L) = 0 := (dotProductEquiv L X).injective (by
    rw [map_zero]
    exact LinearMap.ext fun w => h1 (Submodule.mem_top (x := w)))
  apply hf0
  have h4 : v = 0 := funext fun i => ι.injective (by simpa using congrFun h3 i)
  rw [h4, map_zero]

theorem irred_down {K L G : Type*} [Field K] [Field L] [Group G] (ι : K →+* L) {d : ℕ}
    (ρ : Representation K G d) (h : IsIrreducible (mapRep ι ρ)) : IsIrreducible ρ := by
  refine ⟨h.1, fun W hW => ?_⟩
  have hinv : ∀ (g : G) (x : Fin d → L),
      x ∈ Submodule.span L ((fun f : Fin d → K => (ι ∘ f : Fin d → L)) '' (W : Set (Fin d → K))) →
      (mapRep ι ρ g).val.mulVec x ∈
        Submodule.span L ((fun f : Fin d → K => (ι ∘ f : Fin d → L)) '' (W : Set (Fin d → K))) := by
    intro g x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      refine Submodule.subset_span ⟨(ρ g).val.mulVec w, hW g w hw, ?_⟩
      funext i
      exact RingHom.map_mulVec ι _ _ i
    | zero => rw [Matrix.mulVec_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [Matrix.mulVec_add]; exact add_mem hx hy
    | smul a x _ hx => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ a hx
  rcases h.2 _ hinv with h1 | h1
  · left
    rw [Submodule.eq_bot_iff]
    intro x hx
    have h2 : (ι ∘ x : Fin d → L) ∈ Submodule.span L ((fun f : Fin d → K => (ι ∘ f : Fin d → L)) ''
      (W : Set (Fin d → K))) := Submodule.subset_span ⟨x, hx, rfl⟩
    rw [h1, Submodule.mem_bot] at h2
    exact funext fun i => ι.injective (by simpa using congrFun h2 i)
  · right
    have := span_down ι _ h1
    rwa [Submodule.span_eq] at this

theorem schur {K G : Type*} [Field K] [Group G] {d n : ℕ} (σ : Representation K G d)
    (ρ : Representation K G n) (hσ : IsIrreducible σ) (hρ : IsIrreducible ρ)
    (T : Matrix (Fin d) (Fin n) K) (hT : T ≠ 0)
    (h : ∀ g, (σ g).val * T = T * (ρ g).val) (g : G) :
    Matrix.trace (σ g).val = Matrix.trace (ρ g).val := by
  have hker : LinearMap.ker T.mulVecLin = ⊥ := by
    have hinv : ∀ (g : G) (x : Fin n → K), x ∈ LinearMap.ker T.mulVecLin →
        (ρ g).val.mulVec x ∈ LinearMap.ker T.mulVecLin := by
      intro g x hx
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
      rw [Matrix.mulVec_mulVec, ← h, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
    rcases hρ.2 (LinearMap.ker T.mulVecLin) hinv with h1 | h1
    · exact h1
    · exfalso
      apply hT
      ext i j
      have h2 : T.mulVecLin (Pi.single j 1) = 0 := by
        rw [← LinearMap.mem_ker, h1]; trivial
      simpa using congrFun h2 i
  have hran : LinearMap.range T.mulVecLin = ⊤ := by
    have hinv : ∀ (g : G) (x : Fin d → K), x ∈ LinearMap.range T.mulVecLin →
        (σ g).val.mulVec x ∈ LinearMap.range T.mulVecLin := by
      rintro g _ ⟨x, rfl⟩
      exact ⟨(ρ g).val.mulVec x, by
        rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec, h]⟩
    rcases hσ.2 (LinearMap.range T.mulVecLin) hinv with h1 | h1
    · exfalso
      apply hT
      rw [LinearMap.range_eq_bot] at h1
      ext i j
      simpa using congrFun (LinearMap.congr_fun h1 (Pi.single j 1)) i
    · exact h1
  have hinj := LinearMap.ker_eq_bot.1 hker
  have hdn : n = d := by
    simpa using (LinearEquiv.ofBijective T.mulVecLin ⟨hinj, LinearMap.range_eq_top.1 hran⟩).finrank_eq
  subst hdn
  obtain ⟨u, rfl⟩ := Matrix.mulVec_injective_iff_isUnit.1 hinj
  have h3 : (σ g).val = u.val * (ρ g).val * (u⁻¹).val := by
    rw [← h, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  rw [h3, Matrix.trace_units_conj]

theorem orth {K G : Type*} [Field K] [Group G] [Fintype G] {d n : ℕ} (σ : Representation K G d)
    (ρ : Representation K G n) (hσ : IsIrreducible σ) (hρ : IsIrreducible ρ) :
    (∀ g, Matrix.trace (σ g).val = Matrix.trace (ρ g).val) ∨
    ∑ g, Matrix.trace (σ g).val * Matrix.trace (ρ g⁻¹).val = 0 := by
  classical
  by_cases hX : ∃ X : Matrix (Fin d) (Fin n) K, ∑ h, (σ h).val * X * (ρ h⁻¹).val ≠ 0
  · left
    obtain ⟨X, hX⟩ := hX
    refine schur σ ρ hσ hρ _ hX fun g => ?_
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => ?_
    have h1 : (ρ (g * h)⁻¹).val * (ρ g).val = (ρ h⁻¹).val := by
      rw [← Units.val_mul, ← map_mul]; congr 2; group
    have h2 : (σ (g * h)).val = (σ g).val * (σ h).val := by rw [map_mul, Units.val_mul]
    rw [Equiv.coe_mulLeft, Matrix.mul_assoc _ _ (ρ g).val, h1, h2]
    simp only [Matrix.mul_assoc]
  · right
    simp only [not_exists, not_not] at hX
    have h1 : ∑ g, Matrix.trace (σ g).val * Matrix.trace (ρ g⁻¹).val =
        ∑ i : Fin d, ∑ k : Fin n, (∑ h, (σ h).val * (Matrix.single i k (1 : K) :
          Matrix (Fin d) (Fin n) K) * (ρ h⁻¹).val : Matrix (Fin d) (Fin n) K) i k := by
      simp_rw [Matrix.sum_apply]
      rw [Finset.sum_congr rfl (fun i _ => Finset.sum_comm), Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Matrix.trace, Matrix.trace, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_apply, Finset.sum_eq_single k]
      · rw [Matrix.mul_single_apply_same, mul_one]; rfl
      · intro b _ hb
        rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hb, zero_mul]
      · simp
    rw [h1]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => ?_
    simp only [hX, Matrix.zero_apply]

theorem trace_representative {K G : Type*} [Field K] [Group G] {d : ℕ} (ρ : Representation K G d)
    (g : G) : Matrix.trace (ρ (representative (ConjClasses.mk g))).val = Matrix.trace (ρ g).val := by
  have h : ConjClasses.mk (representative (ConjClasses.mk g)) = ConjClasses.mk g :=
    Classical.choose_spec (ConjClasses.exists_rep (ConjClasses.mk g))
  obtain ⟨c, hc⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 h)
  conv_rhs => rw [← hc]
  rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, Matrix.trace_units_conj]

theorem descent {K L G : Type*} [Field K] [Field L] [CharZero L] [Group G] [Finite G] (ι : K →+* L)
    (hB : ordinaryBasis L G)
    (hK : ∀ χ ∈ ordinaryRows L G, ∃ (d : ℕ) (ρ : Representation K G d), IsIrreducible (mapRep ι ρ) ∧
      ∀ c, χ c = Matrix.trace (mapRep ι ρ (representative c)).val) :
    ordinaryBasis K G ∧
      ∀ χ : ConjClasses G → K, χ ∈ ordinaryRows K G ↔ ι ∘ χ ∈ ordinaryRows L G := by
  classical
  have := Fintype.ofFinite G
  have : Finite (ConjClasses G) := Finite.of_surjective _ (fun c => ConjClasses.exists_rep c)
  have hup : ∀ χ ∈ ordinaryRows L G, ∃ χ' ∈ ordinaryRows K G, ι ∘ χ' = χ := by
    intro χ hχ
    obtain ⟨d, ρ, hρ, h⟩ := hK χ hχ
    exact ⟨fun c => Matrix.trace (ρ (representative c)).val, ⟨d, ρ, irred_down ι ρ hρ, fun c => rfl⟩,
      funext fun c => by rw [h, mapRep_trace]; rfl⟩
  have hiff : ∀ χ : ConjClasses G → K, χ ∈ ordinaryRows K G ↔ ι ∘ χ ∈ ordinaryRows L G := by
    intro χ
    constructor
    · rintro ⟨d, σ, hσ, h⟩
      by_contra hno
      have h1 : ∀ φ ∈ ordinaryRows L G,
          ∑ g, ι (Matrix.trace (σ g).val) * φ (ConjClasses.mk g⁻¹) = 0 := by
        intro φ hφ
        obtain ⟨n, ρ, hρ, h2⟩ := hK φ hφ
        rcases orth σ ρ hσ (irred_down ι ρ hρ) with h3 | h3
        · exfalso
          apply hno
          have : (ι ∘ χ : ConjClasses G → L) = φ := funext fun c => by
            rw [h2, mapRep_trace, ← h3, ← h]; rfl
          rw [this]; exact hφ
        · have h4 : ∀ g, φ (ConjClasses.mk g) = ι (Matrix.trace (ρ g).val) := fun g => by
            rw [h2, mapRep_trace, trace_representative]
          simp_rw [h4, ← map_mul, ← map_sum, h3, map_zero]
      let Φ : (ConjClasses G → L) →ₗ[L] L :=
        ∑ g : G, ι (Matrix.trace (σ g).val) • LinearMap.proj (ConjClasses.mk g⁻¹)
      have hΦ : ∀ φ, Φ φ = ∑ g, ι (Matrix.trace (σ g).val) * φ (ConjClasses.mk g⁻¹) := fun φ => by
        simp [Φ, LinearMap.sum_apply]
      have h5 : Submodule.span L (ordinaryRows L G) ≤ LinearMap.ker Φ := by
        rw [Submodule.span_le]
        intro φ hφ
        show Φ φ = 0
        rw [hΦ]; exact h1 φ hφ
      rw [hB.2] at h5
      have h6 : Φ (Pi.single (ConjClasses.mk 1) 1) = 0 := h5 Submodule.mem_top
      rw [hΦ, Finset.sum_eq_single 1] at h6
      · simp at h6
        exact hσ.1.ne' h6
      · intro g _ hg
        rw [Pi.single_eq_of_ne, mul_zero]
        intro h7
        exact hg (inv_eq_one.1 (isConj_one_left.1 (ConjClasses.mk_eq_mk_iff_isConj.1 h7)))
      · simp
    · intro hχ
      obtain ⟨χ', h1, h2⟩ := hup _ hχ
      have h3 : χ' = χ := funext fun c => ι.injective (congrFun h2 c)
      exact h3 ▸ h1
  refine ⟨⟨?_, ?_⟩, hiff⟩
  · let e : ordinaryRows K G → ordinaryRows L G := fun χ => ⟨ι ∘ χ.val, (hiff _).1 χ.2⟩
    have he : Function.Injective e := fun a b h =>
      Subtype.ext (funext fun c => ι.injective (congrFun (congrArg Subtype.val h) c))
    have hL := hB.1.comp e he
    rw [linearIndependent_iff'] at hL ⊢
    intro s a ha i hi
    apply ι.injective
    rw [map_zero]
    refine hL s (fun i => ι (a i)) ?_ i hi
    funext c
    have := congrArg ι (congrFun ha c)
    simpa [Finset.sum_apply, e, map_sum] using this
  · apply span_down ι
    rw [eq_top_iff, ← hB.2]
    refine Submodule.span_mono fun χ hχ => ?_
    obtain ⟨χ', h1, h2⟩ := hup χ hχ
    exact ⟨χ', h1, h2⟩

theorem lift_rep {K L G : Type*} [Field K] [Field L] [Group G] (ι : K →+* L) {d : ℕ}
    (ρ : Representation L G d) (h : ∀ g i j, ∃ x, ι x = (ρ g).val i j) :
    ∃ ρ' : Representation K G d, mapRep ι ρ' = ρ := by
  choose f hf using h
  have hinj : Function.Injective (fun M : Matrix (Fin d) (Fin d) K => M.map ι) :=
    Matrix.map_injective ι.injective
  have hf' : ∀ g, (Matrix.of (f g)).map ι = (ρ g).val := fun g => by ext i j; exact hf g i j
  let m : G →* Matrix (Fin d) (Fin d) K :=
    { toFun := fun g => Matrix.of (f g)
      map_one' := hinj (by
        show (Matrix.of (f 1)).map ι = (1 : Matrix (Fin d) (Fin d) K).map ι
        rw [hf', map_one]; simp)
      map_mul' := fun a b => hinj (by
        show (Matrix.of (f (a * b))).map ι = (Matrix.of (f a) * Matrix.of (f b)).map ι
        rw [hf', Matrix.map_mul, hf', hf', map_mul, Units.val_mul]) }
  refine ⟨m.toHomUnits, ?_⟩
  ext g i j
  exact hf g i j

theorem om_alg : Algebra.IsAlgebraic ℚ Om := by
  exact AlgebraicClosure.isAlgebraic ℚ

theorem field_set (G : Type*) [Group G] [Finite G] :
    ∃ S : Set Om, S.Finite ∧ ∀ χ ∈ ordinaryRows Om G, ∃ (d : ℕ) (ρ : Representation Om G d),
      IsIrreducible ρ ∧ (∀ c, χ c = Matrix.trace (ρ (representative c)).val) ∧
      ∀ g i j, (ρ g).val i j ∈ S := by
  have hfin : (ordinaryRows Om G).Finite := by
    have : Finite (ConjClasses G) := Finite.of_surjective _ (fun c => ConjClasses.exists_rep c)
    exact (basis_algClosed (k := Om) (G := G)).1.setFinite
  have := hfin.to_subtype
  choose d ρ hρ using fun r : ordinaryRows Om G =>
    (r.2 : ∃ (d : ℕ) (ρ : Representation Om G d), IsIrreducible ρ ∧
      ∀ c, r.val c = Matrix.trace (ρ (representative c)).val)
  exact ⟨⋃ r, ⋃ g, Set.range (fun ij : Fin (d r) × Fin (d r) => (ρ r g).val ij.1 ij.2),
    Set.finite_iUnion fun r => Set.finite_iUnion fun g => Set.finite_range _,
    fun χ hχ => ⟨d ⟨χ, hχ⟩, ρ ⟨χ, hχ⟩, (hρ ⟨χ, hχ⟩).1, (hρ ⟨χ, hχ⟩).2, fun g i j =>
      Set.mem_iUnion.2 ⟨⟨χ, hχ⟩, Set.mem_iUnion.2 ⟨g, ⟨(i, j), rfl⟩⟩⟩⟩⟩

open NumberField in
theorem dvr0 (K0 : Type) [Field K0] [NumberField K0] (p : ℕ) (hp : p.Prime) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : IsDiscreteValuationRing A)
      (_ : Algebra A K0) (_ : IsFractionRing A K0),
      Finite (IsLocalRing.ResidueField A) ∧ (p : IsLocalRing.ResidueField A) = 0 := by
  have : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hp).irreducible
  obtain ⟨P, hP, hPp⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K0)
    (Ideal.span {(p : ℤ)})
  have hpP : (p : 𝓞 K0) ∈ P := by
    have := (Ideal.mem_of_liesOver P (Ideal.span {(p : ℤ)}) (p : ℤ)).1
      (Ideal.mem_span_singleton_self _)
    simpa using this
  have := hP.isPrime
  have hP0 : P ≠ ⊥ := (P.bot_lt_of_maximal (RingOfIntegers.not_isField K0)).ne'
  let A := Localization.subalgebra.ofField K0 P.primeCompl P.primeCompl_le_nonZeroDivisors
  have : IsLocalization.AtPrime A P := Localization.subalgebra.isLocalization_ofField K0 _ _
  have hA : IsDiscreteValuationRing A :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 K0) hP0 A
  refine ⟨A, inferInstance, inferInstance, hA, inferInstance, inferInstance, ?_, ?_⟩
  · exact Finite.of_equiv (𝓞 K0 ⧸ P) (IsLocalization.AtPrime.equivQuotMaximalIdeal P A).toEquiv
  · have h1 := (IsLocalization.AtPrime.to_map_mem_maximal_iff A P (p : 𝓞 K0)).2 hpP
    rw [map_natCast] at h1
    have h2 := (IsLocalRing.residue_eq_zero_iff _).2 h1
    rwa [map_natCast] at h2

theorem frac_transport {A0 K0 A K : Type*} [CommRing A0] [IsDomain A0] [Field K0] [Algebra A0 K0]
    [IsFractionRing A0 K0] [CommRing A] [IsDomain A] [Field K] (eA : A ≃+* A0) (eK : K ≃+* K0) :
    ∃ _ : Algebra A K, IsFractionRing A K := by
  let iL : Algebra A K :=
    (eK.symm.toRingHom.comp ((algebraMap A0 K0).comp eA.toRingHom)).toAlgebra
  have hinj : Function.Injective (algebraMap A K) :=
    eK.symm.injective.comp ((IsFractionRing.injective A0 K0).comp eA.injective)
  have : FaithfulSMul A K := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have hmap : ∀ x, eK (algebraMap A K (eA.symm x)) = algebraMap A0 K0 x := fun x => by
    show eK (eK.symm (algebraMap A0 K0 (eA (eA.symm x)))) = _
    rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  refine ⟨iL, IsFractionRing.of_field _ _ fun z => ?_⟩
  obtain ⟨x, y, _, h⟩ := IsFractionRing.div_surjective A0 (eK z)
  refine ⟨eA.symm x, eA.symm y, eK.injective ?_⟩
  rw [← h, map_div₀, hmap, hmap]

theorem dvr_exists.{u1, u2} (K0 : Type) [Field K0] [NumberField K0] (p : ℕ) (hp : p.Prime) :
    ∃ (A : Type u1) (K : Type u2) (_ : CommRing A) (_ : IsDomain A) (_ : IsDiscreteValuationRing A)
      (_ : Field K) (_ : CharZero K) (_ : Algebra A K) (_ : IsFractionRing A K)
      (_ : CharP (IsLocalRing.ResidueField A) p) (_ : PerfectRing (IsLocalRing.ResidueField A) p),
      Nonempty (K ≃+* K0) := by
  obtain ⟨A0, _, _, _, _, _, hf, h0⟩ := dvr0 K0 p hp
  let eA : ULift.{u1} A0 ≃+* A0 := ULift.ringEquiv
  let eK : ULift.{u2} K0 ≃+* K0 := ULift.ringEquiv
  have iD : IsDomain (ULift.{u1} A0) := MulEquiv.isDomain A0 eA.toMulEquiv
  have iV : IsDiscreteValuationRing (ULift.{u1} A0) :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing eA.symm
  have iZ : CharZero (ULift.{u2} K0) := charZero_of_injective_ringHom (f := eK.symm.toRingHom) eK.symm.injective
  obtain ⟨iL, iF⟩ := frac_transport eA eK
  let eR := IsLocalRing.ResidueField.mapEquiv eA
  have : Finite (IsLocalRing.ResidueField (ULift.{u1} A0)) := Finite.of_equiv _ eR.symm.toEquiv
  have iC : CharP (IsLocalRing.ResidueField (ULift.{u1} A0)) p :=
    (CharP.charP_iff_prime_eq_zero hp).2 (eR.injective (by rw [map_natCast, h0, map_zero]))
  have : ExpChar (IsLocalRing.ResidueField (ULift.{u1} A0)) p := ExpChar.prime hp
  exact ⟨ULift.{u1} A0, ULift.{u2} K0, inferInstance, iD, iV, inferInstance, iZ, iL, iF, iC,
    inferInstance, ⟨eK⟩⟩

theorem splitting.{u1, u2, u3, u4} (G : Type u3) (H : Type u4) [Group G] [Group H] [Finite G] [Finite H]
    (p : ℕ) (hp : p.Prime) :
    ∃ (A : Type u1) (K : Type u2) (_ : CommRing A) (_ : IsDomain A) (_ : IsDiscreteValuationRing A)
      (_ : Field K) (_ : CharZero K) (_ : Algebra A K) (_ : IsFractionRing A K)
      (_ : CharP (IsLocalRing.ResidueField A) p) (_ : PerfectRing (IsLocalRing.ResidueField A) p)
      (ι : K →+* Om),
      ordinaryBasis K G ∧ ordinaryBasis K H ∧
      (∀ χ : ConjClasses G → K, χ ∈ ordinaryRows K G ↔ ι ∘ χ ∈ ordinaryRows Om G) ∧
      (∀ χ : ConjClasses H → K, χ ∈ ordinaryRows K H ↔ ι ∘ χ ∈ ordinaryRows Om H) := by
  obtain ⟨S, hS, hSG⟩ := field_set G
  obtain ⟨S', hS', hSH⟩ := field_set H
  let K0 := IntermediateField.adjoin ℚ (S ∪ S')
  have : Finite ↥(S ∪ S') := (hS.union hS').to_subtype
  have : FiniteDimensional ℚ K0 := IntermediateField.finiteDimensional_adjoin
    fun x _ => (om_alg.isAlgebraic x).isIntegral
  have : NumberField K0 := { to_charZero := inferInstance, to_finiteDimensional := by convert this }
  obtain ⟨A, K, i1, i2, i3, i4, i5, i6, i7, i8, i9, ⟨e⟩⟩ := dvr_exists.{u1, u2} K0 p hp
  let ι : K →+* Om := (algebraMap K0 Om).comp e.toRingHom
  have hι : ∀ x ∈ S ∪ S', ∃ y, ι y = x := fun x hx =>
    ⟨e.symm ⟨x, IntermediateField.subset_adjoin ℚ _ hx⟩, by
      show algebraMap K0 Om (e (e.symm _)) = x
      rw [RingEquiv.apply_symm_apply]; rfl⟩
  have dG := descent (G := G) ι basis_algClosed (fun χ hχ => by
    obtain ⟨d, ρ, h1, h2, h3⟩ := hSG χ hχ
    obtain ⟨ρ', rfl⟩ := lift_rep ι ρ (fun g i j => hι _ (Or.inl (h3 g i j)))
    exact ⟨d, ρ', h1, h2⟩)
  have dH := descent (G := H) ι basis_algClosed (fun χ hχ => by
    obtain ⟨d, ρ, h1, h2, h3⟩ := hSH χ hχ
    obtain ⟨ρ', rfl⟩ := lift_rep ι ρ (fun g i j => hι _ (Or.inr (h3 g i j)))
    exact ⟨d, ρ', h1, h2⟩)
  exact ⟨A, K, i1, i2, i3, i4, i5, i6, i7, i8, i9, ι, dG.1, dH.1, dG.2, dH.2⟩

end H2

namespace H3

/-! ### Elements of SL5 -/

def X0 : SL5 := ⟨Matrix.diagonal ![1, 3, 9, 5, 4], by rw [Matrix.det_diagonal]; decide +kernel⟩
def Y0 : SL5 := ⟨fun i j => if i = j + 1 then 1 else 0, by decide +kernel⟩
def tv (i j : Fin 5) (h : i ≠ j) (a : ZMod 11) : SL5 :=
  ⟨Matrix.transvection i j a, Matrix.det_transvection_of_ne i j h a⟩
def x0 (a : ZMod 11) : SL5 := tv 1 0 (by decide) a
def x1 (a : ZMod 11) : SL5 := tv 2 1 (by decide) a
def x2 (a : ZMod 11) : SL5 := tv 3 2 (by decide) a
def t01 : SL5 := tv 0 1 (by decide) (-1)
def w0 : SL5 := ⟨!![0, 10, 0, 0, 0; 1, 0, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1],
  by decide +kernel⟩

theorem rXY : X0 * Y0 = zz * (Y0 * X0) := Subtype.ext (by decide +kernel)
theorem rX5 : X0 * (X0 * (X0 * (X0 * X0))) = 1 := Subtype.ext (by decide +kernel)
theorem rz5 : zz ^ 5 = 1 := by
  have h : zz * (zz * (zz * (zz * zz))) = 1 := Subtype.ext (by decide +kernel)
  rw [← h]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
theorem rXx0 (a : ZMod 11) : X0 * x0 a = x0 (3 * a) * X0 :=
  Subtype.ext (by revert a; decide +kernel)
theorem rXx2 (a : ZMod 11) : X0 * x2 a = x2 (3 * a) * X0 :=
  Subtype.ext (by revert a; decide +kernel)
theorem rYx0 (a : ZMod 11) : Y0 * x0 a = x1 a * Y0 :=
  Subtype.ext (by revert a; decide +kernel)
theorem rYx1 (a : ZMod 11) : Y0 * x1 a = x2 a * Y0 :=
  Subtype.ext (by revert a; decide +kernel)
theorem rcomm (a b : ZMod 11) : x0 a * x2 b = x2 b * x0 a :=
  Subtype.ext (by revert a b; decide +kernel)
theorem x0_add (a b : ZMod 11) : x0 a * x0 b = x0 (a + b) :=
  Subtype.ext (Matrix.transvection_mul_transvection_same 1 0 (by decide) a b)
theorem x0_zero : x0 0 = 1 := Subtype.ext (Matrix.transvection_zero 1 0)
theorem rw0 : w0 = t01 * x0 1 * t01 := Subtype.ext (by decide +kernel)
theorem rw1 : w0 * x0 1 = t01 * w0 := Subtype.ext (by decide +kernel)
theorem rw2 : (Y0 * Y0) * (Y0 * Y0) = ((w0 * Y0) * (w0 * Y0)) * ((w0 * Y0) * w0) :=
  Subtype.ext (by decide +kernel)

theorem x0_pow (n : ℕ) : x0 1 ^ n = x0 n := by
  induction n with
  | zero => simp [x0_zero]
  | succ n ih => rw [pow_succ, ih, x0_add]; simp

/-! ### Constants -/

section
variable {F : Type*} [Field F] [CharP F 11]

theorem h11 : (11 : F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 11
theorem three5 : (3 : F) ^ 5 = 1 := by linear_combination 22 * (h11 : (11 : F) = 0)

theorem three_ne : (3 : F) ≠ 0 := by
  intro h
  have := three5 (F := F)
  rw [h] at this
  norm_num at this

noncomputable def phi (F : Type*) [Field F] [CharP F 11] : ZMod 11 →+* F := ZMod.castHom (dvd_refl 11) F

theorem phi_inj : Function.Injective (phi F) := by
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  exact ZMod.castHom_injective F

theorem pow3_inj (i k : Fin 5) (h : (3 : F) ^ (i : ℕ) = 3 ^ (k : ℕ)) : i = k := by
  have h1 : phi F (3 ^ (i : ℕ)) = phi F (3 ^ (k : ℕ)) := by
    rw [map_pow, map_pow, map_ofNat]; exact h
  have h2 := phi_inj h1
  clear h h1
  revert i k
  decide

theorem pow3_one {n : ℕ} (h : (3 : F) ^ n = 1) : n % 5 = 0 := by
  have h1 : (3 : F) ^ (n % 5) = 1 := by
    rw [← h]
    conv_rhs => rw [← Nat.mod_add_div n 5, pow_add, pow_mul, three5, one_pow, mul_one]
  have := pow3_inj (F := F) ⟨n % 5, Nat.mod_lt _ (by norm_num)⟩ 0 (by simpa using h1)
  simpa using congrArg Fin.val this

theorem root5 (x : F) (hx : x ^ 5 = 1) : ∃ k < 5, x = 3 ^ k := by
  have h : (x - 1) * (x - 3) * (x - 9) * (x - 5) * (x - 4) = 0 := by
    linear_combination hx + (-2 * x ^ 4 + 16 * x ^ 3 - 58 * x ^ 2 + 93 * x - 49) * (h11 : (11 : F) = 0)
  have h' := (h11 : (11 : F) = 0)
  rcases mul_eq_zero.1 h with h | h
  · rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · rcases mul_eq_zero.1 h with h | h
        · exact ⟨0, by norm_num, by linear_combination h⟩
        · exact ⟨1, by norm_num, by linear_combination h⟩
      · exact ⟨2, by norm_num, by linear_combination h⟩
    · exact ⟨3, by norm_num, by linear_combination h - 2 * h'⟩
  · exact ⟨4, by norm_num, by linear_combination h - 7 * h'⟩

def cc (F : Type*) [Field F] : Fin 5 → F := ![1, 4, 5, 9, 3]

theorem cc4 (l : Fin 5) : (cc F l) ^ 4 = 3 ^ (l : ℕ) := by
  have h' := (h11 : (11 : F) = 0)
  fin_cases l
  · show (1 : F) ^ 4 = 3 ^ 0; norm_num
  · show (4 : F) ^ 4 = 3 ^ 1; linear_combination 23 * h'
  · show (5 : F) ^ 4 = 3 ^ 2; linear_combination 56 * h'
  · show (9 : F) ^ 4 = 3 ^ 3; linear_combination 594 * h'
  · show (3 : F) ^ 4 = 3 ^ 4; rfl

theorem cc5 (l : Fin 5) : (cc F l) ^ 5 = 1 := by
  have h' := (h11 : (11 : F) = 0)
  fin_cases l
  · show (1 : F) ^ 5 = 1; norm_num
  · show (4 : F) ^ 5 = 1; linear_combination 93 * h'
  · show (5 : F) ^ 5 = 1; linear_combination 284 * h'
  · show (9 : F) ^ 5 = 1; linear_combination 5368 * h'
  · show (3 : F) ^ 5 = 1; linear_combination 22 * h'

/-! ### Eigenspaces -/

variable {V : Type*} [AddCommGroup V] [Module F V]

theorem decomp (X : Module.End F V) (hX : ∀ v, X (X (X (X (X v)))) = v) (v : V) :
    ∃ u : Fin 5 → V, (∀ l, X (u l) = (3 : F) ^ (l : ℕ) • u l) ∧ (∑ l, u l = v) ∧
      ∀ T : Module.End F V, (∀ v, T v = 0 → T (X v) = 0) → T v = 0 → ∀ l, T (u l) = 0 := by
  refine ⟨fun l => (9 : F) • (v + cc F l • X v + (cc F l) ^ 2 • X (X v) + (cc F l) ^ 3 • X (X (X v)) +
    (cc F l) ^ 4 • X (X (X (X v)))), ?_, ?_, ?_⟩
  · intro l
    have h5 := cc5 (F := F) l
    rw [← cc4 l]
    simp only [map_smul, map_add, hX]
    generalize cc F l = c at *
    match_scalars <;> first
      | ring1
      | linear_combination (-9) * h5
      | linear_combination (-9 * c) * h5
      | linear_combination (-9 * c ^ 2) * h5
      | linear_combination (-9 * c ^ 3) * h5
  · have h' := (h11 : (11 : F) = 0)
    have e0 : cc F 0 = 1 := rfl
    have e1 : cc F 1 = 4 := rfl
    have e2 : cc F 2 = 5 := rfl
    have e3 : cc F 3 = 9 := rfl
    have e4 : cc F 4 = 3 := rfl
    simp only [Fin.sum_univ_five, e0, e1, e2, e3, e4]
    match_scalars <;> first
      | linear_combination 4 * h'
      | linear_combination 18 * h'
      | linear_combination 108 * h'
      | linear_combination 774 * h'
      | linear_combination 6156 * h'
  · intro T hT h0 l
    have h1 := hT _ h0
    have h2 := hT _ h1
    have h3 := hT _ h2
    have h4 := hT _ h3
    simp only [map_smul, map_add, h0, h1, h2, h3, h4, smul_zero, add_zero]

theorem eigdim [FiniteDimensional F V] (X Y : Module.End F V) (hX : ∀ v, X (X (X (X (X v)))) = v)
    (hY : Function.Injective Y) (j : ℕ) (hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4)
    (hXY : ∀ v, X (Y v) = (3 : F) ^ j • Y (X v)) (l : ℕ) :
    5 * Module.finrank F (Module.End.eigenspace X ((3 : F) ^ l)) = Module.finrank F V := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℕ, ∀ l, d l = Module.finrank F (Module.End.eigenspace X ((3 : F) ^ l)) :=
    ⟨_, fun _ => rfl⟩
  have h1 : ∀ l, d l ≤ d (l + j) := by
    intro l
    rw [hd, hd]
    have hm : ∀ v ∈ Module.End.eigenspace X ((3 : F) ^ l),
        Y v ∈ Module.End.eigenspace X ((3 : F) ^ (l + j)) := by
      intro v hv
      rw [Module.End.mem_eigenspace_iff] at hv ⊢
      rw [hXY, hv, map_smul, smul_smul, pow_add, mul_comm]
    refine LinearMap.finrank_le_finrank_of_injective (f := Y.restrict hm) ?_
    intro a b hab
    exact Subtype.ext (hY (congrArg Subtype.val hab))
  have h5 : ∀ l, d (l + 5) = d l := by
    intro l
    rw [hd, hd, pow_add, three5, mul_one]
  have hsum : Module.finrank F V = d 0 + d 1 + d 2 + d 3 + d 4 := by
    have ind : iSupIndep (fun l : Fin 5 => Module.End.eigenspace X ((3 : F) ^ (l : ℕ))) :=
      (Module.End.eigenspaces_iSupIndep X).comp (f := fun l : Fin 5 => (3 : F) ^ (l : ℕ))
        (fun a b h => pow3_inj a b h)
    have top : ⨆ l : Fin 5, Module.End.eigenspace X ((3 : F) ^ (l : ℕ)) = ⊤ := by
      rw [eq_top_iff]
      intro v _
      obtain ⟨u, hu, hs, -⟩ := decomp X hX v
      rw [← hs]
      exact Submodule.sum_mem _ (fun l _ => Submodule.mem_iSup_of_mem l
        (Module.End.mem_eigenspace_iff.2 (hu l)))
    have int := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ind top
    have e := LinearEquiv.ofBijective (DirectSum.coeLinearMap _) int
    rw [← e.finrank_eq, Module.finrank_directSum, Fin.sum_univ_five, hd, hd, hd, hd, hd]
    rfl
  have a0 := h1 0
  have a1 := h1 1
  have a2 := h1 2
  have a3 := h1 3
  have a4 := h1 4
  have b0 := h5 0
  have b1 := h5 1
  have b2 := h5 2
  have b3 := h5 3
  have key : d 1 = d 0 ∧ d 2 = d 0 ∧ d 3 = d 0 ∧ d 4 = d 0 := by
    rcases hj with rfl | rfl | rfl | rfl <;> norm_num at a0 a1 a2 a3 a4 b0 b1 b2 b3 <;> omega
  have all : ∀ l, d l = d 0 := by
    intro l
    induction l using Nat.strong_induction_on with
    | _ l ih =>
      rcases Nat.lt_or_ge l 5 with h | h
      · interval_cases l
        · rfl
        · exact key.1
        · exact key.2.1
        · exact key.2.2.1
        · exact key.2.2.2
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
        rw [h5]; exact ih k (by omega)
  rw [← hd, all l, hsum]
  omega

/-! ### The core contradiction in dimension 5 -/

theorem core_ops [FiniteDimensional F V] (hV : Module.finrank F V = 5) (X Y A B : Module.End F V)
    (hX : ∀ v, X (X (X (X (X v)))) = v)
    (hY : Function.Injective Y) (j : ℕ) (hj : j = 2 ∨ j = 3)
    (hXY : ∀ v, X (Y v) = (3 : F) ^ j • Y (X v))
    (hA : ∀ v, X (A v) = (3 : F) • A (X v)) (hB : ∀ v, X (B v) = (3 : F) • B (X v))
    (hYA : ∀ v, B (Y (Y v)) = Y (Y (A v))) (hAB : ∀ v, A (B v) = B (A v))
    (hs : ∃ v, v ≠ 0 ∧ A v = 0) : ∀ v, A v = 0 := by
  have hdim : ∀ l : ℕ, Module.finrank F (Module.End.eigenspace X ((3 : F) ^ l)) = 1 := by
    intro l
    have := eigdim X Y hX hY j (by omega) hXY l
    omega
  have hline : ∀ (l : ℕ) (v w : V), X v = (3 : F) ^ l • v → X w = (3 : F) ^ l • w → v ≠ 0 →
      ∃ c : F, c • v = w := by
    intro l v w hv hw h0
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one (hdim l)
      (x := ⟨v, Module.End.mem_eigenspace_iff.2 hv⟩) (fun h => h0 (congrArg Subtype.val h))
      ⟨w, Module.End.mem_eigenspace_iff.2 hw⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  have hex : ∀ l : ℕ, ∃ v : V, v ≠ 0 ∧ X v = (3 : F) ^ l • v := by
    intro l
    have hne : Module.End.eigenspace X ((3 : F) ^ l) ≠ ⊥ := by
      intro h
      have := hdim l
      rw [h, finrank_bot] at this
      omega
    obtain ⟨v, hv, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨v, h0, Module.End.mem_eigenspace_iff.1 hv⟩
  have kill : ∀ (T : Module.End F V) (l : ℕ) (v : V), v ≠ 0 → X v = (3 : F) ^ l • v → T v = 0 →
      ∀ w, X w = (3 : F) ^ l • w → T w = 0 := by
    intro T l v h0 hv hT w hw
    obtain ⟨c, rfl⟩ := hline l v w hv hw h0
    rw [map_smul, hT, smul_zero]
  have raise : ∀ (T : Module.End F V), (∀ v, X (T v) = (3 : F) • T (X v)) → ∀ (l : ℕ) (v : V),
      X v = (3 : F) ^ l • v → X (T v) = (3 : F) ^ (l + 1) • T v := by
    intro T hT l v hv
    rw [hT, hv, map_smul, smul_smul, pow_succ, mul_comm]
  have hYr : ∀ (l : ℕ) (v : V), X v = (3 : F) ^ l • v → X (Y v) = (3 : F) ^ (l + j) • Y v := by
    intro l v hv
    rw [hXY, hv, map_smul, smul_smul, pow_add, mul_comm]
  have hY0 : ∀ v, Y v = 0 → v = 0 := fun v h => hY (by rw [h, map_zero])
  obtain ⟨TA, hTA⟩ : ∃ TA : ℕ → Prop, ∀ l, TA l ↔ ∀ v, X v = (3 : F) ^ l • v → A v = 0 :=
    ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨TB, hTB⟩ : ∃ TB : ℕ → Prop, ∀ l, TB l ↔ ∀ v, X v = (3 : F) ^ l • v → B v = 0 :=
    ⟨_, fun _ => Iff.rfl⟩
  have pA : ∀ l, TA (l + 5) ↔ TA l := fun l => by
    rw [hTA, hTA, pow_add, three5, mul_one]
  have pB : ∀ l, TB (l + 5) ↔ TB l := fun l => by
    rw [hTB, hTB, pow_add, three5, mul_one]
  have c1 : ∀ l, TB (l + j + j) ↔ TA l := by
    intro l
    rw [hTA, hTB]
    constructor
    · intro h v hv
      have := h _ (hYr _ _ (hYr _ _ hv))
      rw [hYA] at this
      exact hY0 _ (hY0 _ this)
    · intro h
      obtain ⟨v, h0, hv⟩ := hex l
      refine kill B _ (Y (Y v)) (fun h' => h0 (hY0 _ (hY0 _ h'))) (hYr _ _ (hYr _ _ hv)) ?_
      rw [hYA, h v hv, map_zero, map_zero]
  have c2 : ∀ l, (TA l ∨ TB (l + 1)) ↔ (TB l ∨ TA (l + 1)) := by
    intro l
    obtain ⟨v, h0, hv⟩ := hex l
    have g1 : (TA l ∨ TB (l + 1)) ↔ B (A v) = 0 := by
      constructor
      · rintro (h | h)
        · rw [(hTA l).1 h v hv, map_zero]
        · exact (hTB _).1 h _ (raise A hA l v hv)
      · intro h
        by_cases hz : A v = 0
        · exact Or.inl ((hTA l).2 (kill A l v h0 hv hz))
        · exact Or.inr ((hTB _).2 (kill B _ _ hz (raise A hA l v hv) h))
    have g2 : (TB l ∨ TA (l + 1)) ↔ A (B v) = 0 := by
      constructor
      · rintro (h | h)
        · rw [(hTB l).1 h v hv, map_zero]
        · exact (hTA _).1 h _ (raise B hB l v hv)
      · intro h
        by_cases hz : B v = 0
        · exact Or.inl ((hTB l).2 (kill B l v h0 hv hz))
        · exact Or.inr ((hTA _).2 (kill A _ _ hz (raise B hB l v hv) h))
    rw [g1, g2, hAB]
  have step : ∀ l, TA l → TA (l + 1) := by
    intro l hl
    rcases hj with rfl | rfl
    · have b : ∀ l, TB l ↔ TA (l + 1) := fun l => by
        rw [← pB l, ← c1 (l + 1)]
      have := (c2 l).1 (Or.inl hl)
      rw [b l] at this
      exact this.elim id id
    · have b : ∀ l, TB (l + 1) ↔ TA l := fun l => by
        rw [← pB (l + 1), ← c1 l]
      have := (c2 (l + 1)).2 (Or.inl ((b l).2 hl))
      rw [b (l + 1)] at this
      exact this.elim id id
  obtain ⟨l0, hl0⟩ : ∃ l : Fin 5, TA l := by
    obtain ⟨v, h0, hv⟩ := hs
    obtain ⟨u, hu, hsum, hT⟩ := decomp X hX v
    have hne : ∃ l, u l ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact h0 (by rw [← hsum]; exact Finset.sum_eq_zero (fun l _ => hcon l))
    obtain ⟨l, hl⟩ := hne
    refine ⟨l, (hTA _).2 (kill A l (u l) hl (hu l) (hT A ?_ hv l))⟩
    intro w hw
    have := hA w
    rw [hw, map_zero] at this
    exact ((smul_eq_zero.1 this.symm).resolve_left three_ne)
  have many : ∀ n, TA (l0 + n) := by
    intro n
    induction n with
    | zero => exact hl0
    | succ n ih => exact step _ ih
  intro v
  obtain ⟨u, hu, hsum, -⟩ := decomp X hX v
  rw [← hsum, map_sum]
  refine Finset.sum_eq_zero (fun l _ => (hTA l).1 ?_ _ (hu l))
  have h := many (l + 5 - l0)
  rw [show (l0 : ℕ) + (l + 5 - l0) = l + 5 by omega] at h
  exact (pA _).1 h

def hh : ZMod 11 → ZMod 11 := (![1, 1, 0, 2, 8, 7, 7, 7, 8, 2, 0] : Fin 11 → ZMod 11)

theorem hh_conv (c : ZMod 11) : ∑ b, hh b * (c - b) ^ 9 =
    (if c = 1 then 1 else 0) - (if c = 0 then 1 else 0) := by
  revert c; decide +kernel

noncomputable def EE (r : SL5 →* Module.End F V) (x : ZMod 11 → SL5) : Module.End F V :=
  ∑ a : ZMod 11, phi F (a ^ 9) • r (x a)

theorem EE_apply (r : SL5 →* Module.End F V) (x : ZMod 11 → SL5) (v : V) :
    EE r x v = ∑ a : ZMod 11, phi F (a ^ 9) • r (x a) v := by
  simp [EE, LinearMap.sum_apply]

theorem r_apply (r : SL5 →* Module.End F V) (g h : SL5) (v : V) : r g (r h v) = r (g * h) v := by
  rw [map_mul]; rfl

theorem EE_X (r : SL5 →* Module.End F V) (x : ZMod 11 → SL5)
    (hx : ∀ a, X0 * x a = x (3 * a) * X0) (v : V) :
    r X0 (EE r x v) = (3 : F) • EE r x (r X0 v) := by
  rw [EE_apply, EE_apply, map_sum, Finset.smul_sum]
  have hbij : Function.Bijective (fun a : ZMod 11 => 3 * a) := by decide +kernel
  refine Fintype.sum_bijective _ hbij _ _ (fun a => ?_)
  rw [map_smul, r_apply, hx, r_apply, smul_smul]
  congr 1
  have h : ∀ a : ZMod 11, a ^ 9 = 3 * (3 * a) ^ 9 := by decide +kernel
  rw [h a, map_mul, map_ofNat]

theorem r_inj (r : SL5 →* Module.End F V) (g : SL5) : Function.Injective (r g) := by
  intro a b h
  have := congrArg (r g⁻¹) h
  rw [r_apply, r_apply, inv_mul_cancel, map_one] at this
  exact this

theorem fixed_vec [FiniteDimensional F V] [Nontrivial V] (r : SL5 →* Module.End F V) :
    ∃ v, v ≠ 0 ∧ r (x0 1) v = v := by
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  haveI : CharP (Module.End F V) 11 :=
    charP_of_injective_algebraMap (algebraMap F (Module.End F V)).injective 11
  have h1 : (r (x0 1)) ^ 11 = 1 := by
    rw [← map_pow, x0_pow, show ((11 : ℕ) : ZMod 11) = 0 from rfl, x0_zero, map_one]
  have nil : IsNilpotent (r (x0 1) - 1) :=
    ⟨11, by rw [sub_pow_char_of_commute (p := 11) (Commute.one_right _), h1, one_pow, sub_self]⟩
  have hk : LinearMap.ker (r (x0 1) - 1) ≠ ⊥ := fun h =>
    nil.not_isUnit ((LinearMap.isUnit_iff_ker_eq_bot _).2 h)
  obtain ⟨v, hv, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  refine ⟨v, h0, ?_⟩
  have := LinearMap.mem_ker.1 hv
  rw [LinearMap.sub_apply, sub_eq_zero] at this
  exact this

theorem EE_fixed (r : SL5 →* Module.End F V) (v : V) (hv : r (x0 1) v = v) : EE r x0 v = 0 := by
  have h1 : ∀ n : ℕ, r (x0 n) v = v := by
    intro n
    induction n with
    | zero => rw [Nat.cast_zero, x0_zero, map_one]; rfl
    | succ n ih => rw [Nat.cast_succ, ← x0_add, ← r_apply, hv, ih]
  have h2 : ∀ a : ZMod 11, r (x0 a) v = v := fun a => by
    have := h1 a.val
    rwa [ZMod.natCast_zmod_val] at this
  rw [EE_apply]
  simp only [h2]
  rw [← Finset.sum_smul, ← map_sum, show ∑ a : ZMod 11, a ^ 9 = 0 by decide +kernel, map_zero, zero_smul]

theorem x0_trivial (r : SL5 →* Module.End F V) (h : ∀ v, EE r x0 v = 0) (v : V) : r (x0 1) v = v := by
  have h1 : ∀ b : ZMod 11, ∑ c : ZMod 11, phi F ((c - b) ^ 9) • r (x0 c) v = 0 := by
    intro b
    have h2 : r (x0 b) (EE r x0 v) = 0 := by rw [h, map_zero]
    rw [EE_apply, map_sum] at h2
    rw [← h2]
    symm
    refine Fintype.sum_equiv (Equiv.addLeft b) _ _ (fun a => ?_)
    rw [map_smul, r_apply, x0_add]
    simp
  have h3 : ∑ b : ZMod 11, phi F (hh b) • ∑ c : ZMod 11, phi F ((c - b) ^ 9) • r (x0 c) v = 0 :=
    Finset.sum_eq_zero (fun b _ => by rw [h1, smul_zero])
  simp only [Finset.smul_sum, smul_smul, ← map_mul] at h3
  rw [Finset.sum_comm] at h3
  simp only [← Finset.sum_smul, ← map_sum, hh_conv] at h3
  simp only [map_sub, sub_smul, Finset.sum_sub_distrib, apply_ite (phi F), map_one, map_zero, ite_smul,
    one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h3
  rw [x0_zero, map_one, sub_eq_zero] at h3
  exact h3

theorem core [FiniteDimensional F V] (hV : Module.finrank F V = 5) (r : SL5 →* Module.End F V)
    (j : ℕ) (hj : j = 2 ∨ j = 3) (hz : ∀ v, r zz v = (3 : F) ^ j • v) : False := by
  haveI : Nontrivial V := Module.nontrivial_of_finrank_pos (R := F) (by omega)
  have hE : ∀ v, EE r x0 v = 0 := by
    refine core_ops hV (r X0) (r Y0) (EE r x0) (EE r x2) ?_ (r_inj r Y0) j hj ?_ (EE_X r x0 rXx0)
      (EE_X r x2 rXx2) ?_ ?_ ?_
    · intro v
      simp only [r_apply]
      rw [show X0 * (X0 * (X0 * (X0 * X0))) = 1 from rX5, map_one]; rfl
    · intro v
      rw [r_apply, rXY, ← r_apply, hz, r_apply]
    · intro v
      rw [EE_apply, EE_apply, map_sum, map_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [map_smul, map_smul]
      simp only [r_apply]
      rw [← mul_assoc, ← rYx1, mul_assoc, ← rYx0]
    · intro v
      rw [EE_apply r x0 (EE r x2 v), EE_apply r x2 (EE r x0 v)]
      simp only [EE_apply, map_smul, Finset.smul_sum, map_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      rw [r_apply, r_apply, rcomm, smul_comm]
    · obtain ⟨v, h0, hv⟩ := fixed_vec r
      exact ⟨v, h0, EE_fixed r v hv⟩
  have hu : r (x0 1) = 1 := LinearMap.ext (x0_trivial r hE)
  let s := r.toHomUnits
  have hs : ∀ g, s g = 1 ↔ r g = 1 := fun g => by
    rw [← Units.val_eq_one]; rfl
  have s1 : s (x0 1) = 1 := (hs _).2 hu
  have s2 : s t01 = 1 := by
    have := congrArg s rw1
    rw [map_mul, map_mul, s1, mul_one] at this
    exact mul_right_cancel (b := s w0) (by rw [one_mul]; exact this.symm)
  have s3 : s w0 = 1 := by rw [rw0, map_mul, map_mul, s1, s2, mul_one, mul_one]
  have s4 : s Y0 = 1 := by
    have := congrArg s rw2
    simp only [map_mul, s3, one_mul, mul_one] at this
    exact mul_left_cancel (a := s Y0 * s Y0 * s Y0)
      (by rw [mul_one, mul_assoc (s Y0 * s Y0)]; exact this)
  have s5 : s zz = 1 := by
    have := congrArg s rXY
    simp only [map_mul, s4, one_mul, mul_one] at this
    exact mul_right_cancel (b := s X0) (by rw [one_mul]; exact this.symm)
  obtain ⟨v, h0⟩ := exists_ne (0 : V)
  have h1 := hz v
  rw [(hs _).1 s5] at h1
  have h2 : ((3 : F) ^ j - 1) • v = 0 := by
    rw [sub_smul, one_smul, ← h1]; simp
  have h3 := pow3_one (sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right h0))
  omega

theorem core25 [FiniteDimensional F V] (hV : Module.finrank F V = 25) (rA rB : SL5 →* Module.End F V)
    (hc : ∀ g h v, rA g (rB h v) = rB h (rA g v)) (i j : ℕ) (hi : i = 2 ∨ i = 3)
    (hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) (hA : ∀ v, rA zz v = (3 : F) ^ i • v)
    (hB : ∀ v, rB zz v = (3 : F) ^ j • v) : False := by
  have hd := eigdim (rB X0) (rB Y0) (fun v => by
      simp only [r_apply]
      rw [show X0 * (X0 * (X0 * (X0 * X0))) = 1 from rX5, map_one]; rfl) (r_inj rB Y0) j hj
    (fun v => by rw [r_apply, rXY, ← r_apply, hB, r_apply]) 0
  have hm : ∀ g, ∀ v ∈ Module.End.eigenspace (rB X0) ((3 : F) ^ 0),
      rA g v ∈ Module.End.eigenspace (rB X0) ((3 : F) ^ 0) := by
    intro g v hv
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    rw [← hc, hv, map_smul]
  let r : SL5 →* Module.End F (Module.End.eigenspace (rB X0) ((3 : F) ^ 0)) :=
    { toFun := fun g => (rA g).restrict (hm g)
      map_one' := by
        ext v
        show rA 1 v.val = v.val
        rw [map_one]; rfl
      map_mul' := fun g h => by
        ext v
        show rA (g * h) v.val = rA g (rA h v.val)
        rw [r_apply] }
  exact core (by omega) r i hi (fun v => Subtype.ext (hA v.val))

end

/-! ### Part A -/

section
variable {F : Type*} [Field F]

theorem schur [IsAlgClosed F] {Q : Type*} [Group Q] {d : ℕ} (σ : Representation F Q d)
    (hσ : IsIrreducible σ) (z : Q) (hz : ∀ g, z * g = g * z) :
    ∃ ω : F, ∀ v, (σ z).val.mulVec v = ω • v := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hσ.1⟩⟩
  obtain ⟨ω, hω⟩ := Module.End.exists_eigenvalue (K := F) (V := Fin d → F) (σ z).val.mulVecLin
  rcases hσ.2 (Module.End.eigenspace (σ z).val.mulVecLin ω) (fun g x hx => by
      rw [Module.End.mem_eigenspace_iff] at hx ⊢
      rw [Matrix.mulVecLin_apply] at hx ⊢
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, hz, map_mul, Units.val_mul,
        ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_smul]) with h | h
  · exact absurd h (Module.End.hasEigenvalue_iff.1 hω)
  · refine ⟨ω, fun v => ?_⟩
    have : v ∈ Module.End.eigenspace (σ z).val.mulVecLin ω := h ▸ Submodule.mem_top
    exact Module.End.mem_eigenspace_iff.1 this

theorem act_pow {Q : Type*} [Group Q] {d : ℕ} (σ : Representation F Q d) (z : Q) (ω : F)
    (v : Fin d → F) (h : (σ z).val.mulVec v = ω • v) (n : ℕ) :
    (σ (z ^ n)).val.mulVec v = ω ^ n • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul,
      pow_succ, mul_comm]

theorem no_deg25 [IsAlgClosed F] [CharP F 11] (ρ : Representation F P 25) (hρ : IsIrreducible ρ)
    (h : ρ (zz, zz ^ 2) = 1) : ρ (zz, 1) = 1 ∧ ρ (1, zz) = 1 := by
  obtain ⟨ω1, h1⟩ := schur ρ hρ (zz, 1) (fun g => by ext1 <;> simp [zz_comm])
  obtain ⟨ω2, h2⟩ := schur ρ hρ (1, zz) (fun g => by ext1 <;> simp [zz_comm])
  obtain ⟨v, h0⟩ := exists_ne (0 : Fin 25 → F)
  have canc : ∀ a : F, a • v = v → a = 1 := by
    intro a ha
    have : (a - 1) • v = 0 := by rw [sub_smul, one_smul, ha, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right h0)
  have e1 : ω1 ^ 5 = 1 := by
    have := act_pow ρ _ ω1 v (h1 v) 5
    rw [show ((zz, 1) : P) ^ 5 = 1 by ext1 <;> simp [rz5]] at this
    exact canc _ (by rw [← this]; simp)
  have e2 : ω2 ^ 5 = 1 := by
    have := act_pow ρ _ ω2 v (h2 v) 5
    rw [show ((1, zz) : P) ^ 5 = 1 by ext1 <;> simp [rz5]] at this
    exact canc _ (by rw [← this]; simp)
  have e3 : ω1 * ω2 ^ 2 = 1 := by
    have := act_pow ρ _ ω2 v (h2 v) 2
    have h3 := congrArg (fun x => (ρ (zz, 1)).val.mulVec x) this
    simp only [Matrix.mulVec_mulVec] at h3
    rw [← Units.val_mul, ← map_mul, show ((zz, 1) : P) * (1, zz) ^ 2 = (zz, zz ^ 2) by ext1 <;> simp, h,
      Matrix.mulVec_smul, h1, smul_smul] at h3
    rw [mul_comm]
    exact canc _ (by rw [← h3]; simp)
  obtain ⟨k1, hk1, rfl⟩ := root5 ω1 e1
  obtain ⟨k2, hk2, rfl⟩ := root5 ω2 e2
  rw [← pow_mul, ← pow_add] at e3
  have hmod := pow3_one e3
  let R : P →* Module.End F (Fin 25 → F) :=
    { toFun := fun g => (ρ g).val.mulVecLin
      map_one' := by rw [map_one, Units.val_one, Matrix.mulVecLin_one]; rfl
      map_mul' := fun g h => by rw [map_mul, Units.val_mul, Matrix.mulVecLin_mul]; rfl }
  have hR : ∀ g h v, R g (R h v) = R (g * h) v := fun g h v => by rw [map_mul]; rfl
  let rA : SL5 →* Module.End F (Fin 25 → F) := R.comp (MonoidHom.inl SL5 SL5)
  let rB : SL5 →* Module.End F (Fin 25 → F) := R.comp (MonoidHom.inr SL5 SL5)
  have hc : ∀ g h v, rA g (rB h v) = rB h (rA g v) := fun g h v => by
    show R (g, 1) (R (1, h) v) = R (1, h) (R (g, 1) v)
    rw [hR, hR]; congr 2; ext1 <;> simp
  have hfin : Module.finrank F (Fin 25 → F) = 25 := by simp
  have hcase : (k1 = 0 ∧ k2 = 0) ∨ ((k1 = 2 ∨ k1 = 3) ∧ (k2 = 1 ∨ k2 = 2 ∨ k2 = 3 ∨ k2 = 4)) ∨
      ((k2 = 2 ∨ k2 = 3) ∧ (k1 = 1 ∨ k1 = 2 ∨ k1 = 3 ∨ k1 = 4)) := by omega
  rcases hcase with ⟨rfl, rfl⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · constructor
    · refine Units.ext (Matrix.toLin'.injective (LinearMap.ext fun x => ?_))
      have := h1 x
      simpa using this
    · refine Units.ext (Matrix.toLin'.injective (LinearMap.ext fun x => ?_))
      have := h2 x
      simpa using this
  · exact (core25 hfin rA rB hc k1 k2 a b h1 h2).elim
  · exact (core25 hfin rB rA (fun g h v => (hc h g v).symm) k2 k1 a b h2 h1).elim

end

/-! ### Part B -/

section
variable (F : Type*) [Field F] [CharP F 11]

noncomputable def mm (g : SL5) : Matrix (Fin 5) (Fin 5) F := g.val.map (phi F)

theorem mm_one : mm F 1 = 1 := by
  show (1 : Matrix (Fin 5) (Fin 5) (ZMod 11)).map (phi F) = 1
  exact Matrix.map_one _ (map_zero _) (map_one _)

theorem mm_mul (g h : SL5) : mm F (g * h) = mm F g * mm F h := by
  show (g.val * h.val).map (phi F) = _
  exact Matrix.map_mul

theorem mm_zz : mm F zz = (3 : F) • 1 := by
  show (Matrix.diagonal (fun _ => (3 : ZMod 11))).map (phi F) = _
  rw [Matrix.diagonal_map (map_zero _), Matrix.smul_one_eq_diagonal]
  congr 1

theorem mm_tv (i j : Fin 5) (h : i ≠ j) : mm F (tv i j h 1) = 1 + Matrix.single i j 1 := by
  show (1 + Matrix.single i j (1 : ZMod 11)).map (phi F) = _
  rw [Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _)]
  congr 1
  ext a b
  simp only [Matrix.map_apply, Matrix.single_apply]
  split_ifs <;> simp

noncomputable def RB : P →* Module.End F (Matrix (Fin 5) (Fin 5) F) where
  toFun g := (LinearMap.mulLeft F (mm F g.1)).comp (LinearMap.mulRight F (mm F g.2⁻¹))
  map_one' := by
    ext1 M
    show mm F 1 * (M * mm F (1 : SL5)⁻¹) = M
    rw [inv_one, mm_one, one_mul, mul_one]
  map_mul' g h := by
    ext1 M
    show mm F (g.1 * h.1) * (M * mm F (g.2 * h.2)⁻¹) =
      mm F g.1 * (mm F h.1 * (M * mm F h.2⁻¹) * mm F g.2⁻¹)
    rw [mul_inv_rev, mm_mul, mm_mul]
    simp only [mul_assoc]

theorem RB_apply (g : P) (M : Matrix (Fin 5) (Fin 5) F) :
    RB F g M = mm F g.1 * (M * mm F g.2⁻¹) := rfl

theorem irrMat (W : Submodule F (Matrix (Fin 5) (Fin 5) F)) (h : ∀ g, ∀ M ∈ W, RB F g M ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases hW : W = ⊥
  · exact Or.inl hW
  right
  obtain ⟨M, hM, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  obtain ⟨p, q, hpq⟩ : ∃ p q, M p q ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact h0 (by ext p q; exact hcon p q)
  have L : ∀ i j, i ≠ j → ∀ M ∈ W, Matrix.single i j (1 : F) * M ∈ W := by
    intro i j hij M hM
    have h1 := W.sub_mem (h (tv i j hij 1, 1) M hM) hM
    rw [RB_apply] at h1
    simp only [inv_one, mm_one, mul_one, mm_tv, add_mul, one_mul, add_sub_cancel_left] at h1
    exact h1
  have R : ∀ i j, i ≠ j → ∀ M ∈ W, M * Matrix.single i j (1 : F) ∈ W := by
    intro i j hij M hM
    have h1 := W.sub_mem (h (1, (tv i j hij 1)⁻¹) M hM) hM
    rw [RB_apply] at h1
    simp only [inv_inv, mm_one, one_mul, mm_tv, mul_add, mul_one, add_sub_cancel_left] at h1
    exact h1
  have ex : ∀ i : Fin 5, ∃ k, i ≠ k := by decide
  have L' : ∀ i j, ∀ M ∈ W, Matrix.single i j (1 : F) * M ∈ W := by
    intro i j M hM
    by_cases hij : i = j
    · subst hij
      obtain ⟨k, hk⟩ := ex i
      have := L i k hk _ (L k i hk.symm M hM)
      rwa [← mul_assoc, Matrix.single_mul_single_same, mul_one] at this
    · exact L i j hij M hM
  have R' : ∀ i j, ∀ M ∈ W, M * Matrix.single i j (1 : F) ∈ W := by
    intro i j M hM
    by_cases hij : i = j
    · subst hij
      obtain ⟨k, hk⟩ := ex i
      have := R k i hk.symm _ (R i k hk M hM)
      rwa [mul_assoc, Matrix.single_mul_single_same, mul_one] at this
    · exact R i j hij M hM
  have S : ∀ i j (c : F), Matrix.single i j c ∈ W := by
    intro i j c
    have h1 := W.smul_mem (c * (M p q)⁻¹) (R' q j _ (L' i p M hM))
    rw [Matrix.single_mul_mul_single, Matrix.smul_single] at h1
    convert h1 using 2
    simp [hpq]
  rw [eq_top_iff]
  intro N _
  rw [Matrix.matrix_eq_sum_single N]
  exact W.sum_mem (fun i _ => W.sum_mem (fun j _ => S i j _))

theorem exists_deg25 : ∃ ρ : Representation F P 25, IsIrreducible ρ ∧ ρ (zz, zz) = 1 ∧
    (ρ (zz, 1)).val = (3 : F) • 1 := by
  let b : Module.Basis (Fin 25) F (Matrix (Fin 5) (Fin 5) F) :=
    (Matrix.stdBasis F (Fin 5) (Fin 5)).reindex (finProdFinEquiv : Fin 5 × Fin 5 ≃ Fin (5 * 5))
  let ρ : Representation F P 25 :=
    (({ toFun := fun g => LinearMap.toMatrixAlgEquiv b (RB F g)
        map_one' := by rw [map_one, map_one]
        map_mul' := fun g h => by rw [map_mul, map_mul] } :
        P →* Matrix (Fin 25) (Fin 25) F)).toHomUnits
  have hρ : ∀ g, (ρ g).val = LinearMap.toMatrixAlgEquiv b (RB F g) := fun g => rfl
  have act : ∀ g M, (ρ g).val.mulVec (b.equivFun M) = b.equivFun (RB F g M) := by
    intro g M
    rw [hρ]
    exact LinearMap.toMatrix_mulVec_repr b b (RB F g) M
  refine ⟨ρ, ⟨by norm_num, ?_⟩, ?_, ?_⟩
  · intro W hW
    have := irrMat F (W.comap (b.equivFun : _ →ₗ[F] _)) (fun g M hM => by
      show b.equivFun (RB F g M) ∈ W
      rw [← act g M]
      exact hW g _ hM)
    rcases this with h | h
    · left
      rw [eq_bot_iff]
      intro x hx
      obtain ⟨M, rfl⟩ := b.equivFun.surjective x
      have : M ∈ W.comap (b.equivFun : _ →ₗ[F] _) := hx
      rw [h, Submodule.mem_bot] at this
      rw [this, map_zero]; exact Submodule.zero_mem _
    · right
      rw [eq_top_iff]
      intro x _
      obtain ⟨M, rfl⟩ := b.equivFun.surjective x
      have : M ∈ W.comap (b.equivFun : _ →ₗ[F] _) := h ▸ Submodule.mem_top
      exact this
  · apply Units.ext
    rw [hρ, show RB F (zz, zz) = 1 from ?_, map_one, Units.val_one]
    ext1 M
    show mm F zz * (M * mm F zz⁻¹) = M
    have h1 : mm F zz * mm F zz⁻¹ = 1 := by rw [← mm_mul, mul_inv_cancel, mm_one]
    rw [← mul_assoc, show mm F zz * M = M * mm F zz by rw [mm_zz]; simp, mul_assoc, h1, mul_one]
  · rw [hρ, show RB F (zz, 1) = (3 : F) • 1 from ?_, map_smul, map_one]
    ext1 M
    show mm F zz * (M * mm F (1 : SL5)⁻¹) = (3 : F) • M
    rw [inv_one, mm_one, mul_one, mm_zz]; simp

end

/-! ### Part C -/

def Reg := {x : P // Nat.Coprime (orderOf x) 11}

section
variable {F E : Type*} [Field F] [Field E] (lift : F → E)

noncomputable def Th {d : ℕ} (ρ : Representation F P d) : Reg → E :=
  fun x => ((Matrix.charpoly (ρ x.1).val).roots.map lift).sum

def BB (K : Subgroup P) : Set (Reg → E) :=
  {θ | ∃ ρ : Representation F P 25, IsIrreducible ρ ∧ (∀ x ∈ K, ρ x = 1) ∧ θ = Th lift ρ}

variable {Q : Type*} [Group Q]

theorem rep_conj (q : Q) : IsConj (representative (ConjClasses.mk q)) q :=
  ConjClasses.mk_eq_mk_iff_isConj.1 (Classical.choose_spec (ConjClasses.exists_rep (ConjClasses.mk q)))

theorem orderOf_rep (q : Q) : orderOf (representative (ConjClasses.mk q)) = orderOf q := by
  obtain ⟨c, hc⟩ := isConj_iff.1 (rep_conj q)
  conv_rhs => rw [← hc]
  exact ((MulAut.conj c).orderOf_eq _).symm

theorem charpoly_rep {d : ℕ} (σ : Representation F Q d) (q : Q) :
    Matrix.charpoly (σ (representative (ConjClasses.mk q))).val = Matrix.charpoly (σ q).val := by
  obtain ⟨c, hc⟩ := isConj_iff.1 (rep_conj q)
  generalize representative (ConjClasses.mk q) = q' at hc ⊢
  subst hc
  rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul]
  rw [Matrix.charpoly_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]

def one11 (Q : Type*) [Group Q] : RegularClass 11 Q :=
  ⟨ConjClasses.mk 1, by rw [orderOf_rep, orderOf_one]; norm_num⟩

def DD (Q : Type*) [Group Q] : Set (RegularClass 11 Q → E) :=
  {χ | χ ∈ brauerRows lift 11 Q ∧ χ (one11 Q) = 25}

theorem theta_scalar (d : ℕ) (ω : F) :
    ((Matrix.charpoly (ω • (1 : Matrix (Fin d) (Fin d) F))).roots.map lift).sum = d * lift ω := by
  rw [Matrix.smul_one_eq_diagonal, Matrix.charpoly_diagonal, Finset.prod_const, Polynomial.roots_pow,
    Polynomial.roots_X_sub_C, Multiset.nsmul_singleton, Multiset.map_replicate,
    Multiset.sum_replicate]
  simp

theorem theta_one (h1 : lift 1 = 1) {d : ℕ} (σ : Representation F Q d) :
    ((Matrix.charpoly (σ 1).val).roots.map lift).sum = d := by
  have := theta_scalar lift d (1 : F)
  rw [one_smul, h1, mul_one] at this
  rw [map_one, Units.val_one, this]

theorem pullback [CharZero E] (h1 : lift 1 = 1) (π : P →* Q) (hπ : Function.Surjective π)
    (hker : ∀ x ∈ π.ker, x ^ 5 = 1) :
    ∃ f : Reg → RegularClass 11 Q, Function.Surjective f ∧
      (fun χ : RegularClass 11 Q → E => χ ∘ f) '' DD lift Q = BB lift π.ker := by
  refine ⟨fun x => ⟨ConjClasses.mk (π x.1), by
    rw [orderOf_rep]; exact Nat.Coprime.coprime_dvd_left (orderOf_map_dvd π x.1) x.2⟩, ?_, ?_⟩
  · intro c
    obtain ⟨x, hx⟩ := hπ (representative c.1)
    refine ⟨⟨x, ?_⟩, Subtype.ext ?_⟩
    · have h2 : x ^ orderOf (representative c.1) ∈ π.ker := by
        rw [MonoidHom.mem_ker, map_pow, hx, pow_orderOf_eq_one]
      have h3 := hker _ h2
      rw [← pow_mul] at h3
      exact Nat.Coprime.coprime_dvd_left (orderOf_dvd_of_pow_eq_one h3)
        (Nat.coprime_mul_iff_left.2 ⟨c.2, by norm_num⟩)
    · show ConjClasses.mk (π x) = c.1
      rw [hx]; exact Classical.choose_spec (ConjClasses.exists_rep c.1)
  · ext θ
    constructor
    · rintro ⟨χ, ⟨⟨d, σ, hσ, hχ⟩, h25⟩, rfl⟩
      have hd : d = 25 := by
        rw [hχ] at h25
        have h2 := charpoly_rep σ (1 : Q)
        change ((Matrix.charpoly (σ (representative (ConjClasses.mk 1))).val).roots.map lift).sum = 25 at h25
        rw [h2, theta_one lift h1] at h25
        exact_mod_cast h25
      subst hd
      refine ⟨σ.comp π, ⟨hσ.1, fun W hW => hσ.2 W fun q x hx => ?_⟩, fun x hx => ?_, funext fun x => ?_⟩
      · obtain ⟨g, rfl⟩ := hπ q
        exact hW g x hx
      · rw [MonoidHom.comp_apply, MonoidHom.mem_ker.1 hx, map_one]
      · refine (hχ _).trans ?_
        show ((Matrix.charpoly (σ (representative (ConjClasses.mk (π x.1)))).val).roots.map lift).sum = _
        rw [charpoly_rep]; rfl
    · rintro ⟨ρ, hρ, hk, rfl⟩
      let σ : Representation F Q 25 := π.liftOfSurjective hπ ⟨ρ, fun x hx => hk x hx⟩
      have hs : ∀ x, σ (π x) = ρ x := fun x => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ x
      refine ⟨fun c => ((Matrix.charpoly (σ (representative c.1)).val).roots.map lift).sum,
        ⟨⟨25, σ, ⟨hρ.1, fun W hW => hρ.2 W fun g x hx => ?_⟩, fun _ => rfl⟩, ?_⟩, funext fun x => ?_⟩
      · rw [← hs]; exact hW _ x hx
      · show ((Matrix.charpoly (σ (representative (ConjClasses.mk 1))).val).roots.map lift).sum = 25
        rw [charpoly_rep, theta_one lift h1]; norm_num
      · show ((Matrix.charpoly (σ (representative (ConjClasses.mk (π x.1)))).val).roots.map lift).sum = _
        rw [charpoly_rep, hs]; rfl

theorem root_pow {d : ℕ} (σ : Representation F Q d) (q : Q) (m : ℕ) (hq : orderOf q ∣ m) (α : F)
    (hα : α ∈ (Matrix.charpoly (σ q).val).roots) : α ^ m = 1 := by
  have h1 := Polynomial.isRoot_of_mem_roots hα
  rw [Polynomial.IsRoot, Matrix.eval_charpoly] at h1
  obtain ⟨v, h0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h1
  rw [Matrix.sub_mulVec, sub_eq_zero] at hv
  have h2 : (σ q).val.mulVec v = α • v := by
    rw [← hv, Matrix.scalar_apply]
    ext i
    rw [Matrix.mulVec_diagonal]; rfl
  have h3 := act_pow σ q α v h2 m
  rw [orderOf_dvd_iff_pow_eq_one.1 hq, map_one, Units.val_one, Matrix.one_mulVec] at h3
  have : (α ^ m - 1) • v = 0 := by rw [sub_smul, one_smul, ← h3, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right h0)

theorem card_roots_le {d : ℕ} (M : Matrix (Fin d) (Fin d) F) : Multiset.card M.charpoly.roots ≤ d := by
  have := Polynomial.card_roots' M.charpoly
  rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this

theorem DD_finite [CharZero E] [Finite Q] (m : ℕ) (hm : 0 < m) (h1 : lift 1 = 1)
    (hQ : ∀ c : RegularClass 11 Q, orderOf (representative c.val) ∣ m) : (DD lift Q).Finite := by
  classical
  haveI : Finite (RegularClass 11 Q) :=
    inferInstanceAs (Finite {c : ConjClasses Q // Nat.Coprime (orderOf (representative c)) 11})
  let T : Finset F := (Polynomial.nthRoots m (1 : F)).toFinset
  let S : Set E := ((25 • T.val).powerset.toFinset.image fun t => (t.map lift).sum : Finset E)
  have hS : S.Finite := Finset.finite_toSet _
  refine (Set.Finite.pi' (fun _ : RegularClass 11 Q => hS)).subset ?_
  rintro χ ⟨⟨d, σ, hσ, hχ⟩, h25⟩ c
  have hd : d = 25 := by
    rw [hχ] at h25
    change ((Matrix.charpoly (σ (representative (ConjClasses.mk 1))).val).roots.map lift).sum = 25 at h25
    rw [charpoly_rep, theta_one lift h1] at h25
    exact_mod_cast h25
  subst hd
  rw [hχ]
  refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨_, ?_, rfl⟩)
  rw [Multiset.mem_toFinset, Multiset.mem_powerset, Multiset.le_iff_count]
  intro a
  by_cases ha : a ∈ (Matrix.charpoly (σ (representative c.1)).val).roots
  · have h2 : a ∈ T.val := by
      show a ∈ T
      rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hm]
      exact root_pow σ _ m (hQ c) a ha
    rw [Multiset.count_nsmul, Multiset.count_eq_one_of_mem T.nodup h2, mul_one]
    exact (Multiset.count_le_card _ _).trans (card_roots_le _)
  · rw [Multiset.count_eq_zero_of_notMem ha]; exact Nat.zero_le _

theorem bound (e : E →+* ℂ) (m : ℕ) (hm : 0 < m) (hlift : rootsCompatible lift m)
    (hQ : ∀ c : RegularClass 11 Q, orderOf (representative c.val) ∣ m)
    (χ : RegularClass 11 Q → E) (hχ : χ ∈ brauerRows lift 11 Q) :
    ∃ d : ℕ, χ (one11 Q) = d ∧ ∀ c, ‖e (χ c)‖ ≤ d := by
  obtain ⟨d, σ, hσ, h⟩ := hχ
  refine ⟨d, ?_, fun c => ?_⟩
  · rw [h]
    show ((Matrix.charpoly (σ (representative (ConjClasses.mk 1))).val).roots.map lift).sum = d
    rw [charpoly_rep, theta_one lift hlift.1]
  · rw [h, map_multiset_sum, Multiset.map_map]
    refine (norm_multiset_sum_le _).trans ?_
    rw [Multiset.map_map]
    have h2 : ∀ x ∈ ((Matrix.charpoly (σ (representative c.1)).val).roots.map
        ((fun x => ‖x‖) ∘ (e ∘ lift))), x ≤ 1 := by
      intro x hx
      obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 hx
      have h3 := (hlift.2 α α (root_pow σ _ m (hQ c) α hα) (root_pow σ _ m (hQ c) α hα)).1
      have h4 : (e (lift α)) ^ m = 1 := by rw [← map_pow, h3, map_one]
      exact (Complex.norm_eq_one_of_pow_eq_one h4 hm.ne').le
    refine (Multiset.sum_le_card_nsmul _ 1 h2).trans ?_
    rw [Multiset.card_map, nsmul_eq_mul, mul_one]
    exact_mod_cast card_roots_le _

theorem DD_match (e : E →+* ℂ) (m : ℕ) (hm : 0 < m) (hlift : rootsCompatible lift m)
    {G H : Type*} [Group G] [Group H]
    (hG : ∀ c : RegularClass 11 G, orderOf (representative c.val) ∣ m)
    (hH : ∀ c : RegularClass 11 H, orderOf (representative c.val) ∣ m)
    (row : brauerRows lift 11 G ≃ brauerRows lift 11 H) (col : RegularClass 11 G ≃ RegularClass 11 H)
    (h : ∀ r c, r.val c = (row r).val (col c)) :
    (fun χ : RegularClass 11 H → E => χ ∘ col) '' DD lift H = DD lift G := by
  have key : ∀ r : brauerRows lift 11 G, r.val (one11 G) = (row r).val (one11 H) := by
    intro r
    obtain ⟨d, h1, h2⟩ := bound lift e m hm hlift hG r.val r.2
    obtain ⟨d', h1', h2'⟩ := bound lift e m hm hlift hH (row r).val (row r).2
    have a1 : (d : ℝ) ≤ d' := by
      have := h2' (col (one11 G))
      rw [← h, h1, map_natCast, Complex.norm_natCast] at this
      exact this
    have a2 : (d' : ℝ) ≤ d := by
      have := h2 (col.symm (one11 H))
      rw [h, Equiv.apply_symm_apply, h1', map_natCast, Complex.norm_natCast] at this
      exact this
    have : d = d' := by exact_mod_cast le_antisymm a1 a2
    rw [h1, h1', this]
  ext χ
  constructor
  · rintro ⟨ψ, ⟨hψ, h25⟩, rfl⟩
    have h1 : ψ ∘ col = (row.symm ⟨ψ, hψ⟩).val := by
      funext c
      rw [h, Equiv.apply_symm_apply]; rfl
    show ψ ∘ col ∈ DD lift G
    rw [h1]
    refine ⟨(row.symm ⟨ψ, hψ⟩).2, ?_⟩
    rw [key, Equiv.apply_symm_apply]; exact h25
  · rintro ⟨hχ, h25⟩
    refine ⟨(row ⟨χ, hχ⟩).val, ⟨(row ⟨χ, hχ⟩).2, ?_⟩, ?_⟩
    · rw [← key]; exact h25
    · funext c
      exact (h ⟨χ, hχ⟩ c).symm

end

theorem zpow5 (y : P) (hy : y ^ 5 = 1) : ∀ x ∈ Subgroup.zpowers y, x ^ 5 = 1 := by
  intro x hx
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hy, one_zpow]

theorem BB_strict {F E : Type*} [Field F] [Field E] [IsAlgClosed F] [CharP F 11] [CharZero E]
    (lift : F → E) (m : ℕ) (hlift : rootsCompatible lift m)
    {G : Type*} [Group G] (πG : P →* G) (hkG : πG.ker = Subgroup.zpowers (zz, zz))
    (hG : ∀ c : RegularClass 11 G, orderOf (representative c.val) ∣ m) :
    BB lift (Subgroup.zpowers (zz, zz ^ 2)) ⊂ BB lift (Subgroup.zpowers (zz, zz)) := by
  have tw : ∀ (ρ : Representation F P 25), (∀ x ∈ Subgroup.zpowers ((zz, zz ^ 2) : P), ρ x = 1) →
      ρ (zz, zz ^ 2) = 1 := fun ρ h => h _ (Subgroup.mem_zpowers _)
  rw [Set.ssubset_iff_subset_ne]
  constructor
  · rintro θ ⟨ρ, hρ, hk, rfl⟩
    refine ⟨ρ, hρ, ?_, rfl⟩
    obtain ⟨h1, h2⟩ := no_deg25 ρ hρ (tw ρ hk)
    intro x hx
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
    rw [map_zpow, show ((zz, zz) : P) = (zz, 1) * (1, zz) by ext1 <;> simp, map_mul, h1, h2, mul_one,
      one_zpow]
  · intro heq
    obtain ⟨ρ, hρ, h1, h3⟩ := exists_deg25 F
    have hker : ∀ x ∈ Subgroup.zpowers ((zz, zz) : P), ρ x = 1 := by
      intro x hx
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
      rw [map_zpow, h1, one_zpow]
    have hmem : Th lift ρ ∈ BB lift (Subgroup.zpowers ((zz, zz) : P)) := ⟨ρ, hρ, hker, rfl⟩
    rw [← heq] at hmem
    obtain ⟨ρ', hρ', hk', hθ⟩ := hmem
    have h2 := (no_deg25 ρ' hρ' (tw ρ' hk')).1
    have y5 : ((zz, 1) : P) ^ 5 = 1 := by ext1 <;> simp [rz5]
    have hreg : Nat.Coprime (orderOf ((zz, 1) : P)) 11 :=
      Nat.Coprime.coprime_dvd_left (orderOf_dvd_of_pow_eq_one y5) (by norm_num)
    have h4 := congrFun hθ ⟨(zz, 1), hreg⟩
    simp only [Th] at h4
    rw [h3, theta_scalar, h2] at h4
    have h5 := theta_scalar lift 25 (1 : F)
    rw [one_smul] at h5
    rw [Units.val_one, h5, hlift.1] at h4
    have h6 : lift 3 = lift 1 := by
      rw [hlift.1]
      exact mul_left_cancel₀ (by norm_num : ((25 : ℕ) : E) ≠ 0) h4
    have h7 : (3 : F) ^ m = 1 := by
      have hr : Nat.Coprime (orderOf (representative (ConjClasses.mk (πG (zz, 1))))) 11 := by
        rw [orderOf_rep]; exact Nat.Coprime.coprime_dvd_left (orderOf_map_dvd πG _) hreg
      have h8 := hG ⟨_, hr⟩
      change orderOf (representative (ConjClasses.mk (πG (zz, 1)))) ∣ m at h8
      rw [orderOf_rep, orderOf_dvd_iff_pow_eq_one, ← map_pow, ← MonoidHom.mem_ker, hkG] at h8
      have h9 := hker _ h8
      have hact := act_pow ρ (zz, 1) (3 : F) (fun _ => 1)
        (by
          rw [h3]
          first
            | rw [Matrix.smul_mulVec, Matrix.one_mulVec]
            | (ext i; simp [Matrix.smul_mulVec])) m
      rw [h9, Units.val_one, Matrix.one_mulVec] at hact
      have := congrFun hact 0
      simpa using this.symm
    have h10 := (hlift.2 3 1 h7 (one_pow m)).2.2 h6
    have h12 := pow3_inj (F := F) 1 0 (by simpa using h10)
    exact absurd h12 (by decide)

theorem brauer_diff {F E : Type*} [Field F] [Field E] [IsAlgClosed F] [CharP F 11] [CharZero E]
    (e : E →+* ℂ) (lift : F → E) (m : ℕ) (hm : 0 < m) (hcop : Nat.Coprime m 11)
    (hlift : rootsCompatible lift m)
    {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (πG : P →* G) (hπG : Function.Surjective πG) (hkG : πG.ker = Subgroup.zpowers (zz, zz))
    (πH : P →* H) (hπH : Function.Surjective πH) (hkH : πH.ker = Subgroup.zpowers (zz, zz ^ 2))
    (hG : ∀ c : RegularClass 11 G, orderOf (representative c.val) ∣ m)
    (hH : ∀ c : RegularClass 11 H, orderOf (representative c.val) ∣ m) :
    ¬ sameTable (brauerRows lift 11 G) (brauerRows lift 11 H) := by
  rintro ⟨row, col, h⟩
  have pG : ((zz, zz) : P) ^ 5 = 1 := by ext1 <;> simp [rz5]
  have pH : ((zz, zz ^ 2) : P) ^ 5 = 1 := by
    ext1
    · simp [rz5]
    · show (zz ^ 2) ^ 5 = 1
      rw [← pow_mul, mul_comm, pow_mul, rz5, one_pow]
  obtain ⟨fG, sG, iG⟩ := pullback lift hlift.1 πG hπG (by rw [hkG]; exact zpow5 _ pG)
  obtain ⟨fH, sH, iH⟩ := pullback lift hlift.1 πH hπH (by rw [hkH]; exact zpow5 _ pH)
  have hmatch := DD_match lift e m hm hlift hG hH row col h
  have c1 : (BB lift πG.ker).ncard = (DD lift G).ncard := by
    rw [← iG]; exact Set.ncard_image_of_injective _ sG.injective_comp_right
  have c2 : (BB lift πH.ker).ncard = (DD lift H).ncard := by
    rw [← iH]; exact Set.ncard_image_of_injective _ sH.injective_comp_right
  have c3 : (DD lift G).ncard = (DD lift H).ncard := by
    rw [← hmatch]; exact Set.ncard_image_of_injective _ col.surjective.injective_comp_right
  have fin : (BB lift πG.ker).Finite := by
    rw [← iG]; exact (DD_finite lift m hm hlift.1 hG).image _
  have hlt := Set.ncard_lt_ncard (hkG ▸ hkH ▸ BB_strict lift m hlift πG hkG hG :
    BB lift πH.ker ⊂ BB lift πG.ker) fin
  omega

end H3

theorem normal_of_central (x : P) (hx : ∀ g : P, x * g = g * x) : (Subgroup.zpowers x).Normal := by
  constructor
  rintro n hn g
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hn
  have h : Commute g (x ^ k) := (show Commute g x from (hx g).symm).zpow_right k
  rw [h.eq, mul_inv_cancel_right]
  exact hn

theorem to_complex {K : Type*} [Field K] (ι : K →+* Om) : Nonempty (AlgebraicClosure K →+* ℂ) := by
  haveI := H2.om_alg
  let e0 : K →+* ℂ := ((IsAlgClosed.lift : Om →ₐ[ℚ] ℂ) : Om →+* ℂ).comp ι
  letI := e0.toAlgebra
  exact ⟨((IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ) : AlgebraicClosure K →+* ℂ)⟩

theorem order_dvd {G : Type*} [Group G] [Finite G] (N : ℕ) (hN : Nat.card G ∣ N) (hN0 : N ≠ 0) (g : G)
    (hg : Nat.Coprime (orderOf g) 11) : orderOf g ∣ N / 11 ^ N.factorization 11 := by
  have h1 : orderOf g ∣ N := (orderOf_dvd_natCard g).trans hN
  have h2 : orderOf g ∣ 11 ^ N.factorization 11 * (N / 11 ^ N.factorization 11) := by
    rwa [Nat.ordProj_mul_ordCompl_eq_self]
  exact (Nat.Coprime.pow_right _ hg).dvd_of_dvd_mul_left h2

end MO

open MO MO.H1 MO.H2 MO.H3 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_372758.main) := by
  intro hmain
  have n1 : (Subgroup.zpowers ((zz, zz) : P)).Normal := normal_of_central _ (fun g => by
    ext1 <;> simp [zz_comm])
  have n2 : (Subgroup.zpowers ((zz, zz ^ 2) : P)).Normal := normal_of_central _ (fun g => by
    ext1
    · simp [zz_comm]
    · exact ((show Commute zz g.2 from zz_comm g.2).pow_left 2).eq)
  let G := ULift (P ⧸ Subgroup.zpowers ((zz, zz) : P))
  let H := ULift (P ⧸ Subgroup.zpowers ((zz, zz ^ 2) : P))
  let πG : P →* G := (MulEquiv.ulift.symm.toMonoidHom).comp (QuotientGroup.mk' _)
  let πH : P →* H := (MulEquiv.ulift.symm.toMonoidHom).comp (QuotientGroup.mk' _)
  have hπG : Function.Surjective πG := MulEquiv.ulift.symm.surjective.comp (QuotientGroup.mk'_surjective _)
  have hπH : Function.Surjective πH := MulEquiv.ulift.symm.surjective.comp (QuotientGroup.mk'_surjective _)
  have hkG : πG.ker = Subgroup.zpowers (zz, zz) := by
    ext x
    rw [← QuotientGroup.eq_one_iff (N := Subgroup.zpowers ((zz, zz) : P)) x, MonoidHom.mem_ker]
    exact ⟨fun h => congrArg ULift.down h, fun h => congrArg ULift.up h⟩
  have hkH : πH.ker = Subgroup.zpowers (zz, zz ^ 2) := by
    ext x
    rw [← QuotientGroup.eq_one_iff (N := Subgroup.zpowers ((zz, zz ^ 2) : P)) x, MonoidHom.mem_ker]
    exact ⟨fun h => congrArg ULift.down h, fun h => congrArg ULift.up h⟩
  haveI : Finite G := Finite.of_surjective _ hπG
  haveI : Finite H := Finite.of_surjective _ hπH
  obtain ⟨A, K, iA1, iA2, iA3, iK1, iK2, iAK, iF, iC, iP, ι, bG, bH, dG, dH⟩ := splitting G H 11 (by norm_num)
  let N := Nat.card G * Nat.card H
  have hN0 : N ≠ 0 := Nat.mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'
  let m := N / 11 ^ N.factorization 11
  have hm : 0 < m := Nat.ordCompl_pos 11 hN0
  have hcop : Nat.Coprime m 11 := (Nat.coprime_ordCompl (by norm_num) hN0).symm
  haveI : CharP (AlgebraicClosure (IsLocalRing.ResidueField A)) 11 :=
    charP_of_injective_algebraMap (algebraMap (IsLocalRing.ResidueField A) _).injective 11
  haveI : CharZero (AlgebraicClosure K) :=
    charZero_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective
  obtain ⟨lift, hlift⟩ := exists_lift (F := AlgebraicClosure (IsLocalRing.ResidueField A))
    (E := AlgebraicClosure K) 11 m hm hcop
  have hG : ∀ c : RegularClass 11 G, orderOf (representative c.val) ∣ m := fun c =>
    order_dvd N (Dvd.intro _ rfl) hN0 _ c.2
  have hH : ∀ c : RegularClass 11 H, orderOf (representative c.val) ∣ m := fun c =>
    order_dvd N (Dvd.intro_left _ rfl) hN0 _ c.2
  obtain ⟨col, hcol⟩ := ordinary_same πG hπG hkG πH hπH hkH
  have key : ∀ χ : ConjClasses H → K, χ ∈ ordinaryRows K H ↔ χ ∘ col ∈ ordinaryRows K G := fun χ => by
    rw [dH, hcol, dG]; rfl
  have hsame : sameTable (ordinaryRows K G) (ordinaryRows K H) := by
    refine ⟨⟨fun r => ⟨r.val ∘ col.symm, (key _).2 (by
        have : (r.val ∘ col.symm) ∘ col = r.val := by ext; simp
        rw [this]; exact r.2)⟩, fun r => ⟨r.val ∘ col, (key _).1 r.2⟩, ?_, ?_⟩, col, ?_⟩
    · intro r; apply Subtype.ext; ext; simp
    · intro r; apply Subtype.ext; ext; simp
    · intro r c; simp
  obtain ⟨e⟩ := to_complex ι
  exact brauer_diff e lift m hm hcop hlift πG hπG hkG πH hπH hkH hG hH
    (hmain A K G H 11 m (by norm_num) hm hcop lift hlift hG hH bG bH hsame)
