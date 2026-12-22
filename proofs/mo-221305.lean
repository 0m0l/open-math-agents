import OMAStatements.S_mo_221305
import Mathlib

namespace OMA.W3010.mo221305

open OMA.S_mo_221305
open scoped BigOperators

section

variable (p : ℕ) [Fact p.Prime]

/-- The unramified model: the group is the p-adic integers, written multiplicatively. -/
abbrev GG := Multiplicative ℤ_[p]

/-- The trivial action on the integers. -/
instance trivAct : DistribMulAction (GG p) ℤ where
  smul _ a := a
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

lemma smul_triv (g : GG p) (a : ℤ) : g • a = a := rfl

instance : ContinuousSMul (GG p) ℤ := ⟨by
  have : (fun q : GG p × ℤ => q.1 • q.2) = Prod.snd := funext fun q => rfl
  rw [this]
  exact continuous_snd⟩

instance : TotallyDisconnectedSpace (GG p) := inferInstanceAs (TotallyDisconnectedSpace ℤ_[p])

lemma fixed_mem (H : Subgroup (GG p)) (a : ℤ) : a ∈ fixed (A := ℤ) H := fun _ _ => rfl

lemma norm_triv (K H : Subgroup (GG p)) (h : H.relIndex K ≠ 0) (a : fixed (A := ℤ) H) :
    OMA.S_mo_221305.norm K H a = (H.relIndex K : ℤ) * (a : ℤ) := by
  have hfin : Finite (K ⧸ H.subgroupOf K) :=
    Subgroup.index_ne_zero_iff_finite.mp (by simpa [Subgroup.relIndex] using h)
  unfold OMA.S_mo_221305.norm
  rw [dif_pos hfin]
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, smul_triv, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  congr 1
  rw [Fintype.card_eq_nat_card]
  rfl

/-- The unit used to rescale the coordinate. -/
noncomputable def uu : ℤ_[p] := 1 + (p : ℤ_[p])

lemma uu_unit : IsUnit (uu p) := by
  rw [PadicInt.isUnit_iff, uu]
  have h1 : ‖(p : ℤ_[p])‖ < 1 := by
    rw [PadicInt.norm_p]
    apply inv_lt_one_of_one_lt₀
    exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact ne_of_gt h1),
    norm_one]
  exact max_eq_left h1.le

noncomputable def dd : GG p →* Multiplicative ℤ_[p] := MonoidHom.id _

noncomputable def dd' : GG p →* Multiplicative ℤ_[p] := AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft (uu p))

noncomputable def vv : fixed (A := ℤ) (⊤ : Subgroup (GG p)) →+ ℤ_[p] :=
  (Int.castAddHom ℤ_[p]).comp (fixed (A := ℤ) (⊤ : Subgroup (GG p))).subtype

noncomputable def vv' : fixed (A := ℤ) (⊤ : Subgroup (GG p)) →+ ℤ_[p] :=
  (AddMonoidHom.mulLeft (uu p)).comp (vv p)

lemma vv_apply (b : fixed (A := ℤ) (⊤ : Subgroup (GG p))) : vv p b = ((b : ℤ) : ℤ_[p]) := rfl

lemma vv'_apply (b : fixed (A := ℤ) (⊤ : Subgroup (GG p))) :
    vv' p b = uu p * ((b : ℤ) : ℤ_[p]) := rfl

lemma degree_dd (H : Subgroup (GG p)) : degree (dd p) H = H.index := by
  unfold degree dd
  rw [Subgroup.map_id]

lemma isProP : IsProP (G := GG p) p := by
  intro H hH _
  intro g
  obtain ⟨g0, rfl⟩ := QuotientGroup.mk_surjective g
  have hT : IsOpen (Multiplicative.ofAdd ⁻¹' (H : Set (GG p))) :=
    hH.preimage continuous_ofAdd
  have h0 : (0 : ℤ_[p]) ∈ Multiplicative.ofAdd ⁻¹' (H : Set (GG p)) := H.one_mem
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hT 0 h0
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε
  refine ⟨k, ?_⟩
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  have hmem : ((p : ℤ_[p]) ^ k * Multiplicative.toAdd g0) ∈ Metric.ball (0 : ℤ_[p]) ε := by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, PadicInt.norm_p_pow]
    calc (p : ℝ) ^ (-(k : ℤ)) * ‖Multiplicative.toAdd g0‖ ≤ (p : ℝ) ^ (-(k : ℤ)) * 1 := by
          apply mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _)
          positivity
      _ < ε := by rw [mul_one]; exact hk
  have e : g0 ^ (p ^ k) = Multiplicative.ofAdd ((p : ℤ_[p]) ^ k * Multiplicative.toAdd g0) := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul]
    push_cast
    ring
  rw [e]
  exact hball hmem

lemma classField : ClassFieldAxiom (G := GG p) (A := ℤ) := by
  intro K H _ _ _ hrel _ _
  have hn : ∀ a : fixed (A := ℤ) H, OMA.S_mo_221305.norm K H a = (H.relIndex K : ℤ) * (a : ℤ) :=
    norm_triv p K H hrel
  constructor
  · have : norms (A := ℤ) K H =
        (AddSubgroup.zmultiples (H.relIndex K : ℤ)).comap (fixed (A := ℤ) K).subtype := by
      ext b
      simp only [norms, AddSubgroup.mem_comap, AddMonoidHom.mem_range,
        AddSubgroup.coe_subtype, Int.mem_zmultiples_iff]
      constructor
      · rintro ⟨a, ha⟩
        rw [hn] at ha
        exact ⟨a, ha.symm⟩
      · rintro ⟨c, hc⟩
        refine ⟨⟨c, fixed_mem p H c⟩, ?_⟩
        rw [hn]
        exact hc.symm
    rw [this, AddSubgroup.index_comap_of_surjective, Int.index_zmultiples]
    · simp
    · intro a
      exact ⟨⟨a, fixed_mem p K a⟩, rfl⟩
  · have h1 : (OMA.S_mo_221305.norm (A := ℤ) K H).ker = ⊥ := by
      rw [eq_bot_iff]
      intro a ha
      rw [AddMonoidHom.mem_ker, hn] at ha
      rw [AddSubgroup.mem_bot]
      apply Subtype.ext
      rcases mul_eq_zero.mp ha with h | h
      · exact absurd (by exact_mod_cast h) hrel
      · exact h
    have h2 : differences (A := ℤ) K H = ⊥ := by
      unfold differences
      rw [AddSubgroup.closure_eq_bot_iff]
      rintro b ⟨g, -, a, rfl⟩
      simp [smul_triv]
    rw [h1, h2, AddSubgroup.map_bot]

lemma range_vv (x : ℤ_[p]) : x ∈ (vv p).range ↔ ∃ z : ℤ, (z : ℤ_[p]) = x := by
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨⟨z, fixed_mem p _ z⟩, rfl⟩

lemma henselian_vv : Henselian (dd p) (vv p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z
    exact (range_vv p _).mpr ⟨z, rfl⟩
  · intro n
    let ψ : (vv p).range →+ ZMod (p ^ n) :=
      (PadicInt.toZModPow n).toAddMonoidHom.comp (vv p).range.subtype
    have hψ : ∀ (z : ℤ) (hz : (z : ℤ_[p]) ∈ (vv p).range), ψ ⟨(z : ℤ_[p]), hz⟩ = (z : ZMod (p ^ n)) := by
      intro z hz
      simp [ψ]
    have hsurj : Function.Surjective ψ := by
      intro y
      obtain ⟨z, rfl⟩ := ZMod.intCast_surjective y
      exact ⟨⟨(z : ℤ_[p]), (range_vv p _).mpr ⟨z, rfl⟩⟩, hψ z _⟩
    have hker : ψ.ker = (multiple (p ^ n) : (vv p).range →+ (vv p).range).range := by
      ext ⟨x, hx⟩
      obtain ⟨z, rfl⟩ := (range_vv p x).mp hx
      rw [AddMonoidHom.mem_ker, hψ, ZMod.intCast_zmod_eq_zero_iff_dvd]
      constructor
      · rintro ⟨w, rfl⟩
        refine ⟨⟨(w : ℤ_[p]), (range_vv p _).mpr ⟨w, rfl⟩⟩, ?_⟩
        apply Subtype.ext
        simp [multiple, nsmul_eq_mul]
      · rintro ⟨⟨y, hy⟩, hxy⟩
        obtain ⟨w, rfl⟩ := (range_vv p y).mp hy
        have h' := congrArg Subtype.val hxy
        simp only [multiple, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddSubgroup.coe_nsmul,
          nsmul_eq_mul] at h'
        refine ⟨w, ?_⟩
        have : (((p ^ n : ℕ) : ℤ) * w : ℤ) = z := by exact_mod_cast h'
        rw [← this]
    refine ⟨(QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective ψ hsurj), ?_⟩
    intro z hz
    rw [AddEquiv.trans_apply]
    exact hψ z hz
  · intro H _ hH
    rw [degree_dd]
    have hrel : H.relIndex ⊤ ≠ 0 := by rwa [Subgroup.relIndex_top_right]
    ext x
    simp only [AddSubgroup.mem_map, norms, AddSubgroup.mem_comap, AddMonoidHom.mem_range,
      AddSubgroup.coe_subtype]
    constructor
    · rintro ⟨b, ⟨a, ha⟩, rfl⟩
      rw [norm_triv p _ _ hrel, Subgroup.relIndex_top_right] at ha
      refine ⟨((a : ℤ) : ℤ_[p]), (range_vv p _).mpr ⟨a, rfl⟩, ?_⟩
      simp [multiple, vv_apply, ← ha, nsmul_eq_mul]
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨z, rfl⟩ := (range_vv p y).mp hy
      refine ⟨⟨(H.index : ℤ) * z, fixed_mem p _ _⟩, ⟨⟨z, fixed_mem p _ z⟩, ?_⟩, ?_⟩
      · rw [norm_triv p _ _ hrel, Subgroup.relIndex_top_right]
      · simp [multiple, vv_apply, nsmul_eq_mul]

lemma normResidue : IsNormResidue (dd p) (dd' p) (vv p) (vv' p) := by
  intro n H _ _ _ g _ hg a b _ hb
  rw [vv'_apply, ← vv_apply, hb]
  congr 1
  simp only [dd', dd, MonoidHom.id_apply] at hg ⊢
  rw [← hg]
  rfl

lemma not_henselian : ¬ Henselian (dd' p) (vv' p) := by
  rintro ⟨h1, -, -⟩
  obtain ⟨b, hb⟩ := h1 1
  rw [vv'_apply, uu] at hb
  have h2 : (((1 + (p : ℤ)) * (b : ℤ) : ℤ) : ℤ_[p]) = ((1 : ℤ) : ℤ_[p]) := by
    push_cast
    exact hb
  have h3 : (1 + (p : ℤ)) * (b : ℤ) = 1 := Int.cast_injective h2
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h3 with h | h <;> omega

lemma dd'_surj : Function.Surjective (dd' p) := by
  intro y
  obtain ⟨w, hw⟩ := uu_unit p
  refine ⟨Multiplicative.ofAdd (((w⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * Multiplicative.toAdd y), ?_⟩
  simp only [dd', AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd,
    AddMonoidHom.coe_mulLeft]
  rw [← mul_assoc, ← hw, Units.mul_inv, one_mul, ofAdd_toAdd]

lemma dd'_cont : Continuous (dd' p) := by
  have : (dd' p : GG p → Multiplicative ℤ_[p]) =
      Multiplicative.ofAdd ∘ (fun x : ℤ_[p] => uu p * x) ∘ Multiplicative.toAdd := rfl
  rw [this]
  exact continuous_ofAdd.comp ((continuous_const_mul _).comp continuous_toAdd)

end

theorem aux : ¬ (∀ (p : ℕ) [Fact p.Prime] (G A : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [DistribMulAction G A] [ContinuousSMul G A]
    (hp : IsProP (G := G) p) (hc : ClassFieldAxiom (G := G) (A := A))
    (d d' : G →* Multiplicative (PadicInt p)) (hd : Continuous d) (hd' : Continuous d')
    (hs : Function.Surjective d) (hs' : Function.Surjective d')
    (v v' : fixed (A := A) (⊤ : Subgroup G) →+ PadicInt p)
    (hv : Henselian d v) (hr : IsNormResidue d d' v v'),
    Henselian d' v') := by
  intro h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact not_henselian 2 (h 2 (GG 2) ℤ (isProP 2) (classField 2) (dd 2) (dd' 2) continuous_id
    (dd'_cont 2) (fun y => ⟨y, rfl⟩) (dd'_surj 2) (vv 2) (vv' 2) (henselian_vv 2)
    (normResidue 2))

end OMA.W3010.mo221305

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_221305.main) := OMA.W3010.mo221305.aux
