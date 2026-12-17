import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1_H2_R1
import Mathlib

/-!
# 2-Descent Elementary-Divisors Rank-Parity Identity

Proves `OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1_H2_R1.H2`:
for any finitely generated abelian group `A` and any abelian group `B` with finite 2-torsion,
letting `U = 2A + A[2^∞]` and `V = B[2] ∩ ⋂_n 2^n B`,
`Nat.log 2 (Nat.card (A ⧸ U) * Nat.card V) = Module.finrank ℤ A + Nat.log 2 (Nat.card V)`.
-/

namespace TwoDescentParity

/-- Every torsion element of an abelian group `A` lies in `2A + A[2^∞]`. -/
lemma mem_U_of_mem_torsion {A : Type*} [AddCommGroup A]
    (x : A) (hx : x ∈ Submodule.torsion ℤ A) :
    x ∈ (nsmulAddMonoidHom (α := A) 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := A) (2 ^ n)).ker := by
  let U := (nsmulAddMonoidHom (α := A) 2).range ⊔
    ⨆ n : ℕ, (nsmulAddMonoidHom (α := A) (2 ^ n)).ker
  rw [Submodule.mem_torsion_iff] at hx
  obtain ⟨⟨k, hk0⟩, hkx⟩ := hx
  have hkx' : k • x = 0 := hkx
  have hk_ne : k ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hk0
  set m : ℕ := k.natAbs
  have hm_pos : 0 < m := Int.natAbs_pos.mpr hk_ne
  have hmx : m • x = 0 := by
    have h1 : (m : ℤ) • x = 0 := by
      rcases Int.natAbs_eq k with h | h
      · rw [← h]; exact hkx'
      · have : (m : ℤ) = -k := by omega
        rw [this, neg_smul, hkx', neg_zero]
    rwa [natCast_zsmul] at h1
  set e : ℕ := m.factorization 2
  set b : ℕ := m / 2 ^ e
  have hfac : 2 ^ e * b = m := Nat.mul_div_cancel' (Nat.ordProj_dvd m 2)
  have hb_odd : Odd b := by
    rw [Nat.odd_iff]
    by_contra h2
    have h2' : 2 ∣ b := Nat.dvd_of_mod_eq_zero (by omega)
    have hdiv : 2 ^ (e + 1) ∣ m := by
      rw [pow_succ, ← hfac]
      exact mul_dvd_mul_left (2 ^ e) h2'
    have hle : e + 1 ≤ m.factorization 2 :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hm_pos.ne').mp hdiv
    omega
  have hbx_ker : b • x ∈ (nsmulAddMonoidHom (α := A) (2 ^ e)).ker := by
    change (2 ^ e) • (b • x) = 0
    rw [← mul_nsmul', hfac, hmx]
  have hbx_U : b • x ∈ U :=
    AddSubgroup.mem_sup_right (AddSubgroup.mem_iSup_of_mem e hbx_ker)
  obtain ⟨q, hq⟩ := hb_odd
  have h2qx_U : (2 : ℕ) • (q • x) ∈ U :=
    AddSubgroup.mem_sup_left ⟨q • x, rfl⟩
  have hx_eq : x = b • x - (2 : ℕ) • (q • x) := by
    rw [hq, add_nsmul, one_nsmul, mul_nsmul']
    abel
  rw [hx_eq]
  exact U.sub_mem hbx_U h2qx_U

/-- For any finitely generated abelian group `A`, `Nat.card (A ⧸ (2A + A[2^∞])) = 2 ^ finrank ℤ A`. -/
theorem card_quot_U_eq_two_pow_finrank (A : Type) [AddCommGroup A] [Module.Finite ℤ A] :
    let U := (nsmulAddMonoidHom (α := A) 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := A) (2 ^ n)).ker
    Nat.card (A ⧸ U) = 2 ^ Module.finrank ℤ A := by
  intro U
  let T : Submodule ℤ A := Submodule.torsion ℤ A
  let Q := A ⧸ T
  have hT_le_U : T.toAddSubgroup ≤ U := fun x hx ↦ mem_U_of_mem_torsion x hx
  let π : A →+ Q := T.mkQ.toAddMonoidHom
  let twoQ : AddSubgroup Q := (nsmulAddMonoidHom (α := Q) 2).range
  have hU_eq : U = twoQ.comap π := by
    apply le_antisymm
    · refine sup_le ?_ (iSup_le fun n x hx ↦ ?_)
      · rintro _ ⟨y, rfl⟩
        exact ⟨π y, by simp [π]⟩
      · have hxT : x ∈ T := by
          rw [Submodule.mem_torsion_iff]
          refine ⟨⟨(2 ^ n : ℕ), mem_nonZeroDivisors_iff_ne_zero.mpr (by positivity)⟩, ?_⟩
          change ((2 ^ n : ℕ) : ℤ) • x = 0
          rw [natCast_zsmul]
          exact hx
        have h0 : π x = 0 := (Submodule.Quotient.mk_eq_zero T).mpr hxT
        change π x ∈ twoQ
        rw [h0]
        exact twoQ.zero_mem
    · rintro x ⟨q, hq⟩
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective T q
      have hdiff : x - (2 : ℕ) • y ∈ T := by
        rw [← Submodule.Quotient.mk_eq_zero T]
        change π (x - (2 : ℕ) • y) = 0
        rw [map_sub, map_nsmul]
        change π x - (nsmulAddMonoidHom (α := Q) 2) (T.mkQ y) = 0
        rw [hq, sub_self]
      have h1 : x - (2 : ℕ) • y ∈ U := hT_le_U hdiff
      have h2 : (2 : ℕ) • y ∈ U := AddSubgroup.mem_sup_left ⟨y, rfl⟩
      have hx : x = (x - (2 : ℕ) • y) + (2 : ℕ) • y := by abel
      rw [hx]
      exact U.add_mem h1 h2
  -- `Q = A ⧸ T` is finitely generated and torsion-free over `ℤ`, hence free of rank `finrank ℤ A`
  have : Module.Finite ℤ Q := Module.Finite.quotient ℤ T
  have : Module.Free ℤ Q := Module.free_of_finite_type_torsion_free'
  have hrank_T : Module.rank ℤ T = 0 := by
    rw [Module.rank_def]
    refine le_antisymm (ciSup_le fun ⟨s, hs⟩ ↦ ?_) (zero_le)
    have hs_empty : s = ∅ := by
      ext ⟨x, hx⟩
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hmem
      have hs' : LinearIndependent ℤ (fun y : s ↦ y.1) := hs
      rw [Submodule.mem_torsion_iff] at hx
      obtain ⟨⟨k, hk0⟩, hkx⟩ := hx
      have hk_ne : k ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hk0
      have h0 : k • (⟨x, hx⟩ : T) = 0 := Subtype.ext hkx
      have hlin := (linearIndependent_iff'.mp hs') {⟨⟨x, hx⟩, hmem⟩} (fun _ ↦ k)
        (by simpa using h0) ⟨⟨x, hx⟩, hmem⟩ (Finset.mem_singleton_self _)
      exact hk_ne hlin
    simp [hs_empty]
  have hrank_Q : Module.rank ℤ Q = Module.rank ℤ A := by
    have h := Submodule.rank_quotient_add_rank T
    rw [hrank_T, add_zero] at h
    exact h
  have hfinrank_Q : Module.finrank ℤ Q = Module.finrank ℤ A := by
    simp [Module.finrank, hrank_Q]
  let b := Module.Free.chooseBasis ℤ Q
  have hcard_idx : Fintype.card (Module.Free.ChooseBasisIndex ℤ Q) = Module.finrank ℤ A := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, hfinrank_Q]
  let idxEquiv : Module.Free.ChooseBasisIndex ℤ Q ≃ Fin (Module.finrank ℤ A) :=
    Fintype.equivFinOfCardEq hcard_idx
  let eQ : Q ≃ₗ[ℤ] (Fin (Module.finrank ℤ A) → ℤ) :=
    b.equivFun.trans (LinearEquiv.funCongrLeft ℤ ℤ idxEquiv.symm)
  let φ : Q →+ (Fin (Module.finrank ℤ A) → ZMod 2) :=
    { toFun := fun q i ↦ (eQ q i : ZMod 2)
      map_zero' := by ext i; simp
      map_add' := fun q₁ q₂ ↦ by ext i; simp }
  have hφ_surj : Function.Surjective φ := by
    intro f
    refine ⟨eQ.symm (fun i ↦ ((f i).val : ℤ)), ?_⟩
    ext i
    simp [φ]
  have hφ_ker : φ.ker = twoQ := by
    ext q
    simp only [AddMonoidHom.mem_ker, twoQ, AddMonoidHom.mem_range, nsmulAddMonoidHom_apply]
    constructor
    · intro hq
      have hdiv : ∀ i, (2 : ℤ) ∣ eQ q i := fun i ↦ by
        have hi : (eQ q i : ZMod 2) = 0 := congr_fun hq i
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd (eQ q i) 2).mp hi
      refine ⟨eQ.symm (fun i ↦ eQ q i / 2), ?_⟩
      apply eQ.injective
      ext i
      rw [map_nsmul, LinearEquiv.apply_symm_apply]
      simpa [nsmul_eq_mul] using Int.mul_ediv_cancel' (hdiv i)
    · rintro ⟨q', rfl⟩
      ext i
      simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_nsmul, Pi.smul_apply, nsmul_eq_mul,
        Pi.zero_apply]
      change (2 : ZMod 2) * (eQ q' i : ZMod 2) = 0
      rw [show (2 : ZMod 2) = 0 by decide, zero_mul]
  let ψ : A →+ (Fin (Module.finrank ℤ A) → ZMod 2) := φ.comp π
  have hψ_surj : Function.Surjective ψ := hφ_surj.comp (Submodule.mkQ_surjective T)
  have hψ_ker : ψ.ker = U := by
    rw [hU_eq, ← hφ_ker]
    rfl
  let e : (A ⧸ U) ≃+ (Fin (Module.finrank ℤ A) → ZMod 2) :=
    (QuotientAddGroup.quotientAddEquivOfEq hψ_ker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ_surj)
  have hcard : Nat.card (A ⧸ U) = Nat.card (Fin (Module.finrank ℤ A) → ZMod 2) :=
    Nat.card_congr e.toEquiv
  rw [hcard, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]

/-- `Nat.log 2 (2 ^ r * m) = r + Nat.log 2 m` for any positive `m`. -/
lemma nat_log_two_mul_pow (r m : ℕ) (hm : 0 < m) :
    Nat.log 2 (2 ^ r * m) = r + Nat.log 2 m := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, mul_right_comm, Nat.log_mul_base (by decide) (by positivity), ih]
    omega

end TwoDescentParity


theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1_H2_R1.H2 := by
  intro A B _ _ _ hfin
  dsimp only
  set U := (nsmulAddMonoidHom (α := A) 2).range ⊔
    ⨆ n : ℕ, (nsmulAddMonoidHom (α := A) (2 ^ n)).ker
  set V := (nsmulAddMonoidHom (α := B) 2).ker ⊓
    ⨅ n : ℕ, (nsmulAddMonoidHom (α := B) (2 ^ n)).range
  have hfinV : Finite V := by
    refine Finite.of_injective (fun x : V ↦ (⟨x.1, x.2.1⟩ : {x : B // (2 : ℕ) • x = 0})) ?_
    intro x y hxy
    exact Subtype.ext (by simpa using congrArg Subtype.val hxy)
  have hV_pos : 0 < Nat.card V := Nat.card_pos
  have hU_card : Nat.card (A ⧸ U) = 2 ^ Module.finrank ℤ A :=
    TwoDescentParity.card_quot_U_eq_two_pow_finrank A
  rw [hU_card]
  exact TwoDescentParity.nat_log_two_mul_pow (Module.finrank ℤ A) (Nat.card V) hV_pos
