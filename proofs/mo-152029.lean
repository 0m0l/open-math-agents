import OMAStatements.S_mo_152029
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_152029.main := by
  intro p hp R _ _ _ _
  have hker_trunc : ∀ n : ℕ,
      RingHom.ker (WittVector.truncate (p := p) (R := R) n) =
        Ideal.span {(p ^ n : WittVector p R)} := by
    intro n
    ext x
    rw [WittVector.mem_ker_truncate, WittVector.mem_span_p_pow_iff_le_coeff_eq_zero]
  let eTrunc : ∀ n : ℕ,
      WittVector p R ⧸ Ideal.span {(p ^ n : WittVector p R)} ≃+* TruncatedWittVector p n R :=
    fun n => (Ideal.quotEquivOfEq (hker_trunc n).symm).trans
      (RingHom.quotientKerEquivOfSurjective (WittVector.truncate_surjective p n R))
  have hquot_p_trunc : ∀ n : ℕ, 1 ≤ n →
      Nonempty (TruncatedWittVector p n R ⧸
        Ideal.span {(p : TruncatedWittVector p n R)} ≃+* R) := by
    intro n hn
    let e := eTrunc n
    have hle : Ideal.span {(p ^ n : WittVector p R)} ≤ Ideal.span {(p : WittVector p R)} :=
      Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self _ (by omega))
    let π : TruncatedWittVector p n R →+* R :=
      (WittVector.quotientPEquiv.toRingHom.comp (Ideal.Quotient.factor hle)).comp e.symm.toRingHom
    have hπ_trunc : ∀ y : WittVector p R,
        π (WittVector.truncate n y) = WittVector.constantCoeff y := by
      intro y
      have he : e.symm (WittVector.truncate n y) = Ideal.Quotient.mk _ y := by
        apply e.injective
        rw [RingEquiv.apply_symm_apply]
        rfl
      simp only [π, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, he]
      rfl
    have hπ_surj : Function.Surjective π := fun r =>
      let ⟨y, hy⟩ := WittVector.constantCoeff_surjective p r
      ⟨WittVector.truncate n y, (hπ_trunc y).trans hy⟩
    have hker_π : RingHom.ker π = Ideal.span {(p : TruncatedWittVector p n R)} := by
      ext x
      obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p n R x
      rw [RingHom.mem_ker, hπ_trunc, ← RingHom.mem_ker, WittVector.ker_constantCoeff]
      constructor
      · intro hy
        rw [Ideal.mem_span_singleton] at hy ⊢
        rcases hy with ⟨u, rfl⟩
        exact ⟨WittVector.truncate n u, by simp⟩
      · intro hx
        rw [Ideal.mem_span_singleton] at hx
        rcases hx with ⟨v, hv⟩
        obtain ⟨u, rfl⟩ := WittVector.truncate_surjective p n R v
        have hsub : y - (p : WittVector p R) * u ∈
            RingHom.ker (WittVector.truncate (p := p) (R := R) n) := by
          rw [RingHom.mem_ker, map_sub, map_mul, map_natCast, hv, sub_self]
        rw [hker_trunc n] at hsub
        have hp_mem : (p : WittVector p R) * u ∈ Ideal.span {(p : WittVector p R)} :=
          Ideal.mem_span_singleton.mpr ⟨u, rfl⟩
        have := (Ideal.span {(p : WittVector p R)}).add_mem (hle hsub) hp_mem
        simpa using this
    exact ⟨(Ideal.quotEquivOfEq hker_π.symm).trans (RingHom.quotientKerEquivOfSurjective hπ_surj)⟩
  have hdiv : ∀ (n m : ℕ), (m : WittVector p R) ∈ Ideal.span {(p ^ n : WittVector p R)} →
      p ^ n ∣ m := by
    intro n
    induction n with
    | zero => intro m _; simp
    | succ k ih =>
      intro m hm
      have h0 : (m : WittVector p R).coeff 0 = 0 :=
        (WittVector.mem_span_p_pow_iff_le_coeff_eq_zero _ _).mp hm 0 (Nat.succ_pos k)
      have h0R : (m : R) = 0 := by
        change WittVector.constantCoeff (m : WittVector p R) = 0 at h0
        simpa [map_natCast] using h0
      have hpm : p ∣ m := (CharP.cast_eq_zero_iff R p m).mp h0R
      rcases hpm with ⟨q, rfl⟩
      rw [Ideal.mem_span_singleton] at hm
      rcases hm with ⟨u, hu⟩
      have hmul : ((q : WittVector p R) - (p ^ k : WittVector p R) * u) *
          (p : WittVector p R) = 0 := by
        have hu' : (p : WittVector p R) * (q : WittVector p R) =
            (p : WittVector p R) * ((p ^ k : WittVector p R) * u) := by
          simpa [pow_succ', mul_assoc, Nat.cast_mul] using hu
        linear_combination hu'
      have hq : (q : WittVector p R) = (p ^ k : WittVector p R) * u :=
        sub_eq_zero.mp (WittVector.eq_zero_of_p_mul_eq_zero _ hmul)
      have hqk : (q : WittVector p R) ∈ Ideal.span {(p ^ k : WittVector p R)} :=
        Ideal.mem_span_singleton.mpr ⟨u, hq⟩
      rcases ih q hqk with ⟨r, rfl⟩
      exact ⟨r, by rw [pow_succ']; ring⟩
  have hchar : ∀ n : ℕ, CharP (TruncatedWittVector p n R) (p ^ n) := by
    intro n
    refine ⟨fun m => ?_⟩
    constructor
    · intro hm
      have hmem : (m : WittVector p R) ∈ RingHom.ker (WittVector.truncate (p := p) (R := R) n) := by
        rw [RingHom.mem_ker, map_natCast, hm]
      rw [hker_trunc n] at hmem
      exact hdiv n m hmem
    · rintro ⟨q, rfl⟩
      have : ((p ^ n * q : ℕ) : WittVector p R) ∈ Ideal.span {(p ^ n : WittVector p R)} := by
        rw [Ideal.mem_span_singleton]
        exact ⟨(q : WittVector p R), by push_cast; rfl⟩
      rw [← hker_trunc n, RingHom.mem_ker] at this
      simpa [map_natCast] using this
  have htor : ∀ n : ℕ, 1 ≤ n → ∀ x : TruncatedWittVector p n R,
      (p : TruncatedWittVector p n R) * x = 0 ↔
        x ∈ Ideal.span {(p ^ (n - 1) : TruncatedWittVector p n R)} := by
    intro n hn x
    obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p n R x
    have hpow : (p ^ n : WittVector p R) = (p : WittVector p R) * (p ^ (n - 1) : WittVector p R) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega]
      rw [pow_succ']
    constructor
    · intro hx
      have hmem : (p : WittVector p R) * y ∈
          RingHom.ker (WittVector.truncate (p := p) (R := R) n) := by
        rw [RingHom.mem_ker, map_mul, map_natCast, hx]
      rw [hker_trunc n, Ideal.mem_span_singleton] at hmem
      rcases hmem with ⟨u, hu⟩
      have hmul : (y - (p ^ (n - 1) : WittVector p R) * u) * (p : WittVector p R) = 0 := by
        linear_combination hu + u * hpow
      have hy : y = (p ^ (n - 1) : WittVector p R) * u :=
        sub_eq_zero.mp (WittVector.eq_zero_of_p_mul_eq_zero _ hmul)
      rw [Ideal.mem_span_singleton]
      exact ⟨WittVector.truncate n u, by
        rw [hy, map_mul, map_pow, map_natCast]⟩
    · intro hx
      rw [Ideal.mem_span_singleton] at hx
      rcases hx with ⟨v, hv⟩
      rw [hv, ← mul_assoc]
      have : (p : TruncatedWittVector p n R) * (p ^ (n - 1) : TruncatedWittVector p n R) = 0 := by
        have hp_eq : (p : TruncatedWittVector p n R) * (p ^ (n - 1) : TruncatedWittVector p n R) =
            ((p ^ n : ℕ) : TruncatedWittVector p n R) := by
          rw [show p ^ n = p * p ^ (n - 1) by
            conv_lhs => rw [show n = (n - 1) + 1 by omega]
            rw [pow_succ']]
          push_cast
          rfl
        rw [hp_eq]
        exact (CharP.cast_eq_zero_iff (TruncatedWittVector p n R) (p ^ n) (p ^ n)).mpr dvd_rfl
      rw [this, zero_mul]
  exact ⟨⟨WittVector.quotientPEquiv⟩, WittVector.eq_zero_of_p_mul_eq_zero, inferInstance,
    fun n => ⟨eTrunc n⟩, hquot_p_trunc, hchar, htor⟩
