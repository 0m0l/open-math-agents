import OMAStatements.S_mo_383902
import Mathlib

private lemma sup_pow_left_eq_top {R : Type} [CommRing R] (I J : Ideal R)
    (h : I ⊔ J = ⊤) (n : ℕ) : I ^ n ⊔ J = ⊤ := by
  induction n with
  | zero => simp [pow_zero]
  | succ m ih =>
    have h1 : (I ^ m ⊔ J) * (I ⊔ J) = ⊤ := by rw [ih, h, Ideal.mul_top]
    have hle : (I ^ m ⊔ J) * (I ⊔ J) ≤ I ^ (m + 1) ⊔ J := by
      refine Ideal.mul_le.mpr fun x hx y hy ↦ ?_
      rw [Submodule.mem_sup] at hx hy
      obtain ⟨x1, hx1, x2, hx2, rfl⟩ := hx
      obtain ⟨y1, hy1, y2, hy2, rfl⟩ := hy
      have hterm1 : x1 * y1 ∈ I ^ (m + 1) := by
        rw [pow_succ]; exact Ideal.mul_mem_mul hx1 hy1
      have hterm2 : x1 * y2 + x2 * y1 + x2 * y2 ∈ J :=
        J.add_mem (J.add_mem (J.mul_mem_left x1 hy2) (J.mul_mem_right y1 hx2))
          (J.mul_mem_left x2 hy2)
      have heq : (x1 + x2) * (y1 + y2) = x1 * y1 + (x1 * y2 + x2 * y1 + x2 * y2) := by ring
      rw [heq]
      exact Submodule.mem_sup.mpr ⟨_, hterm1, _, hterm2, rfl⟩
    exact top_unique (h1 ▸ hle)

theorem OMA.solution : type_of% @OMA.S_mo_383902.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. I ⊔ (f) = ⊤ => I^n ⊔ (f) = ⊤
    intro R _ I f h n
    exact sup_pow_left_eq_top I (Ideal.span {f}) h n
  · -- 2. f is a unit mod I^n
    intro R _ I f h n
    have hsup := sup_pow_left_eq_top I (Ideal.span {f}) h n
    have h1 : (1 : R) ∈ I ^ n ⊔ Ideal.span {f} := hsup ▸ Submodule.mem_top
    rw [Submodule.mem_sup] at h1
    obtain ⟨a, ha, b, hb, hab⟩ := h1
    rw [Ideal.mem_span_singleton] at hb
    obtain ⟨c, rfl⟩ := hb
    refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk (I ^ n) c, ?_⟩
    rw [← map_mul, ← map_one (Ideal.Quotient.mk (I ^ n)), Ideal.Quotient.eq]
    have : f * c - 1 = -a := by linear_combination hab
    rw [this]; exact (I ^ n).neg_mem ha
  · -- 3. CRT splitting for I^n and J
    intro R _ I J h n
    have hsup : I ^ n ⊔ J = ⊤ := sup_pow_left_eq_top I J h n
    have hinf : I ^ n ⊓ J = I ^ n * J := (Ideal.mul_eq_inf_of_coprime hsup).symm
    refine ⟨hsup, hinf, ?_, ?_⟩
    · -- Injectivity
      intro x y hxy
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
      have h1 : Ideal.Quotient.mk (I ^ n) r = Ideal.Quotient.mk (I ^ n) s :=
        congrArg Prod.fst hxy
      have h2 : Ideal.Quotient.mk J r = Ideal.Quotient.mk J s :=
        congrArg Prod.snd hxy
      rw [Ideal.Quotient.eq] at h1 h2 ⊢
      exact ⟨h1, h2⟩
    · -- Surjectivity
      rintro ⟨x, y⟩
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
      have h1 : (1 : R) ∈ I ^ n ⊔ J := hsup ▸ Submodule.mem_top
      rw [Submodule.mem_sup] at h1
      obtain ⟨u, hu, v, hv, huv⟩ := h1
      refine ⟨Ideal.Quotient.mk (I ^ n ⊓ J) (r * v + s * u), ?_⟩
      ext
      · change Ideal.Quotient.mk (I ^ n) (r * v + s * u) = Ideal.Quotient.mk (I ^ n) r
        rw [Ideal.Quotient.eq]
        have : r * v + s * u - r = (s - r) * u := by linear_combination r * huv
        rw [this]; exact (I ^ n).mul_mem_left (s - r) hu
      · change Ideal.Quotient.mk J (r * v + s * u) = Ideal.Quotient.mk J s
        rw [Ideal.Quotient.eq]
        have : r * v + s * u - s = (r - s) * v := by linear_combination s * huv
        rw [this]; exact J.mul_mem_left (r - s) hv
  · -- 4. Translation ring isomorphism R[X]/(X^n) ≃ R[X]/((X-a)^n)
    intro R _ a n
    let f : Polynomial R →+* Polynomial R := Polynomial.aeval (Polynomial.X - Polynomial.C a) |>.toRingHom
    let g : Polynomial R →+* Polynomial R := Polynomial.aeval (Polynomial.X + Polynomial.C a) |>.toRingHom
    have hfg : f.comp g = RingHom.id _ := by
      apply Polynomial.ringHom_ext'
      · ext r; simp [f, g]
      · simp [f, g]
    have hgf : g.comp f = RingHom.id _ := by
      apply Polynomial.ringHom_ext'
      · ext r; simp [f, g]
      · simp [f, g]
    have hf_map : Ideal.span {Polynomial.X ^ n} ≤
        Ideal.comap f (Ideal.span {(Polynomial.X - Polynomial.C a) ^ n}) := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      change f (Polynomial.X ^ n) ∈ Ideal.span {(Polynomial.X - Polynomial.C a) ^ n}
      rw [map_pow]
      have hx : f Polynomial.X = Polynomial.X - Polynomial.C a := by simp [f]
      rw [hx]; exact Ideal.subset_span (Set.mem_singleton _)
    have hg_map : Ideal.span {(Polynomial.X - Polynomial.C a) ^ n} ≤
        Ideal.comap g (Ideal.span {Polynomial.X ^ n}) := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      change g ((Polynomial.X - Polynomial.C a) ^ n) ∈ Ideal.span {Polynomial.X ^ n}
      rw [map_pow, map_sub]
      have hx : g Polynomial.X = Polynomial.X + Polynomial.C a := by simp [g]
      have hc : g (Polynomial.C a) = Polynomial.C a := by simp [g]
      rw [hx, hc, add_sub_cancel_right]
      exact Ideal.subset_span (Set.mem_singleton _)
    let φ := Ideal.quotientMap _ f hf_map
    let ψ := Ideal.quotientMap _ g hg_map
    have hψφ : ψ.comp φ = RingHom.id _ := by
      apply Ideal.Quotient.ringHom_ext
      apply Polynomial.ringHom_ext'
      · ext r
        change ψ (φ (Ideal.Quotient.mk _ (Polynomial.C r))) = Ideal.Quotient.mk _ (Polynomial.C r)
        simp [φ, ψ, f, g]
      · change ψ (φ (Ideal.Quotient.mk _ Polynomial.X)) = Ideal.Quotient.mk _ Polynomial.X
        simp [φ, ψ, f, g]
    have hφψ : φ.comp ψ = RingHom.id _ := by
      apply Ideal.Quotient.ringHom_ext
      apply Polynomial.ringHom_ext'
      · ext r
        change φ (ψ (Ideal.Quotient.mk _ (Polynomial.C r))) = Ideal.Quotient.mk _ (Polynomial.C r)
        simp [φ, ψ, f, g]
      · change φ (ψ (Ideal.Quotient.mk _ Polynomial.X)) = Ideal.Quotient.mk _ Polynomial.X
        simp [φ, ψ, f, g]
    refine ⟨{ toFun := φ
              invFun := ψ
              left_inv := fun x ↦ congrArg (fun h ↦ h x) hψφ
              right_inv := fun x ↦ congrArg (fun h ↦ h x) hφψ
              map_mul' := φ.map_mul
              map_add' := φ.map_add }⟩
