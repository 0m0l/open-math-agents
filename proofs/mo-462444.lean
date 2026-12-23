import OMAStatements.S_mo_462444
import Mathlib

private lemma even_finrank_of_alt_nondeg :
    ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V],
      Module.finrank (ZMod 2) V = n →
      ∀ (B : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2),
        (∀ x y, B x y = B y x) →
        (∀ x, (∀ y, B x y = 0) → x = 0) →
        (∀ x, B x x = 0) →
        Even n := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih V _ _ _ hdim B hsym hndeg halt
  by_cases hn0 : n = 0
  · subst hn0; exact ⟨0, rfl⟩
  · have hpos : 0 < Module.finrank (ZMod 2) V := by omega
    have : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
    obtain ⟨u, hu⟩ := exists_ne (0 : V)
    have hBu : ∃ v : V, B u v ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hu (hndeg u hall)
    obtain ⟨v, huv_ne⟩ := hBu
    have huv : B u v = 1 := by
      generalize hx : B u v = x at huv_ne
      fin_cases x
      · exact absurd rfl huv_ne
      · rfl
    have hvu : B v u = 1 := by rw [hsym, huv]
    have huu : B u u = 0 := halt u
    have hvv : B v v = 0 := halt v
    let P : Submodule (ZMod 2) V := Submodule.span (ZMod 2) ({u, v} : Set V)
    let W : Submodule (ZMod 2) V := LinearMap.ker (B u) ⊓ LinearMap.ker (B v)
    have hdisj : Disjoint P W := by
      rw [disjoint_iff]
      ext x
      simp only [Submodule.mem_inf, Submodule.mem_bot]
      constructor
      · rintro ⟨hxP, hxW⟩
        rw [Submodule.mem_span_pair] at hxP
        obtain ⟨a, b, rfl⟩ := hxP
        have h1 : B u (a • u + b • v) = 0 := hxW.1
        have h2 : B v (a • u + b • v) = 0 := hxW.2
        simp only [map_add, map_smul, smul_eq_mul, huu, huv, hvu, hvv, mul_zero, mul_one,
          zero_add, add_zero] at h1 h2
        rw [h1, h2, zero_smul, zero_smul, add_zero]
      · rintro rfl; exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
    have hsup : P ⊔ W = ⊤ := by
      rw [eq_top_iff]
      intro x _
      let p : V := B v x • u + B u x • v
      let w : V := x - p
      have hpP : p ∈ P := Submodule.mem_span_pair.mpr ⟨B v x, B u x, rfl⟩
      have hwW : w ∈ W := by
        constructor
        · change B u (x - (B v x • u + B u x • v)) = 0
          simp only [map_sub, map_add, map_smul, smul_eq_mul, huu, huv, mul_zero, mul_one, zero_add,
            sub_self]
        · change B v (x - (B v x • u + B u x • v)) = 0
          simp only [map_sub, map_add, map_smul, smul_eq_mul, hvu, hvv, mul_zero, mul_one, add_zero,
            sub_self]
      have hx_eq : x = p + w := by simp [w]
      rw [hx_eq]
      exact Submodule.add_mem_sup hpP hwW
    let fP : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] P := {
      toFun := fun ab => ⟨ab.1 • u + ab.2 • v, Submodule.mem_span_pair.mpr ⟨ab.1, ab.2, rfl⟩⟩
      map_add' := fun ab cd => by
        ext; change (ab.1 + cd.1) • u + (ab.2 + cd.2) • v =
          (ab.1 • u + ab.2 • v) + (cd.1 • u + cd.2 • v)
        simp only [add_smul]; abel
      map_smul' := fun r ab => by
        ext; change (r * ab.1) • u + (r * ab.2) • v = r • (ab.1 • u + ab.2 • v)
        simp only [smul_add, mul_smul]
    }
    have hfP_inj : Function.Injective fP := by
      intro ab cd h
      have h0 : (ab.1 - cd.1) • u + (ab.2 - cd.2) • v = 0 := by
        have hv : ab.1 • u + ab.2 • v = cd.1 • u + cd.2 • v := congrArg Subtype.val h
        simp only [sub_smul]
        calc ab.1 • u - cd.1 • u + (ab.2 • v - cd.2 • v)
            = (ab.1 • u + ab.2 • v) - (cd.1 • u + cd.2 • v) := by abel
          _ = 0 := sub_eq_zero.mpr hv
      have h1 := congrArg (B u) h0
      have h2 := congrArg (B v) h0
      simp only [map_add, map_smul, map_zero, smul_eq_mul, huu, huv, hvu, hvv, mul_zero, mul_one,
        zero_add, add_zero] at h1 h2
      exact Prod.ext (sub_eq_zero.mp h2) (sub_eq_zero.mp h1)
    have hfP_surj : Function.Surjective fP := by
      rintro ⟨x, hx⟩
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
      exact ⟨(a, b), rfl⟩
    let eP : (ZMod 2 × ZMod 2) ≃ₗ[ZMod 2] P := LinearEquiv.ofBijective fP ⟨hfP_inj, hfP_surj⟩
    have hfinP : Module.finrank (ZMod 2) P = 2 := by
      rw [← eP.finrank_eq, Module.finrank_prod, Module.finrank_self]
    have hsum_dim : Module.finrank (ZMod 2) P + Module.finrank (ZMod 2) W = n := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq P W
      rw [hsup, hdisj.eq_bot, finrank_top, finrank_bot, add_zero, hdim] at h
      exact h.symm
    have hfinW_lt : Module.finrank (ZMod 2) W < n := by omega
    let BW : W →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2 := {
      toFun := fun x => (B x.1).comp W.subtype
      map_add' := fun x y => by ext z; simp
      map_smul' := fun r x => by ext z; simp
    }
    have hBW_sym : ∀ x y : W, BW x y = BW y x := fun x y => hsym x.1 y.1
    have hBW_alt : ∀ x : W, BW x x = 0 := fun x => halt x.1
    have hBW_ndeg : ∀ x : W, (∀ y : W, BW x y = 0) → x = 0 := by
      intro x hx
      ext
      refine hndeg x.1 fun y => ?_
      let p : V := B v y • u + B u y • v
      let w : V := y - p
      have hwW : w ∈ W := by
        constructor
        · change B u (y - (B v y • u + B u y • v)) = 0
          simp only [map_sub, map_add, map_smul, smul_eq_mul, huu, huv, mul_zero, mul_one, zero_add,
            sub_self]
        · change B v (y - (B v y • u + B u y • v)) = 0
          simp only [map_sub, map_add, map_smul, smul_eq_mul, hvu, hvv, mul_zero, mul_one, add_zero,
            sub_self]
      have hy_eq : y = p + w := by simp [w]
      rw [hy_eq, map_add]
      have hxp : B x.1 p = 0 := by
        simp only [p, map_add, map_smul, smul_eq_mul]
        have hxu : B x.1 u = 0 := by rw [hsym]; exact x.2.1
        have hxv : B x.1 v = 0 := by rw [hsym]; exact x.2.2
        rw [hxu, hxv, mul_zero, mul_zero, add_zero]
      have hxw : B x.1 w = 0 := hx ⟨w, hwW⟩
      rw [hxp, hxw, add_zero]
    have hWeven : Even (Module.finrank (ZMod 2) W) :=
      ih _ hfinW_lt W rfl BW hBW_sym hBW_ndeg hBW_alt
    rcases hWeven with ⟨m, hm⟩
    refine ⟨m + 1, ?_⟩
    omega

theorem OMA.solution : type_of% @OMA.S_mo_462444.main := by
  intro k H _ _ _ B v_k hpd hsym hndeg hwu hv0
  have halt : ∀ x, B x x = 0 := by
    intro x
    rw [hwu x, hv0, map_zero, LinearMap.zero_apply]
  have hmid : Even (Module.finrank (ZMod 2) (H ⟨k, by omega⟩)) :=
    even_finrank_of_alt_nondeg _ _ rfl B hsym hndeg halt
  refine ⟨hmid, ?_⟩
  let f : Fin (2 * k + 1) → ℤ := fun i => (-1 : ℤ) ^ i.val * (Module.finrank (ZMod 2) (H i) : ℤ)
  have hpair : ∀ i : Fin (2 * k + 1), f ⟨2 * k - i.val, by omega⟩ = f i := by
    intro i
    dsimp only [f]
    have hdim := (hpd i).symm
    have hpow : (-1 : ℤ) ^ (2 * k - i.val) = (-1 : ℤ) ^ i.val := by
      have hi : i.val ≤ 2 * k := by omega
      have hsum : (2 * k - i.val) + i.val = 2 * k := by omega
      have h1 : (-1 : ℤ) ^ (2 * k - i.val) * (-1 : ℤ) ^ i.val = 1 := by
        rw [← pow_add, hsum, pow_mul]; norm_num
      have h2 : (-1 : ℤ) ^ i.val * (-1 : ℤ) ^ i.val = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc (-1 : ℤ) ^ (2 * k - i.val)
          = (-1 : ℤ) ^ (2 * k - i.val) * ((-1 : ℤ) ^ i.val * (-1 : ℤ) ^ i.val) := by rw [h2, mul_one]
        _ = ((-1 : ℤ) ^ (2 * k - i.val) * (-1 : ℤ) ^ i.val) * (-1 : ℤ) ^ i.val := by ring
        _ = (-1 : ℤ) ^ i.val := by rw [h1, one_mul]
    rw [hpow, hdim]
  let S_lo : Finset (Fin (2 * k + 1)) := Finset.univ.filter fun i => i.val < k
  let S_hi : Finset (Fin (2 * k + 1)) := Finset.univ.filter fun i => k < i.val
  let S_mid : Finset (Fin (2 * k + 1)) := {⟨k, by omega⟩}
  have hsplit : ∑ i : Fin (2 * k + 1), f i =
      f ⟨k, by omega⟩ + ∑ i ∈ S_lo, f i + ∑ i ∈ S_hi, f i := by
    have hunion : (Finset.univ : Finset (Fin (2 * k + 1))) = S_mid ∪ S_lo ∪ S_hi := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
        S_mid, S_lo, S_hi, true_and, true_iff]
      by_cases h1 : i.val < k
      · exact Or.inl (Or.inr h1)
      · by_cases h2 : k < i.val
        · exact Or.inr h2
        · exact Or.inl (Or.inl (Fin.ext (by change i.val = k; omega)))
    have hd1 : Disjoint S_mid S_lo := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [S_mid, Finset.mem_singleton] at hi1
      simp only [S_lo, Finset.mem_filter, Finset.mem_univ, true_and] at hi2
      rw [hi1] at hi2; dsimp at hi2; omega
    have hd2 : Disjoint (S_mid ∪ S_lo) S_hi := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_union, S_mid, Finset.mem_singleton, S_lo, Finset.mem_filter,
        Finset.mem_univ, true_and] at hi1
      simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and] at hi2
      rcases hi1 with hi1 | h1
      · rw [hi1] at hi2; dsimp at hi2; omega
      · omega
    rw [hunion, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
  have hhi_eq_lo : ∑ i ∈ S_hi, f i = ∑ i ∈ S_lo, f i := by
    refine Finset.sum_bij (fun i _ => ⟨2 * k - i.val, by omega⟩) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [S_lo, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro i₁ hi₁ i₂ hi₂ heq
      have h := congrArg Fin.val heq
      dsimp at h
      exact Fin.ext (by omega)
    · intro j hj
      simp only [S_lo, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨2 * k - j.val, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
      simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro i _
      exact (hpair i).symm
  rw [hsplit, hhi_eq_lo]
  rcases hmid with ⟨m, hm⟩
  refine ⟨(-1 : ℤ) ^ k * m + ∑ i ∈ S_lo, f i, ?_⟩
  dsimp only [f]
  rw [hm]
  push_cast
  ring
