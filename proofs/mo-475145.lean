import OMAStatements.S_mo_475145
import Mathlib

open OMA.S_mo_475145

namespace OMA475145

lemma part1 (E Q RR : Type u) [AddCommGroup E] [AddCommGroup Q] [AddCommGroup RR]
    (ι : E →+ Q) (s : Q →+ E) (hsec : ι.comp s = AddMonoidHom.id Q) :
    Function.Surjective ι ∧
    Nonempty (E ≃+ (ι.ker) × Q) ∧
    (Nonempty (ι.ker ≃+ RR) → Nonempty (Q ≃+ RR) → Nonempty (E ≃+ RR × RR)) := by
  have hιs : ∀ q : Q, ι (s q) = q := fun q => congrArg (fun f : Q →+ Q => f q) hsec
  have hsurj : Function.Surjective ι := fun q => ⟨s q, hιs q⟩
  let e : E ≃+ ι.ker × Q :=
    { toFun := fun x => (⟨x - s (ι x), by
          change ι (x - s (ι x)) = 0
          rw [map_sub, hιs, sub_self]⟩, ι x)
      invFun := fun p => p.1.1 + s p.2
      left_inv := fun x => by dsimp only; exact sub_add_cancel x (s (ι x))
      right_inv := fun ⟨⟨k, hk⟩, q⟩ => by
        have hkq : ι (k + s q) = q := by
          rw [map_add, show ι k = 0 from hk, zero_add, hιs]
        apply Prod.ext
        · apply Subtype.ext; dsimp only; rw [hkq]; abel
        · exact hkq
      map_add' := fun x y => by
        apply Prod.ext
        · apply Subtype.ext; change (x + y) - s (ι (x + y)) = (x - s (ι x)) + (y - s (ι y))
          rw [map_add, map_add]; abel
        · exact map_add ι x y }
  refine ⟨hsurj, ⟨e⟩, ?_⟩
  rintro ⟨e1⟩ ⟨e2⟩
  exact ⟨e.trans (AddEquiv.prodCongr e1 e2)⟩

lemma part2 (G V : Type u) [Group G] [AddCommGroup V] [Module ℂ V]
    [DistribMulAction G V] [SMulCommClass G ℂ V]
    (J : V →+ V)
    (hconj : ∀ (z : ℂ) (v : V), J (z • v) = (starRingEnd ℂ z) • J v)
    (hinvol : ∀ v : V, J (J v) = v)
    (hequiv : ∀ (g : G) (v : V), J (g • v) = g • J v) :
    ∃ e : V ≃ₗ[ℝ] realSubmod J hconj × realSubmod J hconj,
      (∀ x y : realSubmod J hconj, e.symm (x, y) = x.1 + Complex.I • y.1) ∧
      (∀ (g : G) (v : V), (e (g • v)).1.1 = g • (e v).1.1 ∧ (e (g • v)).2.1 = g • (e v).2.1) := by
  let Vreal := realSubmod J hconj
  have hre_mem : ∀ v : V, ((1 / 2 : ℝ) : ℂ) • (v + J v) ∈ Vreal := fun v => by
    change J (((1 / 2 : ℝ) : ℂ) • (v + J v)) = ((1 / 2 : ℝ) : ℂ) • (v + J v)
    rw [hconj, Complex.conj_ofReal, map_add, hinvol, add_comm]
  have him_mem : ∀ v : V, ((-Complex.I / 2) • (v - J v)) ∈ Vreal := fun v => by
    change J ((-Complex.I / 2) • (v - J v)) = (-Complex.I / 2) • (v - J v)
    rw [hconj, map_sub, hinvol]
    have hcz : starRingEnd ℂ (-Complex.I / 2) = Complex.I / 2 := by
      rw [map_div₀, map_neg, Complex.conj_I, neg_neg, map_ofNat]
    rw [hcz]
    have : (Complex.I / 2) • (J v - v) = (-Complex.I / 2) • (v - J v) := by
      rw [show J v - v = -(v - J v) by abel, smul_neg, ← neg_smul]; congr 1; ring
    exact this
  let toF : V →ₗ[ℝ] Vreal × Vreal :=
    { toFun := fun v =>
        (⟨((1 / 2 : ℝ) : ℂ) • (v + J v), hre_mem v⟩,
         ⟨(-Complex.I / 2) • (v - J v), him_mem v⟩)
      map_add' := fun u v => by
        apply Prod.ext <;> apply Subtype.ext <;>
          simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add]
        · rw [show (u + v) + (J u + J v) = (u + J u) + (v + J v) by abel, smul_add]
        · rw [show (u + v) - (J u + J v) = (u - J u) + (v - J v) by abel, smul_add]
      map_smul' := fun r v => by
        apply Prod.ext <;> apply Subtype.ext <;>
          simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower, RingHom.id_apply] <;>
          rw [show (r • v : V) = (r : ℂ) • v from rfl, hconj, Complex.conj_ofReal]
        · change ((1 / 2 : ℝ) : ℂ) • ((r : ℂ) • v + (r : ℂ) • J v) =
            (r : ℂ) • (((1 / 2 : ℝ) : ℂ) • (v + J v))
          rw [← smul_add, smul_comm]
        · change (-Complex.I / 2) • ((r : ℂ) • v - (r : ℂ) • J v) =
            (r : ℂ) • ((-Complex.I / 2) • (v - J v))
          rw [← smul_sub, smul_comm] }
  let invF : Vreal × Vreal →ₗ[ℝ] V :=
    { toFun := fun p => p.1.1 + Complex.I • p.2.1
      map_add' := fun p q => by
        change (p.1.1 + q.1.1) + Complex.I • (p.2.1 + q.2.1) = _
        rw [smul_add]; abel
      map_smul' := fun r p => by
        change (r : ℂ) • p.1.1 + Complex.I • ((r : ℂ) • p.2.1) =
          (r : ℂ) • (p.1.1 + Complex.I • p.2.1)
        rw [smul_add, smul_comm Complex.I (r : ℂ)] }
  let e : V ≃ₗ[ℝ] Vreal × Vreal :=
    LinearEquiv.ofLinearMap toF invF
      (by
        apply LinearMap.ext; intro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
        have hJx : J x = x := hx
        have hJy : J y = y := hy
        have hJsum : J (x + Complex.I • y) = x - Complex.I • y := by
          rw [map_add, hJx, hconj, hJy, Complex.conj_I, neg_smul]; abel
        apply Prod.ext <;> apply Subtype.ext <;>
          change _ = _ <;> dsimp only [LinearMap.comp_apply, LinearMap.id_apply, toF, invF,
            LinearMap.coe_mk, AddHom.coe_mk] <;> rw [hJsum]
        · rw [show (x + Complex.I • y) + (x - Complex.I • y) = (2 : ℂ) • x by
            rw [two_smul]; abel, smul_smul]
          norm_num
        · rw [show (x + Complex.I • y) - (x - Complex.I • y) = (2 * Complex.I) • y by
            rw [mul_smul, two_smul]; abel, smul_smul]
          have hc : (-Complex.I / 2) * (2 * Complex.I) = 1 := by
            ring_nf; rw [Complex.I_sq]; norm_num
          rw [hc, one_smul])
      (by
        apply LinearMap.ext; intro v
        change ((1 / 2 : ℝ) : ℂ) • (v + J v) + Complex.I • ((-Complex.I / 2) • (v - J v)) = v
        rw [smul_smul]
        have hc : Complex.I * (-Complex.I / 2) = (1 / 2 : ℂ) := by
          ring_nf; rw [Complex.I_sq]; norm_num
        rw [hc, show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num,
          smul_add, smul_sub, show (1 / 2 : ℂ) • v + (1 / 2 : ℂ) • J v +
            ((1 / 2 : ℂ) • v - (1 / 2 : ℂ) • J v) = ((1 / 2 : ℂ) + 1 / 2) • v by
            rw [add_smul]; abel]
        norm_num)
  refine ⟨e, fun x y => rfl, fun g v => ?_⟩
  constructor
  · change ((1 / 2 : ℝ) : ℂ) • (g • v + J (g • v)) = g • (((1 / 2 : ℝ) : ℂ) • (v + J v))
    rw [hequiv, ← smul_add, ← smul_comm g ((1 / 2 : ℝ) : ℂ)]
  · change (-Complex.I / 2) • (g • v - J (g • v)) = g • ((-Complex.I / 2) • (v - J v))
    rw [hequiv, ← smul_sub, ← smul_comm g (-Complex.I / 2)]

lemma part3 (n : ℕ) (hn : 1 ≤ n) :
    ¬ Nonempty (redHomSphere n 0 ≃ redHomS0 0) ∧
    ¬ Nonempty (redHomSphere n n ≃ redHomS0 n) := by
  constructor
  · rintro ⟨e⟩
    have h1 : redHomSphere n 0 = PUnit := by
      unfold redHomSphere; rw [if_pos (by omega)]
    have he' : PUnit ≃ ℤ := (Equiv.cast h1.symm).trans e
    have h01 := he'.symm.injective (Subsingleton.elim (he'.symm 0) (he'.symm 1))
    norm_num at h01
  · rintro ⟨e⟩
    have h1 : redHomSphere n n = ℤ := by
      unfold redHomSphere; rw [if_neg (by omega), Nat.sub_self]; rfl
    have h2 : redHomS0 n = PUnit := by
      cases n with | zero => omega | succ _ => rfl
    have he' : ℤ ≃ PUnit := (Equiv.cast h1.symm).trans (e.trans (Equiv.cast h2))
    have h01 := he'.injective (Subsingleton.elim (he' 0) (he' 1))
    norm_num at h01

lemma part4 :
    (∀ n : Fin 8, n ≠ 0 → n ≠ 4 → ¬ Nonempty (koCoeff 0 ≃ koCoeff n)) ∧
    Nonempty (koCoeff 0 ≃ koCoeff 4) := by
  constructor
  · intro n h0 h4 ⟨e⟩
    fin_cases n
    · exact h0 rfl
    · change ℤ ≃ ZMod 2 at e
      haveI : Finite ℤ := Finite.of_equiv (ZMod 2) e.symm
      exact not_finite ℤ
    · change ℤ ≃ ZMod 2 at e
      haveI : Finite ℤ := Finite.of_equiv (ZMod 2) e.symm
      exact not_finite ℤ
    · change ℤ ≃ PUnit at e
      have h01 : (0 : ℤ) = 1 := e.injective (Subsingleton.elim (e 0) (e 1)); norm_num at h01
    · exact h4 rfl
    · change ℤ ≃ PUnit at e
      have h01 : (0 : ℤ) = 1 := e.injective (Subsingleton.elim (e 0) (e 1)); norm_num at h01
    · change ℤ ≃ PUnit at e
      have h01 : (0 : ℤ) = 1 := e.injective (Subsingleton.elim (e 0) (e 1)); norm_num at h01
    · change ℤ ≃ PUnit at e
      have h01 : (0 : ℤ) = 1 := e.injective (Subsingleton.elim (e 0) (e 1)); norm_num at h01
  · exact ⟨Equiv.refl ℤ⟩

end OMA475145

theorem OMA.solution : type_of% @OMA.S_mo_475145.main :=
  ⟨OMA475145.part1, OMA475145.part2, OMA475145.part3, OMA475145.part4.1, OMA475145.part4.2⟩
