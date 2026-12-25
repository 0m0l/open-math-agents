import OMAStatements.S_mo_370768
import Mathlib

open OMA.S_mo_370768

namespace OMA370768

universe u

lemma support_of_equiv_quotient {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (I : Ideal S) (e : KaehlerDifferential R S ≃ₗ[S] (S ⧸ I)) :
    ramLocus R S = PrimeSpectrum.zeroLocus (I : Set S) := by
  unfold ramLocus
  rw [e.support_eq, Module.support_eq_zeroLocus]
  congr 1; ext x
  rw [SetLike.mem_coe, SetLike.mem_coe, Module.mem_annihilator]
  constructor
  · intro hx
    have := hx (Submodule.Quotient.mk 1)
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero] at this
    exact this
  · intro hx m
    induction m using Submodule.Quotient.induction_on with
    | H y =>
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.mk_eq_zero]
      exact I.mul_mem_right y hx

lemma adjoinRoot_kaehler_equiv (R : Type u) [CommRing R] (n : ℕ) (f : R) (_hn : 1 ≤ n) :
    let S := AdjoinRoot (radPoly n f)
    let xBar : S := AdjoinRoot.root (radPoly n f)
    let I : Ideal S := Ideal.span {(n : S) * xBar ^ (n - 1)}
    Nonempty (KaehlerDifferential R S ≃ₗ[S] (S ⧸ I)) := by
  intro S xBar I
  have hgen_rel : (n : S) * xBar ^ (n - 1) ∈ I := Ideal.subset_span rfl
  -- Build the `R`-derivation `δ' : S → S ⧸ I` sending `xBar ↦ 1` via `Polynomial.derivative`.
  let dPoly : Polynomial R → S ⧸ I :=
    fun p => Ideal.Quotient.mk I (AdjoinRoot.mk (radPoly n f) (Polynomial.derivative p))
  have hd_add : ∀ p q : Polynomial R, dPoly (p + q) = dPoly p + dPoly q := fun p q => by
    simp [dPoly]
  have hd_sub : ∀ p q : Polynomial R, dPoly (p - q) = dPoly p - dPoly q := fun p q => by
    simp [dPoly]
  have hd_smul : ∀ (r : R) (p : Polynomial R), dPoly (r • p) = r • dPoly p := fun r p => by
    change Ideal.Quotient.mk I (AdjoinRoot.mk (radPoly n f) (Polynomial.derivative (r • p))) =
      r • Ideal.Quotient.mk I (AdjoinRoot.mk (radPoly n f) (Polynomial.derivative p))
    rw [Polynomial.derivative_smul, Algebra.smul_def, map_mul, map_mul]
    rw [show (Ideal.Quotient.mk I) ((AdjoinRoot.mk (radPoly n f)) (algebraMap R (Polynomial R) r)) =
      algebraMap R (S ⧸ I) r from rfl, ← Algebra.smul_def]
  have hd_one : dPoly 1 = 0 := by simp [dPoly]
  have hd_leibniz : ∀ p q : Polynomial R,
      dPoly (p * q) = AdjoinRoot.mk (radPoly n f) p • dPoly q +
        AdjoinRoot.mk (radPoly n f) q • dPoly p := fun p q => by
    change Ideal.Quotient.mk I (AdjoinRoot.mk _ (Polynomial.derivative (p * q))) =
      Ideal.Quotient.mk I (AdjoinRoot.mk _ p) * Ideal.Quotient.mk I (AdjoinRoot.mk _ (Polynomial.derivative q)) +
      Ideal.Quotient.mk I (AdjoinRoot.mk _ q) * Ideal.Quotient.mk I (AdjoinRoot.mk _ (Polynomial.derivative p))
    rw [Polynomial.derivative_mul, map_add, map_mul, map_mul, map_add, map_mul, map_mul]
    ring
  have hd_rel : dPoly (radPoly n f) = 0 := by
    change Ideal.Quotient.mk I (AdjoinRoot.mk (radPoly n f)
      (Polynomial.derivative (Polynomial.X ^ n - Polynomial.C f))) = 0
    rw [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
      Polynomial.derivative_X_pow, map_mul, map_natCast, map_pow,
      AdjoinRoot.mk_X, Ideal.Quotient.eq_zero_iff_mem]
    exact hgen_rel
  have hd_respect : ∀ p q : Polynomial R,
      Ideal.Quotient.mk (Ideal.span {radPoly n f}) p =
      Ideal.Quotient.mk (Ideal.span {radPoly n f}) q → dPoly p = dPoly q := by
    intro p q hpq
    have hmem : p - q ∈ Ideal.span {radPoly n f} := Ideal.Quotient.eq.mp hpq
    rw [Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨u, hu⟩
    have h0 : dPoly (p - q) = 0 := by
      rw [hu, hd_leibniz, hd_rel, smul_zero, add_zero]
      have hself : AdjoinRoot.mk (radPoly n f) (radPoly n f) = 0 := AdjoinRoot.mk_self
      rw [hself, zero_smul]
    rw [hd_sub, sub_eq_zero] at h0
    exact h0
  let δ_fn : S → S ⧸ I := fun s => Quotient.liftOn' s dPoly fun p q hpq =>
    hd_respect p q (Quotient.sound hpq)
  have hδ_mk : ∀ p : Polynomial R, δ_fn (AdjoinRoot.mk (radPoly n f) p) = dPoly p := fun _ => rfl
  let δ' : Derivation R S (S ⧸ I) :=
    { toFun := δ_fn
      map_add' := fun a b => by
        obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
        obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective b
        rw [← map_add, hδ_mk, hδ_mk, hδ_mk, hd_add]
      map_smul' := fun r a => by
        obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
        change δ_fn (AdjoinRoot.mk _ (r • p)) = r • δ_fn (AdjoinRoot.mk _ p)
        rw [hδ_mk, hδ_mk, hd_smul]
      map_one_eq_zero' := by
        change δ_fn 1 = 0
        rw [show (1 : S) = AdjoinRoot.mk _ 1 from (map_one _).symm, hδ_mk, hd_one]
      leibniz' := fun a b => by
        obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
        obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective b
        change δ_fn (AdjoinRoot.mk _ p * AdjoinRoot.mk _ q) =
          AdjoinRoot.mk _ p • δ_fn (AdjoinRoot.mk _ q) + AdjoinRoot.mk _ q • δ_fn (AdjoinRoot.mk _ p)
        rw [← map_mul, hδ_mk, hδ_mk, hδ_mk]
        exact hd_leibniz p q }
  let toQ : KaehlerDifferential R S →ₗ[S] (S ⧸ I) := δ'.liftKaehlerDifferential
  have htoQ_D : ∀ s : S, toQ (KaehlerDifferential.D R S s) = δ' s := fun s =>
    Derivation.liftKaehlerDifferential_comp_D δ' s
  have htoQ_xBar : toQ (KaehlerDifferential.D R S xBar) = Ideal.Quotient.mk I 1 := by
    rw [htoQ_D]
    change δ_fn (AdjoinRoot.mk (radPoly n f) Polynomial.X) = Ideal.Quotient.mk I 1
    rw [hδ_mk]
    simp [dPoly]
  have hD_rel : ((n : S) * xBar ^ (n - 1)) • KaehlerDifferential.D R S xBar = 0 := by
    have h0 : KaehlerDifferential.D R S (xBar ^ n - algebraMap R S f) = 0 := by
      have hr : xBar ^ n - algebraMap R S f = 0 := by
        have hself : AdjoinRoot.mk (radPoly n f) (radPoly n f) = 0 := AdjoinRoot.mk_self
        unfold radPoly at hself
        rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at hself
        exact hself
      rw [hr, map_zero]
    rw [map_sub, Derivation.map_algebraMap, sub_zero, Derivation.leibniz_pow] at h0
    rw [← Nat.cast_smul_eq_nsmul S n, ← mul_smul] at h0
    exact h0
  let fromQ : (S ⧸ I) →ₗ[S] KaehlerDifferential R S :=
    Submodule.liftQ I (LinearMap.toSpanSingleton S (KaehlerDifferential R S) (KaehlerDifferential.D R S xBar))
      (by
        rw [Ideal.span_singleton_le_iff_mem, LinearMap.mem_ker]
        exact hD_rel)
  have hfromQ_1 : fromQ (Ideal.Quotient.mk I 1) = KaehlerDifferential.D R S xBar := by
    change (1 : S) • KaehlerDifferential.D R S xBar = KaehlerDifferential.D R S xBar
    exact one_smul S _
  have hleft : ∀ ω : KaehlerDifferential R S, fromQ (toQ ω) = ω := by
    have hspan : Submodule.span S (Set.range (KaehlerDifferential.D R S)) = ⊤ :=
      KaehlerDifferential.span_range_derivation R S
    have heq : fromQ.comp toQ = LinearMap.id := by
      apply LinearMap.ext_on hspan
      rintro _ ⟨s, rfl⟩
      obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective s
      induction p using Polynomial.induction_on with
      | C r =>
        change fromQ (toQ (KaehlerDifferential.D R S (algebraMap R S r))) =
          KaehlerDifferential.D R S (algebraMap R S r)
        simp [Derivation.map_algebraMap]
      | add p q ihp ihq =>
        simp only [map_add] at ihp ihq ⊢; rw [ihp, ihq]
      | monomial k r ih =>
        rw [pow_succ, ← mul_assoc, map_mul, AdjoinRoot.mk_X]
        change fromQ (toQ (KaehlerDifferential.D R S (AdjoinRoot.mk _ (Polynomial.C r * Polynomial.X ^ k) * xBar))) =
          KaehlerDifferential.D R S (AdjoinRoot.mk _ (Polynomial.C r * Polynomial.X ^ k) * xBar)
        rw [Derivation.leibniz, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
          show fromQ (toQ (KaehlerDifferential.D R S (AdjoinRoot.mk (radPoly n f) (Polynomial.C r * Polynomial.X ^ k)))) =
            (fromQ ∘ₗ toQ) (KaehlerDifferential.D R S (AdjoinRoot.mk (radPoly n f) (Polynomial.C r * Polynomial.X ^ k))) from rfl,
          ih, htoQ_xBar, hfromQ_1]; rfl
    exact fun ω => congrArg (fun φ : KaehlerDifferential R S →ₗ[S] KaehlerDifferential R S => φ ω) heq
  have hright : ∀ q : S ⧸ I, toQ (fromQ q) = q := by
    intro q
    induction q using Submodule.Quotient.induction_on with
    | H s =>
      change toQ (s • KaehlerDifferential.D R S xBar) = Ideal.Quotient.mk I s
      rw [map_smul, htoQ_xBar]
      change Ideal.Quotient.mk I (s * 1) = Ideal.Quotient.mk I s
      rw [mul_one]
  exact ⟨LinearEquiv.ofLinearMap toQ fromQ (LinearMap.ext hright) (LinearMap.ext hleft)⟩

lemma part1 (R : Type u) [CommRing R] (n : ℕ) (f : R) (hn : 1 ≤ n) :
    let S := AdjoinRoot (radPoly n f)
    let xBar : S := AdjoinRoot.root (radPoly n f)
    Module.Finite R S ∧
    Nonempty (KaehlerDifferential R S ≃ₗ[S] (S ⧸ Ideal.span {(n : S) * xBar ^ (n - 1)})) ∧
    ramLocus R S = PrimeSpectrum.zeroLocus {(n : S) * xBar ^ (n - 1)} ∧
    ∀ p : PrimeSpectrum S, p ∈ ramLocus R S ↔ (n : S) * xBar ^ (n - 1) ∈ p.asIdeal := by
  intro S xBar
  have hmonic : (radPoly n f).Monic := by
    unfold radPoly
    exact Polynomial.monic_X_pow_sub_C f (by omega)
  have hfin : Module.Finite R S :=
    (AdjoinRoot.powerBasis' hmonic).finite
  obtain ⟨e⟩ := adjoinRoot_kaehler_equiv R n f hn
  have hsupp : ramLocus R S = PrimeSpectrum.zeroLocus {(n : S) * xBar ^ (n - 1)} := by
    rw [support_of_equiv_quotient _ e]
    simp [PrimeSpectrum.zeroLocus_span, xBar]
  refine ⟨hfin, ⟨e⟩, hsupp, fun p => ?_⟩
  rw [hsupp, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
  rfl

lemma cuspSubalg_coeff_one (k : Type u) [CommRing k] (r : cuspSubalg k) :
    r.1.coeff 1 = 0 := by
  have haux : ∀ p : Polynomial k,
      p ∈ Algebra.adjoin k ({Polynomial.X ^ 2, Polynomial.X ^ 3} : Set (Polynomial k)) →
      p.coeff 1 = 0 := fun p hp => by
    induction hp using Algebra.adjoin_induction with
    | mem q hq =>
      rcases hq with rfl | rfl <;> simp [Polynomial.coeff_X_pow]
    | algebraMap c =>
      simp
    | add q₁ q₂ _ _ ih1 ih2 =>
      simp [ih1, ih2]
    | mul q₁ q₂ _ _ ih1 ih2 =>
      rw [Polynomial.coeff_mul]
      apply Finset.sum_eq_zero; intro x hx
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rcases (by omega : x.1 = 1 ∨ x.2 = 1) with h1 | h2
      · rw [h1, ih1, zero_mul]
      · rw [h2, ih2, mul_zero]
  exact haux r.1 r.2

lemma cuspOrigin_coeff_le_one (k : Type u) [CommRing k] (r : cuspSubalg k)
    (hr : r ∈ cuspOrigin k) : r.1.coeff 0 = 0 ∧ r.1.coeff 1 = 0 := by
  have hle : cuspOrigin k ≤
      { carrier := { x : cuspSubalg k | x.1.coeff 0 = 0 }
        add_mem' := fun {a b} ha hb => by
          change (a.1 + b.1).coeff 0 = 0
          rw [Polynomial.coeff_add, show a.1.coeff 0 = 0 from ha, show b.1.coeff 0 = 0 from hb, add_zero]
        zero_mem' := by simp
        smul_mem' := fun c x hx => by
          change (c.1 * x.1).coeff 0 = 0
          rw [Polynomial.coeff_mul]
          simp [show x.1.coeff 0 = 0 from hx] } := by
    rw [cuspOrigin, Ideal.span_le]
    rintro x (rfl | rfl)
    · change (Polynomial.X ^ 2 : Polynomial k).coeff 0 = 0; simp [Polynomial.coeff_X_pow]
    · change (Polynomial.X ^ 3 : Polynomial k).coeff 0 = 0; simp [Polynomial.coeff_X_pow]
  exact ⟨hle hr, cuspSubalg_coeff_one k r⟩

lemma cuspOrigin_sq_coeffs (k : Type u) [CommRing k] (r : cuspSubalg k)
    (hr : r ∈ (cuspOrigin k) ^ 2) :
    r.1.coeff 0 = 0 ∧ r.1.coeff 1 = 0 ∧ r.1.coeff 2 = 0 ∧ r.1.coeff 3 = 0 := by
  have hle : (cuspOrigin k) ^ 2 ≤
      { carrier := { x : cuspSubalg k | x.1.coeff 0 = 0 ∧ x.1.coeff 1 = 0 ∧ x.1.coeff 2 = 0 ∧ x.1.coeff 3 = 0 }
        add_mem' := fun {a b} ha hb =>
          ⟨by change (a.1 + b.1).coeff 0 = 0; simp [ha.1, hb.1],
           by change (a.1 + b.1).coeff 1 = 0; simp [ha.2.1, hb.2.1],
           by change (a.1 + b.1).coeff 2 = 0; simp [ha.2.2.1, hb.2.2.1],
           by change (a.1 + b.1).coeff 3 = 0; simp [ha.2.2.2, hb.2.2.2]⟩
        zero_mem' := by simp
        smul_mem' := fun c x hx => by
          change (c.1 * x.1).coeff 0 = 0 ∧ (c.1 * x.1).coeff 1 = 0 ∧
            (c.1 * x.1).coeff 2 = 0 ∧ (c.1 * x.1).coeff 3 = 0
          have hvan : ∀ m ≤ 3, (c.1 * x.1).coeff m = 0 := fun m hm => by
            rw [Polynomial.coeff_mul]
            apply Finset.sum_eq_zero; intro p hp
            have hadd : p.1 + p.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
            have hle3 : p.2 ≤ 3 := by omega
            interval_cases p.2
            · rw [hx.1, mul_zero]
            · rw [hx.2.1, mul_zero]
            · rw [hx.2.2.1, mul_zero]
            · rw [hx.2.2.2, mul_zero]
          exact ⟨hvan 0 (by omega), hvan 1 (by omega), hvan 2 (by omega), hvan 3 (by omega)⟩ } := by
    rw [pow_two, Ideal.mul_le]
    intro a ha b hb
    obtain ⟨ha0, ha1⟩ := cuspOrigin_coeff_le_one k a ha
    obtain ⟨hb0, hb1⟩ := cuspOrigin_coeff_le_one k b hb
    have hvan : ∀ m ≤ 3, (a.1 * b.1).coeff m = 0 := fun m hm => by
      rw [Polynomial.coeff_mul]
      apply Finset.sum_eq_zero; intro p hp
      have hadd : p.1 + p.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      by_cases h1 : p.1 ≤ 1
      · interval_cases p.1
        · rw [ha0, zero_mul]
        · rw [ha1, zero_mul]
      · have h2 : p.2 ≤ 1 := by omega
        interval_cases p.2
        · rw [hb0, mul_zero]
        · rw [hb1, mul_zero]
    exact ⟨hvan 0 (by omega), hvan 1 (by omega), hvan 2 (by omega), hvan 3 (by omega)⟩
  exact hle hr

lemma part2 (k : Type u) [Field k] :
    let R := cuspSubalg k
    let S := Polynomial k
    let t2 : R := ⟨Polynomial.X ^ 2, Algebra.subset_adjoin (by simp)⟩
    let t3 : R := ⟨Polynomial.X ^ 3, Algebra.subset_adjoin (by simp)⟩
    Module.Finite R S ∧
    Nonempty (KaehlerDifferential R S ≃ₗ[S] (S ⧸ Ideal.span {(2 : S) * Polynomial.X, (3 : S) * Polynomial.X ^ 2})) ∧
    ramLocus R S = PrimeSpectrum.zeroLocus {Polynomial.X} ∧
    (∀ a b : k, (algebraMap k R a) * t2 + (algebraMap k R b) * t3 ∈ (cuspOrigin k) ^ 2 → a = 0 ∧ b = 0) ∧
    ¬ ∃ r : R, r.1 * Polynomial.X ^ 2 = Polynomial.X ^ 3 := by
  intro R S t2 t3
  -- `S = k[t]` is generated over `R` by `{1, t}` (since `t^2 ∈ R`).
  have hfin : Module.Finite R S := by
    classical
    refine ⟨⟨{(1 : S), Polynomial.X}, ?_⟩⟩
    rw [eq_top_iff]; intro p _
    induction p using Polynomial.induction_on with
    | C c =>
      have : Polynomial.C c = (algebraMap k R c) • (1 : S) := by
        change Polynomial.C c = Polynomial.C c * 1; simp
      rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    | add p q ihp ihq => exact Submodule.add_mem _ (ihp trivial) (ihq trivial)
    | monomial m c ih =>
      have hsplit : ∀ j : ℕ, Polynomial.C c * Polynomial.X ^ j ∈
          Submodule.span R ({1, Polynomial.X} : Set S) := fun j => by
        induction j using Nat.strong_induction_on with
        | h j ihj =>
          match j with
          | 0 =>
            simp only [pow_zero, mul_one]
            have : Polynomial.C c = (algebraMap k R c) • (1 : S) := by
              change Polynomial.C c = Polynomial.C c * 1; simp
            rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
          | 1 =>
            simp only [pow_one]
            have : Polynomial.C c * Polynomial.X = (algebraMap k R c) • Polynomial.X := by
              change Polynomial.C c * Polynomial.X = Polynomial.C c * Polynomial.X; rfl
            rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
          | j + 2 =>
            have : Polynomial.C c * Polynomial.X ^ (j + 2) =
                t2 • (Polynomial.C c * Polynomial.X ^ j) := by
              change _ = Polynomial.X ^ 2 * (Polynomial.C c * Polynomial.X ^ j); ring
            rw [this]; exact Submodule.smul_mem _ _ (ihj j (by omega))
      simpa using hsplit (m + 1)
  -- `Ω[k[t] / R] ≃ₗ[k[t]] k[t] / (2t, 3t^2)`.
  let I : Ideal S := Ideal.span {(2 : S) * Polynomial.X, (3 : S) * Polynomial.X ^ 2}
  have h2_mem : (2 : S) * Polynomial.X ∈ I := Ideal.subset_span (by simp)
  have h3_mem : (3 : S) * Polynomial.X ^ 2 ∈ I := Ideal.subset_span (by simp)
  let δ : Derivation R S (S ⧸ I) :=
    { toFun := fun p => Ideal.Quotient.mk I (Polynomial.derivative p)
      map_add' := fun p q => by simp
      map_smul' := fun r p => by
        change Ideal.Quotient.mk I (Polynomial.derivative (r.1 * p)) =
          r.1 • Ideal.Quotient.mk I (Polynomial.derivative p)
        rw [Polynomial.derivative_mul, map_add]
        have hdr : Ideal.Quotient.mk I (Polynomial.derivative r.1) = 0 := by
          rw [Ideal.Quotient.eq_zero_iff_mem]
          have haux : ∀ q : Polynomial k,
              q ∈ Algebra.adjoin k ({Polynomial.X ^ 2, Polynomial.X ^ 3} : Set (Polynomial k)) →
              Polynomial.derivative q ∈ I := fun q hq => by
            induction hq using Algebra.adjoin_induction with
            | mem x hx =>
              rcases hx with rfl | rfl
              · rw [Polynomial.derivative_X_pow]; convert h2_mem using 1; simp [map_ofNat]
              · rw [Polynomial.derivative_X_pow]; convert h3_mem using 1; simp [map_ofNat]
            | algebraMap c => simp
            | add x y _ _ ihx ihy => rw [Polynomial.derivative_add]; exact I.add_mem ihx ihy
            | mul x y _ _ ihx ihy =>
              rw [Polynomial.derivative_mul]
              exact I.add_mem (I.mul_mem_right y ihx) (I.mul_mem_left x ihy)
          exact haux r.1 r.2
        change Ideal.Quotient.mk I (Polynomial.derivative r.1) * Ideal.Quotient.mk I p +
          Ideal.Quotient.mk I r.1 * Ideal.Quotient.mk I (Polynomial.derivative p) = _
        rw [hdr, zero_mul, zero_add]; rfl
      map_one_eq_zero' := by simp
      leibniz' := fun p q => by
        change Ideal.Quotient.mk I (Polynomial.derivative (p * q)) =
          Ideal.Quotient.mk I p * Ideal.Quotient.mk I (Polynomial.derivative q) +
          Ideal.Quotient.mk I q * Ideal.Quotient.mk I (Polynomial.derivative p)
        rw [Polynomial.derivative_mul, map_add, map_mul, map_mul]; ring }
  let toQ : KaehlerDifferential R S →ₗ[S] (S ⧸ I) := δ.liftKaehlerDifferential
  have htoQ_X : toQ (KaehlerDifferential.D R S Polynomial.X) = Ideal.Quotient.mk I 1 := by
    rw [Derivation.liftKaehlerDifferential_comp_D]; simp [δ]
  have hD2 : ((2 : S) * Polynomial.X) • KaehlerDifferential.D R S Polynomial.X = 0 := by
    have h0 : KaehlerDifferential.D R S (Polynomial.X ^ 2 : S) = 0 :=
      (KaehlerDifferential.D R S).map_algebraMap t2
    rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul S 2, show (2 : ℕ) - 1 = 1 by omega,
      pow_one, Nat.cast_ofNat, ← mul_smul] at h0
    exact h0
  have hD3 : ((3 : S) * Polynomial.X ^ 2) • KaehlerDifferential.D R S Polynomial.X = 0 := by
    have h0 : KaehlerDifferential.D R S (Polynomial.X ^ 3 : S) = 0 :=
      (KaehlerDifferential.D R S).map_algebraMap t3
    rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul S 3, show (3 : ℕ) - 1 = 2 by omega,
      Nat.cast_ofNat, ← mul_smul] at h0
    exact h0
  let fromQ : (S ⧸ I) →ₗ[S] KaehlerDifferential R S :=
    Submodule.liftQ I (LinearMap.toSpanSingleton S _ (KaehlerDifferential.D R S Polynomial.X))
      (by
        rw [Ideal.span_le]
        rintro x (rfl | rfl)
        · exact hD2
        · exact hD3)
  have hleft : ∀ ω : KaehlerDifferential R S, fromQ (toQ ω) = ω := by
    have hspan : Submodule.span S (Set.range (KaehlerDifferential.D R S)) = ⊤ :=
      KaehlerDifferential.span_range_derivation R S
    have heq : fromQ.comp toQ = LinearMap.id := by
      apply LinearMap.ext_on hspan
      rintro _ ⟨p, rfl⟩
      induction p using Polynomial.induction_on with
      | C c =>
        change fromQ (toQ (KaehlerDifferential.D R S (algebraMap R S (algebraMap k R c)))) =
          KaehlerDifferential.D R S (algebraMap R S (algebraMap k R c))
        simp [Derivation.map_algebraMap]
      | add p q ihp ihq => simp only [map_add] at ihp ihq ⊢; rw [ihp, ihq]
      | monomial m c ih =>
        rw [pow_succ, ← mul_assoc, Derivation.leibniz, map_add, map_add, map_smul, map_smul,
          map_smul, map_smul, ih,
          show (fromQ ∘ₗ toQ) (KaehlerDifferential.D R S Polynomial.X) =
            fromQ (toQ (KaehlerDifferential.D R S Polynomial.X)) from rfl, htoQ_X]
        change _ • ((1 : S) • KaehlerDifferential.D R S Polynomial.X) + _ = _
        rw [one_smul]; rfl
    exact fun ω => congrArg (fun φ : KaehlerDifferential R S →ₗ[S] KaehlerDifferential R S => φ ω) heq
  have hright : ∀ q : S ⧸ I, toQ (fromQ q) = q := fun q => by
    induction q using Submodule.Quotient.induction_on with
    | H s =>
      change toQ (s • KaehlerDifferential.D R S Polynomial.X) = Ideal.Quotient.mk I s
      rw [map_smul, htoQ_X]
      change Ideal.Quotient.mk I (s * 1) = Ideal.Quotient.mk I s
      rw [mul_one]
  let e : KaehlerDifferential R S ≃ₗ[S] (S ⧸ I) :=
    LinearEquiv.ofLinearMap toQ fromQ (LinearMap.ext hright) (LinearMap.ext hleft)
  have hsupp : ramLocus R S = PrimeSpectrum.zeroLocus {Polynomial.X} := by
    rw [support_of_equiv_quotient I e]
    ext p
    simp only [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff, I, SetLike.mem_coe]
    constructor
    · intro h
      have h2p : (2 : S) * Polynomial.X ∈ p.asIdeal := h (Ideal.subset_span (Set.mem_insert _ _))
      have h3p : (3 : S) * Polynomial.X ^ 2 ∈ p.asIdeal :=
        h (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
      by_cases h2 : (2 : k) = 0
      · have h3ne : (3 : k) ≠ 0 := by
          intro h3; exact one_ne_zero (by rw [show (1 : k) = 3 - 2 by norm_num, h3, h2, sub_self])
        have hX2 : (Polynomial.X : S) ^ 2 ∈ p.asIdeal := by
          have := p.asIdeal.mul_mem_left (Polynomial.C (3 : k)⁻¹) h3p
          simpa [show (3 : S) = Polynomial.C (3 : k) from rfl, ← mul_assoc, ← map_mul,
            inv_mul_cancel₀ h3ne] using this
        exact p.isPrime.mem_of_pow_mem 2 hX2
      · have := p.asIdeal.mul_mem_left (Polynomial.C (2 : k)⁻¹) h2p
        simpa [show (2 : S) = Polynomial.C (2 : k) from rfl, ← mul_assoc, ← map_mul,
          inv_mul_cancel₀ h2] using this
    · intro hX
      show Ideal.span {(2 : S) * Polynomial.X, (3 : S) * Polynomial.X ^ 2} ≤ p.asIdeal
      rw [Ideal.span_le]
      rintro x (rfl | rfl)
      · exact p.asIdeal.mul_mem_left 2 hX
      · exact p.asIdeal.mul_mem_left 3 (p.asIdeal.pow_mem_of_mem hX 2 (by omega))
  have hsing : ∀ a b : k, algebraMap k R a * t2 + algebraMap k R b * t3 ∈ (cuspOrigin k) ^ 2 →
      a = 0 ∧ b = 0 := by
    intro a b hab
    obtain ⟨_, _, h2, h3⟩ := cuspOrigin_sq_coeffs k _ hab
    constructor
    · simpa [t2, t3, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using h2
    · simpa [t2, t3, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using h3
  have hnot_mem : ¬ ∃ r : R, r.1 * Polynomial.X ^ 2 = Polynomial.X ^ 3 := by
    rintro ⟨r, hr⟩
    have hX : r.1 = Polynomial.X :=
      mul_right_cancel₀ (pow_ne_zero 2 Polynomial.X_ne_zero)
        (hr.trans (by ring : (Polynomial.X : Polynomial k) ^ 3 = Polynomial.X * Polynomial.X ^ 2))
    have hc := cuspSubalg_coeff_one k r
    rw [hX, Polynomial.coeff_X_one] at hc
    exact one_ne_zero hc
  exact ⟨hfin, ⟨e⟩, hsupp, hsing, hnot_mem⟩

lemma adjoinRoot_sq_eq {R : Type u} [CommRing R] (f : R) :
    (AdjoinRoot.root (radPoly 2 f)) * (AdjoinRoot.root (radPoly 2 f)) =
    algebraMap R (AdjoinRoot (radPoly 2 f)) f := by
  rw [← pow_two]
  have h : AdjoinRoot.mk (radPoly 2 f) (Polynomial.X ^ 2 - Polynomial.C f) = 0 := AdjoinRoot.mk_self
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h
  exact h

lemma poly_mul_coeff_zero_of_right {k : Type u} [CommRing k] (p q : Polynomial k)
    (hq : q.coeff 0 = 0) : (p * q).coeff 0 = 0 := by
  rw [Polynomial.coeff_mul]; simp [hq]

lemma poly_mul_coeff_one_zero {k : Type u} [CommRing k] (p q : Polynomial k)
    (hp : p.coeff 1 = 0) (hq : q.coeff 1 = 0) : (p * q).coeff 1 = 0 := by
  rw [Polynomial.coeff_mul]
  apply Finset.sum_eq_zero; intro x hx
  have hadd : x.1 + x.2 = 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rcases (by omega : x.1 = 1 ∨ x.2 = 1) with h1 | h2
  · rw [h1, hp, zero_mul]
  · rw [h2, hq, mul_zero]

lemma poly_mul_coeff_three_zero_right {k : Type u} [CommRing k] (p q : Polynomial k)
    (hp1 : p.coeff 1 = 0) (hq0 : q.coeff 0 = 0) (hq1 : q.coeff 1 = 0) (hq3 : q.coeff 3 = 0) :
    (p * q).coeff 3 = 0 := by
  rw [Polynomial.coeff_mul]
  apply Finset.sum_eq_zero; intro x hx
  have hadd : x.1 + x.2 = 3 := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  by_cases h : x.1 ≤ 1
  · interval_cases x.1
    · have h2 : x.2 = 3 := by omega
      rw [h2, hq3, mul_zero]
    · rw [hp1, zero_mul]
  · have h2 : x.2 ≤ 1 := by omega
    interval_cases x.2
    · rw [hq0, mul_zero]
    · rw [hq1, mul_zero]

lemma poly_mul_coeff_three_zero_both {k : Type u} [CommRing k] (p q : Polynomial k)
    (hp0 : p.coeff 0 = 0) (hp1 : p.coeff 1 = 0) (hq0 : q.coeff 0 = 0) (hq1 : q.coeff 1 = 0) :
    (p * q).coeff 3 = 0 := by
  rw [Polynomial.coeff_mul]
  apply Finset.sum_eq_zero; intro x hx
  have hadd : x.1 + x.2 = 3 := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  by_cases h : x.1 ≤ 1
  · interval_cases x.1
    · rw [hp0, zero_mul]
    · rw [hp1, zero_mul]
  · have h2 : x.2 ≤ 1 := by omega
    interval_cases x.2
    · rw [hq0, mul_zero]
    · rw [hq1, mul_zero]

lemma adjoinRoot_rad2_prod {R : Type u} [CommRing R] (f : R) (a₁ b₁ a₂ b₂ : R) :
    let S := AdjoinRoot (radPoly 2 f)
    let x := AdjoinRoot.root (radPoly 2 f)
    (algebraMap R S a₁ + algebraMap R S b₁ * x) *
    (algebraMap R S a₂ + algebraMap R S b₂ * x) =
    algebraMap R S (a₁ * a₂ + b₁ * b₂ * f) +
    algebraMap R S (a₁ * b₂ + b₁ * a₂) * x := by
  intro S x
  have hxx : x * x = algebraMap R S f := adjoinRoot_sq_eq f
  rw [map_add, map_mul, map_mul, map_mul, ← hxx, map_add, map_mul, map_mul]
  ring

set_option maxHeartbeats 600000 in
lemma part3 (k : Type u) [Field k] :
    let R := cuspSubalg k
    let t2 : R := ⟨Polynomial.X ^ 2, Algebra.subset_adjoin (by simp)⟩
    let t3 : R := ⟨Polynomial.X ^ 3, Algebra.subset_adjoin (by simp)⟩
    let S := AdjoinRoot (radPoly 2 t2)
    let xBar : S := AdjoinRoot.root (radPoly 2 t2)
    let mS : Ideal S := Ideal.span {algebraMap R S t2, algebraMap R S t3, xBar}
    Module.Finite R S ∧
    Nonempty (KaehlerDifferential R S ≃ₗ[S] (S ⧸ Ideal.span {(2 : S) * xBar})) ∧
    ((2 : k) ≠ 0 → ramLocus R S = PrimeSpectrum.zeroLocus {xBar}) ∧
    ((2 : k) = 0 → ramLocus R S = Set.univ) ∧
    ∀ b c : k, algebraMap k S b * algebraMap R S t3 + algebraMap k S c * xBar ∈ mS ^ 2 →
      b = 0 ∧ c = 0 := by
  intro R t2 t3 S xBar mS
  obtain ⟨hfin, ⟨e⟩, hsupp, _⟩ := part1 R 2 t2 (by omega)
  have h2x : ((2 : ℕ) : S) * xBar ^ (2 - 1) = (2 : S) * xBar := by simp
  rw [h2x] at e hsupp
  have hne2 : (2 : k) ≠ 0 → ramLocus R S = PrimeSpectrum.zeroLocus {xBar} := by
    intro h2; rw [hsupp]; ext p
    simp only [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff, SetLike.mem_coe]
    constructor
    · intro h
      have := p.asIdeal.mul_mem_left (algebraMap k S (2 : k)⁻¹) h
      rw [show (2 : S) = algebraMap k S 2 from (map_ofNat _ 2).symm,
        ← mul_assoc, ← map_mul, inv_mul_cancel₀ h2, map_one, one_mul] at this
      exact this
    · exact fun hx => p.asIdeal.mul_mem_left 2 hx
  have heq2 : (2 : k) = 0 → ramLocus R S = Set.univ := by
    intro h2; rw [hsupp]; ext p
    simp only [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff, SetLike.mem_coe, Set.mem_univ,
      iff_true]
    rw [show (2 : S) = algebraMap k S 2 from (map_ofNat _ 2).symm, h2, map_zero, zero_mul]
    exact p.asIdeal.zero_mem
  -- Singularity of `S = R[X]/(X^2 - t^2)` at `mS`: use the `R`-linear basis `{1, xBar}`!
  have hsing : ∀ b c : k, algebraMap k S b * algebraMap R S t3 + algebraMap k S c * xBar ∈ mS ^ 2 →
      b = 0 ∧ c = 0 := by
    let pb : PowerBasis R S :=
      AdjoinRoot.powerBasis' (Polynomial.monic_X_pow_sub_C t2 (by omega : 2 ≠ 0) : (radPoly 2 t2).Monic)
    have hdim : pb.dim = 2 := by
      show (AdjoinRoot.powerBasis' (Polynomial.monic_X_pow_sub_C t2 (by omega : 2 ≠ 0) : (radPoly 2 t2).Monic)).dim = 2
      rw [AdjoinRoot.powerBasis'_dim]
      exact Polynomial.natDegree_X_pow_sub_C
    let c0 : S →ₗ[R] R :=
      (Finsupp.lapply (⟨0, by omega⟩ : Fin pb.dim)).comp pb.basis.repr.toLinearMap
    let c1 : S →ₗ[R] R :=
      (Finsupp.lapply (⟨1, by omega⟩ : Fin pb.dim)).comp pb.basis.repr.toLinearMap
    have hpb_gen : pb.gen = xBar := rfl
    have h1 : c0 1 = 1 ∧ c1 1 = 0 := by
      have hrep : pb.basis.repr 1 = Finsupp.single ⟨0, by omega⟩ 1 := by
        have : pb.basis ⟨0, by omega⟩ = 1 := by simp [PowerBasis.basis_eq_pow]
        rw [← this, Module.Basis.repr_self]
      constructor
      · change pb.basis.repr 1 ⟨0, by omega⟩ = 1; rw [hrep]; exact Finsupp.single_eq_same
      · change pb.basis.repr 1 ⟨1, by omega⟩ = 0; rw [hrep]
        exact Finsupp.single_eq_of_ne (by intro h; simp [Fin.ext_iff] at h)
    have hx : c0 xBar = 0 ∧ c1 xBar = 1 := by
      have hrep : pb.basis.repr xBar = Finsupp.single ⟨1, by omega⟩ 1 := by
        have : pb.basis ⟨1, by omega⟩ = xBar := by
          rw [PowerBasis.basis_eq_pow, hpb_gen]; exact pow_one xBar
        rw [← this, Module.Basis.repr_self]
      constructor
      · change pb.basis.repr xBar ⟨0, by omega⟩ = 0; rw [hrep]
        exact Finsupp.single_eq_of_ne (by intro h; simp [Fin.ext_iff] at h)
      · change pb.basis.repr xBar ⟨1, by omega⟩ = 1; rw [hrep]; exact Finsupp.single_eq_same
    have hdecomp : ∀ s : S, s = algebraMap R S (c0 s) + algebraMap R S (c1 s) * xBar := by
      intro s
      have hsum := pb.basis.sum_repr s
      have huniv : (Finset.univ : Finset (Fin pb.dim)) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
        ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        have hi : i.1 < 2 := lt_of_lt_of_eq i.2 hdim
        by_cases h0 : i.1 = 0
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr (Fin.ext (show i.1 = 1 by omega))
      rw [huniv, Finset.sum_pair (by intro h; simp [Fin.ext_iff] at h)] at hsum
      have hb0 : pb.basis ⟨0, by omega⟩ = 1 := by rw [PowerBasis.basis_eq_pow]; exact pow_zero _
      have hb1 : pb.basis ⟨1, by omega⟩ = xBar := by
        rw [PowerBasis.basis_eq_pow, hpb_gen]; exact pow_one _
      rw [hb0, hb1] at hsum
      calc s = (c0 s) • (1 : S) + (c1 s) • xBar := hsum.symm
        _ = algebraMap R S (c0 s) + algebraMap R S (c1 s) * xBar := by
          rw [Algebra.smul_def, mul_one, Algebra.smul_def]
    have hprod_eq : ∀ a₁ b₁ a₂ b₂ : R,
        (algebraMap R S a₁ + algebraMap R S b₁ * xBar) *
        (algebraMap R S a₂ + algebraMap R S b₂ * xBar) =
        algebraMap R S (a₁ * a₂ + b₁ * b₂ * t2) +
        algebraMap R S (a₁ * b₂ + b₁ * a₂) * xBar :=
      fun a₁ b₁ a₂ b₂ => adjoinRoot_rad2_prod t2 a₁ b₁ a₂ b₂
    have hlin_c0 : ∀ a b : R, c0 (algebraMap R S a + algebraMap R S b * xBar) = a := fun a b => by
      have ha : algebraMap R S a = a • (1 : S) := by rw [Algebra.smul_def, mul_one]
      have hb : algebraMap R S b * xBar = b • xBar := (Algebra.smul_def b xBar).symm
      rw [map_add, ha, hb, map_smul, map_smul, h1.1, hx.1, smul_eq_mul, mul_one, smul_zero, add_zero]
    have hlin_c1 : ∀ a b : R, c1 (algebraMap R S a + algebraMap R S b * xBar) = b := fun a b => by
      have ha : algebraMap R S a = a • (1 : S) := by rw [Algebra.smul_def, mul_one]
      have hb : algebraMap R S b * xBar = b • xBar := (Algebra.smul_def b xBar).symm
      rw [map_add, ha, hb, map_smul, map_smul, h1.2, hx.2, smul_zero, smul_eq_mul, mul_one, zero_add]
    have hmul_c0 : ∀ s₁ s₂ : S, c0 (s₁ * s₂) = c0 s₁ * c0 s₂ + c1 s₁ * c1 s₂ * t2 := by
      intro s₁ s₂
      conv_lhs => rw [hdecomp s₁, hdecomp s₂]
      rw [hprod_eq, hlin_c0]
    have hmul_c1 : ∀ s₁ s₂ : S, c1 (s₁ * s₂) = c0 s₁ * c1 s₂ + c1 s₁ * c0 s₂ := by
      intro s₁ s₂
      conv_lhs => rw [hdecomp s₁, hdecomp s₂]
      rw [hprod_eq, hlin_c1]
    have hmS_c0 : ∀ s ∈ mS, (c0 s).1.coeff 0 = 0 := by
      have hle : mS ≤
          { carrier := { s : S | (c0 s).1.coeff 0 = 0 }
            add_mem' := fun {a b} ha hb => by
              change (c0 (a + b)).1.coeff 0 = 0
              simp [map_add, show (c0 a).1.coeff 0 = 0 from ha, show (c0 b).1.coeff 0 = 0 from hb]
            zero_mem' := by simp
            smul_mem' := fun r s hs => by
              change (c0 (r * s)).1.coeff 0 = 0
              rw [hmul_c0]
              change ((c0 r).1 * (c0 s).1 + (c1 r).1 * (c1 s).1 * Polynomial.X ^ 2).coeff 0 = 0
              rw [Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul]
              simp [show (c0 s).1.coeff 0 = 0 from hs, Polynomial.coeff_X_pow] } := by
        rw [Ideal.span_le]
        rintro s (rfl | rfl | rfl)
        · change (c0 (algebraMap R S t2)).1.coeff 0 = 0
          rw [← mul_one (algebraMap R S t2), ← Algebra.smul_def, map_smul, h1.1, smul_eq_mul, mul_one]
          simp [t2, Polynomial.coeff_X_pow]
        · change (c0 (algebraMap R S t3)).1.coeff 0 = 0
          rw [← mul_one (algebraMap R S t3), ← Algebra.smul_def, map_smul, h1.1, smul_eq_mul, mul_one]
          simp [t3, Polynomial.coeff_X_pow]
        · change (c0 xBar).1.coeff 0 = 0
          rw [hx.1]; simp
      exact hle
    have hmS_sq : ∀ s ∈ mS ^ 2, (c0 s).1.coeff 0 = 0 ∧ (c0 s).1.coeff 3 = 0 ∧ (c1 s).1.coeff 0 = 0 := by
      let P (s : S) : Prop := (c0 s).1.coeff 0 = 0 ∧ (c0 s).1.coeff 3 = 0 ∧ (c1 s).1.coeff 0 = 0
      have hP_add : ∀ a b : S, P a → P b → P (a + b) := fun a b ha hb =>
        ⟨by change (c0 (a + b)).1.coeff 0 = 0; rw [map_add]; exact by rw [show (c0 a + c0 b).1 = (c0 a).1 + (c0 b).1 from rfl, Polynomial.coeff_add, ha.1, hb.1, add_zero],
         by change (c0 (a + b)).1.coeff 3 = 0; rw [map_add]; exact by rw [show (c0 a + c0 b).1 = (c0 a).1 + (c0 b).1 from rfl, Polynomial.coeff_add, ha.2.1, hb.2.1, add_zero],
         by change (c1 (a + b)).1.coeff 0 = 0; rw [map_add]; exact by rw [show (c1 a + c1 b).1 = (c1 a).1 + (c1 b).1 from rfl, Polynomial.coeff_add, ha.2.2, hb.2.2, add_zero]⟩
      have hP_zero : P 0 := ⟨by simp, by simp, by simp⟩
      have hP_smul : ∀ (r s : S), P s → P (r * s) := fun r s hs => by
        dsimp only [P] at hs ⊢
        rw [hmul_c0, hmul_c1]
        have hr1 := cuspSubalg_coeff_one k (c0 r)
        have hs1 := cuspSubalg_coeff_one k (c0 s)
        have hqr1 := cuspSubalg_coeff_one k (c1 r)
        have hqs1 := cuspSubalg_coeff_one k (c1 s)
        refine ⟨?_, ?_, ?_⟩
        · change ((c0 r).1 * (c0 s).1 + (c1 r).1 * (c1 s).1 * Polynomial.X ^ 2).coeff 0 = 0
          rw [Polynomial.coeff_add, poly_mul_coeff_zero_of_right (c0 r).1 (c0 s).1 hs.1,
            Polynomial.coeff_mul_X_pow', if_neg (by omega), add_zero]
        · change ((c0 r).1 * (c0 s).1 + (c1 r).1 * (c1 s).1 * Polynomial.X ^ 2).coeff 3 = 0
          rw [Polynomial.coeff_add,
            poly_mul_coeff_three_zero_right (c0 r).1 (c0 s).1 hr1 hs.1 hs1 hs.2.1,
            Polynomial.coeff_mul_X_pow', if_pos (by omega), show 3 - 2 = 1 by omega,
            poly_mul_coeff_one_zero (c1 r).1 (c1 s).1 hqr1 hqs1, add_zero]
        · change ((c0 r).1 * (c1 s).1 + (c1 r).1 * (c0 s).1).coeff 0 = 0
          rw [Polynomial.coeff_add,
            poly_mul_coeff_zero_of_right (c0 r).1 (c1 s).1 hs.2.2,
            poly_mul_coeff_zero_of_right (c1 r).1 (c0 s).1 hs.1, add_zero]
      have hP_mul : ∀ a ∈ mS, ∀ b ∈ mS, P (a * b) := fun a ha b hb => by
        dsimp only [P]
        have ha0 := hmS_c0 a ha
        have hb0 := hmS_c0 b hb
        have ha1 := cuspSubalg_coeff_one k (c0 a)
        have hb1 := cuspSubalg_coeff_one k (c0 b)
        have hqa1 := cuspSubalg_coeff_one k (c1 a)
        have hqb1 := cuspSubalg_coeff_one k (c1 b)
        rw [hmul_c0, hmul_c1]
        refine ⟨?_, ?_, ?_⟩
        · change ((c0 a).1 * (c0 b).1 + (c1 a).1 * (c1 b).1 * Polynomial.X ^ 2).coeff 0 = 0
          rw [Polynomial.coeff_add, poly_mul_coeff_zero_of_right (c0 a).1 (c0 b).1 hb0,
            Polynomial.coeff_mul_X_pow', if_neg (by omega), add_zero]
        · change ((c0 a).1 * (c0 b).1 + (c1 a).1 * (c1 b).1 * Polynomial.X ^ 2).coeff 3 = 0
          rw [Polynomial.coeff_add,
            poly_mul_coeff_three_zero_both (c0 a).1 (c0 b).1 ha0 ha1 hb0 hb1,
            Polynomial.coeff_mul_X_pow', if_pos (by omega), show 3 - 2 = 1 by omega,
            poly_mul_coeff_one_zero (c1 a).1 (c1 b).1 hqa1 hqb1, add_zero]
        · change ((c0 a).1 * (c1 b).1 + (c1 a).1 * (c0 b).1).coeff 0 = 0
          rw [Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul]
          simp [ha0, hb0]
      let sqIdeal : Ideal S :=
        { carrier := { s : S | P s }
          add_mem' := fun ha hb => hP_add _ _ ha hb
          zero_mem' := hP_zero
          smul_mem' := fun r s hs => hP_smul r s hs }
      have hle : mS ^ 2 ≤ sqIdeal := by
        rw [pow_two, Ideal.mul_le]
        exact hP_mul
      exact hle
    intro b c hbc
    obtain ⟨_, h3, h0⟩ := hmS_sq _ hbc
    have harg : algebraMap k S b * algebraMap R S t3 + algebraMap k S c * xBar =
        algebraMap R S (algebraMap k R b * t3) + algebraMap R S (algebraMap k R c) * xBar := by
      rw [map_mul (algebraMap R S), IsScalarTower.algebraMap_apply k R S b,
        IsScalarTower.algebraMap_apply k R S c]
    rw [harg] at h3 h0
    rw [hlin_c0] at h3
    rw [hlin_c1] at h0
    constructor
    · simpa [t3, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using h3
    · simpa [Polynomial.coeff_C] using h0
  exact ⟨hfin, ⟨e⟩, hne2, heq2, hsing⟩

end OMA370768

theorem OMA.solution : type_of% @OMA.S_mo_370768.main :=
  ⟨OMA370768.part1, OMA370768.part2, OMA370768.part3⟩
