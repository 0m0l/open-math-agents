import OMAStatements.S_mo_379491
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.Algebra.Field.ULift
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.Ring

namespace Mo379491Proof

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open OMA.S_mo_379491

/-! ### Section 1: Polynomial ring and Koszul syzygy module algebra -/

section PolyKoszul

lemma mvPoly_div_X {k : Type u} [Field k] {m : ℕ} (j : Fin m)
    (f : MvPolynomial (Fin m) k)
    (h0 : ∀ μ : Fin m →₀ ℕ, μ j = 0 → MvPolynomial.coeff μ f = 0) :
    ∃ h : MvPolynomial (Fin m) k, f = MvPolynomial.X j * h := by
  classical
  refine ⟨∑ μ ∈ f.support,
    MvPolynomial.monomial (μ - Finsupp.single j 1) (MvPolynomial.coeff μ f), ?_⟩
  ext ν
  rw [MvPolynomial.coeff_X_mul', MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hν : ν j = 0
  · rw [if_neg (by simp [hν]), h0 ν hν]
  · rw [if_pos (by simp [hν])]
    have hsub : ν - Finsupp.single j 1 + Finsupp.single j 1 = ν := by
      ext a
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases ha : a = j
      · subst ha; simp only [↓reduceIte]; omega
      · simp [Ne.symm ha]
    by_cases hmem : ν ∈ f.support
    · rw [Finset.sum_eq_single ν]
      · simp
      · intro μ hμ hne
        rw [if_neg]
        intro heq
        apply hne
        have hμ0 : μ j ≠ 0 := fun hz ↦ (MvPolynomial.mem_support_iff.mp hμ) (h0 μ hz)
        have hμs : μ - Finsupp.single j 1 + Finsupp.single j 1 = μ := by
          ext a
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases ha : a = j
          · subst ha; simp only [↓reduceIte]; omega
          · simp [Ne.symm ha]
        rw [← hμs, heq, hsub]
      · intro hn; exact absurd hmem hn
    · rw [MvPolynomial.notMem_support_iff.mp hmem, eq_comm]
      refine Finset.sum_eq_zero fun μ hμ ↦ if_neg fun heq ↦ hmem ?_
      have hμ0 : μ j ≠ 0 := fun hz ↦ (MvPolynomial.mem_support_iff.mp hμ) (h0 μ hz)
      have hμs : μ - Finsupp.single j 1 + Finsupp.single j 1 = μ := by
        ext a
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases ha : a = j
        · subst ha; simp only [↓reduceIte]; omega
        · simp [Ne.symm ha]
      rwa [← hsub, ← heq, hμs]

lemma mvPoly_coprime_dvd {k : Type u} [Field k] {m : ℕ} {i j : Fin m} (hij : i ≠ j)
    {f g : MvPolynomial (Fin m) k}
    (h : MvPolynomial.X i * f = MvPolynomial.X j * g) :
    ∃ q : MvPolynomial (Fin m) k, f = MvPolynomial.X j * q := by
  refine mvPoly_div_X j f fun μ hμ ↦ ?_
  have hc := congr_arg (MvPolynomial.coeff (μ + Finsupp.single i 1)) h
  have h1 : MvPolynomial.coeff (μ + Finsupp.single i 1) (MvPolynomial.X i * f) =
      MvPolynomial.coeff μ f := by
    rw [add_comm, MvPolynomial.coeff_X_mul]
  have h2 : MvPolynomial.coeff (μ + Finsupp.single i 1) (MvPolynomial.X j * g) = 0 := by
    rw [MvPolynomial.coeff_X_mul', if_neg]
    simp [Finsupp.single_eq_of_ne hij.symm, hμ]
  exact h1.symm.trans (hc.trans h2)

lemma mvPoly_decomp_finset {k : Type u} [Field k] {m : ℕ} (s : Finset (Fin m))
    (f : MvPolynomial (Fin m) k) :
    ∃ (q : Fin m → MvPolynomial (Fin m) k) (r : MvPolynomial (Fin m) k),
      f = (∑ b ∈ s, MvPolynomial.X b * q b) + r ∧
        ∀ μ : Fin m →₀ ℕ, MvPolynomial.coeff μ r ≠ 0 → ∀ b ∈ s, μ b = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, f, by simp, fun _ _ _ hb ↦ absurd hb (Finset.notMem_empty _)⟩
  | @insert a s has ih =>
    obtain ⟨q, r, hfr, hr⟩ := ih
    let r₀ : MvPolynomial (Fin m) k :=
      ∑ μ ∈ r.support with μ a = 0, MvPolynomial.monomial μ (MvPolynomial.coeff μ r)
    have hr₀_coeff : ∀ μ, MvPolynomial.coeff μ r₀ =
        if μ a = 0 then MvPolynomial.coeff μ r else 0 := by
      intro μ
      simp only [r₀, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      by_cases hμa : μ a = 0
      · rw [if_pos hμa]
        by_cases hμr : μ ∈ r.support
        · rw [Finset.sum_eq_single μ]
          · simp
          · intro ν _ hne; exact if_neg hne
          · intro hn; exact absurd (Finset.mem_filter.mpr ⟨hμr, hμa⟩) hn
        · rw [MvPolynomial.notMem_support_iff.mp hμr]
          exact Finset.sum_eq_zero fun ν hν ↦
            if_neg fun heq : ν = μ ↦ hμr (heq ▸ (Finset.mem_filter.mp hν).1)
      · rw [if_neg hμa]
        exact Finset.sum_eq_zero fun ν hν ↦
          if_neg fun heq : ν = μ ↦ hμa (heq ▸ (Finset.mem_filter.mp hν).2)
    obtain ⟨qa, hqa⟩ : ∃ qa, r - r₀ = MvPolynomial.X a * qa := by
      refine mvPoly_div_X a (r - r₀) fun μ hμ ↦ ?_
      rw [MvPolynomial.coeff_sub, hr₀_coeff, if_pos hμ, sub_self]
    refine ⟨Function.update q a qa, r₀, ?_, ?_⟩
    · rw [Finset.sum_insert has, Function.update_self]
      have hsum : ∑ b ∈ s, MvPolynomial.X b * Function.update q a qa b =
          ∑ b ∈ s, MvPolynomial.X b * q b :=
        Finset.sum_congr rfl fun b hb ↦ by
          rw [Function.update_of_ne (fun h : b = a ↦ has (h ▸ hb))]
      rw [hsum, hfr, ← hqa]
      ring
    · intro μ hμ b hb
      rw [hr₀_coeff] at hμ
      by_cases hμa : μ a = 0
      · rw [if_pos hμa] at hμ
        rcases Finset.mem_insert.mp hb with rfl | hbs
        · exact hμa
        · exact hr μ hμ b hbs
      · exact absurd (if_neg hμa) hμ

noncomputable def koszulVec (k : Type u) [Field k] (m : ℕ) (i j : Fin m) :
    Fin m → MvPolynomial (Fin m) k :=
  fun r ↦ (if r = i then MvPolynomial.X j else 0) - (if r = j then MvPolynomial.X i else 0)

lemma koszulVec_sum_zero (k : Type u) [Field k] (m : ℕ) (i j : Fin m) :
    ∑ r : Fin m, MvPolynomial.X r * koszulVec k m i j r = 0 := by
  simp only [koszulVec, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

lemma koszul_exact_aux {k : Type u} [Field k] {m : ℕ} :
    ∀ (c : ℕ) (s : Finset (Fin m)) (_ : s.card = c)
      (d : Fin m → MvPolynomial (Fin m) k),
      (∀ i, i ∉ s → d i = 0) →
      ∑ r : Fin m, MvPolynomial.X r * d r = 0 →
      d ∈ Submodule.span (MvPolynomial (Fin m) k)
        (Set.range fun p : Fin m × Fin m ↦ koszulVec k m p.1 p.2)
  | 0, s, hc, d, hsupp, _ => by
    have hs : s = ∅ := Finset.card_eq_zero.mp hc
    have hd : d = 0 := funext fun i ↦ hsupp i (by simp [hs])
    rw [hd]
    exact Submodule.zero_mem _
  | c + 1, s, hc, d, hsupp, hsum => by
    classical
    obtain ⟨a, has⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    let s' := s.erase a
    have hcs' : s'.card = c := by
      have hcard : s'.card + 1 = s.card := Finset.card_erase_add_one has
      omega
    obtain ⟨q, r, hda, hr⟩ := mvPoly_decomp_finset s' (d a)
    have hsum_s : ∑ i ∈ s, MvPolynomial.X i * d i = 0 := by
      rw [← hsum]
      refine Finset.sum_subset (Finset.subset_univ s) fun i _ his ↦ ?_
      rw [hsupp i his, mul_zero]
    have hr0 : r = 0 := by
      have heq : MvPolynomial.X a * r =
          -(∑ b ∈ s', MvPolynomial.X b * (d b + MvPolynomial.X a * q b)) := by
        have h1 : ∑ i ∈ s, MvPolynomial.X i * d i =
            MvPolynomial.X a * d a + ∑ b ∈ s', MvPolynomial.X b * d b :=
          (Finset.add_sum_erase s (fun i ↦ MvPolynomial.X i * d i) has).symm
        rw [h1, hda, mul_add, Finset.mul_sum] at hsum_s
        have h2 : ∑ b ∈ s', MvPolynomial.X a * (MvPolynomial.X b * q b) +
            ∑ b ∈ s', MvPolynomial.X b * d b =
            ∑ b ∈ s', MvPolynomial.X b * (d b + MvPolynomial.X a * q b) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun b _ ↦ by ring
        have h3 : MvPolynomial.X a * r + (∑ b ∈ s', MvPolynomial.X a * (MvPolynomial.X b * q b) +
            ∑ b ∈ s', MvPolynomial.X b * d b) = 0 := by linear_combination hsum_s
        rw [h2] at h3
        exact eq_neg_of_add_eq_zero_left h3
      ext μ
      rw [MvPolynomial.coeff_zero]
      by_contra hμ
      have hμb := hr μ hμ
      have hc1 := congr_arg (MvPolynomial.coeff (μ + Finsupp.single a 1)) heq
      have hlhs : MvPolynomial.coeff (μ + Finsupp.single a 1) (MvPolynomial.X a * r) =
          MvPolynomial.coeff μ r := by
        rw [add_comm, MvPolynomial.coeff_X_mul]
      have hrhs : MvPolynomial.coeff (μ + Finsupp.single a 1)
          (-(∑ b ∈ s', MvPolynomial.X b * (d b + MvPolynomial.X a * q b))) = 0 := by
        rw [MvPolynomial.coeff_neg, MvPolynomial.coeff_sum, Finset.sum_eq_zero, neg_zero]
        intro b hb
        have hba : b ≠ a := Finset.ne_of_mem_erase hb
        rw [MvPolynomial.coeff_X_mul', if_neg]
        simp [Finsupp.single_eq_of_ne hba, hμb b hb]
      exact hμ (hlhs.symm.trans (hc1.trans hrhs))
    rw [hr0, add_zero] at hda
    let w : Fin m → MvPolynomial (Fin m) k := ∑ b ∈ s', q b • koszulVec k m a b
    have hw_mem : w ∈ Submodule.span (MvPolynomial (Fin m) k)
        (Set.range fun p : Fin m × Fin m ↦ koszulVec k m p.1 p.2) :=
      Submodule.sum_mem _ fun b _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a, b), rfl⟩)
    let d' : Fin m → MvPolynomial (Fin m) k := d - w
    have hd'_supp : ∀ i, i ∉ s' → d' i = 0 := by
      intro i hi
      simp only [d', w, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, koszulVec]
      by_cases hia : i = a
      · rw [hia]
        have hwa : ∑ b ∈ s', q b *
            ((if a = a then MvPolynomial.X b else 0) -
              (if a = b then MvPolynomial.X a else 0)) =
            ∑ b ∈ s', MvPolynomial.X b * q b :=
          Finset.sum_congr rfl fun b hb ↦ by
            have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
            simp [hab, mul_comm]
        rw [hwa, hda, sub_self]
      · have his : i ∉ s := fun hs ↦ hi (Finset.mem_erase.mpr ⟨hia, hs⟩)
        rw [hsupp i his, zero_sub, neg_eq_zero]
        refine Finset.sum_eq_zero fun b hb ↦ ?_
        have hib : i ≠ b := fun h ↦ hi (h ▸ hb)
        simp [hia, hib]
    have hd'_sum : ∑ i : Fin m, MvPolynomial.X i * d' i = 0 := by
      simp only [d', Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hsum, zero_sub, neg_eq_zero]
      simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have : ∑ x : Fin m, MvPolynomial.X x * (q b * koszulVec k m a b x) =
          q b * ∑ x : Fin m, MvPolynomial.X x * koszulVec k m a b x := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
      rw [this, koszulVec_sum_zero, mul_zero]
    have hd'_mem := koszul_exact_aux c s' hcs' d' hd'_supp hd'_sum
    have hdeq : d = d' + w := by simp [d']
    rw [hdeq]
    exact Submodule.add_mem _ hd'_mem hw_mem

lemma koszul_exact {k : Type u} [Field k] {m : ℕ}
    (d : Fin m → MvPolynomial (Fin m) k)
    (hsum : ∑ r : Fin m, MvPolynomial.X r * d r = 0) :
    d ∈ Submodule.span (MvPolynomial (Fin m) k)
      (Set.range fun p : Fin m × Fin m ↦ koszulVec k m p.1 p.2) :=
  koszul_exact_aux Finset.univ.card Finset.univ rfl d
    (fun _ hi ↦ absurd (Finset.mem_univ _) hi) hsum

lemma koszul_three_term (k : Type u) [Field k] (m : ℕ) (a b c : Fin m) :
    (MvPolynomial.X a : MvPolynomial (Fin m) k) • koszulVec k m b c -
      (MvPolynomial.X b : MvPolynomial (Fin m) k) • koszulVec k m a c +
      (MvPolynomial.X c : MvPolynomial (Fin m) k) • koszulVec k m a b = 0 := by
  funext r
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, koszulVec]
  split_ifs <;> ring

noncomputable def syzSubmod (k : Type u) [Field k] (n : ℕ) :
    Submodule (MvPolynomial (Fin n) k) (Fin n → MvPolynomial (Fin n) k) where
  carrier := {f | ∑ r : Fin n, MvPolynomial.X r * f r = 0}
  zero_mem' := by simp
  add_mem' {f g} hf hg := by
    change ∑ r : Fin n, MvPolynomial.X r * (f r + g r) = 0
    simp only [mul_add, Finset.sum_add_distrib]
    rw [hf, hg, add_zero]
  smul_mem' c {f} hf := by
    change ∑ r : Fin n, MvPolynomial.X r * (c * f r) = 0
    have h1 : ∑ r : Fin n, MvPolynomial.X r * (c * f r) =
        c * ∑ r : Fin n, MvPolynomial.X r * f r := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [h1, hf, mul_zero]

noncomputable def koszulGen (k : Type u) [Field k] (n : ℕ) (p : Fin n × Fin n) :
    syzSubmod k n :=
  ⟨koszulVec k n p.1 p.2, koszulVec_sum_zero k n p.1 p.2⟩

lemma span_koszulGen (k : Type u) [Field k] (n : ℕ) :
    Submodule.span (MvPolynomial (Fin n) k) (Set.range (koszulGen k n)) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨d, hd⟩ -
  have hmem := koszul_exact d hd
  have himg : Submodule.map (syzSubmod k n).subtype
      (Submodule.span (MvPolynomial (Fin n) k) (Set.range (koszulGen k n))) =
      Submodule.span (MvPolynomial (Fin n) k)
        (Set.range fun p : Fin n × Fin n ↦ koszulVec k n p.1 p.2) := by
    rw [LinearMap.map_span]
    congr 1
    ext x
    simp [koszulGen]
  obtain ⟨y, hy, hyx⟩ := himg.symm ▸ hmem
  have : y = ⟨d, hd⟩ := Subtype.ext hyx
  exact this ▸ hy

noncomputable def syzLocSubmod (k : Type u) [Field k] (n : ℕ)
    (s : MvPolynomial (Fin n) k) :
    Submodule (Localization.Away s) (Fin n → Localization.Away s) where
  carrier := {g | ∑ r : Fin n,
    algebraMap (MvPolynomial (Fin n) k) (Localization.Away s) (MvPolynomial.X r) * g r = 0}
  zero_mem' := by simp
  add_mem' {f g} hf hg := by
    change ∑ r : Fin n, _ * (f r + g r) = 0
    simp only [mul_add, Finset.sum_add_distrib]
    rw [hf, hg, add_zero]
  smul_mem' c {f} hf := by
    change ∑ r : Fin n, _ * (c * f r) = 0
    have h1 : ∑ r : Fin n,
        algebraMap (MvPolynomial (Fin n) k) (Localization.Away s) (MvPolynomial.X r) * (c * f r) =
        c * ∑ r : Fin n,
          algebraMap (MvPolynomial (Fin n) k) (Localization.Away s) (MvPolynomial.X r) * f r := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [h1, hf, mul_zero]

noncomputable def syzToLoc (k : Type u) [Field k] (n : ℕ) (s : MvPolynomial (Fin n) k) :
    syzSubmod k n →ₗ[MvPolynomial (Fin n) k] syzLocSubmod k n s where
  toFun f := ⟨fun r ↦ algebraMap (MvPolynomial (Fin n) k) (Localization.Away s) (f.1 r), by
    change ∑ r : Fin n, algebraMap (MvPolynomial (Fin n) k) (Localization.Away s)
      (MvPolynomial.X r) * algebraMap (MvPolynomial (Fin n) k) (Localization.Away s) (f.1 r) = 0
    simp_rw [← map_mul, ← map_sum]
    rw [f.2, map_zero]⟩
  map_add' f g := Subtype.ext (funext fun r ↦ map_add _ (f.1 r) (g.1 r))
  map_smul' c f := Subtype.ext (funext fun r ↦ by
    change algebraMap (MvPolynomial (Fin n) k) (Localization.Away s) (c * f.1 r) =
      c • algebraMap (MvPolynomial (Fin n) k) (Localization.Away s) (f.1 r)
    rw [Algebra.smul_def, map_mul])

lemma syzToLoc_isLocalized (k : Type u) [Field k] (n : ℕ) (s : MvPolynomial (Fin n) k) :
    IsLocalizedModule (Submonoid.powers s) (syzToLoc k n s) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, m, rfl⟩
    have hu : IsUnit (algebraMap (MvPolynomial (Fin n) k) (Localization.Away s) (s ^ m)) :=
      IsLocalization.map_units (Localization.Away s) (⟨s ^ m, m, rfl⟩ : Submonoid.powers s)
    obtain ⟨u, hu'⟩ := hu
    refine ⟨⟨{
      toFun := fun g ↦ u.1 • g
      map_add' := fun a b ↦ smul_add u.1 a b
      map_smul' := fun c a ↦ Subtype.ext (funext fun r ↦ by
        change u.1 * (c • a.1 r) = c • (u.1 * a.1 r); simp only [Algebra.smul_def]; ring) }, {
      toFun := fun g ↦ (↑u⁻¹ : Localization.Away s) • g
      map_add' := fun a b ↦ smul_add _ a b
      map_smul' := fun c a ↦ Subtype.ext (funext fun r ↦ by
        change (↑u⁻¹ : Localization.Away s) * (c • a.1 r) =
          c • ((↑u⁻¹ : Localization.Away s) * a.1 r)
        simp only [Algebra.smul_def]; ring) },
      by ext g r; change u.1 * ((↑u⁻¹ : Localization.Away s) * g.1 r) = g.1 r
         rw [← mul_assoc, u.mul_inv, one_mul],
      by ext g r; change (↑u⁻¹ : Localization.Away s) * (u.1 * g.1 r) = g.1 r
         rw [← mul_assoc, u.inv_mul, one_mul]⟩,
      by ext g r; change u.1 * g.1 r = (s ^ m) • g.1 r; rw [Algebra.smul_def, hu']⟩
  · intro g
    have hsurj : ∀ r : Fin n, ∃ p : MvPolynomial (Fin n) k × Submonoid.powers s,
        g.1 r * algebraMap _ _ p.2.1 = algebraMap _ _ p.1 := fun r ↦
      IsLocalization.surj (Submonoid.powers s) (g.1 r)
    choose p hnd using hsurj
    have hpe : ∀ r : Fin n, ∃ e : ℕ, s ^ e = (p r).2.1 := fun r ↦ (p r).2.2
    choose e he using hpe
    let E : ℕ := ∑ r : Fin n, e r
    let f₀ : Fin n → MvPolynomial (Fin n) k := fun r ↦ s ^ (E - e r) * (p r).1
    have hf₀ : ∀ r : Fin n,
        algebraMap (MvPolynomial (Fin n) k) (Localization.Away s) (s ^ E) * g.1 r =
          algebraMap _ _ (f₀ r) := by
      intro r
      have hle : e r ≤ E := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
      have hpow : s ^ E = s ^ (E - e r) * (p r).2.1 := by
        rw [← he r, ← pow_add, Nat.sub_add_cancel hle]
      rw [hpow, map_mul, mul_assoc, mul_comm (algebraMap _ _ (p r).2.1), hnd r, ← map_mul]
    have hsum0 : algebraMap (MvPolynomial (Fin n) k) (Localization.Away s)
        (∑ r : Fin n, MvPolynomial.X r * f₀ r) = 0 := by
      rw [map_sum]
      have h1 : ∑ r : Fin n,
          algebraMap (MvPolynomial (Fin n) k) (Localization.Away s) (MvPolynomial.X r * f₀ r) =
          algebraMap (MvPolynomial (Fin n) k) (Localization.Away s) (s ^ E) *
            ∑ r : Fin n, algebraMap (MvPolynomial (Fin n) k) (Localization.Away s)
              (MvPolynomial.X r) * g.1 r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [map_mul, ← hf₀ r]; ring
      rw [h1, g.2, mul_zero]
    obtain ⟨⟨_, c, rfl⟩, hc⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers s) (Localization.Away s) _).mp hsum0
    refine ⟨⟨⟨fun r ↦ s ^ c * f₀ r, ?_⟩, ⟨s ^ (c + E), c + E, rfl⟩⟩, ?_⟩
    · change ∑ r : Fin n, MvPolynomial.X r * (s ^ c * f₀ r) = 0
      have h1 : ∑ r : Fin n, MvPolynomial.X r * (s ^ c * f₀ r) =
          s ^ c * ∑ r : Fin n, MvPolynomial.X r * f₀ r := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      rw [h1, hc]
    · refine Subtype.ext (funext fun r ↦ ?_)
      change (s ^ (c + E)) • g.1 r =
        algebraMap (MvPolynomial (Fin n) k) (Localization.Away s) (s ^ c * f₀ r)
      rw [Algebra.smul_def, pow_add, map_mul, mul_assoc, hf₀ r, ← map_mul]
  · intro f₁ f₂ h
    have h' : ∀ r : Fin n,
        algebraMap (MvPolynomial (Fin n) k) (Localization.Away s) (f₁.1 r) =
          algebraMap (MvPolynomial (Fin n) k) (Localization.Away s) (f₂.1 r) :=
      fun r ↦ congr_fun (congr_arg Subtype.val h) r
    choose t ht using fun r : Fin n ↦
      (IsLocalization.eq_iff_exists (Submonoid.powers s) (Localization.Away s)).mp (h' r)
    have hte : ∀ r : Fin n, ∃ e : ℕ, s ^ e = (t r).1 := fun r ↦ (t r).2
    choose e he using hte
    let E : ℕ := ∑ r : Fin n, e r
    refine ⟨⟨s ^ E, E, rfl⟩, Subtype.ext (funext fun r ↦ ?_)⟩
    change s ^ E * f₁.1 r = s ^ E * f₂.1 r
    have hle : e r ≤ E := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
    have hpow : s ^ E = s ^ (E - e r) * t r := by
      rw [← he r, ← pow_add, Nat.sub_add_cancel hle]
    rw [hpow, mul_assoc, ht r, mul_assoc]

lemma mvPoly_loc_coprime_dvd {k : Type u} [Field k] {m : ℕ}
    {s : MvPolynomial (Fin m) k} (hs : s ≠ 0) {i j : Fin m} (hij : i ≠ j)
    {u v : Localization.Away s}
    (h : algebraMap (MvPolynomial (Fin m) k) (Localization.Away s) (MvPolynomial.X i) * u =
      algebraMap (MvPolynomial (Fin m) k) (Localization.Away s) (MvPolynomial.X j) * v) :
    ∃ w : Localization.Away s,
      u = algebraMap (MvPolynomial (Fin m) k) (Localization.Away s) (MvPolynomial.X j) * w := by
  let R := MvPolynomial (Fin m) k
  have hmem : Submonoid.powers s ≤ nonZeroDivisors R := by
    rw [Submonoid.powers_le]; exact mem_nonZeroDivisors_of_ne_zero hs
  have hinj : Function.Injective (algebraMap R (Localization.Away s)) :=
    IsLocalization.injective (Localization.Away s) hmem
  obtain ⟨⟨a, da⟩, ha⟩ := IsLocalization.surj (Submonoid.powers s) u
  obtain ⟨ea, hea⟩ := da.2
  obtain ⟨⟨b, db⟩, hb⟩ := IsLocalization.surj (Submonoid.powers s) v
  obtain ⟨eb, heb⟩ := db.2
  have ha' : u * algebraMap (MvPolynomial (Fin m) k) (Localization.Away s) (s ^ ea) =
      algebraMap (MvPolynomial (Fin m) k) (Localization.Away s) a := by
    dsimp at hea; rw [hea]; exact ha
  have hb' : v * algebraMap (MvPolynomial (Fin m) k) (Localization.Away s) (s ^ eb) =
      algebraMap (MvPolynomial (Fin m) k) (Localization.Away s) b := by
    dsimp at heb; rw [heb]; exact hb
  have heq : MvPolynomial.X i * (s ^ eb * a) = MvPolynomial.X j * (s ^ ea * b) := by
    apply hinj
    simp only [map_mul]
    calc algebraMap _ (Localization.Away s) (MvPolynomial.X i) *
          (algebraMap _ _ (s ^ eb) * algebraMap _ _ a)
        = algebraMap _ _ (s ^ eb) *
            (algebraMap _ _ (MvPolynomial.X i) * (u * algebraMap _ _ (s ^ ea))) := by
          rw [ha']; ring
      _ = algebraMap _ _ (s ^ eb) * (algebraMap _ _ (s ^ ea) *
            (algebraMap _ _ (MvPolynomial.X i) * u)) := by ring
      _ = algebraMap _ _ (s ^ eb) * (algebraMap _ _ (s ^ ea) *
            (algebraMap _ _ (MvPolynomial.X j) * v)) := by rw [h]
      _ = algebraMap _ _ (MvPolynomial.X j) *
            (algebraMap _ _ (s ^ ea) * (v * algebraMap _ _ (s ^ eb))) := by ring
      _ = algebraMap _ _ (MvPolynomial.X j) *
            (algebraMap _ _ (s ^ ea) * algebraMap _ _ b) := by rw [hb']
  obtain ⟨q, hq⟩ := mvPoly_coprime_dvd hij heq
  let den : Submonoid.powers s := ⟨s ^ (ea + eb), ⟨ea + eb, rfl⟩⟩
  refine ⟨IsLocalization.mk' (Localization.Away s) q den, ?_⟩
  have hunit : IsUnit
      (algebraMap (MvPolynomial (Fin m) k) (Localization.Away s) (s ^ (ea + eb))) :=
    IsLocalization.map_units (Localization.Away s) den
  apply hunit.mul_right_cancel
  calc u * algebraMap _ _ (s ^ (ea + eb))
      = (u * algebraMap _ _ (s ^ ea)) * algebraMap _ _ (s ^ eb) := by
        rw [pow_add, map_mul, mul_assoc]
    _ = algebraMap _ _ (s ^ eb * a) := by rw [ha', map_mul, mul_comm]
    _ = algebraMap _ _ (MvPolynomial.X j) * algebraMap _ _ q := by rw [hq, map_mul]
    _ = algebraMap _ _ (MvPolynomial.X j) *
          (IsLocalization.mk' (Localization.Away s) q den *
            algebraMap _ _ (s ^ (ea + eb))) := by
        rw [IsLocalization.mk'_spec]
    _ = _ := by ring

lemma syzLoc_dual_rep (k : Type u) [Field k] {n : ℕ} (hn : 3 ≤ n)
    {s : MvPolynomial (Fin n) k} (hs : s ≠ 0)
    (lam : Module.Dual (Localization.Away s) (syzLocSubmod k n s)) :
    ∃ a : Fin n → Localization.Away s,
      ∀ g : syzLocSubmod k n s, lam g = ∑ r : Fin n, a r * g.1 r := by
  let R := MvPolynomial (Fin n) k
  let Rs := Localization.Away s
  have hmem : Submonoid.powers s ≤ nonZeroDivisors R :=
    by rw [Submonoid.powers_le]; exact mem_nonZeroDivisors_of_ne_zero hs
  have hinj : Function.Injective (algebraMap R Rs) := IsLocalization.injective Rs hmem
  have : IsDomain Rs := IsLocalization.isDomain_localization hmem
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := fun h ↦ by simpa [i0, i1] using congr_arg Fin.val h
  have h12 : i1 ≠ i2 := fun h ↦ by simpa [i1, i2] using congr_arg Fin.val h
  have h02 : i0 ≠ i2 := fun h ↦ by simpa [i0, i2] using congr_arg Fin.val h
  let e : Fin n → Fin n → syzLocSubmod k n s := fun p q ↦ syzToLoc k n s (koszulGen k n (p, q))
  have h3 : ∀ a b c : Fin n,
      algebraMap R Rs (MvPolynomial.X a) • e b c -
        algebraMap R Rs (MvPolynomial.X b) • e a c +
        algebraMap R Rs (MvPolynomial.X c) • e a b = 0 := by
    intro a b c
    ext r
    simp only [e, syzToLoc, koszulGen, LinearMap.coe_mk, AddHom.coe_mk,
      Submodule.coe_add, Submodule.coe_sub, SetLike.val_smul, Submodule.coe_zero,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    have ht := congr_fun (koszul_three_term k n a b c) r
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at ht
    change algebraMap R Rs _ * algebraMap R Rs _ - algebraMap R Rs _ * algebraMap R Rs _ +
      algebraMap R Rs _ * algebraMap R Rs _ = 0
    rw [← map_mul, ← map_mul, ← map_mul, ← map_sub, ← map_add, ht, map_zero]
  obtain ⟨⟨v01, d01⟩, hv01'⟩ := IsLocalization.surj (Submonoid.powers s) (lam (e i0 i1))
  obtain ⟨m01, hm01⟩ := d01.2
  have hv01 : lam (e i0 i1) * algebraMap R Rs (s ^ m01) = algebraMap R Rs v01 := by
    simpa [hm01] using hv01'
  obtain ⟨⟨v02, d02⟩, hv02'⟩ := IsLocalization.surj (Submonoid.powers s) (lam (e i0 i2))
  obtain ⟨m02, hm02⟩ := d02.2
  have hv02 : lam (e i0 i2) * algebraMap R Rs (s ^ m02) = algebraMap R Rs v02 := by
    simpa [hm02] using hv02'
  obtain ⟨⟨v12, d12⟩, hv12'⟩ := IsLocalization.surj (Submonoid.powers s) (lam (e i1 i2))
  obtain ⟨m12, hm12⟩ := d12.2
  have hv12 : lam (e i1 i2) * algebraMap R Rs (s ^ m12) = algebraMap R Rs v12 := by
    simpa [hm12] using hv12'
  let M : ℕ := m01 + m02 + m12
  let u01 : R := s ^ (m02 + m12) * v01
  let u02 : R := s ^ (m01 + m12) * v02
  let u12 : R := s ^ (m01 + m02) * v12
  have hu01 : lam (e i0 i1) * algebraMap R Rs (s ^ M) = algebraMap R Rs u01 := by
    have : s ^ M = s ^ m01 * s ^ (m02 + m12) := by simp only [M, ← pow_add]; congr 1; omega
    rw [this, map_mul, ← mul_assoc, hv01]; simp only [u01, map_mul, mul_comm]
  have hu02 : lam (e i0 i2) * algebraMap R Rs (s ^ M) = algebraMap R Rs u02 := by
    have : s ^ M = s ^ m02 * s ^ (m01 + m12) := by simp only [M, ← pow_add]; congr 1; omega
    rw [this, map_mul, ← mul_assoc, hv02]; simp only [u02, map_mul, mul_comm]
  have hu12 : lam (e i1 i2) * algebraMap R Rs (s ^ M) = algebraMap R Rs u12 := by
    have : s ^ M = s ^ m12 * s ^ (m01 + m02) := by simp only [M, ← pow_add]; congr 1; omega
    rw [this, map_mul, ← mul_assoc, hv12]; simp only [u12, map_mul, mul_comm]
  have hrel : MvPolynomial.X i2 * u01 - MvPolynomial.X i1 * u02 +
      MvPolynomial.X i0 * u12 = 0 := by
    apply hinj
    simp only [map_add, map_sub, map_mul, map_zero, ← hu01, ← hu02, ← hu12]
    have hlam := congr_arg lam (h3 i0 i1 i2)
    simp only [map_add, map_sub, map_smul, map_zero, smul_eq_mul] at hlam
    linear_combination hlam * algebraMap R Rs (s ^ M)
  obtain ⟨q1, r1, hqr1, hr1⟩ := mvPoly_decomp_finset {i0} u01
  obtain ⟨q2, r2, hqr2, hr2⟩ := mvPoly_decomp_finset {i0} u02
  simp only [Finset.sum_singleton] at hqr1 hqr2
  have hrr : MvPolynomial.X i2 * r1 = MvPolynomial.X i1 * r2 := by
    have hd : MvPolynomial.X i2 * r1 - MvPolynomial.X i1 * r2 =
        -(MvPolynomial.X i0 *
          (MvPolynomial.X i2 * q1 i0 - MvPolynomial.X i1 * q2 i0 + u12)) := by
      rw [hqr1, hqr2] at hrel
      linear_combination hrel
    rw [← sub_eq_zero]
    ext μ
    rw [MvPolynomial.coeff_zero]
    by_cases hμ0 : μ i0 = 0
    · rw [hd, MvPolynomial.coeff_neg, MvPolynomial.coeff_X_mul', if_neg (by simp [hμ0]), neg_zero]
    · rw [MvPolynomial.coeff_sub]
      have hc1 : MvPolynomial.coeff μ (MvPolynomial.X i2 * r1) = 0 := by
        rw [MvPolynomial.coeff_X_mul']
        split_ifs with h2
        · by_contra hne
          refine hμ0 ?_
          have h20 := hr1 (μ - Finsupp.single i2 1) hne i0 (Finset.mem_singleton_self i0)
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne h02, Nat.sub_zero] at h20
          exact h20
        · rfl
      have hc2 : MvPolynomial.coeff μ (MvPolynomial.X i1 * r2) = 0 := by
        rw [MvPolynomial.coeff_X_mul']
        split_ifs with h1
        · by_contra hne
          refine hμ0 ?_
          have h10 := hr2 (μ - Finsupp.single i1 1) hne i0 (Finset.mem_singleton_self i0)
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne h01, Nat.sub_zero] at h10
          exact h10
        · rfl
      rw [hc1, hc2, sub_self]
  obtain ⟨c0, hc0⟩ := mvPoly_coprime_dvd h12.symm hrr
  let sm : Submonoid.powers s := ⟨s ^ M, ⟨M, rfl⟩⟩
  let a0 : Rs := IsLocalization.mk' Rs c0 sm
  let a1 : Rs := IsLocalization.mk' Rs (-q1 i0) sm
  have ha01 : lam (e i0 i1) =
      algebraMap R Rs (MvPolynomial.X i1) * a0 -
        algebraMap R Rs (MvPolynomial.X i0) * a1 := by
    have hu : IsUnit (algebraMap R Rs (s ^ M)) := IsLocalization.map_units Rs sm
    apply hu.mul_right_cancel
    rw [hu01, hqr1, hc0, sub_mul, mul_assoc, mul_assoc]
    have hs0 : a0 * algebraMap R Rs (s ^ M) = algebraMap R Rs c0 :=
      IsLocalization.mk'_spec Rs c0 sm
    have hs1 : a1 * algebraMap R Rs (s ^ M) = algebraMap R Rs (-q1 i0) :=
      IsLocalization.mk'_spec Rs (-q1 i0) sm
    rw [hs0, hs1, map_add, map_mul, map_mul, map_neg]
    ring
  have hex : ∀ r : Fin n, ∃ ar : Rs,
      lam (e i0 r) = algebraMap R Rs (MvPolynomial.X r) * a0 -
        algebraMap R Rs (MvPolynomial.X i0) * ar := by
    intro r
    have hlam := congr_arg lam (h3 i0 i1 r)
    simp only [map_add, map_sub, map_smul, map_zero, smul_eq_mul] at hlam
    have hcop : algebraMap R Rs (MvPolynomial.X i1) *
        (algebraMap R Rs (MvPolynomial.X r) * a0 - lam (e i0 r)) =
        algebraMap R Rs (MvPolynomial.X i0) *
          (algebraMap R Rs (MvPolynomial.X r) * a1 - lam (e i1 r)) := by
      rw [ha01] at hlam
      linear_combination hlam
    obtain ⟨ar, har⟩ := mvPoly_loc_coprime_dvd hs h01.symm hcop
    exact ⟨ar, by linear_combination -har⟩
  choose a ha using hex
  refine ⟨a, fun g ↦ ?_⟩
  have hdecomp : (-algebraMap R Rs (MvPolynomial.X i0)) • g =
      ∑ r : Fin n, g.1 r • e i0 r := by
    ext p
    simp only [SetLike.val_smul, Submodule.coe_sum, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, e, syzToLoc, koszulGen, LinearMap.coe_mk, AddHom.coe_mk, koszulVec,
      map_sub, mul_sub, Finset.sum_sub_distrib]
    by_cases hp : p = i0
    · subst hp
      have h1 : ∑ r : Fin n, g.1 r *
          algebraMap R Rs (if i0 = i0 then MvPolynomial.X r else 0) = 0 := by
        simp only [↓reduceIte, mul_comm (g.1 _)]
        exact g.2
      have h2 : ∑ r : Fin n, g.1 r *
          algebraMap R Rs (if i0 = r then MvPolynomial.X i0 else 0) =
          algebraMap R Rs (MvPolynomial.X i0) * g.1 i0 := by
        rw [Finset.sum_eq_single i0]
        · simp only [↓reduceIte, mul_comm]
        · intro r _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ i0) h
      rw [h1, h2]; ring
    · have h1 : ∑ r : Fin n, g.1 r *
          algebraMap R Rs (if p = i0 then MvPolynomial.X r else 0) = 0 := by
        simp [hp]
      have h2 : ∑ r : Fin n, g.1 r *
          algebraMap R Rs (if p = r then MvPolynomial.X i0 else 0) =
          algebraMap R Rs (MvPolynomial.X i0) * g.1 p := by
        rw [Finset.sum_eq_single p]
        · simp only [↓reduceIte, mul_comm]
        · intro r _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ p) h
      rw [h1, h2]; ring
  have hY0 : -algebraMap R Rs (MvPolynomial.X i0) ≠ 0 :=
    neg_ne_zero.mpr fun hz ↦
      MvPolynomial.X_ne_zero i0 (hinj (hz.trans (map_zero _).symm))
  apply mul_left_cancel₀ hY0
  have hlam := congr_arg lam hdecomp
  rw [map_smul, map_sum, smul_eq_mul] at hlam
  simp_rw [map_smul, smul_eq_mul] at hlam
  rw [hlam]
  simp_rw [ha]
  have hcalc : ∑ r : Fin n, g.1 r *
      (algebraMap R Rs (MvPolynomial.X r) * a0 -
        algebraMap R Rs (MvPolynomial.X i0) * a r) =
      a0 * (∑ r : Fin n, algebraMap R Rs (MvPolynomial.X r) * g.1 r) +
        (-algebraMap R Rs (MvPolynomial.X i0)) * ∑ r : Fin n, a r * g.1 r := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hcalc, g.2, mul_zero, zero_add]

/-- The quotient homomorphism `k[Y_0, ..., Y_{n-1}] →+* k[Z_0, ..., Z_{n-2}]` setting `Y_0 = 0`. -/
noncomputable def quotZeroHom (k : Type u) [Field k] (n : ℕ) :
    MvPolynomial (Fin n) k →+* MvPolynomial (Fin (n - 1)) k :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun r : Fin n ↦
    if hr : r.1 = 0 then 0 else MvPolynomial.X ⟨r.1 - 1, by omega⟩

lemma quotZeroHom_X_zero (k : Type u) [Field k] {n : ℕ} (hn : 1 ≤ n) :
    quotZeroHom k n (MvPolynomial.X ⟨0, hn⟩) = 0 := by
  simp only [quotZeroHom, MvPolynomial.eval₂Hom_X']
  exact dif_pos trivial

lemma quotZeroHom_X_succ (k : Type u) [Field k] {n : ℕ} (_ : 1 ≤ n) (j : Fin (n - 1)) :
    quotZeroHom k n (MvPolynomial.X ⟨j.1 + 1, by omega⟩) = MvPolynomial.X j := by
  simp only [quotZeroHom, MvPolynomial.eval₂Hom_X', Nat.succ_ne_zero, ↓reduceDIte]
  rfl

lemma quotZeroHom_surjective (k : Type u) [Field k] {n : ℕ} (hn : 1 ≤ n) :
    Function.Surjective (quotZeroHom k n) := by
  let sec : MvPolynomial (Fin (n - 1)) k →+* MvPolynomial (Fin n) k :=
    MvPolynomial.eval₂Hom MvPolynomial.C fun j : Fin (n - 1) ↦
      MvPolynomial.X ⟨j.1 + 1, by omega⟩
  have hcomp : (quotZeroHom k n).comp sec = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext'
    · ext c; simp [quotZeroHom, sec]
    · intro j; simp [sec, quotZeroHom_X_succ k hn j]
  exact fun y ↦ ⟨sec y, RingHom.congr_fun hcomp y⟩

lemma ker_quotZeroHom (k : Type u) [Field k] {n : ℕ} (hn : 1 ≤ n) :
    RingHom.ker (quotZeroHom k n) =
      Ideal.span ({MvPolynomial.X (⟨0, hn⟩ : Fin n)} : Set (MvPolynomial (Fin n) k)) := by
  let r0 : Fin n := ⟨0, hn⟩
  apply le_antisymm
  · intro f hf
    rw [RingHom.mem_ker] at hf
    obtain ⟨q, r, hfr, hr⟩ := mvPoly_decomp_finset {r0} f
    simp only [Finset.sum_singleton] at hfr
    have hr_eq : r = 0 := by
      have hrf : quotZeroHom k n r = 0 := by
        rw [hfr, map_add, map_mul, quotZeroHom_X_zero k hn, zero_mul, zero_add] at hf
        exact hf
      let sec : MvPolynomial (Fin (n - 1)) k →+* MvPolynomial (Fin n) k :=
        MvPolynomial.eval₂Hom MvPolynomial.C fun j : Fin (n - 1) ↦
          MvPolynomial.X ⟨j.1 + 1, by omega⟩
      have hsr : sec (quotZeroHom k n r) = r := by
        rw [r.as_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun μ hμ ↦ ?_
        have hμ0 : μ r0 = 0 :=
          hr μ (MvPolynomial.mem_support_iff.mp hμ) r0 (Finset.mem_singleton_self r0)
        rw [MvPolynomial.monomial_eq, map_mul, map_mul]
        have hC : sec (quotZeroHom k n (MvPolynomial.C (MvPolynomial.coeff μ r))) =
            MvPolynomial.C (MvPolynomial.coeff μ r) := by simp [sec, quotZeroHom]
        rw [hC]
        congr 1
        simp only [Finsupp.prod, map_prod, map_pow]
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hi0 : i.1 ≠ 0 := by
          intro hz
          have : i = r0 := Fin.ext hz
          exact (Finsupp.mem_support_iff.mp hi) (this ▸ hμ0)
        have h1 : quotZeroHom k n (MvPolynomial.X i) =
            MvPolynomial.X ⟨i.1 - 1, by omega⟩ := by simp [quotZeroHom, hi0]
        rw [h1]
        have h2 : sec (MvPolynomial.X ⟨i.1 - 1, by omega⟩) = MvPolynomial.X i := by
          simp only [sec, MvPolynomial.eval₂Hom_X']
          congr 1
          exact Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0))
        rw [h2]
      rw [← hsr, hrf, map_zero]
    rw [hfr, hr_eq, add_zero, Ideal.mem_span_singleton]
    exact dvd_mul_right _ _
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    exact quotZeroHom_X_zero k hn

/-- The homogeneous maximal ideal `(Z_0, ..., Z_{m-1}) ⊆ k[Z_0, ..., Z_{m-1}]`. -/
noncomputable def maxId (k : Type u) [Field k] (m : ℕ) :
    Ideal (MvPolynomial (Fin m) k) :=
  Ideal.span (Set.range (MvPolynomial.X : Fin m → MvPolynomial (Fin m) k))

lemma mem_maxId_iff (k : Type u) [Field k] (m : ℕ) (g : MvPolynomial (Fin m) k) :
    g ∈ maxId k m ↔ MvPolynomial.coeff 0 g = 0 := by
  constructor
  · intro hg
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [MvPolynomial.coeff_add, ha, hb, add_zero])
      (fun c a _ ha ↦ ?_) hg
    · rintro _ ⟨j, rfl⟩
      rw [MvPolynomial.coeff_X]
      exact if_neg fun h ↦
        (one_ne_zero : (1 : ℕ) ≠ 0) (by simpa using congr_arg (fun f : Fin m →₀ ℕ ↦ f j) h)
    · change MvPolynomial.constantCoeff (c * a) = 0
      rw [map_mul]
      have ha' : MvPolynomial.constantCoeff a = 0 := ha
      rw [ha', mul_zero]
  · intro hg0
    obtain ⟨q, r, hgr, hr⟩ := mvPoly_decomp_finset Finset.univ g
    have hr0 : r = 0 := by
      ext μ
      rw [MvPolynomial.coeff_zero]
      by_cases hμ : μ = 0
      · subst hμ
        have hsum0 : MvPolynomial.coeff 0
            (∑ b : Fin m, MvPolynomial.X b * q b) = 0 := by
          rw [MvPolynomial.coeff_sum]
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          rw [MvPolynomial.coeff_X_mul', if_neg (by simp)]
        have := congr_arg (MvPolynomial.coeff 0) hgr
        rw [hg0, MvPolynomial.coeff_add, hsum0, zero_add] at this
        exact this.symm
      · by_contra hne
        apply hμ
        ext b
        exact hr μ hne b (Finset.mem_univ b)
    rw [hgr, hr0, add_zero]
    refine Submodule.sum_mem _ fun b _ ↦ ?_
    rw [mul_comm]
    exact Ideal.mul_mem_left _ (q b) (Ideal.subset_span ⟨b, rfl⟩)

lemma one_not_mem_maxId (k : Type u) [Field k] (m : ℕ) :
    (1 : MvPolynomial (Fin m) k) ∉ maxId k m := by
  rw [mem_maxId_iff, MvPolynomial.coeff_one, if_pos rfl]
  exact one_ne_zero

lemma maxId_exists_rep (k : Type u) [Field k] (m : ℕ) (g : maxId k m) :
    ∃ h : Fin m → MvPolynomial (Fin m) k,
      g.1 = ∑ j : Fin m, MvPolynomial.X j * h j := by
  have hg0 := (mem_maxId_iff k m g.1).mp g.2
  obtain ⟨h, r, hgr, hr⟩ := mvPoly_decomp_finset Finset.univ g.1
  have hr0 : r = 0 := by
    ext μ
    rw [MvPolynomial.coeff_zero]
    by_cases hμ : μ = 0
    · subst hμ
      have hs : MvPolynomial.coeff 0 (∑ b : Fin m, MvPolynomial.X b * h b) = 0 := by
        rw [MvPolynomial.coeff_sum]
        exact Finset.sum_eq_zero fun b _ ↦ by rw [MvPolynomial.coeff_X_mul', if_neg (by simp)]
      have := congr_arg (MvPolynomial.coeff 0) hgr
      rw [hg0, MvPolynomial.coeff_add, hs, zero_add] at this
      exact this.symm
    · by_contra hne
      exact hμ (Finsupp.ext fun b ↦ hr μ hne b (Finset.mem_univ b))
  exact ⟨h, by rw [hgr, hr0, add_zero]⟩

/-- Finite relation set for the Koszul presentation of `syzSubmod k n`. -/
noncomputable def syzRelFinset (k : Type u) [Field k] (n : ℕ) :
    Finset ((Fin n × Fin n) →₀ MvPolynomial (Fin n) k) :=
  (IsNoetherian.noetherian
    (LinearMap.ker (Finsupp.linearCombination (MvPolynomial (Fin n) k) (koszulGen k n)))).choose

lemma syzRelFinset_span (k : Type u) [Field k] (n : ℕ) :
    Submodule.span (MvPolynomial (Fin n) k) (syzRelFinset k n : Set _) =
      LinearMap.ker (Finsupp.linearCombination (MvPolynomial (Fin n) k) (koszulGen k n)) :=
  (IsNoetherian.noetherian
    (LinearMap.ker
      (Finsupp.linearCombination (MvPolynomial (Fin n) k) (koszulGen k n)))).choose_spec

noncomputable def syzRelMap (k : Type u) [Field k] (n : ℕ) :
    (↑(syzRelFinset k n : Set ((Fin n × Fin n) →₀ MvPolynomial (Fin n) k)) →₀
        MvPolynomial (Fin (n - 1)) k) →ₗ[MvPolynomial (Fin (n - 1)) k]
      ((Fin n × Fin n) →₀ MvPolynomial (Fin (n - 1)) k) :=
  Finsupp.linearCombination (MvPolynomial (Fin (n - 1)) k) fun t ↦
    Finsupp.mapRange (quotZeroHom k n) (map_zero _) t.1

/-- The base-changed syzygy module `R̄ ⊗_R syzSubmod`, presented as cokernel of `syzRelMap`. -/
noncomputable abbrev quotSyz (k : Type u) [Field k] (n : ℕ) :=
  ((Fin n × Fin n) →₀ MvPolynomial (Fin (n - 1)) k) ⧸ LinearMap.range (syzRelMap k n)

lemma quotSyz_has_retract (k : Type u) [Field k] {n : ℕ} (hn : 3 ≤ n) :
    ∃ (α : quotSyz k n →ₗ[MvPolynomial (Fin (n - 1)) k] maxId k (n - 1))
      (β : maxId k (n - 1) →ₗ[MvPolynomial (Fin (n - 1)) k] quotSyz k n),
      α.comp β = LinearMap.id := by
  classical
  let R := MvPolynomial (Fin n) k
  let Rbar := MvPolynomial (Fin (n - 1)) k
  let r0 : Fin n := ⟨0, by omega⟩
  let succIdx : Fin (n - 1) → Fin n := fun j ↦ ⟨j.1 + 1, by omega⟩
  have h0_mem : ∀ p : Fin n × Fin n,
      quotZeroHom k n ((koszulGen k n p).1 r0) ∈ maxId k (n - 1) := by
    intro p
    rw [mem_maxId_iff]
    simp only [koszulGen, koszulVec, map_sub, MvPolynomial.coeff_sub]
    have hterm : ∀ a b : Fin n,
        MvPolynomial.coeff 0
          (quotZeroHom k n (if r0 = a then MvPolynomial.X b else 0)) = 0 := by
      intro a b
      split_ifs
      · by_cases hb : b.1 = 0
        · have : b = r0 := Fin.ext hb
          rw [this, quotZeroHom_X_zero k (by omega), MvPolynomial.coeff_zero]
        · have hX : quotZeroHom k n (MvPolynomial.X b) =
              MvPolynomial.X ⟨b.1 - 1, by omega⟩ := by simp [quotZeroHom, hb]
          rw [hX, MvPolynomial.coeff_X, if_neg]
          intro hc
          exact (one_ne_zero : (1 : ℕ) ≠ 0)
            (by simpa using congr_arg (fun f : Fin (n - 1) →₀ ℕ ↦ f ⟨b.1 - 1, by omega⟩) hc)
      · simp
    rw [hterm, hterm, sub_self]
  let α₀ : ((Fin n × Fin n) →₀ Rbar) →ₗ[Rbar] maxId k (n - 1) :=
    Finsupp.linearCombination Rbar fun p ↦ ⟨quotZeroHom k n ((koszulGen k n p).1 r0), h0_mem p⟩
  have hα_ker : LinearMap.range (syzRelMap k n) ≤ LinearMap.ker α₀ := by
    rintro _ ⟨x, rfl⟩
    refine Finsupp.induction_linear x (by simp)
      (fun a b ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb) fun t c ↦ ?_
    rw [syzRelMap, Finsupp.linearCombination_single, LinearMap.mem_ker, map_smul]
    suffices h1 : α₀ (Finsupp.mapRange (quotZeroHom k n) (map_zero _) t.1) = 0 by
      rw [h1, smul_zero]
    apply Subtype.ext
    change (Finsupp.linearCombination Rbar (fun p : Fin n × Fin n ↦
      (⟨quotZeroHom k n ((koszulGen k n p).1 r0), h0_mem p⟩ : maxId k (n - 1)))
      (Finsupp.mapRange (quotZeroHom k n) (map_zero _) t.1)).1 = 0
    let g0 : Fin n × Fin n → maxId k (n - 1) := fun p ↦
      ⟨quotZeroHom k n ((koszulGen k n p).1 r0), h0_mem p⟩
    change (Finsupp.sum (Finsupp.mapRange (quotZeroHom k n) (map_zero _) t.1)
      (fun p c ↦ c • g0 p)).1 = 0
    have hmr : Finsupp.sum (Finsupp.mapRange (quotZeroHom k n) (map_zero _) t.1)
        (fun p c ↦ c • g0 p) =
        Finsupp.sum t.1 (fun p c ↦ quotZeroHom k n c • g0 p) :=
      Finsupp.sum_mapRange_index fun p ↦ zero_smul Rbar (g0 p)
    rw [hmr]
    dsimp only [Finsupp.sum]
    rw [Submodule.coe_sum]
    simp only [SetLike.val_smul, smul_eq_mul, g0]
    have ht_ker : t.1 ∈ LinearMap.ker (Finsupp.linearCombination R (koszulGen k n)) := by
      rw [← syzRelFinset_span k n]
      exact Submodule.subset_span t.2
    rw [LinearMap.mem_ker, Finsupp.linearCombination_apply] at ht_ker
    have ht0 := congr_fun (congr_arg Subtype.val ht_ker) r0
    simp only [Finsupp.sum, Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply] at ht0
    have hmap := congr_arg (quotZeroHom k n) ht0
    rw [map_sum, map_zero] at hmap
    rw [← hmap]
    exact Finset.sum_congr rfl fun p _ ↦ (map_mul (quotZeroHom k n) _ _).symm
  let α : quotSyz k n →ₗ[Rbar] maxId k (n - 1) :=
    Submodule.liftQ (LinearMap.range (syzRelMap k n)) α₀ hα_ker
  let qGen : Fin (n - 1) → quotSyz k n := fun j ↦
    Submodule.Quotient.mk (Finsupp.single (r0, succIdx j) (1 : Rbar))
  have hq_comm : ∀ j l : Fin (n - 1),
      (MvPolynomial.X l : Rbar) • qGen j - (MvPolynomial.X j : Rbar) • qGen l = 0 := by
    intro j l
    let c : (Fin n × Fin n) →₀ R :=
      Finsupp.single (succIdx j, succIdx l) (MvPolynomial.X r0) -
        Finsupp.single (r0, succIdx l) (MvPolynomial.X (succIdx j)) +
        Finsupp.single (r0, succIdx j) (MvPolynomial.X (succIdx l))
    have hc_ker : c ∈ LinearMap.ker (Finsupp.linearCombination R (koszulGen k n)) := by
      rw [LinearMap.mem_ker]
      have hlin : ∀ (p : Fin n × Fin n) (a : R),
          Finsupp.linearCombination R (koszulGen k n) (Finsupp.single p a) =
            a • koszulGen k n p := fun p a ↦
          Finsupp.linearCombination_single R (v := koszulGen k n) a p
      dsimp only [c]
      rw [map_add, map_sub, hlin, hlin, hlin]
      exact Subtype.ext (koszul_three_term k n r0 (succIdx j) (succIdx l))
    rw [← syzRelFinset_span k n] at hc_ker
    have hmap_mem : ∀ x ∈ Submodule.span R (syzRelFinset k n : Set _),
        Finsupp.mapRange (quotZeroHom k n) (map_zero _) x ∈
          LinearMap.range (syzRelMap k n) := by
      intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · intro y hy
        refine ⟨Finsupp.single ⟨y, hy⟩ 1, ?_⟩
        simp [syzRelMap]
      · exact ⟨0, by simp⟩
      · intro a b _ _ ha hb
        rw [Finsupp.mapRange_add (map_add _)]
        exact Submodule.add_mem _ ha hb
      · intro r a _ ha
        have hsmul : Finsupp.mapRange (quotZeroHom k n) (map_zero _) (r • a) =
            quotZeroHom k n r • Finsupp.mapRange (quotZeroHom k n) (map_zero _) a := by
          ext p
          simp [map_mul]
        rw [hsmul]
        exact Submodule.smul_mem _ _ ha
    have hc_bar := hmap_mem c hc_ker
    have hc_eq : Finsupp.mapRange (quotZeroHom k n) (map_zero _) c =
        (MvPolynomial.X l : Rbar) • Finsupp.single (r0, succIdx j) (1 : Rbar) -
          (MvPolynomial.X j : Rbar) • Finsupp.single (r0, succIdx l) (1 : Rbar) := by
      dsimp only [c]
      rw [Finsupp.mapRange_add (map_add _), Finsupp.mapRange_sub (map_sub _),
        Finsupp.mapRange_single, Finsupp.mapRange_single, Finsupp.mapRange_single,
        quotZeroHom_X_zero k (show 1 ≤ n by omega),
        quotZeroHom_X_succ k (show 1 ≤ n by omega),
        quotZeroHom_X_succ k (show 1 ≤ n by omega), Finsupp.single_zero]
      ext p
      simp only [Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_smul, zero_sub, Finsupp.coe_neg,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
        Finsupp.single_apply, mul_ite, mul_one, mul_zero]
      rw [sub_eq_add_neg, add_comm]
    rw [hc_eq] at hc_bar
    simp only [qGen, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub,
      Submodule.Quotient.mk_eq_zero]
    exact hc_bar
  have hwell : ∀ d : Fin (n - 1) → Rbar,
      ∑ j : Fin (n - 1), MvPolynomial.X j * d j = 0 →
      ∑ j : Fin (n - 1), d j • qGen j = 0 := by
    intro d hd
    let L : (Fin (n - 1) → Rbar) →ₗ[Rbar] quotSyz k n :=
      { toFun := fun v ↦ ∑ j : Fin (n - 1), v j • qGen j
        map_add' := fun u v ↦ by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r u ↦ by simp [Finset.smul_sum, mul_smul] }
    change L d = 0
    refine Submodule.span_induction ?_ (map_zero L)
      (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun r a _ ha ↦ by rw [map_smul, ha, smul_zero]) (koszul_exact d hd)
    rintro _ ⟨⟨j, l⟩, rfl⟩
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, koszulVec, sub_smul,
      Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact hq_comm j l
  let β : maxId k (n - 1) →ₗ[Rbar] quotSyz k n :=
    { toFun := fun g ↦ ∑ j : Fin (n - 1), (maxId_exists_rep k (n - 1) g).choose j • qGen j
      map_add' := fun g₁ g₂ ↦ by
        have h1 := (maxId_exists_rep k (n - 1) g₁).choose_spec
        have h2 := (maxId_exists_rep k (n - 1) g₂).choose_spec
        have h12 := (maxId_exists_rep k (n - 1) (g₁ + g₂)).choose_spec
        rw [← sub_eq_zero, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        simp_rw [← add_smul, ← sub_smul]
        refine hwell _ ?_
        simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← h1, ← h2, ← h12, Submodule.coe_add, sub_self]
      map_smul' := fun r g ↦ by
        have h1 := (maxId_exists_rep k (n - 1) g).choose_spec
        have hr := (maxId_exists_rep k (n - 1) (r • g)).choose_spec
        simp only [RingHom.id_apply, Finset.smul_sum, smul_smul]
        rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
        simp_rw [← sub_smul]
        refine hwell _ ?_
        have : ∑ j : Fin (n - 1), MvPolynomial.X j *
            ((maxId_exists_rep k (n - 1) (r • g)).choose j -
              r * (maxId_exists_rep k (n - 1) g).choose j) =
            (r • g).1 - r * g.1 := by
          simp only [mul_sub, Finset.sum_sub_distrib, ← hr]
          refine congr_arg _ ?_
          have h1' : (g : MvPolynomial (Fin (n - 1)) k) =
              ∑ j : Fin (n - 1), MvPolynomial.X j * (maxId_exists_rep k (n - 1) g).choose j :=
            h1
          exact ((Finset.sum_congr rfl fun j _ ↦ by ring).trans (Finset.mul_sum _ _ _).symm).trans
            (congr_arg (r * ·) h1'.symm)
        rw [this, SetLike.val_smul, smul_eq_mul, sub_self] }
  refine ⟨α, β, LinearMap.ext fun g ↦ Subtype.ext ?_⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply, β,
    LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, Submodule.coe_sum,
    SetLike.val_smul, smul_eq_mul]
  have hαq : ∀ j : Fin (n - 1), (α (qGen j)).1 = MvPolynomial.X j := by
    intro j
    have h0s : r0 ≠ succIdx j := fun h ↦ absurd (congr_arg Fin.val h) (by simp [r0, succIdx])
    simp [α, qGen, α₀, koszulGen, koszulVec, h0s, succIdx, quotZeroHom_X_succ k (by omega) j]
  simp_rw [hαq, mul_comm _ (MvPolynomial.X _)]
  exact (maxId_exists_rep k (n - 1) g).choose_spec.symm

noncomputable def maxIdLoc (k : Type u) [Field k] (m : ℕ) (s : MvPolynomial (Fin m) k) :
    Ideal (Localization.Away s) :=
  Ideal.map (algebraMap (MvPolynomial (Fin m) k) (Localization.Away s)) (maxId k m)

noncomputable def maxIdToLoc (k : Type u) [Field k] (m : ℕ) (s : MvPolynomial (Fin m) k) :
    maxId k m →ₗ[MvPolynomial (Fin m) k] maxIdLoc k m s where
  toFun g := ⟨algebraMap _ _ g.1, Ideal.mem_map_of_mem _ g.2⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp [Algebra.smul_def]

lemma maxIdToLoc_isLocalized (k : Type u) [Field k] (m : ℕ) (s : MvPolynomial (Fin m) k) :
    IsLocalizedModule (Submonoid.powers s) (maxIdToLoc k m s) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, e, rfl⟩
    obtain ⟨u, hu⟩ := IsLocalization.map_units (Localization.Away s)
      (⟨s ^ e, ⟨e, rfl⟩⟩ : Submonoid.powers s)
    refine ⟨⟨{
      toFun := fun x ↦ u.1 • x
      map_add' := fun a b ↦ smul_add u.1 a b
      map_smul' := fun c a ↦ Subtype.ext (by
        change _ * (c • a.1) = c • (_ * a.1); simp only [Algebra.smul_def]; ring) }, {
      toFun := fun x ↦ (↑u⁻¹ : Localization.Away s) • x
      map_add' := fun a b ↦ smul_add _ a b
      map_smul' := fun c a ↦ Subtype.ext (by
        change _ * (c • a.1) = c • (_ * a.1); simp only [Algebra.smul_def]; ring) },
      by ext x; change u.1 * ((↑u⁻¹ : Localization.Away s) * x.1) = x.1
         rw [← mul_assoc, u.mul_inv, one_mul],
      by ext x; change (↑u⁻¹ : Localization.Away s) * (u.1 * x.1) = x.1
         rw [← mul_assoc, u.inv_mul, one_mul]⟩,
      by ext x; change u.1 * x.1 = (s ^ e) • x.1; rw [Algebra.smul_def, hu]⟩
  · rintro ⟨y, hy⟩
    have hmem : ∀ z ∈ maxIdLoc k m s,
        ∃ (g : maxId k m) (t : Submonoid.powers s),
          algebraMap (MvPolynomial (Fin m) k) (Localization.Away s) t.1 * z =
            algebraMap _ _ g.1 := by
      intro z hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨a, ha, rfl⟩
        exact ⟨⟨a, ha⟩, 1, by simp⟩
      · exact ⟨0, 1, by simp⟩
      · rintro a b - - ⟨ga, ta, ha⟩ ⟨gb, tb, hb⟩
        refine ⟨ta.1 • gb + tb.1 • ga, ta * tb, ?_⟩
        simp only [Submonoid.coe_mul, map_mul, mul_add, Submodule.coe_add, SetLike.val_smul,
          smul_eq_mul, map_add]
        have h1 : algebraMap _ (Localization.Away s) ta.1 * algebraMap _ _ tb.1 * a =
            algebraMap _ _ tb.1 * (algebraMap _ _ ta.1 * a) := by ring
        have h2 : algebraMap _ (Localization.Away s) ta.1 * algebraMap _ _ tb.1 * b =
            algebraMap _ _ ta.1 * (algebraMap _ _ tb.1 * b) := by ring
        rw [h1, h2, ha, hb]
        ring
      · rintro c a - ⟨ga, ta, ha⟩
        obtain ⟨⟨num, den⟩, hcd⟩ := IsLocalization.surj (Submonoid.powers s) c
        refine ⟨num • ga, den * ta, ?_⟩
        simp only [Submonoid.coe_mul, map_mul, smul_eq_mul, SetLike.val_smul]
        calc algebraMap _ (Localization.Away s) den.1 * algebraMap _ _ ta.1 * (c * a)
            = (c * algebraMap _ _ den.1) * (algebraMap _ _ ta.1 * a) := by ring
          _ = algebraMap _ _ num * algebraMap _ _ ga.1 := by rw [hcd, ha]
    obtain ⟨g, t, hgt⟩ := hmem y hy
    exact ⟨⟨g, t⟩, Subtype.ext (by
      change t.1 • y = algebraMap _ _ g.1; rwa [Algebra.smul_def])⟩
  · intro g₁ g₂ h
    obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers s)
      (Localization.Away s)).mp (congr_arg Subtype.val h)
    exact ⟨t, Subtype.ext ht⟩

lemma maxIdLoc_dual_unique (k : Type u) [Field k] {m : ℕ} (hm : 2 ≤ m)
    (s : MvPolynomial (Fin m) k)
    (lam : Module.Dual (Localization.Away s) (maxIdLoc k m s)) :
    ∃! c : Localization.Away s, ∀ x : maxIdLoc k m s, lam x = c * x.1 := by
  by_cases hs : s = 0
  · have : Subsingleton (Localization.Away s) :=
      IsLocalization.subsingleton (M := Submonoid.powers s) ⟨1, by dsimp; rw [pow_one, hs]⟩
    exact ⟨0, fun _ ↦ Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩
  · let R := MvPolynomial (Fin m) k
    let Rs := Localization.Away s
    have hmem : Submonoid.powers s ≤ nonZeroDivisors R :=
      by rw [Submonoid.powers_le]; exact mem_nonZeroDivisors_of_ne_zero hs
    have hinj : Function.Injective (algebraMap R Rs) := IsLocalization.injective Rs hmem
    have : IsDomain Rs := IsLocalization.isDomain_localization hmem
    let j0 : Fin m := ⟨0, by omega⟩
    let j1 : Fin m := ⟨1, by omega⟩
    have hj : j1 ≠ j0 := fun h ↦ by simpa [j0, j1] using congr_arg Fin.val h
    let z0 : maxIdLoc k m s := ⟨algebraMap R Rs (MvPolynomial.X j0),
      Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨j0, rfl⟩)⟩
    let z1 : maxIdLoc k m s := ⟨algebraMap R Rs (MvPolynomial.X j1),
      Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨j1, rfl⟩)⟩
    have hcomm : algebraMap R Rs (MvPolynomial.X j1) • z0 =
        algebraMap R Rs (MvPolynomial.X j0) • z1 :=
      Subtype.ext (mul_comm _ _)
    have hlam := congr_arg lam hcomm
    simp only [map_smul, smul_eq_mul] at hlam
    obtain ⟨c, hc⟩ := mvPoly_loc_coprime_dvd hs hj hlam
    have hz0_ne : z0.1 ≠ 0 := fun hz ↦
      MvPolynomial.X_ne_zero j0 (hinj (hz.trans (map_zero _).symm))
    refine ⟨c, fun x ↦ ?_, fun c' hc' ↦ ?_⟩
    · apply mul_left_cancel₀ hz0_ne
      have hx : z0.1 • x = x.1 • z0 := by ext; simp [mul_comm]
      have hlx := congr_arg lam hx
      simp only [map_smul, smul_eq_mul] at hlx
      rw [hlx, hc]
      change x.1 * (z0.1 * c) = z0.1 * (c * x.1)
      ring
    · apply mul_right_cancel₀ hz0_ne
      rw [← hc' z0, hc, mul_comm]

end PolyKoszul

/-! ### Section 2: Sheaf biduality, gluing, retracts, and affine `tilde` criteria -/

section SheafBidual

lemma DualSection_ext {X : Scheme.{u}} {E : X.Modules} {U : X.Opens}
    {φ ψ : DualSection E U}
    (h : ∀ (V : X.Opens) (hVU : V ≤ U) (m : Γ(E, V)), φ.app V hVU m = ψ.app V hVU m) :
    φ = ψ := by
  cases φ; cases ψ
  simp only [DualSection.mk.injEq]
  ext V hVU m
  exact h V hVU m

lemma BidualSection_ext {X : Scheme.{u}} {E : X.Modules} {U : X.Opens}
    {Φ Ψ : BidualSection E U}
    (h : ∀ (V : X.Opens) (hVU : V ≤ U) (φ : DualSection E V),
      Φ.app V hVU φ = Ψ.app V hVU φ) :
    Φ = Ψ := by
  cases Φ; cases Ψ
  simp only [BidualSection.mk.injEq]
  ext V hVU φ
  exact h V hVU φ

noncomputable def BidualSection_res {X : Scheme.{u}} {E : X.Modules} {U U' : X.Opens}
    (h : U' ≤ U) (Ψ : BidualSection E U) : BidualSection E U' where
  app V hV := Ψ.app V (hV.trans h)
  map_add V hV := Ψ.map_add V (hV.trans h)
  map_smul V hV := Ψ.map_smul V (hV.trans h)
  naturality _ _ hWV hV := Ψ.naturality hWV (hV.trans h)

lemma toBidualApp_res {X : Scheme.{u}} {E : X.Modules} {U U' : X.Opens}
    (h : U' ≤ U) (s : Γ(E, U)) :
    BidualSection_res h (toBidualApp E U s) =
      toBidualApp E U' (E.presheaf.map (homOfLE h).op s) := by
  refine BidualSection_ext fun V hV φ ↦ ?_
  change φ.app V le_rfl (E.presheaf.map (homOfLE (hV.trans h)).op s) =
    φ.app V le_rfl (E.presheaf.map (homOfLE hV).op (E.presheaf.map (homOfLE h).op s))
  congr 1
  exact ConcreteCategory.congr_hom (E.presheaf.map_comp (homOfLE h).op (homOfLE hV).op) s

noncomputable def DualSection_precomp {X : Scheme.{u}} {E F : X.Modules}
    (f : E ⟶ F) {U : X.Opens} (φ : DualSection F U) : DualSection E U where
  app V hVU :=
    { toFun := fun m ↦ φ.app V hVU (f.app V m)
      map_add' := fun a b ↦ by simp only [map_add]
      map_smul' := fun r a ↦ by rw [f.app_smul, (φ.app V hVU).map_smul]; rfl }
  naturality W V hWV hVU m := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hnat : f.app W (E.presheaf.map (homOfLE hWV).op m) =
        F.presheaf.map (homOfLE hWV).op (f.app V m) :=
      ConcreteCategory.congr_hom (f.mapPresheaf.naturality (homOfLE hWV).op) m
    rw [hnat]
    exact φ.naturality hWV hVU (f.app V m)

noncomputable def BidualSection_map {X : Scheme.{u}} {E F : X.Modules}
    (f : E ⟶ F) {U : X.Opens} (Ψ : BidualSection E U) : BidualSection F U where
  app V hVU φ := Ψ.app V hVU (DualSection_precomp f φ)
  map_add V hVU φ ψ :=
    (congr_arg (Ψ.app V hVU) (DualSection_ext (φ := DualSection_precomp f (φ.add ψ))
      (ψ := (DualSection_precomp f φ).add (DualSection_precomp f ψ)) fun _ _ _ ↦ rfl)).trans
      (Ψ.map_add V hVU (DualSection_precomp f φ) (DualSection_precomp f ψ))
  map_smul V hVU r φ := Ψ.map_smul V hVU r (DualSection_precomp f φ)
  naturality _ _ hWV hVU φ := Ψ.naturality hWV hVU (DualSection_precomp f φ)

lemma toBidualApp_natural {X : Scheme.{u}} {E F : X.Modules}
    (f : E ⟶ F) (U : X.Opens) (s : Γ(E, U)) :
    toBidualApp F U (f.app U s) = BidualSection_map f (toBidualApp E U s) := by
  refine BidualSection_ext fun V hVU φ ↦ ?_
  have hn : f.app V (E.presheaf.map (homOfLE hVU).op s) =
      F.presheaf.map (homOfLE hVU).op (f.app U s) :=
    ConcreteCategory.congr_hom (f.mapPresheaf.naturality (homOfLE hVU).op) s
  exact congr_arg (φ.app V le_rfl) hn.symm

lemma BidualSection_map_comp {X : Scheme.{u}} {E F G : X.Modules}
    (f : E ⟶ F) (g : F ⟶ G) {U : X.Opens} (Ψ : BidualSection E U) :
    BidualSection_map g (BidualSection_map f Ψ) = BidualSection_map (f ≫ g) Ψ := by
  refine BidualSection_ext fun V hVU φ ↦ ?_
  dsimp only [BidualSection_map]
  refine congr_arg (Ψ.app V hVU) (DualSection_ext fun W hWV m ↦ ?_)
  have hc : (f ≫ g).app W m = g.app W (f.app W m) := by rw [Scheme.Modules.Hom.comp_app]; rfl
  exact congr_arg (φ.app W hWV) hc.symm

lemma BidualSection_map_id {X : Scheme.{u}} {E : X.Modules}
    {U : X.Opens} (Ψ : BidualSection E U) :
    BidualSection_map (𝟙 E) Ψ = Ψ := by
  refine BidualSection_ext fun V hVU φ ↦ ?_
  dsimp only [BidualSection_map]
  refine congr_arg (Ψ.app V hVU) (DualSection_ext fun W hWV m ↦ ?_)
  have hc : Scheme.Modules.Hom.app (𝟙 E) W m = m := by rw [Scheme.Modules.Hom.id_app]; rfl
  exact congr_arg (φ.app W hWV) hc.symm

lemma toBidual_retract_surj {X : Scheme.{u}} {E F : X.Modules}
    (i : F ⟶ E) (r : E ⟶ F) (hir : i ≫ r = 𝟙 F) (U : X.Opens)
    (hsurj : Function.Surjective (toBidualApp E U)) :
    Function.Surjective (toBidualApp F U) := by
  intro Ψ
  obtain ⟨s, hs⟩ := hsurj (BidualSection_map i Ψ)
  refine ⟨r.app U s, ?_⟩
  rw [toBidualApp_natural r U s, hs, BidualSection_map_comp, hir, BidualSection_map_id]

lemma toBidual_bijective_of_iso {X : Scheme.{u}} {E F : X.Modules}
    (e : E ≅ F) (U : X.Opens)
    (hE : Function.Bijective (toBidualApp E U)) :
    Function.Bijective (toBidualApp F U) := by
  refine ⟨?_, toBidual_retract_surj e.inv e.hom e.inv_hom_id U hE.2⟩
  intro s₁ s₂ h
  have h1 : toBidualApp E U (e.inv.app U s₁) =
      toBidualApp E U (e.inv.app U s₂) := by
    rw [toBidualApp_natural, toBidualApp_natural, h]
  have h2 := congr_arg (e.hom.app U) (hE.1 h1)
  have hinv : ∀ s, e.hom.app U (e.inv.app U s) = s := fun s ↦ by
    change (e.inv.app U ≫ e.hom.app U) s = s
    rw [← Scheme.Modules.Hom.comp_app, e.inv_hom_id, Scheme.Modules.Hom.id_app]; rfl
  rwa [hinv, hinv] at h2

lemma openImm_preimage_le {X Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f]
    {U : Y.Opens} {W : X.Opens} (hW : W ≤ f ''ᵁ U) : f ⁻¹ᵁ W ≤ U := by
  intro y hy
  have hmem : f y ∈ (f ''ᵁ U : Set X) := hW hy
  obtain ⟨y', hy', hyy'⟩ := hmem
  exact f.isOpenEmbedding.injective hyy' ▸ hy'

lemma openImm_image_preimage {X Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f]
    {U : Y.Opens} {W : X.Opens} (hW : W ≤ f ''ᵁ U) : f ''ᵁ (f ⁻¹ᵁ W) = W :=
  Opens.ext (Set.image_preimage_eq_inter_range.trans
    (Set.inter_eq_left.mpr (Set.Subset.trans hW (Set.image_subset_range f (U : Set Y)))))

/-- Transport `DualSection` across an open immersion `f : Y ⟶ X`. -/
noncomputable def DualSection_ofRestrict {X Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f]
    (E : X.Modules) {U : Y.Opens} (φ : DualSection (E.restrict f) U) :
    DualSection E (f ''ᵁ U) where
  app W hW :=
    let V : Y.Opens := f ⁻¹ᵁ W
    have hVU : V ≤ U := openImm_preimage_le f hW
    have hVW : f ''ᵁ V = W := openImm_image_preimage f hW
    { toFun := fun m ↦ X.presheaf.map (eqToHom hVW.symm).op
        ((f.appIso V).inv (φ.app V hVU
          ((E.restrictAppIso f V).inv (E.presheaf.map (eqToHom hVW).op m))))
      map_add' := fun a b ↦ by simp
      map_smul' := fun r a ↦ by
        simp only [RingHom.id_apply, E.map_smul]
        have hsr := Scheme.Modules.smul_restrictAppIso_inv_apply f E V
          (X.presheaf.map (eqToHom hVW).op r) (E.presheaf.map (eqToHom hVW).op a)
        change (E.restrictAppIso f V).inv
          (X.presheaf.map (eqToHom hVW).op r • E.presheaf.map (eqToHom hVW).op a) =
          (f.appIso V).hom (X.presheaf.map (eqToHom hVW).op r) •
            (E.restrictAppIso f V).inv (E.presheaf.map (eqToHom hVW).op a) at hsr
        rw [hsr, map_smul]
        change X.presheaf.map (eqToHom hVW.symm).op
          ((f.appIso V).inv ((f.appIso V).hom (X.presheaf.map (eqToHom hVW).op r) *
            φ.app V hVU ((E.restrictAppIso f V).inv (E.presheaf.map (eqToHom hVW).op a)))) = _
        rw [map_mul, Iso.hom_inv_id_apply, map_mul]
        congr 1
        have hid : X.presheaf.map (eqToHom hVW).op ≫ X.presheaf.map (eqToHom hVW.symm).op =
            𝟙 Γ(X, W) := by
          rw [← Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
            CategoryTheory.Functor.map_id]
        exact ConcreteCategory.congr_hom hid r }
  naturality W₁ W₂ h12 hW₂ m := by
    let V₁ : Y.Opens := f ⁻¹ᵁ W₁
    let V₂ : Y.Opens := f ⁻¹ᵁ W₂
    have hV12 : V₁ ≤ V₂ := fun y hy ↦ h12 hy
    have hV₂ : V₂ ≤ U := openImm_preimage_le f hW₂
    have hVW₁ : f ''ᵁ V₁ = W₁ := openImm_image_preimage f (h12.trans hW₂)
    have hVW₂ : f ''ᵁ V₂ = W₂ := openImm_image_preimage f hW₂
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hm : (E.restrictAppIso f V₁).inv
        (E.presheaf.map (eqToHom hVW₁).op (E.presheaf.map (homOfLE h12).op m)) =
        (E.restrict f).presheaf.map (homOfLE hV12).op
          ((E.restrictAppIso f V₂).inv (E.presheaf.map (eqToHom hVW₂).op m)) := by
      have hcomm : E.presheaf.map (homOfLE h12).op ≫ E.presheaf.map (eqToHom hVW₁).op =
          E.presheaf.map (eqToHom hVW₂).op ≫
            E.presheaf.map (homOfLE (f.opensFunctor.map (homOfLE hV12)).le).op := by
        simp only [← Functor.map_comp, ← op_comp]
        rfl
      exact ConcreteCategory.congr_hom hcomm m
    rw [hm, φ.naturality hV12 hV₂]
    set x := φ.app V₂ hV₂ ((E.restrictAppIso f V₂).inv (E.presheaf.map (eqToHom hVW₂).op m))
    have hring : (f.appIso V₁).inv (Y.presheaf.map (homOfLE hV12).op x) =
        X.presheaf.map (homOfLE (f.opensFunctor.map (homOfLE hV12)).le).op
          ((f.appIso V₂).inv x) :=
      ConcreteCategory.congr_hom (Scheme.Hom.appIso_inv_naturality f (homOfLE hV12).op) x
    rw [hring]
    have hcomm2 : X.presheaf.map (homOfLE (f.opensFunctor.map (homOfLE hV12)).le).op ≫
        X.presheaf.map (eqToHom hVW₁.symm).op =
        X.presheaf.map (eqToHom hVW₂.symm).op ≫ X.presheaf.map (homOfLE h12).op := by
      simp only [← Functor.map_comp, ← op_comp]
      rfl
    exact ConcreteCategory.congr_hom hcomm2 ((f.appIso V₂).inv x)

noncomputable def DualSection_toRestrict {X Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f]
    (E : X.Modules) {U : Y.Opens} (ψ : DualSection E (f ''ᵁ U)) :
    DualSection (E.restrict f) U where
  app V hVU :=
    have hV : f ''ᵁ V ≤ f ''ᵁ U := Set.image_mono hVU
    { toFun := fun m ↦ (f.appIso V).hom (ψ.app (f ''ᵁ V) hV ((E.restrictAppIso f V).hom m))
      map_add' := fun a b ↦ by simp
      map_smul' := fun r a ↦ by
        simp only [RingHom.id_apply]
        have hsr := Scheme.Modules.smul_restrictAppIso_hom_apply f E V r a
        change (E.restrictAppIso f V).hom (r • a) =
          (f.appIso V).inv r • (E.restrictAppIso f V).hom a at hsr
        rw [hsr, map_smul]
        change (f.appIso V).hom ((f.appIso V).inv r * _) = r * _
        rw [map_mul, Iso.inv_hom_id_apply] }
  naturality V₁ V₂ h12 hV₂ m := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    have h12' : f ''ᵁ V₁ ≤ f ''ᵁ V₂ := Set.image_mono h12
    have hV₂' : f ''ᵁ V₂ ≤ f ''ᵁ U := Set.image_mono hV₂
    have hm : (E.restrictAppIso f V₁).hom ((E.restrict f).presheaf.map (homOfLE h12).op m) =
        E.presheaf.map (homOfLE h12').op ((E.restrictAppIso f V₂).hom m) := rfl
    rw [hm, ψ.naturality h12' hV₂']
    exact ConcreteCategory.congr_hom
      (Scheme.Hom.appIso_hom_naturality f (homOfLE h12).op)
      (ψ.app (f ''ᵁ V₂) hV₂' ((E.restrictAppIso f V₂).hom m))

lemma DualSection_toRestrict_ofRestrict {X Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f]
    (E : X.Modules) {U : Y.Opens} (φ : DualSection (E.restrict f) U) :
    DualSection_toRestrict f E (DualSection_ofRestrict f E φ) = φ := by
  refine DualSection_ext fun V hVU m ↦ ?_
  have hop : f ⁻¹ᵁ (f ''ᵁ V) = V :=
    Opens.ext (Set.preimage_image_eq _ f.isOpenEmbedding.injective)
  have hgen : ∀ (V' : Y.Opens) (h : V' = V) (hV'U : V' ≤ U) (himg : f ''ᵁ V' = f ''ᵁ V),
      (f.appIso V).hom (X.presheaf.map (eqToHom himg.symm).op
        ((f.appIso V').inv (φ.app V' hV'U ((E.restrictAppIso f V').inv
          (E.presheaf.map (eqToHom himg).op ((E.restrictAppIso f V).hom m)))))) =
      φ.app V hVU m := by
    rintro V' rfl hV'U himg
    simp
  exact hgen (f ⁻¹ᵁ (f ''ᵁ V)) hop (openImm_preimage_le f (Set.image_mono hVU))
      (congr_arg (f ''ᵁ ·) hop)

lemma DualSection_ofRestrict_toRestrict {X Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f]
    (E : X.Modules) {U : Y.Opens} (ψ : DualSection E (f ''ᵁ U)) :
    DualSection_ofRestrict f E (DualSection_toRestrict f E ψ) = ψ := by
  refine DualSection_ext fun W hW m ↦ ?_
  have hVW : f ''ᵁ (f ⁻¹ᵁ W) = W := openImm_image_preimage f hW
  dsimp only [DualSection_toRestrict, DualSection_ofRestrict, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Iso.hom_inv_id_apply, Iso.inv_hom_id_apply]
  have hnat := ψ.naturality (le_of_eq hVW) hW m
  have heq : (homOfLE (le_of_eq hVW) : f ''ᵁ (f ⁻¹ᵁ W) ⟶ W) = eqToHom hVW := rfl
  rw [heq] at hnat
  rw [hnat]
  have hid : X.presheaf.map (eqToHom hVW).op ≫ X.presheaf.map (eqToHom hVW.symm).op = 𝟙 _ := by
    rw [← Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
            CategoryTheory.Functor.map_id]
  exact ConcreteCategory.congr_hom hid (ψ.app W hW m)

lemma toBidual_restrict_openImmersion {X Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f]
    (E : X.Modules) (U : Y.Opens) :
    Function.Bijective (toBidualApp (E.restrict f) U) ↔
      Function.Bijective (toBidualApp E (f ''ᵁ U)) := by
  let bwd : BidualSection E (f ''ᵁ U) → BidualSection (E.restrict f) U := fun Ψ ↦
    { app := fun V hVU φ ↦
        (f.appIso V).hom (Ψ.app (f ''ᵁ V) (Set.image_mono hVU) (DualSection_ofRestrict f E φ))
      map_add := fun V hVU φ₁ φ₂ ↦ by
        have hadd : DualSection_ofRestrict f E (DualSection.add φ₁ φ₂) =
            DualSection.add (DualSection_ofRestrict f E φ₁) (DualSection_ofRestrict f E φ₂) := by
          refine DualSection_ext fun W hW m ↦ ?_
          dsimp only [DualSection_ofRestrict, DualSection.add, LinearMap.add_apply,
            LinearMap.coe_mk, AddHom.coe_mk]
          change X.presheaf.map _ ((f.appIso _).inv (φ₁.app _ _ _ + φ₂.app _ _ _)) = _
          rw [map_add, map_add]
        exact (congr_arg (fun θ ↦ (f.appIso V).hom (Ψ.app _ _ θ)) hadd).trans
          ((congr_arg (f.appIso V).hom (Ψ.map_add _ _ _ _)).trans (map_add _ _ _))
      map_smul := fun V hVU r φ ↦ by
        have hsm : DualSection_ofRestrict f E (DualSection.smul r φ) =
            DualSection.smul ((f.appIso V).inv r) (DualSection_ofRestrict f E φ) := by
          refine DualSection_ext fun W hW m ↦ ?_
          let V' : Y.Opens := f ⁻¹ᵁ W
          have hV'V : V' ≤ V := openImm_preimage_le f hW
          have hVW : f ''ᵁ V' = W := openImm_image_preimage f hW
          dsimp only [DualSection_ofRestrict, DualSection.smul, LinearMap.smul_apply,
            smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk]
          rw [map_mul, map_mul]
          congr 1
          have hr := ConcreteCategory.congr_hom
            (Scheme.Hom.appIso_inv_naturality f (homOfLE hV'V).op) r
          change (f.appIso V').inv (Y.presheaf.map (homOfLE hV'V).op r) =
            X.presheaf.map (f.opensFunctor.map (homOfLE hV'V)).op ((f.appIso V).inv r) at hr
          rw [hr]
          have hc : X.presheaf.map (f.opensFunctor.map (homOfLE hV'V)).op ≫
              X.presheaf.map (eqToHom hVW.symm).op = X.presheaf.map (homOfLE hW).op := by
            rw [← Functor.map_comp]; rfl
          exact ConcreteCategory.congr_hom hc ((f.appIso V).inv r)
        exact (congr_arg (fun θ ↦ (f.appIso V).hom (Ψ.app _ _ θ)) hsm).trans
          ((congr_arg (f.appIso V).hom (Ψ.map_smul _ _ _ _)).trans
            (by rw [map_mul, Iso.inv_hom_id_apply]))
      naturality := fun V₁ V₂ h12 hV₂ φ ↦ by
        have hres : DualSection_ofRestrict f E (DualSection.res h12 φ) =
            DualSection.res (Set.image_mono h12) (DualSection_ofRestrict f E φ) :=
          DualSection_ext fun W hW m ↦ rfl
        rw [hres, Ψ.naturality (Set.image_mono h12) (Set.image_mono hV₂)]
        exact ConcreteCategory.congr_hom
          (Scheme.Hom.appIso_hom_naturality f (homOfLE h12).op) _ }
  let fwd : BidualSection (E.restrict f) U → BidualSection E (f ''ᵁ U) := fun Φ ↦
    { app := fun W hW ψ ↦
        let V : Y.Opens := f ⁻¹ᵁ W
        have hVU : V ≤ U := openImm_preimage_le f hW
        have hVW : f ''ᵁ V = W := openImm_image_preimage f hW
        X.presheaf.map (eqToHom hVW.symm).op
          ((f.appIso V).inv (Φ.app V hVU
            (DualSection_toRestrict f E (DualSection.res (le_of_eq hVW) ψ))))
      map_add := fun W hW ψ₁ ψ₂ ↦ by
        have hadd : ∀ (V : Y.Opens) (hVW : f ''ᵁ V = W),
            DualSection_toRestrict f E (DualSection.res (le_of_eq hVW) (DualSection.add ψ₁ ψ₂)) =
            DualSection.add
              (DualSection_toRestrict f E (DualSection.res (le_of_eq hVW) ψ₁))
              (DualSection_toRestrict f E (DualSection.res (le_of_eq hVW) ψ₂)) := fun V hVW ↦
          DualSection_ext fun V' hV' m ↦ by
            dsimp only [DualSection_toRestrict, DualSection.res, DualSection.add,
              LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
            rw [map_add]
        dsimp only
        exact (congr_arg (fun θ ↦ X.presheaf.map (eqToHom (openImm_image_preimage f hW).symm).op
          ((f.appIso (f ⁻¹ᵁ W)).inv (Φ.app (f ⁻¹ᵁ W) (openImm_preimage_le f hW) θ)))
            (hadd (f ⁻¹ᵁ W) (openImm_image_preimage f hW))).trans
          (by rw [Φ.map_add, map_add, map_add])
      map_smul := fun W hW r ψ ↦ by
        let V : Y.Opens := f ⁻¹ᵁ W
        have hVW : f ''ᵁ V = W := openImm_image_preimage f hW
        have hsm : DualSection_toRestrict f E
            (DualSection.res (le_of_eq hVW) (DualSection.smul r ψ)) =
            DualSection.smul ((f.appIso V).hom (X.presheaf.map (eqToHom hVW).op r))
              (DualSection_toRestrict f E (DualSection.res (le_of_eq hVW) ψ)) :=
          DualSection_ext fun V' hV' m ↦ by
            dsimp only [DualSection_toRestrict, DualSection.res, DualSection.smul,
              LinearMap.smul_apply, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk]
            rw [map_mul]
            congr 1
            have hr := (ConcreteCategory.congr_hom
              (Scheme.Hom.appIso_hom_naturality f (homOfLE hV').op)
              (X.presheaf.map (eqToHom hVW).op r)).symm
            change Y.presheaf.map (homOfLE hV').op ((f.appIso V).hom _) =
              (f.appIso V').hom (X.presheaf.map _ (X.presheaf.map (eqToHom hVW).op r)) at hr
            rw [hr]
            congr 1
            have hc : X.presheaf.map (eqToHom hVW).op ≫
                X.presheaf.map (f.opensFunctor.map (homOfLE hV')).op =
                X.presheaf.map (homOfLE (Set.Subset.trans (Set.image_mono hV')
                  (le_of_eq (congr_arg SetLike.coe hVW)))).op := by
              rw [← Functor.map_comp]; rfl
            exact (ConcreteCategory.congr_hom hc r).symm
        dsimp only
        rw [hsm, Φ.map_smul, map_mul, Iso.hom_inv_id_apply, map_mul]
        congr 1
        have hid : X.presheaf.map (eqToHom hVW).op ≫ X.presheaf.map (eqToHom hVW.symm).op =
            𝟙 _ := by
          rw [← Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
            CategoryTheory.Functor.map_id]
        exact ConcreteCategory.congr_hom hid r
      naturality := fun W₁ W₂ h12 hW₂ ψ ↦ by
        let V₁ : Y.Opens := f ⁻¹ᵁ W₁
        let V₂ : Y.Opens := f ⁻¹ᵁ W₂
        have hV12 : V₁ ≤ V₂ := fun y hy ↦ h12 hy
        have hV₂ : V₂ ≤ U := openImm_preimage_le f hW₂
        have hVW₁ : f ''ᵁ V₁ = W₁ := openImm_image_preimage f (h12.trans hW₂)
        have hVW₂ : f ''ᵁ V₂ = W₂ := openImm_image_preimage f hW₂
        dsimp only
        have hres : DualSection_toRestrict f E
            (DualSection.res (le_of_eq hVW₁) (DualSection.res h12 ψ)) =
            DualSection.res hV12
              (DualSection_toRestrict f E (DualSection.res (le_of_eq hVW₂) ψ)) :=
          DualSection_ext fun V' hV' m ↦ rfl
        rw [hres, Φ.naturality hV12 hV₂]
        set x := Φ.app V₂ hV₂ (DualSection_toRestrict f E (DualSection.res (le_of_eq hVW₂) ψ))
        have hr := ConcreteCategory.congr_hom
          (Scheme.Hom.appIso_inv_naturality f (homOfLE hV12).op) x
        change (f.appIso V₁).inv (Y.presheaf.map (homOfLE hV12).op x) =
          X.presheaf.map (f.opensFunctor.map (homOfLE hV12)).op ((f.appIso V₂).inv x) at hr
        rw [hr]
        have hc : X.presheaf.map (f.opensFunctor.map (homOfLE hV12)).op ≫
            X.presheaf.map (eqToHom hVW₁.symm).op =
            X.presheaf.map (eqToHom hVW₂.symm).op ≫ X.presheaf.map (homOfLE h12).op := by
          rw [← Functor.map_comp, ← Functor.map_comp]; rfl
        exact ConcreteCategory.congr_hom hc ((f.appIso V₂).inv x) }
  have hbf : Function.LeftInverse bwd fwd := fun Φ ↦ by
    refine BidualSection_ext fun V hVU φ ↦ ?_
    have hop : f ⁻¹ᵁ (f ''ᵁ V) = V :=
      Opens.ext (Set.preimage_image_eq _ f.isOpenEmbedding.injective)
    have hgen : ∀ (V' : Y.Opens) (h : V' = V) (hV'U : V' ≤ U) (himg : f ''ᵁ V' = f ''ᵁ V),
        (f.appIso V).hom (X.presheaf.map (eqToHom himg.symm).op
          ((f.appIso V').inv (Φ.app V' hV'U (DualSection_toRestrict f E
            (DualSection.res (le_of_eq himg) (DualSection_ofRestrict f E φ)))))) =
        Φ.app V hVU φ := by
      rintro V' rfl hV'U himg
      simp only [eqToHom_refl, op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply,
        Iso.inv_hom_id_apply]
      have h1 : DualSection.res (le_refl (f ''ᵁ V')) (DualSection_ofRestrict f E φ) =
          DualSection_ofRestrict f E φ := DualSection_ext fun _ _ _ ↦ rfl
      rw [h1, DualSection_toRestrict_ofRestrict]
    exact hgen (f ⁻¹ᵁ (f ''ᵁ V)) hop (openImm_preimage_le f (Set.image_mono hVU))
      (congr_arg (f ''ᵁ ·) hop)
  have hfb : Function.RightInverse bwd fwd := fun Ψ ↦ by
    refine BidualSection_ext fun W hW ψ ↦ ?_
    have hVW : f ''ᵁ (f ⁻¹ᵁ W) = W := openImm_image_preimage f hW
    dsimp only [bwd, fwd]
    rw [Iso.hom_inv_id_apply, DualSection_ofRestrict_toRestrict,
      Ψ.naturality (le_of_eq hVW) hW ψ]
    have hid : X.presheaf.map (homOfLE (le_of_eq hVW)).op ≫
        X.presheaf.map (eqToHom hVW.symm).op = 𝟙 _ := by
      rw [← Functor.map_comp]
      have ho : (homOfLE (le_of_eq hVW)).op ≫ (eqToHom hVW.symm).op = 𝟙 (op W) :=
        Subsingleton.elim _ _
      rw [ho, CategoryTheory.Functor.map_id]
    exact ConcreteCategory.congr_hom hid (Ψ.app W hW ψ)
  let eBid : BidualSection (E.restrict f) U ≃ BidualSection E (f ''ᵁ U) := ⟨fwd, bwd, hbf, hfb⟩
  let eSec : Γ(E.restrict f, U) ≃ Γ(E, f ''ᵁ U) := Equiv.refl _
  have hcomm : ∀ s : Γ(E.restrict f, U),
      bwd (toBidualApp E (f ''ᵁ U) (eSec s)) = toBidualApp (E.restrict f) U s := fun s ↦ by
    refine BidualSection_ext fun V hVU φ ↦ ?_
    dsimp only [bwd, toBidualApp]
    have hd := DualSection_toRestrict_ofRestrict f E φ
    have happ := congr_arg
      (fun θ ↦ θ.app V le_rfl ((E.restrict f).presheaf.map (homOfLE hVU).op s)) hd
    exact happ
  constructor
  · intro h
    have : toBidualApp E (f ''ᵁ U) = eBid ∘ toBidualApp (E.restrict f) U ∘ eSec.symm := by
      ext t : 1
      apply eBid.symm.injective
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      change bwd (toBidualApp E (f ''ᵁ U) t) = toBidualApp (E.restrict f) U (eSec.symm t)
      rw [← hcomm (eSec.symm t), eSec.apply_symm_apply]
    rw [this]
    exact eBid.bijective.comp (h.comp eSec.symm.bijective)
  · intro h
    have : toBidualApp (E.restrict f) U = eBid.symm ∘ toBidualApp E (f ''ᵁ U) ∘ eSec :=
      funext fun s ↦ (hcomm s).symm
    rw [this]
    exact eBid.symm.bijective.comp (h.comp eSec.bijective)

lemma module_section_ext {X : Scheme.{u}} (E : X.Modules) {ι : Type*}
    (W : ι → X.Opens) (U : X.Opens) (hW : ∀ a, W a ≤ U) (hcov : ⨆ a, W a = U)
    (s₁ s₂ : Γ(E, U))
    (h : ∀ a, E.presheaf.map (homOfLE (hW a)).op s₁ = E.presheaf.map (homOfLE (hW a)).op s₂) :
    s₁ = s₂ := by
  have hsh : TopCat.Presheaf.IsSheaf (E.presheaf ⋙ forget AddCommGrpCat) :=
    (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat) E.presheaf).mp E.isSheaf
  exact TopCat.Sheaf.eq_of_locally_eq' ⟨E.presheaf ⋙ forget AddCommGrpCat, hsh⟩ W U
    (fun a ↦ homOfLE (hW a)) (le_of_eq hcov.symm) s₁ s₂ h

lemma module_section_glue {X : Scheme.{u}} (E : X.Modules) {ι : Type*}
    (W : ι → X.Opens) (U : X.Opens) (hW : ∀ a, W a ≤ U) (hcov : ⨆ a, W a = U)
    (sf : ∀ a, Γ(E, W a))
    (hcompat : ∀ a b,
      E.presheaf.map (homOfLE (inf_le_left : W a ⊓ W b ≤ W a)).op (sf a) =
        E.presheaf.map (homOfLE (inf_le_right : W a ⊓ W b ≤ W b)).op (sf b)) :
    ∃ s : Γ(E, U), ∀ a, E.presheaf.map (homOfLE (hW a)).op s = sf a := by
  have hsh : TopCat.Presheaf.IsSheaf (E.presheaf ⋙ forget AddCommGrpCat) :=
    (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat) E.presheaf).mp E.isSheaf
  obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing'
    ⟨E.presheaf ⋙ forget AddCommGrpCat, hsh⟩ W U (fun a ↦ homOfLE (hW a))
    (le_of_eq hcov.symm) sf (fun a b ↦ hcompat a b)
  exact ⟨s, hs⟩

lemma ring_section_ext {X : Scheme.{u}} {ι : Type*}
    (W : ι → X.Opens) (U : X.Opens) (hW : ∀ a, W a ≤ U) (hcov : ⨆ a, W a = U)
    (s₁ s₂ : Γ(X, U))
    (h : ∀ a, X.presheaf.map (homOfLE (hW a)).op s₁ = X.presheaf.map (homOfLE (hW a)).op s₂) :
    s₁ = s₂ := by
  have hsh : TopCat.Presheaf.IsSheaf (X.presheaf ⋙ forget CommRingCat) :=
    (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget CommRingCat) X.presheaf).mp X.sheaf.2
  exact TopCat.Sheaf.eq_of_locally_eq' ⟨X.presheaf ⋙ forget CommRingCat, hsh⟩ W U
    (fun a ↦ homOfLE (hW a)) (le_of_eq hcov.symm) s₁ s₂ h

lemma ring_section_glue {X : Scheme.{u}} {ι : Type*}
    (W : ι → X.Opens) (U : X.Opens) (hW : ∀ a, W a ≤ U) (hcov : ⨆ a, W a = U)
    (sf : ∀ a, Γ(X, W a))
    (hcompat : ∀ a b,
      X.presheaf.map (homOfLE (inf_le_left : W a ⊓ W b ≤ W a)).op (sf a) =
        X.presheaf.map (homOfLE (inf_le_right : W a ⊓ W b ≤ W b)).op (sf b)) :
    ∃ s : Γ(X, U), ∀ a, X.presheaf.map (homOfLE (hW a)).op s = sf a := by
  have hsh : TopCat.Presheaf.IsSheaf (X.presheaf ⋙ forget CommRingCat) :=
    (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget CommRingCat) X.presheaf).mp X.sheaf.2
  obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing'
    ⟨X.presheaf ⋙ forget CommRingCat, hsh⟩ W U (fun a ↦ homOfLE (hW a))
    (le_of_eq hcov.symm) sf (fun a b ↦ hcompat a b)
  exact ⟨s, hs⟩

lemma toBidual_bijective_of_cover {X : Scheme.{u}} (E : X.Modules) {ι : Type*}
    (W : ι → X.Opens) (U : X.Opens) (hW : ∀ a, W a ≤ U) (hcov : ⨆ a, W a = U)
    (hbij : ∀ a (V : X.Opens), V ≤ W a → Function.Bijective (toBidualApp E V)) :
    Function.Bijective (toBidualApp E U) := by
  refine ⟨?_, ?_⟩
  · intro s₁ s₂ h
    refine module_section_ext E W U hW hcov s₁ s₂ fun a ↦ (hbij a (W a) le_rfl).1 ?_
    rw [← toBidualApp_res (hW a), ← toBidualApp_res (hW a), h]
  · intro Ψ
    choose sf hsf using fun a ↦ (hbij a (W a) le_rfl).2 (BidualSection_res (hW a) Ψ)
    have hcompat : ∀ a b,
        E.presheaf.map (homOfLE (inf_le_left : W a ⊓ W b ≤ W a)).op (sf a) =
          E.presheaf.map (homOfLE (inf_le_right : W a ⊓ W b ≤ W b)).op (sf b) := by
      intro a b
      refine (hbij a (W a ⊓ W b) inf_le_left).1 ?_
      rw [← toBidualApp_res inf_le_left, ← toBidualApp_res inf_le_right, hsf a, hsf b]
      rfl
    obtain ⟨s, hs⟩ := module_section_glue E W U hW hcov sf hcompat
    refine ⟨s, BidualSection_ext fun V hVU φ ↦ ?_⟩
    have hVcov : ⨆ a, V ⊓ W a = V := by
      ext x
      change (x ∈ ⨆ a, V ⊓ W a) ↔ x ∈ V
      rw [Opens.mem_iSup]
      refine ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ?_⟩
      obtain ⟨a, ha⟩ := Opens.mem_iSup.mp (hcov.symm ▸ hVU hx)
      exact ⟨a, hx, ha⟩
    refine ring_section_ext (fun a ↦ V ⊓ W a) V (fun _ ↦ inf_le_left) hVcov _ _ fun a ↦ ?_
    rw [← (toBidualApp E U s).naturality inf_le_left hVU φ,
      ← Ψ.naturality inf_le_left hVU φ]
    have h1 := congr_arg
      (fun Φ ↦ Φ.app (V ⊓ W a) inf_le_right (DualSection.res inf_le_left φ))
      (toBidualApp_res (hW a) s)
    dsimp only [BidualSection_res] at h1
    rw [h1, hs a, hsf a]
    rfl

/-- Direct finite-product module `𝒪_X^F`, isomorphic to `SheafOfModules.free F`. -/
noncomputable def piModule (X : Scheme.{u}) (F : Type u) : X.Modules where
  val :=
    { obj := fun U ↦ ModuleCat.of (X.ringCatSheaf.obj.obj U) (F → (X.ringCatSheaf.obj.obj U))
      map := fun {U V} i ↦ ModuleCat.ofHom
        (X := ModuleCat.of (X.ringCatSheaf.obj.obj U) (F → (X.ringCatSheaf.obj.obj U)))
        (Y := (ModuleCat.restrictScalars (X.ringCatSheaf.obj.map i).hom).obj
          (ModuleCat.of (X.ringCatSheaf.obj.obj V) (F → (X.ringCatSheaf.obj.obj V))))
        { toFun := fun s j ↦ X.presheaf.map i (s j)
          map_add' := fun a b ↦ funext fun j ↦ map_add (X.presheaf.map i).hom (a j) (b j)
          map_smul' := fun r a ↦ funext fun j ↦ map_mul (X.presheaf.map i).hom r (a j) }
      map_id := fun U ↦ ModuleCat.hom_ext (LinearMap.ext fun s ↦
        funext fun j ↦ ConcreteCategory.congr_hom (X.presheaf.map_id U) (s j))
      map_comp := fun f g ↦ ModuleCat.hom_ext (LinearMap.ext fun s ↦
        funext fun j ↦ ConcreteCategory.congr_hom (X.presheaf.map_comp f g) (s j)) }
  isSheaf := by
    refine (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat) _).mpr ?_
    rw [
      TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types]
    intro ι W sf hcompat
    have hW : ∀ a, W a ≤ iSup W := le_iSup W
    have hgl : ∀ j : F, ∃ s : Γ(X, iSup W),
        ∀ a, X.presheaf.map (homOfLE (hW a)).op s = (sf a : F → Γ(X, W a)) j := fun j ↦
      ring_section_glue W (iSup W) hW rfl (fun a ↦ (sf a : F → Γ(X, W a)) j) fun a b ↦
        congr_fun (hcompat a b) j
    choose s hs using hgl
    refine ⟨(s : F → Γ(X, iSup W)), fun a ↦ funext fun j ↦ hs j a,
      fun s' hs' ↦ funext fun j ↦ ?_⟩
    exact ring_section_ext W (iSup W) hW rfl ((s' : F → Γ(X, iSup W)) j) (s j) fun a ↦
      (congr_fun (hs' a) j).trans (hs j a).symm

lemma piModule_toBidual_bijective (X : Scheme.{u}) (F : Type u) [Fintype F] (U : X.Opens) :
    Function.Bijective (toBidualApp (piModule X F) U) := by
  classical
  let piGet {V : X.Opens} (s : Γ(piModule X F, V)) (i : F) : Γ(X, V) := (s : F → _) i
  let basisSec : ∀ (V : X.Opens), F → Γ(piModule X F, V) := fun V j ↦
    (fun i ↦ if i = j then (1 : Γ(X, V)) else 0 : F → Γ(X, V))
  let projDual : ∀ (V : X.Opens), F → DualSection (piModule X F) V := fun V j ↦
    { app := fun W _ ↦
        { toFun := fun s : Γ(piModule X F, W) ↦ (s : F → Γ(X, W)) j
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      naturality := fun _ _ _ _ _ ↦ rfl }
  refine ⟨?_, ?_⟩
  · intro s₁ s₂ h
    refine funext fun j ↦ ?_
    have hj := congr_arg (fun Φ ↦ Φ.app U le_rfl (projDual U j)) h
    have h1 : (toBidualApp (piModule X F) U s₁).app U le_rfl (projDual U j) = piGet s₁ j :=
      congr_fun (ConcreteCategory.congr_hom ((piModule X F).presheaf.map_id (op U)) s₁) j
    have h2 : (toBidualApp (piModule X F) U s₂).app U le_rfl (projDual U j) = piGet s₂ j :=
      congr_fun (ConcreteCategory.congr_hom ((piModule X F).presheaf.map_id (op U)) s₂) j
    exact h1.symm.trans (hj.trans h2)
  · intro Ψ
    have hadd_sum : ∀ {α : Type u} (l : List α) (V : X.Opens) (hVU : V ≤ U)
        (g : α → DualSection (piModule X F) V) (z : DualSection (piModule X F) V),
        Ψ.app V hVU (l.foldr (fun a acc ↦ DualSection.add (g a) acc) z) =
          (l.map fun a ↦ Ψ.app V hVU (g a)).sum + Ψ.app V hVU z := by
      intro α l V hVU g z
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.foldr_cons, Ψ.map_add, ih, List.map_cons, List.sum_cons, add_assoc]
    have hzero : ∀ (V : X.Opens) (hVU : V ≤ U),
        Ψ.app V hVU
          { app := fun W _ ↦ 0
            naturality := fun _ _ _ _ _ ↦ (map_zero (X.presheaf.map _).hom).symm } = 0 := by
      intro V hVU
      let z : DualSection (piModule X F) V :=
        { app := fun W _ ↦ 0
          naturality := fun _ _ _ _ _ ↦ (map_zero (X.presheaf.map _).hom).symm }
      have hz : DualSection.smul (0 : Γ(X, V)) z = z :=
        DualSection_ext fun W _ m ↦ by
          change X.presheaf.map _ 0 * 0 = 0; simp
      have := Ψ.map_smul V hVU 0 z
      rw [hz, zero_mul] at this
      exact this
    let s : F → Γ(X, U) := fun j ↦ Ψ.app U le_rfl (projDual U j)
    refine ⟨s, BidualSection_ext fun V hVU φ ↦ ?_⟩
    let z : DualSection (piModule X F) V :=
      { app := fun W _ ↦ 0
        naturality := fun _ _ _ _ _ ↦ (map_zero (X.presheaf.map _).hom).symm }
    let g : F → DualSection (piModule X F) V := fun j ↦
      DualSection.smul (φ.app V le_rfl (basisSec V j)) (projDual V j)
    let l : List F := Finset.univ.toList
    have hφ_eq : φ = l.foldr (fun j acc ↦ DualSection.add (g j) acc) z := by
      refine DualSection_ext fun W hWV m ↦ ?_
      have hfold : ∀ (l' : List F),
          (l'.foldr (fun j acc ↦ DualSection.add (g j) acc) z).app W hWV m =
            (l'.map fun j ↦ piGet m j *
              X.presheaf.map (homOfLE hWV).op (φ.app V le_rfl (basisSec V j))).sum := by
        intro l'
        induction l' with
        | nil => rfl
        | cons a l' ih =>
          change X.presheaf.map (homOfLE hWV).op (φ.app V le_rfl (basisSec V a)) *
            piGet m a +
            (l'.foldr (fun j acc ↦ DualSection.add (g j) acc) z).app W hWV m = _
          rw [ih, List.map_cons, List.sum_cons, mul_comm]
      rw [hfold l]
      have hm_eq : m = ∑ j : F, (piGet m j : Γ(X, W)) • basisSec W j :=
        funext fun i ↦ by
          let sc : F → Γ(X, W) := fun j ↦ piGet m j
          have hsum : ∀ (S : Finset F),
              piGet (∑ j ∈ S, sc j • basisSec W j) i =
                ∑ j ∈ S, sc j * (if i = j then (1 : Γ(X, W)) else 0) := by
            intro S
            refine Finset.induction_on S rfl fun a S' ha ih ↦ ?_
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            exact congr_arg₂ (· + ·) rfl ih
          exact (by simp [sc] : piGet m i =
            ∑ j : F, sc j * (if i = j then (1 : Γ(X, W)) else 0)).trans (hsum Finset.univ).symm
      have hbasis_res : ∀ j : F,
          (piModule X F).presheaf.map (homOfLE hWV).op (basisSec V j) = basisSec W j :=
        fun j ↦ funext fun i ↦ by
          change X.presheaf.map (homOfLE hWV).op (if i = j then (1 : Γ(X, V)) else 0) =
            if i = j then (1 : Γ(X, W)) else 0
          split_ifs <;> simp
      conv_lhs => rw [hm_eq]
      rw [map_sum]
      have hsum_eq : ∑ j : F, φ.app W hWV ((piGet m j : Γ(X, W)) • basisSec W j) =
          ∑ j : F, piGet m j *
            X.presheaf.map (homOfLE hWV).op (φ.app V le_rfl (basisSec V j)) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [map_smul, smul_eq_mul, ← hbasis_res j, φ.naturality hWV le_rfl]
      rw [hsum_eq]; symm
      change (List.map _ Finset.univ.toList).sum = _; simp [Finset.sum_map_toList]
    have hΨ_eval : Ψ.app V hVU φ =
        ∑ j : F, φ.app V le_rfl (basisSec V j) *
          X.presheaf.map (homOfLE hVU).op (s j) := by
      conv_lhs => rw [hφ_eq]
      rw [hadd_sum l V hVU g z, hzero V hVU, add_zero]
      have hmap : (l.map fun j ↦ Ψ.app V hVU (g j)) =
          l.map fun j ↦ φ.app V le_rfl (basisSec V j) *
            X.presheaf.map (homOfLE hVU).op (s j) :=
        List.map_congr_left fun j _ ↦ by
          rw [Ψ.map_smul]
          congr 1
          have hpres : projDual V j = DualSection.res hVU (projDual U j) := rfl
          rw [hpres, Ψ.naturality hVU le_rfl]
      rw [hmap]; change (List.map _ Finset.univ.toList).sum = _; simp [Finset.sum_map_toList]
    rw [hΨ_eval]
    have hs_eq : (piModule X F).presheaf.map (homOfLE hVU).op (s : Γ(piModule X F, U)) =
        ∑ j : F, X.presheaf.map (homOfLE hVU).op (s j) • basisSec V j :=
      funext fun i ↦ by
        change X.presheaf.map (homOfLE hVU).op (s i) =
          (∑ j : F, (fun l ↦ X.presheaf.map (homOfLE hVU).op (s j) *
            if l = j then (1 : Γ(X, V)) else 0)) i
        simp [Finset.sum_apply]
    change φ.app V le_rfl ((piModule X F).presheaf.map (homOfLE hVU).op s) = _
    rw [hs_eq, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

/-- Canonical isomorphism `SheafOfModules.free F ≅ piModule X F` for finite `F`. -/
noncomputable def freeIsoPiModule (X : Scheme.{u}) (F : Type u) [Fintype F] :
    SheafOfModules.free (R := X.ringCatSheaf) F ≅ piModule X F := by
  classical
  let eSec : F → (piModule X F).sections := fun j ↦
    { val := fun U ↦ (fun i ↦ if i = j then (1 : Γ(X, unop U)) else 0 : F → Γ(X, unop U))
      property := fun {U V} f ↦ funext fun i ↦ by
        change X.presheaf.map f (if i = j then (1 : Γ(X, unop U)) else 0) =
          if i = j then (1 : Γ(X, unop V)) else 0
        split_ifs
        · exact map_one (X.presheaf.map f).hom
        · exact map_zero (X.presheaf.map f).hom }
  let toP : SheafOfModules.free (R := X.ringCatSheaf) F ⟶ piModule X F :=
    ((piModule X F).freeHomEquiv).symm eSec
  let fromP : piModule X F ⟶ SheafOfModules.free (R := X.ringCatSheaf) F :=
    { val :=
        { app := fun U ↦
            let Fr : X.Modules := SheafOfModules.free (R := X.ringCatSheaf) F
            let b : F → Fr.val.obj U := fun j ↦
              (SheafOfModules.freeSection (R := X.ringCatSheaf) (I := F) j).val U
            ModuleCat.ofHom
              { toFun := fun s : F → (X.ringCatSheaf.obj.obj U) ↦ ∑ j : F, s j • b j
                map_add' := fun a c ↦ by simp [add_smul, Finset.sum_add_distrib]
                map_smul' := fun r a ↦ by simp [Finset.smul_sum, mul_smul] }
          naturality := fun {U V} f ↦ by
            let Fr : X.Modules := SheafOfModules.free (R := X.ringCatSheaf) F
            let bU : F → Fr.val.obj U := fun j ↦ (SheafOfModules.freeSection j).val U
            let bV : F → Fr.val.obj V := fun j ↦ (SheafOfModules.freeSection j).val V
            refine ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_)
            change ∑ j : F, X.ringCatSheaf.obj.map f (s j) • bV j =
              Fr.val.map f (∑ j : F, s j • bU j)
            exact ((map_sum (Fr.val.map f).hom (fun j : F ↦ s j • bU j) Finset.univ).trans
              (Finset.sum_congr rfl fun j _ ↦
                (Fr.val.map_smul f (s j) (bU j)).trans
                  (congr_arg (fun z : Fr.val.obj V ↦ (X.ringCatSheaf.obj.map f (s j)) • z)
                    ((SheafOfModules.freeSection (R := X.ringCatSheaf) j).property f)))).symm } }

  refine ⟨toP, fromP, ?_, ?_⟩
  · apply (SheafOfModules.freeHomEquiv _).injective
    ext j U
    have h1 := congr_fun (congr_arg Subtype.val
      (SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection eSec j)) U
    let Fr : X.Modules := SheafOfModules.free (R := X.ringCatSheaf) F
    let b : F → Fr.val.obj U := fun l ↦ (SheafOfModules.freeSection l).val U
    have h1' : toP.val.app U (b j) = (eSec j).val U := h1
    change fromP.val.app U (toP.val.app U (b j)) = b j
    rw [h1']
    change ∑ l : F, (if l = j then (1 : X.ringCatSheaf.obj.obj U) else 0) • b l = b j
    exact (Finset.sum_eq_single j (fun l _ hne ↦ by rw [if_neg hne, zero_smul])
      (fun hn ↦ absurd (Finset.mem_univ j) hn)).trans (by rw [if_pos rfl, one_smul])
  · let Fr : X.Modules := SheafOfModules.free (R := X.ringCatSheaf) F
    apply Scheme.Modules.hom_ext
    intro U
    refine ConcreteCategory.ext (AddMonoidHom.ext fun s ↦ ?_)
    change (fun i ↦ _) = (s : F → Γ(X, U))
    refine funext fun i ↦ ?_
    let sF : F → X.ringCatSheaf.obj.obj (op U) := s
    let bU : F → Fr.val.obj (op U) := fun j ↦ (SheafOfModules.freeSection j).val (op U)
    let eU : F → (piModule X F).val.obj (op U) := fun j ↦ (eSec j).val (op U)
    have hmap : toP.val.app (op U) (∑ j : F, sF j • bU j) = ∑ j : F, sF j • eU j := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(toP.val.app (op U)).hom.map_smul]
      exact congr_arg (sF j • ·) (congr_fun (congr_arg Subtype.val
        (SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection eSec j)) (op U))
    refine (congr_fun hmap i).trans ?_
    let sG : F → Γ(X, U) := s
    change (∑ j : F, (fun l ↦ sG j * if l = j then (1 : Γ(X, U)) else 0)) i = sG i
    simp [Finset.sum_apply]

noncomputable abbrev specOpenAlg (R : CommRingCat.{u}) (V : (Spec R).Opens) :
    Algebra R Γ(Spec R, V) :=
  StructureSheaf.openAlgebra R (op V)

noncomputable def specToOpen (R : CommRingCat.{u}) (V : (Spec R).Opens) : R →+* Γ(Spec R, V) :=
  @algebraMap R Γ(Spec R, V) _ _ (specOpenAlg R V)

lemma specToOpen_res {R : CommRingCat.{u}} {W V : (Spec R).Opens} (hWV : W ≤ V) (r : R) :
    (Spec R).presheaf.map (homOfLE hWV).op (specToOpen R V r) = specToOpen R W r := rfl

lemma specBasic_isLocalization (R : CommRingCat.{u}) (s : R) :
    letI : Algebra R Γ(Spec R, PrimeSpectrum.basicOpen s) :=
      specOpenAlg R (PrimeSpectrum.basicOpen s)
    IsLocalization.Away s Γ(Spec R, PrimeSpectrum.basicOpen s) :=
  StructureSheaf.IsLocalization.to_basicOpen R s

lemma spec_ring_isUnit_away {R : CommRingCat.{u}} (s : R) (V : (Spec R).Opens)
    (hV : V ≤ PrimeSpectrum.basicOpen s) :
    IsUnit (specToOpen R V s) := by
  let : Algebra R Γ(Spec R, PrimeSpectrum.basicOpen s) :=
    specOpenAlg R (PrimeSpectrum.basicOpen s)
  have : IsLocalization.Away s Γ(Spec R, PrimeSpectrum.basicOpen s) :=
    specBasic_isLocalization R s
  have hu : IsUnit (specToOpen R (PrimeSpectrum.basicOpen s) s) :=
    IsLocalization.map_units Γ(Spec R, PrimeSpectrum.basicOpen s)
      (⟨s, 1, pow_one s⟩ : Submonoid.powers s)
  rw [← specToOpen_res hV s]
  exact hu.map ((Spec R).presheaf.map (homOfLE hV).op).hom

noncomputable def specBasicRingEquiv (R : CommRingCat.{u}) (s : R) :
    Localization.Away s ≃+* Γ(Spec R, PrimeSpectrum.basicOpen s) :=
  letI : Algebra R Γ(Spec R, PrimeSpectrum.basicOpen s) :=
    specOpenAlg R (PrimeSpectrum.basicOpen s)
  haveI : IsLocalization.Away s Γ(Spec R, PrimeSpectrum.basicOpen s) :=
    specBasic_isLocalization R s
  (IsLocalization.algEquiv (Submonoid.powers s)
    (Localization.Away s) Γ(Spec R, PrimeSpectrum.basicOpen s)).toRingEquiv

lemma specBasicRingEquiv_algebraMap (R : CommRingCat.{u}) (s : R) (r : R) :
    specBasicRingEquiv R s (algebraMap R (Localization.Away s) r) =
      specToOpen R (PrimeSpectrum.basicOpen s) r := by
  let : Algebra R Γ(Spec R, PrimeSpectrum.basicOpen s) :=
    specOpenAlg R (PrimeSpectrum.basicOpen s)
  have : IsLocalization.Away s Γ(Spec R, PrimeSpectrum.basicOpen s) :=
    specBasic_isLocalization R s
  exact AlgEquiv.commutes (IsLocalization.algEquiv (Submonoid.powers s)
    (Localization.Away s) Γ(Spec R, PrimeSpectrum.basicOpen s)) r

noncomputable abbrev tildeSecR {R : CommRingCat.{u}} (M : ModuleCat.{u} R)
    (W : (Spec R).Opens) : Type u :=
  (modulesSpecToSheaf.obj (tilde M)).obj.obj (op W)

noncomputable def tildeBasicEquiv {R : CommRingCat.{u}} (M : ModuleCat.{u} R) (s : R)
    {N : Type u} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)
    (hf : IsLocalizedModule (Submonoid.powers s) f) :
    N ≃ₗ[R] tildeSecR M (PrimeSpectrum.basicOpen s) :=
  haveI := hf
  haveI : IsLocalizedModule (Submonoid.powers s)
      (tilde.toOpen M (PrimeSpectrum.basicOpen s)).hom :=
    inferInstanceAs (IsLocalizedModule.Away s (tilde.toOpen M (PrimeSpectrum.basicOpen s)).hom)
  IsLocalizedModule.linearEquiv (Submonoid.powers s) f
    (tilde.toOpen M (PrimeSpectrum.basicOpen s)).hom

lemma tildeBasicEquiv_apply {R : CommRingCat.{u}} (M : ModuleCat.{u} R) (s : R)
    {N : Type u} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)
    (hf : IsLocalizedModule (Submonoid.powers s) f) (m : M) :
    tildeBasicEquiv M s f hf (f m) = (tilde.toOpen M (PrimeSpectrum.basicOpen s)) m := by
  have := hf
  have : IsLocalizedModule (Submonoid.powers s)
      (tilde.toOpen M (PrimeSpectrum.basicOpen s)).hom :=
    inferInstanceAs (IsLocalizedModule.Away s (tilde.toOpen M (PrimeSpectrum.basicOpen s)).hom)
  exact IsLocalizedModule.linearEquiv_apply (Submonoid.powers s) f
    (tilde.toOpen M (PrimeSpectrum.basicOpen s)).hom m

lemma spec_basicOpen_cover {R : CommRingCat.{u}} (U : (Spec R).Opens) :
    ⨆ (t : {t : R // PrimeSpectrum.basicOpen t ≤ U}), PrimeSpectrum.basicOpen t.1 = U := by
  ext x
  simp only [Opens.mem_iSup, SetLike.mem_coe]
  refine ⟨fun ⟨t, hx⟩ ↦ t.2 hx, fun hx ↦ ?_⟩
  obtain ⟨_, ⟨t, rfl⟩, hxt, htU⟩ :=
    Opens.isBasis_iff_nbhd.mp (PrimeSpectrum.isBasis_basic_opens (R := R)) hx
  exact ⟨⟨t, htU⟩, hxt⟩

/-- On a basic open `D(s) ⊆ Spec R`, sections of `(tilde M)^∨` identify with
`Hom_{R_s}(M_s, R_s)` for any localization `f : M →ₗ[R] N` away from `s`. -/
noncomputable def tildeBasicOpenDualFwd {R : CommRingCat.{u}} (M : ModuleCat.{u} R)
    (s : R) {N : Type u} [AddCommGroup N] [Module R N]
    [Module (Localization.Away s) N] [IsScalarTower R (Localization.Away s) N]
    (f : M →ₗ[R] N) (hf : IsLocalizedModule (Submonoid.powers s) f)
    (φ : DualSection (tilde M) (PrimeSpectrum.basicOpen s)) :
    Module.Dual (Localization.Away s) N :=
  let Rs := Localization.Away s
  let Us : (Spec R).Opens := PrimeSpectrum.basicOpen s
  let eRing : Rs ≃+* Γ(Spec R, Us) := specBasicRingEquiv R s
  let eMod : N ≃ₗ[R] tildeSecR M Us := tildeBasicEquiv M s f hf
  { toFun := fun x ↦ eRing.symm (φ.app Us le_rfl (eMod x))
    map_add' := fun a b ↦ by
      rw [eMod.map_add]
      exact (congr_arg eRing.symm ((φ.app Us le_rfl).map_add (eMod a) (eMod b))).trans
        (map_add eRing.symm _ _)
    map_smul' := fun c x ↦ by
      simp only [RingHom.id_apply, smul_eq_mul]
      obtain ⟨⟨r, d⟩, hc⟩ := IsLocalization.surj (Submonoid.powers s) c
      have hc' : c * algebraMap R Rs d.1 = algebraMap R Rs r := hc
      have hud : IsUnit (algebraMap R Rs d.1) := IsLocalization.map_units Rs d
      apply hud.mul_left_cancel
      have hsmul : ∀ (a : R) (y : N),
          eRing.symm (φ.app Us le_rfl (eMod (a • y))) =
            algebraMap R Rs a * eRing.symm (φ.app Us le_rfl (eMod y)) := fun a y ↦ by
        let ey : Γ(tilde M, Us) := eMod y
        have heq : (eMod (a • y) : Γ(tilde M, Us)) =
            (specToOpen R Us a) • ey := eMod.map_smul a y
        rw [heq, (φ.app Us le_rfl).map_smul, smul_eq_mul, map_mul,
          ← specBasicRingEquiv_algebraMap R s a, eRing.symm_apply_apply]
      have h1 : algebraMap R Rs d.1 * eRing.symm (φ.app Us le_rfl (eMod (c • x))) =
          eRing.symm (φ.app Us le_rfl (eMod (r • x))) := by
        rw [← hsmul d.1 (c • x), ← IsScalarTower.algebraMap_smul Rs d.1, smul_smul,
          mul_comm (algebraMap R Rs d.1) c, hc', IsScalarTower.algebraMap_smul]
      rw [h1, hsmul r x, ← hc']
      ring }

noncomputable def tildeBasicOpenDualEquiv {R : CommRingCat.{u}} (M : ModuleCat.{u} R)
    (s : R) {N : Type u} [AddCommGroup N] [Module R N] [Module (Localization.Away s) N]
    [IsScalarTower R (Localization.Away s) N]
    (f : M →ₗ[R] N) (hf : IsLocalizedModule (Submonoid.powers s) f) :
    DualSection (tilde M) (PrimeSpectrum.basicOpen s) ≃
      Module.Dual (Localization.Away s) N := by
  haveI : IsLocalizedModule (Submonoid.powers s) f := hf
  let Rs := Localization.Away s
  let Us : (Spec R).Opens := PrimeSpectrum.basicOpen s
  let eRing : Rs ≃+* Γ(Spec R, Us) := specBasicRingEquiv R s
  have heRing_alg : ∀ r : R, eRing (algebraMap R Rs r) = specToOpen R Us r :=
    specBasicRingEquiv_algebraMap R s
  let eMod : N ≃ₗ[R] tildeSecR M Us := tildeBasicEquiv M s f hf
  have hsmul_R : ∀ (W : (Spec R).Opens) (r : R) (x : Γ(tilde M, W)),
      (r • (x : (modulesSpecToSheaf.obj (tilde M)).obj.obj (op W)) : Γ(tilde M, W)) =
        specToOpen R W r • x := fun _ _ _ ↦ rfl
  let fwd : DualSection (tilde M) Us → Module.Dual Rs N := fun φ ↦
    { toFun := fun x ↦ eRing.symm (φ.app Us le_rfl (eMod x))
      map_add' := fun a b ↦ by
        rw [eMod.map_add]
        exact (congr_arg eRing.symm ((φ.app Us le_rfl).map_add _ _)).trans (eRing.symm.map_add _ _)
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply]
        obtain ⟨⟨num, den⟩, hc⟩ := IsLocalization.surj (Submonoid.powers s) c
        dsimp only at hc
        have huden : IsUnit (algebraMap R Rs den.1) := IsLocalization.map_units Rs den
        apply huden.mul_left_cancel
        have h1 : algebraMap R Rs den.1 * (c * eRing.symm (φ.app Us le_rfl (eMod x))) =
            algebraMap R Rs num * eRing.symm (φ.app Us le_rfl (eMod x)) := by
          rw [← mul_assoc, mul_comm (algebraMap R Rs den.1) c, hc]
        change algebraMap R Rs den.1 * eRing.symm _ = algebraMap R Rs den.1 * (c * eRing.symm _)
        rw [h1]
        have h2 : algebraMap R Rs den.1 • (c • x) = num • x := by
          rw [smul_smul, mul_comm, hc, ← IsScalarTower.algebraMap_smul Rs num x]
        apply eRing.injective
        simp only [map_mul, eRing.apply_symm_apply, heRing_alg]
        have hsm1 := (φ.app Us le_rfl).map_smul (specToOpen R Us den.1) (eMod (c • x))
        have hsm2 := (φ.app Us le_rfl).map_smul (specToOpen R Us num) (eMod x)
        change specToOpen R Us den.1 • φ.app Us le_rfl (eMod (c • x)) =
          specToOpen R Us num • φ.app Us le_rfl (eMod x)
        rw [← hsm1, ← hsm2]
        exact congr_arg (φ.app Us le_rfl) (by
          change den.1 • eMod (c • x) = num • eMod x
          rw [← eMod.map_smul, ← eMod.map_smul,
            ← IsScalarTower.algebraMap_smul Rs den.1 (c • x), h2]) }
  let bOpen (t : R) : (Spec R).Opens := PrimeSpectrum.basicOpen t
  have unitEndOfLe : ∀ (t : R) (W : (Spec R).Opens) (hW : W ≤ bOpen t),
      letI : Algebra R Γ(Spec R, W) := specOpenAlg R W
      ∀ y : Submonoid.powers t, IsUnit (algebraMap R (Module.End R Γ(Spec R, W)) y.1) := by
    intro t W hW
    let : Algebra R Γ(Spec R, W) := specOpenAlg R W
    rintro ⟨_, e, rfl⟩
    obtain ⟨u, hu⟩ := (spec_ring_isUnit_away t W hW).pow e
    have hu' : u.1 = specToOpen R W (t ^ e) := by rw [hu, map_pow]
    exact ⟨⟨{
      toFun := fun z : Γ(Spec R, W) ↦ u.1 * z
      map_add' := fun a b ↦ mul_add u.1 a b
      map_smul' := fun r a ↦ by
        simp only [RingHom.id_apply, Algebra.smul_def]; ring }, {
      toFun := fun z : Γ(Spec R, W) ↦ (↑u⁻¹ : Γ(Spec R, W)) * z
      map_add' := fun a b ↦ mul_add _ a b
      map_smul' := fun r a ↦ by
        simp only [RingHom.id_apply, Algebra.smul_def]; ring },
      by ext z; change u.1 * ((↑u⁻¹ : Γ(Spec R, W)) * z) = z; simp [← mul_assoc],
      by ext z; change (↑u⁻¹ : Γ(Spec R, W)) * (u.1 * z) = z; simp [← mul_assoc]⟩,
      LinearMap.ext fun z ↦ by
        change u.1 * z = t ^ e • z
        rw [Algebra.smul_def]; exact congr_arg (· * z) hu'⟩
  let liftOnBasic (lam : Module.Dual Rs N) (t : R) (ht : bOpen t ≤ Us) :
      Γ(tilde M, bOpen t) →ₗ[Γ(Spec R, bOpen t)] Γ(Spec R, bOpen t) :=
    letI : Algebra R Γ(Spec R, bOpen t) := specOpenAlg R (bOpen t)
    haveI : IsLocalization.Away t Γ(Spec R, bOpen t) := specBasic_isLocalization R t
    haveI : IsLocalizedModule (Submonoid.powers t) (tilde.toOpen M (bOpen t)).hom :=
      inferInstanceAs (IsLocalizedModule.Away t (tilde.toOpen M (PrimeSpectrum.basicOpen t)).hom)
    let ρ : Rs →+* Γ(Spec R, bOpen t) :=
      IsLocalization.Away.lift s (spec_ring_isUnit_away s (bOpen t) ht)
    let g0 : M →ₗ[R] Γ(Spec R, bOpen t) :=
      { toFun := fun m ↦ ρ (lam (f m))
        map_add' := fun a b ↦ by simp
        map_smul' := fun r a ↦ by
          simp only [RingHom.id_apply, Algebra.smul_def]
          change ρ (lam (f (r • a))) = specToOpen R (bOpen t) r * ρ (lam (f a))
          rw [map_smul, ← IsScalarTower.algebraMap_smul Rs r (f a), map_smul, smul_eq_mul,
            map_mul, IsLocalization.Away.lift_eq s (spec_ring_isUnit_away s (bOpen t) ht)] }
    let lR : tildeSecR M (bOpen t) →ₗ[R] Γ(Spec R, bOpen t) :=
      IsLocalizedModule.lift (Submonoid.powers t) (tilde.toOpen M (bOpen t)).hom g0
        (unitEndOfLe t (bOpen t) le_rfl)
    { toFun := fun x ↦ lR x
      map_add' := fun a b ↦ lR.map_add a b
      map_smul' := fun c x ↦ by
        obtain ⟨⟨num, den⟩, hc⟩ := IsLocalization.surj (Submonoid.powers t) c
        have hc' : c * specToOpen R (bOpen t) den.1 = specToOpen R (bOpen t) num := hc
        have huden : IsUnit (specToOpen R (bOpen t) den.1) :=
          IsLocalization.map_units Γ(Spec R, bOpen t) den
        simp only [RingHom.id_apply, smul_eq_mul]
        apply huden.mul_left_cancel
        have hmul1 : lR ((specToOpen R (bOpen t) den.1 * c) • x) =
            specToOpen R (bOpen t) den.1 * lR (c • x) := by
          rw [← smul_smul, ← hsmul_R]
          exact (lR.map_smul den.1 (c • x)).trans (Algebra.smul_def _ _)
        have hmul2 : lR (specToOpen R (bOpen t) num • x) =
            specToOpen R (bOpen t) num * lR x := by
          rw [← hsmul_R]; exact (lR.map_smul num x).trans (Algebra.smul_def _ _)
        rw [← hmul1, mul_comm (specToOpen R (bOpen t) den.1) c, hc', hmul2, ← hc']
        ring }
  have hlift_toMod : ∀ (lam : Module.Dual Rs N) (t : R) (ht : bOpen t ≤ Us) (m : M),
      liftOnBasic lam t ht ((tilde.toOpen M (bOpen t)) m) =
        IsLocalization.Away.lift s (spec_ring_isUnit_away s (bOpen t) ht) (lam (f m)) :=
    fun lam t ht m ↦ by
      let : Algebra R Γ(Spec R, bOpen t) := specOpenAlg R (bOpen t)
      have : IsLocalizedModule (Submonoid.powers t) (tilde.toOpen M (bOpen t)).hom :=
        inferInstanceAs (IsLocalizedModule.Away t (tilde.toOpen M (PrimeSpectrum.basicOpen t)).hom)
      exact IsLocalizedModule.lift_apply (Submonoid.powers t)
        (tilde.toOpen M (bOpen t)).hom _ (unitEndOfLe t (bOpen t) le_rfl) m
  have hlift_res : ∀ (lam : Module.Dual Rs N) (t₁ t₂ : R) (h12 : bOpen t₁ ≤ bOpen t₂)
      (ht₂ : bOpen t₂ ≤ Us) (x : Γ(tilde M, bOpen t₂)),
      liftOnBasic lam t₁ (h12.trans ht₂) ((tilde M).presheaf.map (homOfLE h12).op x) =
        (Spec R).presheaf.map (homOfLE h12).op (liftOnBasic lam t₂ ht₂ x) := by
    intro lam t₁ t₂ h12 ht₂ x
    let : Algebra R Γ(Spec R, bOpen t₁) := specOpenAlg R (bOpen t₁)
    have : IsLocalizedModule (Submonoid.powers t₂) (tilde.toOpen M (bOpen t₂)).hom :=
      inferInstanceAs (IsLocalizedModule.Away t₂ (tilde.toOpen M (PrimeSpectrum.basicOpen t₂)).hom)
    let L₁ : tildeSecR M (bOpen t₂) →ₗ[R] Γ(Spec R, bOpen t₁) :=
      { toFun := fun z ↦
          liftOnBasic lam t₁ (h12.trans ht₂) ((tilde M).presheaf.map (homOfLE h12).op z)
        map_add' := fun a b ↦ (congr_arg (liftOnBasic lam t₁ (h12.trans ht₂))
          (map_add ((tilde M).presheaf.map (homOfLE h12).op).hom a b)).trans
            ((liftOnBasic lam t₁ (h12.trans ht₂)).map_add _ _)
        map_smul' := fun r a ↦ by
          simp only [RingHom.id_apply, Algebra.smul_def]
          have hms : (tilde M).presheaf.map (homOfLE h12).op (r • a) =
              ((Spec R).presheaf.map (homOfLE h12).op (specToOpen R (bOpen t₂) r)) •
                ((tilde M).presheaf.map (homOfLE h12).op a) :=
            (tilde M).val.map_smul (homOfLE h12).op (specToOpen R (bOpen t₂) r) a
          exact (congr_arg (liftOnBasic lam t₁ (h12.trans ht₂)) hms).trans
            ((liftOnBasic lam t₁ (h12.trans ht₂)).map_smul _ _) }
    let L₂ : tildeSecR M (bOpen t₂) →ₗ[R] Γ(Spec R, bOpen t₁) :=
      { toFun := fun z ↦ (Spec R).presheaf.map (homOfLE h12).op (liftOnBasic lam t₂ ht₂ z)
        map_add' := fun a b ↦ (congr_arg ((Spec R).presheaf.map (homOfLE h12).op)
          ((liftOnBasic lam t₂ ht₂).map_add a b)).trans
            (map_add ((Spec R).presheaf.map (homOfLE h12).op).hom _ _)
        map_smul' := fun r a ↦ by
          simp only [RingHom.id_apply, Algebra.smul_def]
          have h1 : liftOnBasic lam t₂ ht₂ (r • a) =
              specToOpen R (bOpen t₂) r * liftOnBasic lam t₂ ht₂ a :=
            (liftOnBasic lam t₂ ht₂).map_smul (specToOpen R (bOpen t₂) r) a
          exact (congr_arg ((Spec R).presheaf.map (homOfLE h12).op) h1).trans (map_mul _ _ _) }
    have hL : L₁ = L₂ :=
      IsLocalizedModule.ext (Submonoid.powers t₂) (tilde.toOpen M (bOpen t₂)).hom
        (unitEndOfLe t₂ (bOpen t₁) h12) (LinearMap.ext fun m ↦ by
          change liftOnBasic lam t₁ (h12.trans ht₂) ((tilde.toOpen M (bOpen t₁)) m) =
            (Spec R).presheaf.map (homOfLE h12).op
              (liftOnBasic lam t₂ ht₂ ((tilde.toOpen M (bOpen t₂)) m))
          rw [hlift_toMod lam t₁ (h12.trans ht₂) m, hlift_toMod lam t₂ ht₂ m]
          have hρ : (IsLocalization.Away.lift s
              (spec_ring_isUnit_away s (bOpen t₁) (h12.trans ht₂)) : Rs →+* _) =
              ((Spec R).presheaf.map (homOfLE h12).op).hom.comp
                (IsLocalization.Away.lift s
                  (spec_ring_isUnit_away s (bOpen t₂) ht₂) : Rs →+* _) := by
            apply IsLocalization.ringHom_ext (Submonoid.powers s)
            ext r
            simp only [RingHom.coe_comp, Function.comp_apply, IsLocalization.Away.lift_eq]
            rfl
          exact RingHom.congr_fun hρ (lam (f m)))
    exact LinearMap.congr_fun hL x
  have bwd_glue : ∀ (lam : Module.Dual Rs N) (V : (Spec R).Opens) (hVU : V ≤ Us)
      (x : Γ(tilde M, V)), ∃ z : Γ(Spec R, V),
        ∀ t : {t : R // bOpen t ≤ V},
          (Spec R).presheaf.map (homOfLE t.2).op z =
            liftOnBasic lam t.1 (t.2.trans hVU) ((tilde M).presheaf.map (homOfLE t.2).op x) :=
    fun lam V hVU x ↦
      ring_section_glue (fun t : {t : R // bOpen t ≤ V} ↦ bOpen t.1) V (fun t ↦ t.2)
        (spec_basicOpen_cover V)
        (fun t ↦ liftOnBasic lam t.1 (t.2.trans hVU) ((tilde M).presheaf.map (homOfLE t.2).op x))
        (fun t₁ t₂ ↦ by
          have hmul : bOpen (t₁.1 * t₂.1) = bOpen t₁.1 ⊓ bOpen t₂.1 :=
            PrimeSpectrum.basicOpen_mul t₁.1 t₂.1
          have hl : bOpen (t₁.1 * t₂.1) ≤ bOpen t₁.1 := hmul.le.trans inf_le_left
          have hr : bOpen (t₁.1 * t₂.1) ≤ bOpen t₂.1 := hmul.le.trans inf_le_right
          have h1 := hlift_res lam (t₁.1 * t₂.1) t₁.1 hl (t₁.2.trans hVU)
            ((tilde M).presheaf.map (homOfLE t₁.2).op x)
          have h2 := hlift_res lam (t₁.1 * t₂.1) t₂.1 hr (t₂.2.trans hVU)
            ((tilde M).presheaf.map (homOfLE t₂.2).op x)
          have hcomp : (tilde M).presheaf.map (homOfLE hl).op
              ((tilde M).presheaf.map (homOfLE t₁.2).op x) =
              (tilde M).presheaf.map (homOfLE hr).op
              ((tilde M).presheaf.map (homOfLE t₂.2).op x) :=
            (ConcreteCategory.congr_hom
              ((tilde M).presheaf.map_comp (homOfLE t₁.2).op (homOfLE hl).op) x).symm.trans
            (ConcreteCategory.congr_hom
              ((tilde M).presheaf.map_comp (homOfLE t₂.2).op (homOfLE hr).op) x)
          have h0 := congr_arg ((Spec R).presheaf.map (eqToHom hmul.symm).op)
            ((h1.symm.trans (congr_arg _ hcomp)).trans h2)
          exact ((ConcreteCategory.congr_hom
            ((Spec R).presheaf.map_comp (homOfLE hl).op (eqToHom hmul.symm).op) _).symm.trans
              h0).trans (ConcreteCategory.congr_hom
                ((Spec R).presheaf.map_comp (homOfLE hr).op (eqToHom hmul.symm).op) _))
  let bwd : Module.Dual Rs N → DualSection (tilde M) Us := fun lam ↦
    { app := fun V hVU ↦
        { toFun := fun x ↦ (bwd_glue lam V hVU x).choose
          map_add' := fun a b ↦
            ring_section_ext (fun t : {t : R // bOpen t ≤ V} ↦ bOpen t.1) V (fun t ↦ t.2)
              (spec_basicOpen_cover V) _ _ fun t ↦ by
              dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
              have h_ab := (bwd_glue lam V hVU (a + b)).choose_spec t
              have h_a := (bwd_glue lam V hVU a).choose_spec t
              have h_b := (bwd_glue lam V hVU b).choose_spec t
              exact h_ab.trans (((congr_arg (liftOnBasic lam t.1 (t.2.trans hVU))
                (map_add ((tilde M).presheaf.map (homOfLE t.2).op).hom a b)).trans
                ((liftOnBasic lam t.1 (t.2.trans hVU)).map_add _ _)).trans
                ((congr_arg₂ (· + ·) h_a.symm h_b.symm).trans (map_add _ _ _).symm))
          map_smul' := fun r a ↦
            ring_section_ext (fun t : {t : R // bOpen t ≤ V} ↦ bOpen t.1) V (fun t ↦ t.2)
              (spec_basicOpen_cover V) _ _ fun t ↦ by
              dsimp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply]
              have h_ra := (bwd_glue lam V hVU (r • a)).choose_spec t
              have h_a := (bwd_glue lam V hVU a).choose_spec t
              have hms : (tilde M).presheaf.map (homOfLE t.2).op (r • a) =
                  ((Spec R).presheaf.map (homOfLE t.2).op r) •
                    ((tilde M).presheaf.map (homOfLE t.2).op a) :=
                (tilde M).val.map_smul (homOfLE t.2).op r a
              exact h_ra.trans (((congr_arg (liftOnBasic lam t.1 (t.2.trans hVU)) hms).trans
                ((liftOnBasic lam t.1 (t.2.trans hVU)).map_smul _ _)).trans
                ((congr_arg _ h_a.symm).trans (map_mul _ _ _).symm)) }
      naturality := fun W V hWV hVU x ↦
        ring_section_ext (fun t : {t : R // bOpen t ≤ W} ↦ bOpen t.1) W (fun t ↦ t.2)
          (spec_basicOpen_cover W) _ _ fun t ↦ by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
          rw [(bwd_glue lam W (hWV.trans hVU) _).choose_spec t]
          let t' : {t : R // bOpen t ≤ V} := ⟨t.1, t.2.trans hWV⟩
          have hrhs : (Spec R).presheaf.map (homOfLE t.2).op
              ((Spec R).presheaf.map (homOfLE hWV).op (bwd_glue lam V hVU x).choose) =
              (Spec R).presheaf.map (homOfLE t'.2).op (bwd_glue lam V hVU x).choose :=
            (ConcreteCategory.congr_hom
              ((Spec R).presheaf.map_comp (homOfLE hWV).op (homOfLE t.2).op) _).symm
          have hsp := (bwd_glue lam V hVU x).choose_spec t'
          exact (congr_arg (liftOnBasic lam t.1 (t.2.trans (hWV.trans hVU)))
            (ConcreteCategory.congr_hom
              ((tilde M).presheaf.map_comp (homOfLE hWV).op (homOfLE t.2).op) x).symm).trans
            (hsp.symm.trans hrhs.symm) }
  have hbwd_basic : ∀ (lam : Module.Dual Rs N) (t : R) (ht : bOpen t ≤ Us)
      (x : Γ(tilde M, bOpen t)), (bwd lam).app (bOpen t) ht x = liftOnBasic lam t ht x :=
    fun lam t ht x ↦
      ring_section_ext (fun r : {r : R // bOpen r ≤ bOpen t} ↦ bOpen r.1) (bOpen t) (fun r ↦ r.2)
        (spec_basicOpen_cover _) _ _ fun r ↦
        ((bwd_glue lam (bOpen t) ht x).choose_spec r).trans (hlift_res lam r.1 t r.2 ht x)
  refine ⟨tildeBasicOpenDualFwd M s f hf, bwd, fun φ ↦ ?_, fun lam ↦ ?_⟩
  · refine DualSection_ext fun V hVU x ↦ ?_
    refine ring_section_ext (fun t : {t : R // PrimeSpectrum.basicOpen t ≤ V} ↦
      PrimeSpectrum.basicOpen t.1) V (fun t ↦ t.2) (spec_basicOpen_cover V) _ _ fun t ↦ ?_
    rw [← (bwd (tildeBasicOpenDualFwd M s f hf φ)).naturality t.2 hVU x, ← φ.naturality t.2 hVU x,
      hbwd_basic (tildeBasicOpenDualFwd M s f hf φ) t.1 (t.2.trans hVU)]
    set y := (tilde M).presheaf.map (homOfLE t.2).op x
    let : Algebra R Γ(Spec R, bOpen t.1) := specOpenAlg R (bOpen t.1)
    have : IsLocalizedModule (Submonoid.powers t.1) (tilde.toOpen M (bOpen t.1)).hom :=
      inferInstanceAs
        (IsLocalizedModule.Away t.1 (tilde.toOpen M (PrimeSpectrum.basicOpen t.1)).hom)
    let L₁ : tildeSecR M (bOpen t.1) →ₗ[R] Γ(Spec R, bOpen t.1) :=
      { toFun := fun z ↦ liftOnBasic (tildeBasicOpenDualFwd M s f hf φ) t.1 (t.2.trans hVU) z
        map_add' := (liftOnBasic (tildeBasicOpenDualFwd M s f hf φ) t.1 (t.2.trans hVU)).map_add
        map_smul' := fun r z ↦ by
          simp only [RingHom.id_apply, Algebra.smul_def]
          exact (liftOnBasic (tildeBasicOpenDualFwd M s f hf φ) t.1 (t.2.trans hVU)).map_smul
            (specToOpen R (bOpen t.1) r) z }
    let L₂ : tildeSecR M (bOpen t.1) →ₗ[R] Γ(Spec R, bOpen t.1) :=
      { toFun := fun z ↦ φ.app (bOpen t.1) (t.2.trans hVU) z
        map_add' := (φ.app (bOpen t.1) (t.2.trans hVU)).map_add
        map_smul' := fun r z ↦ by
          simp only [RingHom.id_apply, Algebra.smul_def]
          exact (φ.app (bOpen t.1) (t.2.trans hVU)).map_smul (specToOpen R (bOpen t.1) r) z }
    refine LinearMap.congr_fun
      (IsLocalizedModule.ext (Submonoid.powers t.1) (tilde.toOpen M (bOpen t.1)).hom
        (unitEndOfLe t.1 (bOpen t.1) le_rfl) (j := L₁) (k := L₂) (LinearMap.ext fun m ↦ ?_)) y
    change liftOnBasic (tildeBasicOpenDualFwd M s f hf φ) t.1 (t.2.trans hVU)
        ((tilde.toOpen M (bOpen t.1)).hom m) =
      φ.app (bOpen t.1) (t.2.trans hVU) ((tilde.toOpen M (bOpen t.1)).hom m)
    rw [hlift_toMod (tildeBasicOpenDualFwd M s f hf φ) t.1 (t.2.trans hVU) m]
    have hfwd' : (tildeBasicOpenDualFwd M s f hf φ) (f m) =
        eRing.symm (φ.app Us le_rfl ((tilde.toOpen M Us).hom m)) := by
      change eRing.symm (φ.app Us le_rfl (eMod (f m))) = _
      rw [tildeBasicEquiv_apply M s f hf m]
    rw [hfwd']
    have hlift_e : (IsLocalization.Away.lift s
        (spec_ring_isUnit_away s (bOpen t.1) (t.2.trans hVU)) : Rs →+* _) =
        ((Spec R).presheaf.map (homOfLE (t.2.trans hVU)).op).hom.comp eRing.toRingHom := by
      apply IsLocalization.ringHom_ext (Submonoid.powers s)
      ext r
      change (IsLocalization.Away.lift s
          (spec_ring_isUnit_away s (bOpen t.1) (t.2.trans hVU)) : Rs →+* _) (algebraMap R Rs r) =
        (Spec R).presheaf.map (homOfLE (t.2.trans hVU)).op (eRing (algebraMap R Rs r))
      rw [IsLocalization.Away.lift_eq, specBasicRingEquiv_algebraMap]
      exact (specToOpen_res (t.2.trans hVU) r).symm
    rw [hlift_e]
    change (Spec R).presheaf.map (homOfLE (t.2.trans hVU)).op
      (eRing (eRing.symm (φ.app Us le_rfl ((tilde.toOpen M Us).hom m)))) = _
    rw [eRing.apply_symm_apply]
    exact (φ.naturality (t.2.trans hVU) le_rfl ((tilde.toOpen M Us) m)).symm
  · refine LinearMap.ext fun x ↦ ?_
    obtain ⟨⟨m, t⟩, hx⟩ := IsLocalizedModule.surj (Submonoid.powers s) f x
    have hut : IsUnit (algebraMap R Rs t.1) := IsLocalization.map_units Rs t
    apply hut.mul_left_cancel
    have h1 : algebraMap R Rs t.1 * tildeBasicOpenDualFwd M s f hf (bwd lam) x =
        tildeBasicOpenDualFwd M s f hf (bwd lam) (f m) := by
      rw [← smul_eq_mul, ← map_smul, IsScalarTower.algebraMap_smul, ← Submonoid.smul_def, hx]
    have h2 : algebraMap R Rs t.1 * lam x = lam (f m) := by
      rw [← smul_eq_mul, ← map_smul, IsScalarTower.algebraMap_smul, ← Submonoid.smul_def, hx]
    rw [h1, h2]
    dsimp only [tildeBasicOpenDualFwd, LinearMap.coe_mk, AddHom.coe_mk]
    have hfm : eMod (f m) = (tilde.toOpen M Us).hom m :=
      IsLocalizedModule.linearEquiv_apply (Submonoid.powers s) f ((tilde.toOpen M Us).hom) m
    have hbw := hbwd_basic lam s (le_rfl : bOpen s ≤ Us) ((tilde.toOpen M (bOpen s)) m)
    have hlt := hlift_toMod lam s (le_rfl : bOpen s ≤ Us) m
    have heq : (bwd lam).app Us le_rfl (eMod (f m)) =
        IsLocalization.Away.lift s (spec_ring_isUnit_away s (bOpen s) le_rfl) (lam (f m)) := by
      rw [hfm]; exact hbw.trans hlt
    rw [heq]; exact eRing.symm_apply_apply (lam (f m))

lemma tildeBasicOpenDualEquiv_apply {R : CommRingCat.{u}} (M : ModuleCat.{u} R)
    (s : R) {N : Type u} [AddCommGroup N] [Module R N]
    [Module (Localization.Away s) N] [IsScalarTower R (Localization.Away s) N]
    (f : M →ₗ[R] N) (hf : IsLocalizedModule (Submonoid.powers s) f)
    (φ : DualSection (tilde M) (PrimeSpectrum.basicOpen s)) (x : N) :
    tildeBasicOpenDualEquiv M s f hf φ x =
      (specBasicRingEquiv R s).symm
        (φ.app (PrimeSpectrum.basicOpen s) le_rfl (tildeBasicEquiv M s f hf x)) := by
  change tildeBasicOpenDualFwd M s f hf φ x = _
  rfl

lemma tildeBasicOpenDualEquiv_map_add {R : CommRingCat.{u}} (M : ModuleCat.{u} R)
    (s : R) {N : Type u} [AddCommGroup N] [Module R N] [Module (Localization.Away s) N]
    [IsScalarTower R (Localization.Away s) N]
    (f : M →ₗ[R] N) (hf : IsLocalizedModule (Submonoid.powers s) f)
    (φ ψ : DualSection (tilde M) (PrimeSpectrum.basicOpen s)) :
    tildeBasicOpenDualEquiv M s f hf (DualSection.add φ ψ) =
      tildeBasicOpenDualEquiv M s f hf φ + tildeBasicOpenDualEquiv M s f hf ψ := by
  ext x
  rw [tildeBasicOpenDualEquiv_apply, LinearMap.add_apply,
    tildeBasicOpenDualEquiv_apply, tildeBasicOpenDualEquiv_apply]
  exact map_add (specBasicRingEquiv R s).symm
    (φ.app (PrimeSpectrum.basicOpen s) le_rfl (tildeBasicEquiv M s f hf x))
    (ψ.app (PrimeSpectrum.basicOpen s) le_rfl (tildeBasicEquiv M s f hf x))

lemma tildeBasicOpenDualEquiv_map_smul {R : CommRingCat.{u}} (M : ModuleCat.{u} R)
    (s : R) {N : Type u} [AddCommGroup N] [Module R N] [Module (Localization.Away s) N]
    [IsScalarTower R (Localization.Away s) N]
    (f : M →ₗ[R] N) (hf : IsLocalizedModule (Submonoid.powers s) f)
    (c : Localization.Away s) (φ : DualSection (tilde M) (PrimeSpectrum.basicOpen s)) :
    tildeBasicOpenDualEquiv M s f hf (DualSection.smul (specBasicRingEquiv R s c) φ) =
      c • tildeBasicOpenDualEquiv M s f hf φ := by
  ext x
  simp only [tildeBasicOpenDualEquiv_apply, LinearMap.smul_apply, smul_eq_mul]
  change (specBasicRingEquiv R s).symm
    ((Spec R).presheaf.map (homOfLE le_rfl).op (specBasicRingEquiv R s c) *
      φ.app _ le_rfl _) = _
  have hid : (Spec R).presheaf.map (homOfLE (le_refl (PrimeSpectrum.basicOpen s))).op
      (specBasicRingEquiv R s c) = specBasicRingEquiv R s c :=
    ConcreteCategory.congr_hom ((Spec R).presheaf.map_id _) _
  let z : Γ(Spec R, PrimeSpectrum.basicOpen s) :=
    φ.app (PrimeSpectrum.basicOpen s) le_rfl (tildeBasicEquiv M s f hf x)
  have hid' : ((Spec R).presheaf.map (homOfLE (le_refl (PrimeSpectrum.basicOpen s))).op
      (specBasicRingEquiv R s c) : Γ(Spec R, PrimeSpectrum.basicOpen s)) =
      specBasicRingEquiv R s c := hid
  change (specBasicRingEquiv R s).symm
    ((show Γ(Spec R, PrimeSpectrum.basicOpen s) from
      (Spec R).presheaf.map (homOfLE (le_refl (PrimeSpectrum.basicOpen s))).op
        (specBasicRingEquiv R s c)) * z) = _
  rw [hid', map_mul, (specBasicRingEquiv R s).symm_apply_apply]

/-- Every open of `Spec (k[Y_0, ..., Y_{n-1}])` has bijective `toBidualApp` on `tilde (syzSubmod)`
for `n ≥ 3`. -/
lemma tilde_syz_toBidual_bijective (k : Type u) [Field k] {n : ℕ} (hn : 3 ≤ n) :
    let R : CommRingCat.{u} := CommRingCat.of (MvPolynomial (Fin n) k)
    let M : ModuleCat.{u} R := ModuleCat.of R (syzSubmod k n)
    ∀ U : (Spec R).Opens, Function.Bijective (toBidualApp (tilde M) U) := by
  intro R M U
  have hadd_fold : ∀ {W : (Spec R).Opens}
      (Ψ : BidualSection (tilde M) W) (l : List (Fin n)) (V : (Spec R).Opens) (hVW : V ≤ W)
      (g : Fin n → DualSection (tilde M) V) (z : DualSection (tilde M) V),
      Ψ.app V hVW (l.foldr (fun a acc ↦ DualSection.add (g a) acc) z) =
        (l.map fun a ↦ Ψ.app V hVW (g a)).sum + Ψ.app V hVW z := by
    intro W Ψ l V hVW g z
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.foldr_cons, Ψ.map_add, ih, List.map_cons, List.sum_cons, add_assoc]
  let zeroDual : ∀ (V : (Spec R).Opens), DualSection (tilde M) V := fun V ↦
    { app := fun W _ ↦ 0
      naturality := fun _ _ _ _ _ ↦ (map_zero ((Spec R).presheaf.map _).hom).symm }
  have hΨ_zero : ∀ (Ψ : BidualSection (tilde M) U) (V : (Spec R).Opens) (hVU : V ≤ U),
      Ψ.app V hVU (zeroDual V) = 0 := fun Ψ V hVU ↦ by
    have hz : DualSection.smul (0 : Γ(Spec R, V)) (zeroDual V) = zeroDual V :=
      DualSection_ext fun W _ _ ↦ by change (Spec R).presheaf.map _ 0 * 0 = 0; simp
    have := Ψ.map_smul V hVU 0 (zeroDual V)
    rwa [hz, zero_mul] at this
  have htop_eq : PrimeSpectrum.basicOpen (1 : R) = ⊤ := PrimeSpectrum.basicOpen_one
  let coordTop : Fin n → DualSection (tilde M) ⊤ := fun r ↦
    DualSection.res (le_of_eq htop_eq.symm)
      ((tildeBasicOpenDualEquiv M (1 : R) (syzToLoc k n 1) (syzToLoc_isLocalized k n 1)).symm
        { toFun := fun g ↦ g.1 r
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl })
  have hcoord_basic : ∀ (r : Fin n) (t : R) (x : syzLocSubmod k n t),
      tildeBasicOpenDualEquiv M t (syzToLoc k n t) (syzToLoc_isLocalized k n t)
        (DualSection.res le_top (coordTop r)) x = x.1 r := by
    intro r t x
    have := syzToLoc_isLocalized k n t
    have := syzToLoc_isLocalized k n (1 : R)
    obtain ⟨⟨m, d⟩, hmx⟩ := IsLocalizedModule.surj (Submonoid.powers t) (syzToLoc k n t) x
    have hud : IsUnit (algebraMap (MvPolynomial (Fin n) k) (Localization.Away t) d.1) :=
      IsLocalization.map_units _ d
    apply hud.mul_left_cancel
    set lam := tildeBasicOpenDualEquiv M t (syzToLoc k n t) (syzToLoc_isLocalized k n t)
      (DualSection.res le_top (coordTop r))
    have h1 : algebraMap _ (Localization.Away t) d.1 * lam x = lam (syzToLoc k n t m) := by
      rw [← smul_eq_mul, ← lam.map_smul, IsScalarTower.algebraMap_smul, ← Submonoid.smul_def, hmx]
    have h2 : algebraMap _ (Localization.Away t) d.1 * x.1 r = (syzToLoc k n t m).1 r :=
      by simpa [Submonoid.smul_def, Algebra.smul_def] using congr_fun (congr_arg Subtype.val hmx) r
    rw [h1, h2, tildeBasicOpenDualEquiv_apply]
    have hmeq :
        tildeBasicEquiv M t (syzToLoc k n t) (syzToLoc_isLocalized k n t) (syzToLoc k n t m) =
        (tilde.toOpen M (PrimeSpectrum.basicOpen t)) m :=
      tildeBasicEquiv_apply M t (syzToLoc k n t) (syzToLoc_isLocalized k n t) m
    rw [hmeq]
    let φ1 := (tildeBasicOpenDualEquiv M (1 : R) (syzToLoc k n 1)
      (syzToLoc_isLocalized k n 1)).symm
      { toFun := fun g ↦ g.1 r, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hle1 : PrimeSpectrum.basicOpen t ≤ PrimeSpectrum.basicOpen (1 : R) :=
      le_top.trans (le_of_eq htop_eq.symm)
    change (specBasicRingEquiv R t).symm
      (φ1.app (PrimeSpectrum.basicOpen t) hle1
        ((tilde M).presheaf.map (homOfLE hle1).op
          ((tilde.toOpen M (PrimeSpectrum.basicOpen (1 : R))) m))) =
      algebraMap _ (Localization.Away t) (m.1 r)
    have hnat1 := φ1.naturality hle1 le_rfl ((tilde.toOpen M (PrimeSpectrum.basicOpen (1 : R))) m)
    exact (congr_arg (specBasicRingEquiv R t).symm hnat1).trans (by
      have hφ1 : φ1.app (PrimeSpectrum.basicOpen (1 : R)) le_rfl
          ((tilde.toOpen M (PrimeSpectrum.basicOpen (1 : R))) m) =
          specToOpen R (PrimeSpectrum.basicOpen (1 : R)) (m.1 r) := by
        have happ := tildeBasicOpenDualEquiv_apply M (1 : R) (syzToLoc k n 1)
          (syzToLoc_isLocalized k n 1) φ1 (syzToLoc k n 1 m)
        rw [tildeBasicEquiv_apply M (1 : R) (syzToLoc k n 1) (syzToLoc_isLocalized k n 1) m,
          Equiv.apply_symm_apply] at happ
        change algebraMap R (Localization.Away (1 : R)) _ = _ at happ
        have h := congr_arg (specBasicRingEquiv R (1 : R)) happ
        rw [RingEquiv.apply_symm_apply, specBasicRingEquiv_algebraMap] at h
        exact h.symm
      rw [hφ1, specToOpen_res hle1, ← specBasicRingEquiv_algebraMap R t (m.1 r),
        RingEquiv.symm_apply_apply])
  refine ⟨?_, ?_⟩
  · intro s₁ s₂ h
    refine module_section_ext (tilde M)
      (fun t : {t : R // PrimeSpectrum.basicOpen t ≤ U} ↦ PrimeSpectrum.basicOpen t.1)
      U (fun t ↦ t.2) (spec_basicOpen_cover U) s₁ s₂ fun t ↦ ?_
    have := syzToLoc_isLocalized k n t.1
    let Ut : (Spec R).Opens := PrimeSpectrum.basicOpen t.1
    let eMt : syzLocSubmod k n t.1 ≃ₗ[R] tildeSecR M Ut :=
      tildeBasicEquiv M t.1 (syzToLoc k n t.1) (syzToLoc_isLocalized k n t.1)
    apply eMt.symm.injective
    ext r
    set y₁ : syzLocSubmod k n t.1 := eMt.symm ((tilde M).presheaf.map (homOfLE t.2).op s₁)
    set y₂ : syzLocSubmod k n t.1 := eMt.symm ((tilde M).presheaf.map (homOfLE t.2).op s₂)
    change y₁.1 r = y₂.1 r
    rw [← hcoord_basic r t.1 y₁, ← hcoord_basic r t.1 y₂,
      tildeBasicOpenDualEquiv_apply, tildeBasicOpenDualEquiv_apply]
    have hy1 : tildeBasicEquiv M t.1 (syzToLoc k n t.1) (syzToLoc_isLocalized k n t.1) y₁ =
        (tilde M).presheaf.map (homOfLE t.2).op s₁ := eMt.apply_symm_apply _
    have hy2 : tildeBasicEquiv M t.1 (syzToLoc k n t.1) (syzToLoc_isLocalized k n t.1) y₂ =
        (tilde M).presheaf.map (homOfLE t.2).op s₂ := eMt.apply_symm_apply _
    rw [hy1, hy2]
    congr 1
    exact congr_arg (fun Φ ↦ Φ.app Ut t.2 (DualSection.res le_top (coordTop r))) h
  · intro Ψ
    let c : Fin n → Γ(Spec R, U) := fun r ↦ Ψ.app U le_rfl (DualSection.res le_top (coordTop r))
    have hc_sum : ∀ t : {t : R // PrimeSpectrum.basicOpen t ≤ U},
        ∑ r : Fin n,
          algebraMap (MvPolynomial (Fin n) k) (Localization.Away t.1) (MvPolynomial.X r) *
            (specBasicRingEquiv R t.1).symm
              ((Spec R).presheaf.map (homOfLE t.2).op (c r) :
                Γ(Spec R, PrimeSpectrum.basicOpen t.1)) = 0 := by
      intro t
      let Ut : (Spec R).Opens := PrimeSpectrum.basicOpen t.1
      let xr : Fin n → Γ(Spec R, Ut) := fun r ↦ specToOpen R Ut (MvPolynomial.X r)
      let cr : Fin n → Γ(Spec R, Ut) := fun r ↦ (Spec R).presheaf.map (homOfLE t.2).op (c r)
      apply (specBasicRingEquiv R t.1).injective
      rw [map_sum, map_zero]
      have hsum_eq : ∑ r : Fin n,
          (specBasicRingEquiv R t.1)
            (algebraMap (MvPolynomial (Fin n) k) (Localization.Away t.1) (MvPolynomial.X r) *
              (specBasicRingEquiv R t.1).symm (cr r)) =
          ∑ r : Fin n, xr r * cr r :=
        Finset.sum_congr rfl fun r _ ↦ by
          rw [map_mul]
          exact congr_arg₂ (· * ·)
            (specBasicRingEquiv_algebraMap R t.1 (MvPolynomial.X r : R))
            ((specBasicRingEquiv R t.1).apply_symm_apply (cr r))
      rw [hsum_eq]
      let g : Fin n → DualSection (tilde M) Ut := fun r ↦
        DualSection.smul (specToOpen R Ut (MvPolynomial.X r))
          (DualSection.res le_top (coordTop r))
      let l : List (Fin n) := Finset.univ.toList
      have hfold_zero : l.foldr (fun r acc ↦ DualSection.add (g r) acc) (zeroDual Ut) =
          zeroDual Ut := by
        apply (tildeBasicOpenDualEquiv M t.1 (syzToLoc k n t.1)
          (syzToLoc_isLocalized k n t.1)).injective
        ext x
        have hstep : ∀ l' : List (Fin n),
            tildeBasicOpenDualEquiv M t.1 (syzToLoc k n t.1) (syzToLoc_isLocalized k n t.1)
              (l'.foldr (fun r acc ↦ DualSection.add (g r) acc) (zeroDual Ut)) x =
              (l'.map fun r ↦
                algebraMap (MvPolynomial (Fin n) k) (Localization.Away t.1) (MvPolynomial.X r) *
                  x.1 r).sum := by
          intro l'
          induction l' with
          | nil =>
            dsimp only [List.foldr_nil, List.map_nil, List.sum_nil]
            rw [tildeBasicOpenDualEquiv_apply]; exact map_zero _
          | cons a l' ih =>
            dsimp only [List.foldr_cons, List.map_cons, List.sum_cons, g]
            let eDt :=
              tildeBasicOpenDualEquiv M t.1 (syzToLoc k n t.1) (syzToLoc_isLocalized k n t.1)
            have hga : eDt (g a) x =
                algebraMap (MvPolynomial (Fin n) k) (Localization.Away t.1) (MvPolynomial.X a) *
                  x.1 a := by
              dsimp only [eDt, g]
              have hsc : specToOpen R Ut (MvPolynomial.X a) =
                  specBasicRingEquiv R t.1 (algebraMap R (Localization.Away t.1)
                    (MvPolynomial.X a : R)) :=
                (specBasicRingEquiv_algebraMap R t.1 (MvPolynomial.X a : R)).symm
              rw [hsc, tildeBasicOpenDualEquiv_map_smul, LinearMap.smul_apply, smul_eq_mul,
                hcoord_basic a t.1 x]
            exact (congr_arg (fun L ↦ L x) (tildeBasicOpenDualEquiv_map_add M t.1
              (syzToLoc k n t.1) (syzToLoc_isLocalized k n t.1) (g a) _)).trans
              (congr_arg₂ (· + ·) hga ih)
        rw [hstep l]
        have hls : (List.map (fun r : Fin n ↦
            algebraMap (MvPolynomial (Fin n) k) (Localization.Away t.1) (MvPolynomial.X r) *
              x.1 r) l).sum =
            ∑ r : Fin n, algebraMap (MvPolynomial (Fin n) k) (Localization.Away t.1)
              (MvPolynomial.X r) * x.1 r := by simp [l, Finset.sum_map_toList]
        rw [hls, x.2, tildeBasicOpenDualEquiv_apply]
        exact (map_zero (specBasicRingEquiv R t.1).symm).symm
      have hΨf := hadd_fold Ψ l Ut t.2 g (zeroDual Ut)
      rw [hfold_zero, hΨ_zero Ψ Ut t.2, add_zero] at hΨf
      have hmap : (l.map fun r ↦ Ψ.app Ut t.2 (g r)) = l.map (fun r ↦ xr r * cr r) :=
        List.map_congr_left fun r _ ↦
          (Ψ.map_smul Ut t.2 (xr r) (DualSection.res le_top (coordTop r))).trans
            (congr_arg (xr r * ·) (Ψ.naturality t.2 le_rfl (DualSection.res le_top (coordTop r))))
      have hls : (l.map fun r ↦ xr r * cr r).sum = ∑ r : Fin n, xr r * cr r := by
        simp [l, Finset.sum_map_toList]
      rw [hmap, hls] at hΨf
      exact hΨf.symm
    have hsf_ex : ∀ t : {t : R // PrimeSpectrum.basicOpen t ≤ U},
        ∃ s0 : Γ(tilde M, PrimeSpectrum.basicOpen t.1),
          s0 = tildeBasicEquiv M t.1 (syzToLoc k n t.1) (syzToLoc_isLocalized k n t.1)
            ⟨fun r ↦ (specBasicRingEquiv R t.1).symm
              ((Spec R).presheaf.map (homOfLE t.2).op (c r) :
                Γ(Spec R, PrimeSpectrum.basicOpen t.1)), hc_sum t⟩ := fun t ↦ ⟨_, rfl⟩
    choose sf hsf_def using hsf_ex
    have hsf_coord : ∀ (t : {t : R // PrimeSpectrum.basicOpen t ≤ U}) (r : Fin n),
        (coordTop r).app (PrimeSpectrum.basicOpen t.1) le_top (sf t) =
          (Spec R).presheaf.map (homOfLE t.2).op (c r) := by
      intro t r
      let v : syzLocSubmod k n t.1 :=
        ⟨fun i ↦ (specBasicRingEquiv R t.1).symm
          ((Spec R).presheaf.map (homOfLE t.2).op (c i) :
            Γ(Spec R, PrimeSpectrum.basicOpen t.1)), hc_sum t⟩
      have h1 : (specBasicRingEquiv R t.1).symm
          ((coordTop r).app (PrimeSpectrum.basicOpen t.1) le_top (sf t)) = v.1 r := by
        rw [hsf_def t]
        have hc := hcoord_basic r t.1 v
        rw [tildeBasicOpenDualEquiv_apply] at hc
        exact hc
      exact ((specBasicRingEquiv R t.1).apply_symm_apply _).symm.trans
        ((congr_arg (specBasicRingEquiv R t.1) h1).trans
          ((specBasicRingEquiv R t.1).apply_symm_apply _))
    have hcompat : ∀ t₁ t₂ : {t : R // PrimeSpectrum.basicOpen t ≤ U},
        (tilde M).presheaf.map (homOfLE (inf_le_left :
          PrimeSpectrum.basicOpen t₁.1 ⊓ PrimeSpectrum.basicOpen t₂.1 ≤ _)).op (sf t₁) =
        (tilde M).presheaf.map (homOfLE inf_le_right).op (sf t₂) := by
      intro t₁ t₂
      let tm : R := t₁.1 * t₂.1
      have hmul : PrimeSpectrum.basicOpen tm =
          PrimeSpectrum.basicOpen t₁.1 ⊓ PrimeSpectrum.basicOpen t₂.1 :=
        PrimeSpectrum.basicOpen_mul t₁.1 t₂.1
      have hl : PrimeSpectrum.basicOpen tm ≤ PrimeSpectrum.basicOpen t₁.1 :=
        hmul.le.trans inf_le_left
      have hr : PrimeSpectrum.basicOpen tm ≤ PrimeSpectrum.basicOpen t₂.1 :=
        hmul.le.trans inf_le_right
      suffices heq : (tilde M).presheaf.map (homOfLE hl).op (sf t₁) =
          (tilde M).presheaf.map (homOfLE hr).op (sf t₂) by
        have h0 := congr_arg ((tilde M).presheaf.map (eqToHom hmul.symm).op) heq
        have hc1 := (ConcreteCategory.congr_hom
          ((tilde M).presheaf.map_comp (homOfLE hl).op (eqToHom hmul.symm).op) (sf t₁)).symm
        have hc2 := (ConcreteCategory.congr_hom
          ((tilde M).presheaf.map_comp (homOfLE hr).op (eqToHom hmul.symm).op) (sf t₂)).symm
        exact (hc1.trans h0).trans hc2.symm
      have := syzToLoc_isLocalized k n tm
      let eMm : syzLocSubmod k n tm ≃ₗ[R] tildeSecR M (PrimeSpectrum.basicOpen tm) :=
        tildeBasicEquiv M tm (syzToLoc k n tm) (syzToLoc_isLocalized k n tm)
      apply eMm.symm.injective
      ext r
      set y₁ : syzLocSubmod k n tm := eMm.symm ((tilde M).presheaf.map (homOfLE hl).op (sf t₁))
      set y₂ : syzLocSubmod k n tm := eMm.symm ((tilde M).presheaf.map (homOfLE hr).op (sf t₂))
      rw [← hcoord_basic r tm y₁, ← hcoord_basic r tm y₂,
        tildeBasicOpenDualEquiv_apply, tildeBasicOpenDualEquiv_apply]
      have hy1 : tildeBasicEquiv M tm (syzToLoc k n tm) (syzToLoc_isLocalized k n tm) y₁ =
          (tilde M).presheaf.map (homOfLE hl).op (sf t₁) := eMm.apply_symm_apply _
      have hy2 : tildeBasicEquiv M tm (syzToLoc k n tm) (syzToLoc_isLocalized k n tm) y₂ =
          (tilde M).presheaf.map (homOfLE hr).op (sf t₂) := eMm.apply_symm_apply _
      rw [hy1, hy2]
      congr 1
      change (coordTop r).app _ le_top ((tilde M).presheaf.map (homOfLE hl).op (sf t₁)) =
        (coordTop r).app _ le_top ((tilde M).presheaf.map (homOfLE hr).op (sf t₂))
      have hn1 := (coordTop r).naturality hl le_top (sf t₁)
      have hn2 := (coordTop r).naturality hr le_top (sf t₂)
      have hc1 : (Spec R).presheaf.map (homOfLE hl).op
          ((Spec R).presheaf.map (homOfLE t₁.2).op (c r)) =
          (Spec R).presheaf.map (homOfLE (hl.trans t₁.2)).op (c r) :=
        (ConcreteCategory.congr_hom
          ((Spec R).presheaf.map_comp (homOfLE t₁.2).op (homOfLE hl).op) (c r)).symm
      have hc2 : (Spec R).presheaf.map (homOfLE hr).op
          ((Spec R).presheaf.map (homOfLE t₂.2).op (c r)) =
          (Spec R).presheaf.map (homOfLE (hr.trans t₂.2)).op (c r) :=
        (ConcreteCategory.congr_hom
          ((Spec R).presheaf.map_comp (homOfLE t₂.2).op (homOfLE hr).op) (c r)).symm
      exact (hn1.trans ((congr_arg _ (hsf_coord t₁ r)).trans hc1)).trans
        (hn2.trans ((congr_arg _ (hsf_coord t₂ r)).trans hc2)).symm
    obtain ⟨s, hs⟩ := module_section_glue (tilde M)
      (fun t : {t : R // PrimeSpectrum.basicOpen t ≤ U} ↦ PrimeSpectrum.basicOpen t.1)
      U (fun t ↦ t.2) (spec_basicOpen_cover U) sf hcompat
    refine ⟨s, BidualSection_ext fun V hVU φ ↦ ?_⟩
    refine ring_section_ext
      (fun t : {t : R // PrimeSpectrum.basicOpen t ≤ V} ↦ PrimeSpectrum.basicOpen t.1)
      V (fun t ↦ t.2) (spec_basicOpen_cover V) _ _ fun t ↦ ?_
    let Ut : (Spec R).Opens := PrimeSpectrum.basicOpen t.1
    let htU : Ut ≤ U := t.2.trans hVU
    rw [← (toBidualApp (tilde M) U s).naturality t.2 hVU φ, ← Ψ.naturality t.2 hVU φ]
    by_cases ht0 : t.1 = 0
    · have : Subsingleton (Localization.Away t.1) :=
        IsLocalization.subsingleton (R := R) (M := Submonoid.powers t.1)
          (⟨1, (pow_one t.1).trans ht0⟩ : (0 : R) ∈ Submonoid.powers t.1)
      apply (specBasicRingEquiv R t.1).symm.injective
      exact Subsingleton.elim _ _
    · let eDt := tildeBasicOpenDualEquiv M t.1 (syzToLoc k n t.1) (syzToLoc_isLocalized k n t.1)
      let φt := DualSection.res t.2 φ
      obtain ⟨a, ha⟩ := syzLoc_dual_rep k hn ht0 (eDt φt)
      let g : Fin n → DualSection (tilde M) Ut := fun r ↦
        DualSection.smul (specBasicRingEquiv R t.1 (a r)) (DualSection.res le_top (coordTop r))
      let l : List (Fin n) := Finset.univ.toList
      have hφt_eq : φt = l.foldr (fun r acc ↦ DualSection.add (g r) acc) (zeroDual Ut) := by
        apply eDt.injective
        ext x
        rw [ha x]
        have hstep : ∀ l' : List (Fin n),
            eDt (l'.foldr (fun r acc ↦ DualSection.add (g r) acc) (zeroDual Ut)) x =
              (l'.map fun r ↦ a r * x.1 r).sum := by
          intro l'
          induction l' with
          | nil =>
            dsimp only [List.foldr_nil, List.map_nil, List.sum_nil]
            rw [tildeBasicOpenDualEquiv_apply]; exact map_zero _
          | cons b l' ih =>
            simp only [eDt, List.foldr_cons, tildeBasicOpenDualEquiv_map_add, LinearMap.add_apply,
              ih, List.map_cons, List.sum_cons, g, tildeBasicOpenDualEquiv_map_smul,
              LinearMap.smul_apply, smul_eq_mul, hcoord_basic b t.1 x]
        rw [hstep l]; symm; simp [l]
      change (toBidualApp (tilde M) U s).app Ut htU φt = Ψ.app Ut htU φt
      have hz1 : (toBidualApp (tilde M) U s).app Ut htU (zeroDual Ut) = 0 := rfl
      rw [hφt_eq, hadd_fold (toBidualApp (tilde M) U s) l Ut htU g (zeroDual Ut),
        hadd_fold Ψ l Ut htU g (zeroDual Ut), hz1, hΨ_zero Ψ Ut htU, add_zero, add_zero]
      apply congr_arg List.sum
      refine List.map_congr_left fun r _ ↦ ?_
      simp only [g, (toBidualApp (tilde M) U s).map_smul, Ψ.map_smul]
      congr 1
      change (coordTop r).app Ut le_top ((tilde M).presheaf.map (homOfLE htU).op s) =
        Ψ.app Ut htU (DualSection.res htU (DualSection.res le_top (coordTop r)))
      rw [hs ⟨t.1, htU⟩, hsf_coord ⟨t.1, htU⟩ r, Ψ.naturality htU le_rfl]
      rfl

lemma dual_smul_unique_of_basic {R : CommRingCat.{u}} {E : (Spec R).Modules}
    (inclTop : DualSection E ⊤)
    (hbasic_uniq : ∀ (t : R) (φ : DualSection E (PrimeSpectrum.basicOpen t)),
      ∃! r : Γ(Spec R, PrimeSpectrum.basicOpen t),
        φ = DualSection.smul r (DualSection.res le_top inclTop))
    (V : (Spec R).Opens) (φ : DualSection E V) :
    ∃! r : Γ(Spec R, V), φ = DualSection.smul r (DualSection.res le_top inclTop) := by
  let rf : ∀ t : {t : R // PrimeSpectrum.basicOpen t ≤ V},
      Γ(Spec R, PrimeSpectrum.basicOpen t.1) := fun t ↦
    (hbasic_uniq t.1 (DualSection.res t.2 φ)).choose
  have hrf : ∀ t : {t : R // PrimeSpectrum.basicOpen t ≤ V},
      DualSection.res t.2 φ =
        DualSection.smul (rf t) (DualSection.res le_top inclTop) := fun t ↦
    (hbasic_uniq t.1 (DualSection.res t.2 φ)).choose_spec.1
  have hsmul_res : ∀ {V₁ V₂ : (Spec R).Opens} (h12 : V₁ ≤ V₂) (a : Γ(Spec R, V₂))
      (ψ : DualSection E V₂),
      DualSection.res h12 (DualSection.smul a ψ) =
        DualSection.smul ((Spec R).presheaf.map (homOfLE h12).op a) (DualSection.res h12 ψ) :=
    fun h12 a ψ ↦ DualSection_ext fun W hW x ↦
      congr_arg (· * ψ.app W (hW.trans h12) x)
        (ConcreteCategory.congr_hom
          ((Spec R).presheaf.map_comp (homOfLE h12).op (homOfLE hW).op) a)
  have hcompat : ∀ t₁ t₂ : {t : R // PrimeSpectrum.basicOpen t ≤ V},
      (Spec R).presheaf.map (homOfLE (inf_le_left :
        PrimeSpectrum.basicOpen t₁.1 ⊓ PrimeSpectrum.basicOpen t₂.1 ≤ _)).op (rf t₁) =
      (Spec R).presheaf.map (homOfLE inf_le_right).op (rf t₂) := by
    intro t₁ t₂
    let tm : R := t₁.1 * t₂.1
    have hmul : PrimeSpectrum.basicOpen tm =
        PrimeSpectrum.basicOpen t₁.1 ⊓ PrimeSpectrum.basicOpen t₂.1 :=
      PrimeSpectrum.basicOpen_mul t₁.1 t₂.1
    have hl : PrimeSpectrum.basicOpen tm ≤ PrimeSpectrum.basicOpen t₁.1 :=
      hmul.le.trans inf_le_left
    have hr : PrimeSpectrum.basicOpen tm ≤ PrimeSpectrum.basicOpen t₂.1 :=
      hmul.le.trans inf_le_right
    have heq : (Spec R).presheaf.map (homOfLE hl).op (rf t₁) =
        (Spec R).presheaf.map (homOfLE hr).op (rf t₂) := by
      have h1 : DualSection.res (hl.trans t₁.2) φ =
          DualSection.smul ((Spec R).presheaf.map (homOfLE hl).op (rf t₁))
            (DualSection.res le_top inclTop) :=
        (hrf t₁ ▸ rfl : DualSection.res hl (DualSection.res t₁.2 φ) = _).trans
          (hsmul_res hl (rf t₁) (DualSection.res le_top inclTop))
      have h2 : DualSection.res (hl.trans t₁.2) φ =
          DualSection.smul ((Spec R).presheaf.map (homOfLE hr).op (rf t₂))
            (DualSection.res le_top inclTop) :=
        (hrf t₂ ▸ rfl : DualSection.res hr (DualSection.res t₂.2 φ) = _).trans
          (hsmul_res hr (rf t₂) (DualSection.res le_top inclTop))
      exact ((hbasic_uniq tm _).choose_spec.2 _ h1).trans
        ((hbasic_uniq tm _).choose_spec.2 _ h2).symm
    have h0 := congr_arg ((Spec R).presheaf.map (eqToHom hmul.symm).op) heq
    have hc1 := (ConcreteCategory.congr_hom
      ((Spec R).presheaf.map_comp (homOfLE hl).op (eqToHom hmul.symm).op) (rf t₁)).symm
    have hc2 := (ConcreteCategory.congr_hom
      ((Spec R).presheaf.map_comp (homOfLE hr).op (eqToHom hmul.symm).op) (rf t₂)).symm
    exact (hc1.trans h0).trans hc2.symm
  obtain ⟨r, hr⟩ := ring_section_glue
    (fun t : {t : R // PrimeSpectrum.basicOpen t ≤ V} ↦ PrimeSpectrum.basicOpen t.1)
    V (fun t ↦ t.2) (spec_basicOpen_cover V) rf hcompat
  refine ⟨r, ?_, fun r' hr' ↦ ?_⟩
  · refine DualSection_ext fun W hWV x ↦ ?_
    refine ring_section_ext
      (fun t : {t : R // PrimeSpectrum.basicOpen t ≤ W} ↦ PrimeSpectrum.basicOpen t.1)
      W (fun t ↦ t.2) (spec_basicOpen_cover W) _ _ fun t ↦ ?_
    rw [← φ.naturality t.2 hWV x,
      ← (DualSection.smul r (DualSection.res le_top inclTop)).naturality t.2 hWV x]
    let t' : {t : R // PrimeSpectrum.basicOpen t ≤ V} := ⟨t.1, t.2.trans hWV⟩
    have hres_eq : DualSection.res t'.2 φ =
        DualSection.res t'.2 (DualSection.smul r (DualSection.res le_top inclTop)) := by
      rw [hrf t', hsmul_res t'.2 r (DualSection.res le_top inclTop), hr t']; rfl
    exact congr_arg (fun ψ ↦ ψ.app (PrimeSpectrum.basicOpen t.1) le_rfl
      (E.presheaf.map (homOfLE t.2).op x)) hres_eq
  · refine ring_section_ext
      (fun t : {t : R // PrimeSpectrum.basicOpen t ≤ V} ↦ PrimeSpectrum.basicOpen t.1)
      V (fun t ↦ t.2) (spec_basicOpen_cover V) r' r fun t ↦ ?_
    rw [hr t]
    refine (hbasic_uniq t.1 (DualSection.res t.2 φ)).choose_spec.2 _ ?_
    exact (congr_arg (DualSection.res t.2) hr').trans
      (hsmul_res t.2 r' (DualSection.res le_top inclTop))

/-- For `m ≥ 2`, the sheaf `tilde (maxId k m)` on `Spec k[Z_0, ..., Z_{m-1}]` fails to have
surjective evaluation into its double dual on global sections. -/
lemma tilde_maxId_not_toBidual_surj (k : Type u) [Field k] {m : ℕ} (hm : 2 ≤ m) :
    let R : CommRingCat.{u} := CommRingCat.of (MvPolynomial (Fin m) k)
    let M : ModuleCat.{u} R := ModuleCat.of R (maxId k m)
    ¬ Function.Surjective (toBidualApp (tilde M) ⊤) := by
  intro R M hsurj
  have htop_eq : PrimeSpectrum.basicOpen (1 : R) = ⊤ := PrimeSpectrum.basicOpen_one
  let inclTop : DualSection (tilde M) ⊤ :=
    DualSection.res (le_of_eq htop_eq.symm)
      ((tildeBasicOpenDualEquiv M (1 : R) (maxIdToLoc k m 1) (maxIdToLoc_isLocalized k m 1)).symm
        { toFun := fun x ↦ x.1
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl })
  have hincl_basic : ∀ (t : R) (x : maxIdLoc k m t),
      tildeBasicOpenDualEquiv M t (maxIdToLoc k m t) (maxIdToLoc_isLocalized k m t)
        (DualSection.res le_top inclTop) x = x.1 := by
    intro t x
    have := maxIdToLoc_isLocalized k m t
    have := maxIdToLoc_isLocalized k m (1 : R)
    obtain ⟨⟨g, d⟩, hgx⟩ := IsLocalizedModule.surj (Submonoid.powers t) (maxIdToLoc k m t) x
    have hud : IsUnit (algebraMap (MvPolynomial (Fin m) k) (Localization.Away t) d.1) :=
      IsLocalization.map_units _ d
    apply hud.mul_left_cancel
    set lam := tildeBasicOpenDualEquiv M t (maxIdToLoc k m t) (maxIdToLoc_isLocalized k m t)
      (DualSection.res le_top inclTop)
    have h1 : algebraMap _ (Localization.Away t) d.1 * lam x = lam (maxIdToLoc k m t g) := by
      rw [← smul_eq_mul, ← lam.map_smul, IsScalarTower.algebraMap_smul, ← Submonoid.smul_def, hgx]
    have h2 : algebraMap _ (Localization.Away t) d.1 * x.1 = (maxIdToLoc k m t g).1 :=
      by simpa [Submonoid.smul_def, Algebra.smul_def] using congr_arg Subtype.val hgx
    rw [h1, h2, tildeBasicOpenDualEquiv_apply]
    have hgeq : tildeBasicEquiv M t (maxIdToLoc k m t)
        (maxIdToLoc_isLocalized k m t) (maxIdToLoc k m t g) =
        (tilde.toOpen M (PrimeSpectrum.basicOpen t)) g :=
      tildeBasicEquiv_apply M t (maxIdToLoc k m t) (maxIdToLoc_isLocalized k m t) g
    rw [hgeq]
    let φ1 := (tildeBasicOpenDualEquiv M (1 : R) (maxIdToLoc k m 1)
      (maxIdToLoc_isLocalized k m 1)).symm
      { toFun := fun y ↦ y.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hle1 : PrimeSpectrum.basicOpen t ≤ PrimeSpectrum.basicOpen (1 : R) :=
      le_top.trans (le_of_eq htop_eq.symm)
    exact (congr_arg (specBasicRingEquiv R t).symm
      (φ1.naturality hle1 le_rfl ((tilde.toOpen M (PrimeSpectrum.basicOpen (1 : R))) g))).trans (by
      have hφ1 : φ1.app (PrimeSpectrum.basicOpen (1 : R)) le_rfl
          ((tilde.toOpen M (PrimeSpectrum.basicOpen (1 : R))) g) =
          specToOpen R (PrimeSpectrum.basicOpen (1 : R)) g.1 := by
        have happ := tildeBasicOpenDualEquiv_apply M (1 : R) (maxIdToLoc k m 1)
          (maxIdToLoc_isLocalized k m 1) φ1 (maxIdToLoc k m 1 g)
        rw [tildeBasicEquiv_apply M (1 : R) (maxIdToLoc k m 1) (maxIdToLoc_isLocalized k m 1) g,
          Equiv.apply_symm_apply] at happ
        change algebraMap R (Localization.Away (1 : R)) _ = _ at happ
        have h := congr_arg (specBasicRingEquiv R (1 : R)) happ
        rw [RingEquiv.apply_symm_apply, specBasicRingEquiv_algebraMap] at h
        exact h.symm
      exact (congr_arg (specBasicRingEquiv R t).symm
        ((congr_arg ((Spec R).presheaf.map (homOfLE hle1).op) hφ1).trans
          ((specToOpen_res hle1 g.1).trans (specBasicRingEquiv_algebraMap R t g.1).symm))).trans
        ((specBasicRingEquiv R t).symm_apply_apply _))
  have hbasic_uniq : ∀ (t : R) (φ : DualSection (tilde M) (PrimeSpectrum.basicOpen t)),
      ∃! r : Γ(Spec R, PrimeSpectrum.basicOpen t),
        φ = DualSection.smul r (DualSection.res le_top inclTop) := by
    intro t φ
    let eDt := tildeBasicOpenDualEquiv M t (maxIdToLoc k m t) (maxIdToLoc_isLocalized k m t)
    obtain ⟨c, hc, huniq⟩ := maxIdLoc_dual_unique k hm t (eDt φ)
    refine ⟨specBasicRingEquiv R t c, ?_, fun r hr ↦ ?_⟩
    · apply eDt.injective
      ext x
      rw [tildeBasicOpenDualEquiv_map_smul, LinearMap.smul_apply, smul_eq_mul,
        hincl_basic t x, hc x]
    · have : c = (specBasicRingEquiv R t).symm r := by
        symm
        refine huniq _ fun x ↦ ?_
        have h1 : eDt φ x = eDt (DualSection.smul r (DualSection.res le_top inclTop)) x :=
          congr_arg (fun ψ ↦ eDt ψ x) hr
        have h2 : r = specBasicRingEquiv R t ((specBasicRingEquiv R t).symm r) :=
          ((specBasicRingEquiv R t).apply_symm_apply r).symm
        rw [h2, tildeBasicOpenDualEquiv_map_smul, LinearMap.smul_apply, smul_eq_mul,
          hincl_basic t x] at h1
        exact h1
      rw [this, RingEquiv.apply_symm_apply]
  have hopen_uniq := dual_smul_unique_of_basic inclTop hbasic_uniq
  let Ψ : BidualSection (tilde M) ⊤ :=
    { app := fun V _ φ ↦ (hopen_uniq V φ).choose
      map_add := fun V _ φ₁ φ₂ ↦ by
        symm
        refine (hopen_uniq V (DualSection.add φ₁ φ₂)).choose_spec.2 _ ?_
        exact (congr_arg₂ DualSection.add (hopen_uniq V φ₁).choose_spec.1
          (hopen_uniq V φ₂).choose_spec.1).trans (DualSection_ext fun W hW x ↦ by
          change _ * _ + _ * _ = (Spec R).presheaf.map _ (_ + _) * _; rw [map_add, add_mul])
      map_smul := fun V _ c φ ↦ by
        symm
        refine (hopen_uniq V (DualSection.smul c φ)).choose_spec.2 _ ?_
        exact (congr_arg (DualSection.smul c) (hopen_uniq V φ).choose_spec.1).trans
          (DualSection_ext fun W hW x ↦ by
            change _ * (_ * _) = (Spec R).presheaf.map _ (_ * _) * _; rw [map_mul, mul_assoc])
      naturality := fun W V hWV _ φ ↦ by
        symm
        refine (hopen_uniq W (DualSection.res hWV φ)).choose_spec.2 _ ?_
        exact (congr_arg (DualSection.res hWV) (hopen_uniq V φ).choose_spec.1).trans
          (DualSection_ext fun W' hW' x ↦
            congr_arg (· * _) (ConcreteCategory.congr_hom
              ((Spec R).presheaf.map_comp (homOfLE hWV).op (homOfLE hW').op) _)) }
  have hΨ_incl : Ψ.app ⊤ le_rfl inclTop = 1 := by
    symm
    refine (hopen_uniq ⊤ inclTop).choose_spec.2 1 ?_
    exact DualSection_ext fun W hW x ↦ by
      change inclTop.app W hW x = (Spec R).presheaf.map _ 1 * inclTop.app W hW x
      rw [map_one, one_mul]
  obtain ⟨s, hs⟩ := hsurj Ψ
  let U1 : (Spec R).Opens := PrimeSpectrum.basicOpen (1 : R)
  have hs1 : (toBidualApp (tilde M) ⊤ s).app U1 le_top (DualSection.res le_top inclTop) = 1 :=
    (congr_arg (fun Φ ↦ Φ.app U1 le_top (DualSection.res le_top inclTop)) hs).trans
      ((Ψ.naturality (le_top : U1 ≤ ⊤) le_rfl inclTop).trans
        (by rw [hΨ_incl]; exact map_one _))
  have := maxIdToLoc_isLocalized k m (1 : R)
  let eM1 : maxIdLoc k m 1 ≃ₗ[R] tildeSecR M (PrimeSpectrum.basicOpen (1 : R)) :=
    tildeBasicEquiv M (1 : R) (maxIdToLoc k m 1) (maxIdToLoc_isLocalized k m 1)
  let x1 : maxIdLoc k m 1 :=
    eM1.symm ((tilde M).presheaf.map (homOfLE (le_top : PrimeSpectrum.basicOpen (1 : R) ≤ ⊤)).op s)
  have hx1 : x1.1 = 1 := by
    rw [← hincl_basic (1 : R) x1, tildeBasicOpenDualEquiv_apply]
    have hx1' : tildeBasicEquiv M (1 : R) (maxIdToLoc k m 1) (maxIdToLoc_isLocalized k m 1) x1 =
        (tilde M).presheaf.map (homOfLE (le_top : U1 ≤ ⊤)).op s := eM1.apply_symm_apply _
    rw [hx1']
    exact (congr_arg (specBasicRingEquiv R (1 : R)).symm hs1).trans (map_one _)
  obtain ⟨⟨g, ⟨_, e, rfl⟩⟩, hgx⟩ :=
    IsLocalizedModule.surj (Submonoid.powers (1 : R)) (maxIdToLoc k m 1) x1
  have hg1 : algebraMap (MvPolynomial (Fin m) k) (Localization.Away (1 : R)) g.1 = 1 := by
    have h0 := congr_arg Subtype.val hgx
    dsimp only [maxIdToLoc, LinearMap.coe_mk, AddHom.coe_mk] at h0
    simpa [Submonoid.smul_def, Algebra.smul_def, one_pow, hx1] using h0.symm
  obtain ⟨⟨_, e', rfl⟩, heq⟩ :=
    (IsLocalization.eq_iff_exists (Submonoid.powers (1 : MvPolynomial (Fin m) k))
      (Localization.Away (1 : MvPolynomial (Fin m) k))).mp (hg1.trans (map_one _).symm)
  simp only [one_pow, one_mul] at heq
  exact one_not_mem_maxId k m (heq ▸ g.2)

end SheafBidual

/-! ### Section 3: The twisted Koszul syzygy sheaf on `ℙ^n_k` -/

section ProjSyz

noncomputable abbrev polyGraded (k : Type u) [Field k] (n : ℕ) :=
  MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k

noncomputable def stdOpen (k : Type u) [Field k] (n : ℕ) (r : Fin (n + 1)) :
    (projSpace k n).Opens :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
  Proj.basicOpen (polyGraded k n) (MvPolynomial.X r)

lemma stdOpen_cover (k : Type u) [Field k] (n : ℕ) :
    ⨆ r : Fin (n + 1), stdOpen k n r = ⊤ := by
  let := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
  rw [eq_top_iff]
  intro p _
  rw [Opens.mem_iSup]
  by_contra hall
  simp only [not_exists] at hall
  refine p.not_irrelevant_le fun f hf ↦ ?_
  change f ∈ HomogeneousIdeal.irrelevant (polyGraded k n) at hf
  have h0 : MvPolynomial.coeff 0 f = 0 := by
    rw [HomogeneousIdeal.mem_irrelevant_iff] at hf
    have hf0 : MvPolynomial.homogeneousComponent 0 f = 0 := by
      rw [← MvPolynomial.decomposition.decompose'_apply]; exact hf
    simpa [MvPolynomial.coeff_homogeneousComponent] using congr_arg (MvPolynomial.coeff 0) hf0
  have hmem : f ∈ maxId k (n + 1) := (mem_maxId_iff k (n + 1) f).mpr h0
  have hle : maxId k (n + 1) ≤ p.asHomogeneousIdeal.toIdeal := by
    rw [maxId, Ideal.span_le]
    rintro _ ⟨r, rfl⟩
    have hnr : p ∉ stdOpen k n r := hall r
    exact not_not.mp (show MvPolynomial.X r ∉ p.asHomogeneousIdeal → False from hnr)
  exact hle hmem

/-- Degree-0 homogeneous fraction `X_s / X_r` in `HomogeneousLocalization.Away 𝒜 (X_r)`. -/
noncomputable def coordRatioAway (k : Type u) [Field k] (n : ℕ) (r s : Fin (n + 1)) :
    letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
    HomogeneousLocalization.Away (polyGraded k n) (MvPolynomial.X r) :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
  HomogeneousLocalization.mk
    { deg := 1
      num := ⟨MvPolynomial.X s, MvPolynomial.isHomogeneous_X k s⟩
      den := ⟨MvPolynomial.X r, MvPolynomial.isHomogeneous_X k r⟩
      den_mem := ⟨1, pow_one _⟩ }

/-- Dehomogenization ring hom `k[X_0, ..., X_n] →+* k[Y_0, ..., Y_{n-1}]` setting `X_r = 1`. -/
noncomputable def dehomogHom (k : Type u) [Field k] (n : ℕ) (r : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1)) k →+* MvPolynomial (Fin n) k :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun s : Fin (n + 1) ↦
    if hs : s = r then 1
    else MvPolynomial.X
      (if _ : s.1 < r.1 then ⟨s.1, by omega⟩
        else ⟨s.1 - 1, by have := Fin.val_ne_of_ne hs; omega⟩)

lemma dehomogHom_X_self (k : Type u) [Field k] (n : ℕ) (r : Fin (n + 1)) :
    dehomogHom k n r (MvPolynomial.X r) = 1 := by
  simp [dehomogHom]

lemma dehomogHom_X_succAbove (k : Type u) [Field k] (n : ℕ) (r : Fin (n + 1)) (j : Fin n) :
    dehomogHom k n r (MvPolynomial.X (r.succAbove j)) = MvPolynomial.X j := by
  simp only [dehomogHom, MvPolynomial.eval₂Hom_X', Fin.succAbove_ne, ↓reduceDIte]
  congr 1
  apply Fin.ext
  by_cases hj : j.castSucc < r
  · have hv : (r.succAbove j).1 = j.1 := by rw [Fin.succAbove_of_castSucc_lt r j hj]; rfl
    have hlt : (r.succAbove j).1 < r.1 := by rw [hv]; exact hj
    rw [dif_pos hlt, hv]
  · have hv : (r.succAbove j).1 = j.1 + 1 := by
      rw [Fin.succAbove_of_le_castSucc r j (not_lt.mp hj)]; rfl
    have hlt : ¬ (r.succAbove j).1 < r.1 := by
      have hle : r.1 ≤ j.1 := not_lt.mp hj; omega
    rw [dif_neg hlt]; dsimp only; rw [hv]; omega

/-- Standard ring isomorphism `(k[X_0, ..., X_n]_{(X_r)})_0 ≃+* k[Y_0, ..., Y_{n-1}]`. -/
noncomputable def constAwayHom (k : Type u) [Field k] (n : ℕ) (r : Fin (n + 1)) :
    letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
    k →+* HomogeneousLocalization.Away (polyGraded k n) (MvPolynomial.X r) :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
  let xr : MvPolynomial (Fin (n + 1)) k := MvPolynomial.X r
  let oneSub : Submonoid.powers xr := ⟨1, ⟨0, pow_zero xr⟩⟩
  { toFun := fun c ↦ HomogeneousLocalization.mk
      { deg := 0
        num := ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C (Fin (n + 1)) c⟩
        den := ⟨1, MvPolynomial.isHomogeneous_one (Fin (n + 1)) k⟩
        den_mem := ⟨0, pow_zero xr⟩ }
    map_one' := by
      ext; rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.val_one]
      change Localization.mk (MvPolynomial.C (1 : k)) oneSub = 1
      rw [map_one]; exact Localization.mk_one
    map_mul' := fun a b ↦ by
      ext; rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mul,
        HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk]
      change Localization.mk (MvPolynomial.C (a * b)) oneSub =
        Localization.mk (MvPolynomial.C a) oneSub * Localization.mk (MvPolynomial.C b) oneSub
      rw [map_mul, Localization.mk_mul]
      exact congr_arg (Localization.mk (MvPolynomial.C a * MvPolynomial.C b))
        (Subtype.ext (one_mul (1 : MvPolynomial (Fin (n + 1)) k)).symm)
    map_zero' := by
      ext; rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.val_zero]
      change Localization.mk (MvPolynomial.C (0 : k)) oneSub = 0
      rw [map_zero]; exact Localization.mk_zero oneSub
    map_add' := fun a b ↦ by
      ext; rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.val_add,
        HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk]
      change Localization.mk (MvPolynomial.C (a + b)) oneSub =
        Localization.mk (MvPolynomial.C a) oneSub + Localization.mk (MvPolynomial.C b) oneSub
      rw [map_add]
      exact (Localization.add_mk_self (MvPolynomial.C a) oneSub (MvPolynomial.C b)).symm }

lemma constAwayHom_val (k : Type u) [Field k] (n : ℕ) (r : Fin (n + 1)) (c : k) :
    letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
    (constAwayHom k n r c).val =
      algebraMap (MvPolynomial (Fin (n + 1)) k)
        (Localization.Away (MvPolynomial.X r : MvPolynomial (Fin (n + 1)) k))
        (MvPolynomial.C c) := by
  let := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
  let xr : MvPolynomial (Fin (n + 1)) k := MvPolynomial.X r
  change (HomogeneousLocalization.mk
    { deg := 0
      num := ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C (Fin (n + 1)) c⟩
      den := ⟨1, MvPolynomial.isHomogeneous_one (Fin (n + 1)) k⟩
      den_mem :=
        (⟨0, pow_zero xr⟩ : (1 : MvPolynomial (Fin (n + 1)) k) ∈ Submonoid.powers xr) }).val = _
  rw [HomogeneousLocalization.val_mk, Localization.mk_eq_mk']
  exact IsLocalization.mk'_one (Localization.Away xr) (MvPolynomial.C c)

noncomputable def awayEquivMvPoly (k : Type u) [Field k] (n : ℕ) (r : Fin (n + 1)) :
    letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
    HomogeneousLocalization.Away (polyGraded k n) (MvPolynomial.X r) ≃+*
      MvPolynomial (Fin n) k := by
  letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
  let A := HomogeneousLocalization.Away (polyGraded k n) (MvPolynomial.X r)
  let dehom := dehomogHom k n r
  have hden_one : ∀ x : Submonoid.powers (MvPolynomial.X r), dehom x.1 = 1 := by
    rintro ⟨_, e, rfl⟩
    rw [map_pow, dehomogHom_X_self, one_pow]
  have hXr_unit : IsUnit (dehom (MvPolynomial.X r)) := by
    dsimp only [dehom]; rw [dehomogHom_X_self]; exact isUnit_one
  have hXr_pow : ∀ y : Submonoid.powers (MvPolynomial.X r), IsUnit (dehom y.1) := by
    rintro ⟨_, m, rfl⟩; rw [map_pow]; exact hXr_unit.pow m
  let xr : MvPolynomial (Fin (n + 1)) k := MvPolynomial.X r
  let locToMv : Localization.Away xr →+* MvPolynomial (Fin n) k :=
    IsLocalization.lift (M := Submonoid.powers xr) (S := Localization.Away xr)
      (g := dehom) hXr_pow
  let valHom : A →+* Localization.Away xr :=
    { toFun := HomogeneousLocalization.val
      map_one' := HomogeneousLocalization.val_one
      map_mul' := fun _ _ ↦ HomogeneousLocalization.val_mul _ _
      map_zero' := HomogeneousLocalization.val_zero
      map_add' := fun _ _ ↦ HomogeneousLocalization.val_add _ _ }
  let toF : A →+* MvPolynomial (Fin n) k := locToMv.comp valHom
  let constAway : k →+* A := constAwayHom k n r
  let fromF : MvPolynomial (Fin n) k →+* A :=
    MvPolynomial.eval₂Hom constAway fun j : Fin n ↦ coordRatioAway k n r (r.succAbove j)
  have htoF_mk : ∀ c : HomogeneousLocalization.NumDenSameDeg (polyGraded k n)
      (Submonoid.powers xr), toF (HomogeneousLocalization.mk c) = dehom c.num.1 := by
    intro c
    change locToMv (HomogeneousLocalization.mk c).val = dehom c.num.1
    rw [HomogeneousLocalization.val_mk, Localization.mk_eq_mk']
    have hspec := congr_arg locToMv
      (IsLocalization.mk'_spec (Localization.Away xr) c.num.1 ⟨c.den.1, c.den_mem⟩)
    rw [map_mul, IsLocalization.lift_eq (M := Submonoid.powers xr) hXr_pow c.den.1,
      IsLocalization.lift_eq (M := Submonoid.powers xr) hXr_pow c.num.1,
      hden_one ⟨c.den.1, c.den_mem⟩, mul_one] at hspec
    exact hspec
  have hright : ∀ f : MvPolynomial (Fin n) k, toF (fromF f) = f := by
    intro f
    have hcomp : toF.comp fromF = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext
      · intro c
        change toF (fromF (MvPolynomial.C c)) = MvPolynomial.C c
        rw [show fromF (MvPolynomial.C c) = constAway c from MvPolynomial.eval₂Hom_C _ _ c]
        exact (htoF_mk _).trans (MvPolynomial.eval₂Hom_C _ _ c)
      · intro j
        simp only [RingHom.coe_comp, Function.comp_apply, MvPolynomial.eval₂Hom_X',
          RingHom.id_apply, fromF, coordRatioAway, htoF_mk, dehom, dehomogHom_X_succAbove]
    exact RingHom.congr_fun hcomp f
  have hleft : ∀ a : A, fromF (toF a) = a := by
    intro a
    obtain ⟨c, rfl⟩ := HomogeneousLocalization.mk_surjective a
    rw [htoF_mk]
    obtain ⟨e, he⟩ := c.den_mem
    have hden_eq : c.den.1 = MvPolynomial.X r ^ e := he.symm
    by_cases hnum0 : c.num.1 = 0
    · rw [hnum0, map_zero, map_zero]
      ext
      simp [HomogeneousLocalization.val_mk, hnum0, Localization.mk_zero]
    · have hdeg_e : e = c.deg := by
        have h1 : (MvPolynomial.X r ^ e : MvPolynomial (Fin (n + 1)) k).IsHomogeneous e := by
          simpa using (MvPolynomial.isHomogeneous_X k r).pow e
        have h2 : (MvPolynomial.X r ^ e : MvPolynomial (Fin (n + 1)) k).IsHomogeneous c.deg :=
          hden_eq ▸ c.den.2
        have hne : (MvPolynomial.X r ^ e : MvPolynomial (Fin (n + 1)) k) ≠ 0 :=
          pow_ne_zero e (MvPolynomial.X_ne_zero r)
        exact MvPolynomial.IsHomogeneous.inj_right h1 h2 hne
      ext
      have hnum_hom : c.num.1.IsHomogeneous e := hdeg_e ▸ c.num.2
      rw [c.num.1.as_sum, map_sum, map_sum, HomogeneousLocalization.val_mk,
        Localization.mk_eq_mk']
      have hsum_val : (∑ μ ∈ c.num.1.support,
          fromF (dehom (MvPolynomial.monomial μ (MvPolynomial.coeff μ c.num.1)))).val =
          ∑ μ ∈ c.num.1.support,
            (fromF (dehom (MvPolynomial.monomial μ (MvPolynomial.coeff μ c.num.1)))).val :=
        map_sum valHom _ _
      rw [hsum_val]
      have hunit : IsUnit
          (algebraMap (MvPolynomial (Fin (n + 1)) k) (Localization.Away xr) c.den.1) :=
        IsLocalization.map_units (Localization.Away xr) ⟨c.den.1, c.den_mem⟩
      apply hunit.mul_right_cancel
      rw [IsLocalization.mk'_spec, hden_eq, Finset.sum_mul]
      conv_rhs => rw [c.num.1.as_sum, map_sum]
      refine Finset.sum_congr rfl fun μ hμ ↦ ?_
      have hμ_deg : ∑ s : Fin (n + 1), μ s = e := by
        have := hnum_hom (MvPolynomial.mem_support_iff.mp hμ)
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
      have hsplit : μ r + ∑ j : Fin n, μ (r.succAbove j) = e := by
        rw [← Fin.sum_univ_succAbove _ r, hμ_deg]
      have hmon : MvPolynomial.monomial μ (MvPolynomial.coeff μ c.num.1) =
          MvPolynomial.C (MvPolynomial.coeff μ c.num.1) *
            (MvPolynomial.X r ^ μ r *
              ∏ j : Fin n, MvPolynomial.X (r.succAbove j) ^ μ (r.succAbove j)) := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_of_support_subset μ (Finset.subset_univ _)
          (fun m e ↦ (MvPolynomial.X m : MvPolynomial (Fin (n + 1)) k) ^ e)
          (fun _ _ ↦ pow_zero _), Fin.prod_univ_succAbove _ r]
      rw [hmon]
      simp only [map_mul, map_prod, map_pow, dehom, dehomogHom_X_self, dehomogHom_X_succAbove,
        one_pow, one_mul]
      have hC : (fromF (MvPolynomial.C (MvPolynomial.coeff μ c.num.1))).val =
          algebraMap (MvPolynomial (Fin (n + 1)) k) (Localization.Away xr)
            (MvPolynomial.C (MvPolynomial.coeff μ c.num.1)) :=
        (congr_arg HomogeneousLocalization.val
          (MvPolynomial.eval₂Hom_C constAway _ (MvPolynomial.coeff μ c.num.1))).trans
          (constAwayHom_val k n r (MvPolynomial.coeff μ c.num.1))
      have hX : ∀ j : Fin n,
          (fromF (MvPolynomial.X j)).val *
            algebraMap (MvPolynomial (Fin (n + 1)) k) (Localization.Away xr) xr =
            algebraMap (MvPolynomial (Fin (n + 1)) k) (Localization.Away xr)
              (MvPolynomial.X (r.succAbove j)) := fun j ↦ by
        have hfX : fromF (MvPolynomial.X j) = coordRatioAway k n r (r.succAbove j) :=
          MvPolynomial.eval₂Hom_X' constAway _ j
        rw [hfX]
        dsimp only [coordRatioAway]
        rw [HomogeneousLocalization.val_mk, Localization.mk_eq_mk']
        let xrSub : Submonoid.powers xr := ⟨xr, ⟨1, pow_one xr⟩⟩
        exact IsLocalization.mk'_spec (Localization.Away xr)
          (MvPolynomial.X (r.succAbove j)) xrSub
      let am := algebraMap (MvPolynomial (Fin (n + 1)) k) (Localization.Away xr)
      have hXpow : ∀ (j : Fin n) (d : ℕ),
          (fromF (MvPolynomial.X j)).val ^ d * am (xr ^ d) =
            am (MvPolynomial.X (r.succAbove j) ^ d) := fun j d ↦ by
        rw [map_pow, map_pow, ← mul_pow, hX j]
      have hprod : (∏ j : Fin n, (fromF (MvPolynomial.X j)).val ^ μ (r.succAbove j)) *
          am (xr ^ (∑ j : Fin n, μ (r.succAbove j))) =
          am (∏ j : Fin n, MvPolynomial.X (r.succAbove j) ^ μ (r.succAbove j)) := by
        rw [← Finset.prod_pow_eq_pow_sum, map_prod, ← Finset.prod_mul_distrib, map_prod]
        exact Finset.prod_congr rfl fun j _ ↦ hXpow j _
      have hval_mul : (fromF (dehomogHom k n r (MvPolynomial.C (MvPolynomial.coeff μ c.num.1))) *
          ∏ j : Fin n, fromF (MvPolynomial.X j) ^ μ (r.succAbove j)).val =
          (fromF (dehomogHom k n r (MvPolynomial.C (MvPolynomial.coeff μ c.num.1)))).val *
            ∏ j : Fin n, (fromF (MvPolynomial.X j)).val ^ μ (r.succAbove j) := by
        change valHom _ = _
        simp only [map_mul, map_prod, map_pow]
        rfl
      have hdehomC : dehomogHom k n r (MvPolynomial.C (MvPolynomial.coeff μ c.num.1)) =
          MvPolynomial.C (MvPolynomial.coeff μ c.num.1) := MvPolynomial.eval₂_C _ _ _
      rw [hval_mul, hdehomC, hC, ← hsplit, pow_add]
      have hpow2 : am (MvPolynomial.X r) ^ ∑ j : Fin n, μ (r.succAbove j) =
          am (xr ^ ∑ j : Fin n, μ (r.succAbove j)) := (map_pow am xr _).symm
      change (am (MvPolynomial.C (MvPolynomial.coeff μ c.num.1)) *
          ∏ j : Fin n, (fromF (MvPolynomial.X j)).val ^ μ (r.succAbove j)) *
          (am (MvPolynomial.X r) ^ μ r * am (MvPolynomial.X r) ^ ∑ j : Fin n, μ (r.succAbove j)) =
        am (MvPolynomial.C (MvPolynomial.coeff μ c.num.1)) *
          (am (MvPolynomial.X r) ^ μ r *
            ∏ j : Fin n, am (MvPolynomial.X (r.succAbove j)) ^ μ (r.succAbove j))
      calc (am (MvPolynomial.C (MvPolynomial.coeff μ c.num.1)) *
            ∏ j : Fin n, (fromF (MvPolynomial.X j)).val ^ μ (r.succAbove j)) *
            (am (MvPolynomial.X r) ^ μ r * am (MvPolynomial.X r) ^ ∑ j : Fin n, μ (r.succAbove j))
          = am (MvPolynomial.C (MvPolynomial.coeff μ c.num.1)) *
              (am (MvPolynomial.X r) ^ μ r *
                ((∏ j : Fin n, (fromF (MvPolynomial.X j)).val ^ μ (r.succAbove j)) *
                  am (xr ^ ∑ j : Fin n, μ (r.succAbove j)))) := by
            rw [hpow2]; ring
        _ = am (MvPolynomial.C (MvPolynomial.coeff μ c.num.1)) *
              (am (MvPolynomial.X r) ^ μ r *
                am (∏ j : Fin n, MvPolynomial.X (r.succAbove j) ^ μ (r.succAbove j))) := by
            rw [hprod]
        _ = _ := by rw [map_prod]; simp only [map_pow]
  exact RingEquiv.ofRingHom toF fromF (RingHom.ext hright) (RingHom.ext hleft)

lemma awayEquivMvPoly_last_ratio (k : Type u) [Field k] (n : ℕ) (i : Fin n) :
    awayEquivMvPoly k n (Fin.last n) (coordRatioAway k n (Fin.last n) i.castSucc) =
      MvPolynomial.X i := by
  let := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
  have h : (Fin.last n).succAbove i = i.castSucc := congr_fun (@Fin.succAbove_last n) i
  have hsym : (awayEquivMvPoly k n (Fin.last n)).symm (MvPolynomial.X i) =
      coordRatioAway k n (Fin.last n) i.castSucc := by
    change MvPolynomial.eval₂Hom (constAwayHom k n (Fin.last n))
        (fun j : Fin n ↦ coordRatioAway k n (Fin.last n) ((Fin.last n).succAbove j))
        (MvPolynomial.X i) = _
    rw [MvPolynomial.eval₂Hom_X', h]
  rw [← hsym, RingEquiv.apply_symm_apply]

/-- The section `X_{i.castSucc} / X_r ∈ Γ(ℙ^n_k, D_+(X_r))`. -/
noncomputable def ratioSec (k : Type u) [Field k] (n : ℕ) (r : Fin (n + 1)) (i : Fin n) :
    Γ(projSpace k n, stdOpen k n r) :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
  Proj.awayToSection (polyGraded k n) (MvPolynomial.X r) (coordRatioAway k n r i.castSucc)

lemma ratioSec_self (k : Type u) [Field k] (n : ℕ) (i : Fin n) :
    ratioSec k n i.castSucc i = 1 := by
  let := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
  have hone : coordRatioAway k n i.castSucc i.castSucc = 1 := by
    ext
    simp only [coordRatioAway, HomogeneousLocalization.val_mk, HomogeneousLocalization.val_one,
      Localization.mk_eq_mk']
    let s0 : Submonoid.powers (MvPolynomial.X i.castSucc : MvPolynomial (Fin (n + 1)) k) :=
      ⟨MvPolynomial.X i.castSucc, 1, pow_one _⟩
    apply (IsLocalization.map_units
      (Localization.Away (MvPolynomial.X i.castSucc)) s0).mul_right_cancel
    rw [one_mul]
    exact IsLocalization.mk'_spec
      (Localization.Away (MvPolynomial.X i.castSucc)) (MvPolynomial.X i.castSucc) s0
  change (Proj.awayToSection (polyGraded k n) (MvPolynomial.X i.castSucc)).hom
    (coordRatioAway k n i.castSucc i.castSucc) = 1
  rw [hone, map_one]

/-- Transition identity `(X_i / X_{r'}) = (X_r / X_{r'}) * (X_i / X_r)` on `U_r ⊓ U_{r'}`. -/
lemma ratioSec_transition (k : Type u) [Field k] (n : ℕ) (r r' : Fin (n + 1)) :
    ∃ t : Γ(projSpace k n, stdOpen k n r ⊓ stdOpen k n r'),
      ∀ i : Fin n,
        (projSpace k n).presheaf.map (homOfLE (inf_le_right :
          stdOpen k n r ⊓ stdOpen k n r' ≤ stdOpen k n r')).op (ratioSec k n r' i) =
          t * (projSpace k n).presheaf.map (homOfLE inf_le_left).op (ratioSec k n r i) := by
  let := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
  let x : MvPolynomial (Fin (n + 1)) k := MvPolynomial.X r * MvPolynomial.X r'
  have hmul : Proj.basicOpen (polyGraded k n) x = stdOpen k n r ⊓ stdOpen k n r' :=
    Proj.basicOpen_mul (polyGraded k n) (MvPolynomial.X r) (MvPolynomial.X r')
  have hr_deg : MvPolynomial.X r ∈ polyGraded k n 1 := MvPolynomial.isHomogeneous_X k r
  have hr'_deg : MvPolynomial.X r' ∈ polyGraded k n 1 := MvPolynomial.isHomogeneous_X k r'
  let t₀ : HomogeneousLocalization.Away (polyGraded k n) x :=
    HomogeneousLocalization.mk
      { deg := 2
        num := ⟨MvPolynomial.X r ^ 2, by simpa using hr_deg.pow 2⟩
        den := ⟨x, by simpa [x] using SetLike.mul_mem_graded hr_deg hr'_deg⟩
        den_mem := ⟨1, pow_one _⟩ }
  let toInf : HomogeneousLocalization.Away (polyGraded k n) x →+*
      Γ(projSpace k n, stdOpen k n r ⊓ stdOpen k n r') :=
    (((projSpace k n).presheaf.map (eqToHom hmul.symm).op).hom).comp
      (Proj.awayToSection (polyGraded k n) x).hom
  refine ⟨toInf t₀, fun i ↦ ?_⟩
  have hlhs : (projSpace k n).presheaf.map (homOfLE inf_le_right).op (ratioSec k n r' i) =
      toInf (HomogeneousLocalization.awayMap (polyGraded k n) hr_deg (mul_comm _ _)
        (coordRatioAway k n r' i.castSucc)) := by
    have h1 := ConcreteCategory.congr_hom
      (Proj.awayMap_awayToSection (polyGraded k n) hr_deg (x := x) (mul_comm _ _))
      (coordRatioAway k n r' i.castSucc)
    have hle : Proj.basicOpen (polyGraded k n) x ≤ stdOpen k n r' :=
      Proj.basicOpen_mono _ _ _ ⟨_, mul_comm _ _⟩
    exact (ConcreteCategory.congr_hom
      ((projSpace k n).presheaf.map_comp (homOfLE hle).op (eqToHom hmul.symm).op)
      (ratioSec k n r' i)).symm.trans
      (congr_arg ((projSpace k n).presheaf.map (eqToHom hmul.symm).op) h1.symm)
  have hrhs : (projSpace k n).presheaf.map (homOfLE inf_le_left).op (ratioSec k n r i) =
      toInf (HomogeneousLocalization.awayMap (polyGraded k n) hr'_deg rfl
        (coordRatioAway k n r i.castSucc)) := by
    have h1 := ConcreteCategory.congr_hom
      (Proj.awayMap_awayToSection (polyGraded k n) hr'_deg (x := x) rfl)
      (coordRatioAway k n r i.castSucc)
    have hle : Proj.basicOpen (polyGraded k n) x ≤ stdOpen k n r :=
      Proj.basicOpen_mono _ _ _ ⟨_, rfl⟩
    exact (ConcreteCategory.congr_hom
      ((projSpace k n).presheaf.map_comp (homOfLE hle).op (eqToHom hmul.symm).op)
      (ratioSec k n r i)).symm.trans
      (congr_arg ((projSpace k n).presheaf.map (eqToHom hmul.symm).op) h1.symm)
  rw [hlhs, hrhs, ← map_mul]
  congr 1
  ext
  let xSub : Submonoid.powers x := ⟨x, 1, pow_one x⟩
  have haway_mk : ∀ (f g a : MvPolynomial (Fin (n + 1)) k) (hf : f ∈ polyGraded k n 1)
      (hg : g ∈ polyGraded k n 1) (ha : a ∈ polyGraded k n 1) (hx_eq : x = f * g),
      (HomogeneousLocalization.awayMap (polyGraded k n) hg hx_eq
        (HomogeneousLocalization.mk ⟨1, ⟨a, ha⟩, ⟨f, hf⟩, ⟨1, pow_one f⟩⟩)).val =
        IsLocalization.mk' (Localization.Away x) (a * g) xSub := by
    intro f g a hf hg ha hx_eq
    have hinv : algebraMap (MvPolynomial (Fin (n + 1)) k) (Localization.Away x) f *
        IsLocalization.mk' (Localization.Away x) g xSub = 1 := by
      apply (IsLocalization.map_units (Localization.Away x) xSub).mul_right_cancel
      rw [one_mul, mul_assoc, IsLocalization.mk'_spec (Localization.Away x) g xSub,
        ← map_mul, ← hx_eq]
    have hinv' : algebraMap (MvPolynomial (Fin (n + 1)) k) (Localization.Away x) f *
        Localization.mk g xSub = 1 := by rwa [Localization.mk_eq_mk']
    have hsub : (⟨f, ⟨1, pow_one f⟩⟩ : Submonoid.powers f) = ⟨f ^ 1, ⟨1, rfl⟩⟩ :=
      Subtype.ext (pow_one f).symm
    rw [HomogeneousLocalization.val_awayMap, HomogeneousLocalization.val_mk]
    change Localization.awayLift (algebraMap (MvPolynomial (Fin (n + 1)) k) (Localization.Away x))
      f _ (Localization.mk a ⟨f, ⟨1, pow_one f⟩⟩) = _
    rw [hsub, Localization.awayLift_mk (hv := hinv'), pow_one,
      ← Algebra.smul_def, Localization.smul_mk, smul_eq_mul, Localization.mk_eq_mk']
  have ht0_val : t₀.val = IsLocalization.mk' (Localization.Away x) (MvPolynomial.X r ^ 2) xSub := by
    rw [HomogeneousLocalization.val_mk, Localization.mk_eq_mk']
  dsimp only [coordRatioAway]
  rw [HomogeneousLocalization.val_mul, ht0_val,
    haway_mk (MvPolynomial.X r') (MvPolynomial.X r) (MvPolynomial.X i.castSucc) hr'_deg hr_deg
      (MvPolynomial.isHomogeneous_X k i.castSucc) (mul_comm _ _),
    haway_mk (MvPolynomial.X r) (MvPolynomial.X r') (MvPolynomial.X i.castSucc) hr_deg hr'_deg
      (MvPolynomial.isHomogeneous_X k i.castSucc) rfl,
    ← IsLocalization.mk'_mul]
  have hux : IsUnit (algebraMap (MvPolynomial (Fin (n + 1)) k) (Localization.Away x) x) :=
    IsLocalization.map_units (Localization.Away x) xSub
  apply (hux.mul hux).mul_right_cancel
  have h1 : IsLocalization.mk' (Localization.Away x)
      (MvPolynomial.X i.castSucc * MvPolynomial.X r) xSub *
      (algebraMap _ _ x * algebraMap _ _ x) =
      algebraMap _ _ (MvPolynomial.X i.castSucc * MvPolynomial.X r * x) := by
    rw [← mul_assoc, IsLocalization.mk'_spec, ← map_mul]
  have h2 : ∀ (p q : MvPolynomial (Fin (n + 1)) k),
      IsLocalization.mk' (Localization.Away x) (p * q)
        (xSub * xSub) *
        (algebraMap _ _ x * algebraMap _ _ x) = algebraMap _ _ (p * q) := fun p q ↦ by
    rw [← map_mul]; exact IsLocalization.mk'_spec _ _ _
  rw [h1, h2]; congr 1; dsimp only [x]; ring

/-- Abstract syzygy section condition on an open `U` of any scheme `X`. -/
def genIsSyz {X : Scheme.{u}} {ι : Type*} {n : ℕ} (O : ι → X.Opens)
    (ρ : ∀ r : ι, Fin n → Γ(X, O r)) (U : X.Opens) (s : Fin n → Γ(X, U)) : Prop :=
  ∀ r : ι,
    ∑ i : Fin n,
      X.presheaf.map (homOfLE (inf_le_right : U ⊓ O r ≤ O r)).op (ρ r i) *
        X.presheaf.map (homOfLE (inf_le_left : U ⊓ O r ≤ U)).op (s i) = 0

lemma genIsSyz_of_le {X : Scheme.{u}} {ι : Type*} {n : ℕ} (O : ι → X.Opens)
    (ρ : ∀ r : ι, Fin n → Γ(X, O r))
    (htrans : ∀ r r' : ι, ∃ t : Γ(X, O r ⊓ O r'), ∀ i : Fin n,
      X.presheaf.map (homOfLE (inf_le_right : O r ⊓ O r' ≤ O r')).op (ρ r' i) =
        t * X.presheaf.map (homOfLE inf_le_left).op (ρ r i))
    {U : X.Opens} {r : ι} (hU : U ≤ O r) (s : Fin n → Γ(X, U)) :
    genIsSyz O ρ U s ↔
      ∑ i : Fin n, X.presheaf.map (homOfLE hU).op (ρ r i) * s i = 0 := by
  constructor
  · intro hs
    have hinf : U ⊓ O r = U := inf_eq_left.mpr hU
    have h0 := congr_arg (X.presheaf.map (eqToHom hinf.symm).op) (hs r)
    rw [map_sum, map_zero] at h0
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h0
    rw [map_mul]
    exact congr_arg₂ (· * ·)
      (ConcreteCategory.congr_hom
        (X.presheaf.map_comp (homOfLE (inf_le_right : U ⊓ O r ≤ O r)).op
          (eqToHom hinf.symm).op) (ρ r i))
      ((ConcreteCategory.congr_hom (X.presheaf.map_id (op U)) (s i)).symm.trans
        (ConcreteCategory.congr_hom
          (X.presheaf.map_comp (homOfLE (inf_le_left : U ⊓ O r ≤ U)).op
            (eqToHom hinf.symm).op) (s i)))
  · intro h r'
    obtain ⟨t, ht⟩ := htrans r r'
    have hle_inf : U ⊓ O r' ≤ O r ⊓ O r' := le_inf (inf_le_left.trans hU) inf_le_right
    have hlu : U ⊓ O r' ≤ U := inf_le_left
    have hlr : O r ⊓ O r' ≤ O r := inf_le_left
    have hterm : ∀ i : Fin n,
        X.presheaf.map (homOfLE (inf_le_right : U ⊓ O r' ≤ O r')).op (ρ r' i) *
          X.presheaf.map (homOfLE hlu).op (s i) =
        X.presheaf.map (homOfLE hle_inf).op t *
          X.presheaf.map (homOfLE hlu).op (X.presheaf.map (homOfLE hU).op (ρ r i) * s i) := by
      intro i
      have h1 : X.presheaf.map (homOfLE (inf_le_right : U ⊓ O r' ≤ O r')).op (ρ r' i) =
          X.presheaf.map (homOfLE hle_inf).op
            (X.presheaf.map (homOfLE inf_le_right).op (ρ r' i)) :=
        ConcreteCategory.congr_hom
          (X.presheaf.map_comp (homOfLE inf_le_right).op (homOfLE hle_inf).op) (ρ r' i)
      rw [h1, ht i, map_mul, map_mul, mul_assoc]
      refine congr_arg₂ (· * ·) rfl (congr_arg₂ (· * ·) ?_ rfl)
      exact (ConcreteCategory.congr_hom
        (X.presheaf.map_comp (homOfLE hlr).op (homOfLE hle_inf).op) (ρ r i)).symm.trans
        (ConcreteCategory.congr_hom
          (X.presheaf.map_comp (homOfLE hU).op (homOfLE hlu).op) (ρ r i))
    simp_rw [hterm, ← Finset.mul_sum, ← map_sum, h, map_zero, mul_zero]

lemma genIsSyz_res {X : Scheme.{u}} {ι : Type*} {n : ℕ} (O : ι → X.Opens)
    (ρ : ∀ r : ι, Fin n → Γ(X, O r)) {V U : X.Opens} (hVU : V ≤ U)
    {s : Fin n → Γ(X, U)} (hs : genIsSyz O ρ U s) :
    genIsSyz O ρ V (fun i ↦ X.presheaf.map (homOfLE hVU).op (s i)) := by
  intro r
  have hle : V ⊓ O r ≤ U ⊓ O r := inf_le_inf_right (O r) hVU
  have h0 := congr_arg (X.presheaf.map (homOfLE hle).op) (hs r)
  rw [map_sum, map_zero] at h0
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h0
  rw [map_mul]
  exact congr_arg₂ (· * ·)
    (ConcreteCategory.congr_hom
      (X.presheaf.map_comp (homOfLE (inf_le_right : U ⊓ O r ≤ O r)).op
        (homOfLE hle).op) (ρ r i))
    ((ConcreteCategory.congr_hom
      (X.presheaf.map_comp (homOfLE hVU).op
        (homOfLE (inf_le_left : V ⊓ O r ≤ V)).op) (s i)).symm.trans
      (ConcreteCategory.congr_hom
        (X.presheaf.map_comp (homOfLE (inf_le_left : U ⊓ O r ≤ U)).op
          (homOfLE hle).op) (s i)))

noncomputable def genSyzSubmod {X : Scheme.{u}} {ι : Type*} {n : ℕ} (O : ι → X.Opens)
    (ρ : ∀ r : ι, Fin n → Γ(X, O r)) (U : X.Opens) :
    Submodule (X.ringCatSheaf.obj.obj (op U)) (Fin n → X.ringCatSheaf.obj.obj (op U)) where
  carrier := {s | genIsSyz O ρ U s}
  zero_mem' r := Finset.sum_eq_zero fun i _ ↦ by
    change _ * X.presheaf.map _ (0 : Γ(X, U)) = 0
    rw [map_zero, mul_zero]
  add_mem' {a b} ha hb r := by
    have h : ∑ i : Fin n,
        X.presheaf.map (homOfLE (inf_le_right : U ⊓ O r ≤ O r)).op (ρ r i) *
          X.presheaf.map (homOfLE (inf_le_left : U ⊓ O r ≤ U)).op ((a + b) i) =
        (∑ i : Fin n, X.presheaf.map (homOfLE inf_le_right).op (ρ r i) *
          X.presheaf.map (homOfLE inf_le_left).op (a i)) +
        (∑ i : Fin n, X.presheaf.map (homOfLE inf_le_right).op (ρ r i) *
          X.presheaf.map (homOfLE inf_le_left).op (b i)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hm : X.presheaf.map (homOfLE (inf_le_left : U ⊓ O r ≤ U)).op ((a + b) i) =
          X.presheaf.map (homOfLE inf_le_left).op (a i) +
            X.presheaf.map (homOfLE inf_le_left).op (b i) :=
        map_add (X.presheaf.map (homOfLE (inf_le_left : U ⊓ O r ≤ U)).op).hom (a i) (b i)
      rw [hm, mul_add]
    rw [h, ha r, hb r, add_zero]
  smul_mem' c {a} ha r := by
    have h : ∑ i : Fin n,
        X.presheaf.map (homOfLE (inf_le_right : U ⊓ O r ≤ O r)).op (ρ r i) *
          X.presheaf.map (homOfLE (inf_le_left : U ⊓ O r ≤ U)).op ((c • a) i) =
        X.presheaf.map (homOfLE (inf_le_left : U ⊓ O r ≤ U)).op c *
          ∑ i : Fin n, X.presheaf.map (homOfLE inf_le_right).op (ρ r i) *
            X.presheaf.map (homOfLE inf_le_left).op (a i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hm : X.presheaf.map (homOfLE (inf_le_left : U ⊓ O r ≤ U)).op ((c • a) i) =
          X.presheaf.map (homOfLE inf_le_left).op c *
            X.presheaf.map (homOfLE inf_le_left).op (a i) :=
        map_mul (X.presheaf.map (homOfLE (inf_le_left : U ⊓ O r ≤ U)).op).hom c (a i)
      rw [hm]; ring
    rw [h, ha r, mul_zero]

noncomputable def genSyzSheaf {X : Scheme.{u}} {ι : Type*} {n : ℕ} (O : ι → X.Opens)
    (ρ : ∀ r : ι, Fin n → Γ(X, O r)) : X.Modules where
  val :=
    { obj := fun U ↦ ModuleCat.of (X.ringCatSheaf.obj.obj U) (genSyzSubmod O ρ (unop U))
      map := fun {U V} f ↦ ModuleCat.ofHom
        (X := ModuleCat.of (X.ringCatSheaf.obj.obj U) (genSyzSubmod O ρ (unop U)))
        (Y := (ModuleCat.restrictScalars (X.ringCatSheaf.obj.map f).hom).obj
          (ModuleCat.of (X.ringCatSheaf.obj.obj V) (genSyzSubmod O ρ (unop V))))
        { toFun := fun s ↦
            ⟨fun i ↦ X.presheaf.map f (s.1 i), genIsSyz_res O ρ (leOfHom f.unop) s.2⟩
          map_add' := fun a b ↦ Subtype.ext (funext fun i ↦
            map_add (X.presheaf.map f).hom (a.1 i) (b.1 i))
          map_smul' := fun c a ↦ Subtype.ext (funext fun i ↦
            map_mul (X.presheaf.map f).hom c (a.1 i)) }
      map_id := fun U ↦ by
        ext s
        exact Subtype.ext (funext fun i ↦
          ConcreteCategory.congr_hom (X.presheaf.map_id U) (s.1 i))
      map_comp := fun f g ↦ by
        ext s
        exact Subtype.ext (funext fun i ↦
          ConcreteCategory.congr_hom (X.presheaf.map_comp f g) (s.1 i)) }
  isSheaf := by
    refine (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget Ab) _).mpr ?_
    rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types]
    intro α W sf hcompat
    have hW : ∀ a, W a ≤ iSup W := le_iSup W
    choose s hs using fun i : Fin n ↦
      ring_section_glue W (iSup W) hW rfl (fun a ↦ (sf a : genSyzSubmod O ρ (W a)).1 i) fun a b ↦
        congr_fun (congr_arg Subtype.val (hcompat a b)) i
    have hsyz : genIsSyz O ρ (iSup W) s := by
      intro r
      have hcov : ⨆ a, W a ⊓ O r = iSup W ⊓ O r := by
        ext x
        change (x ∈ ⨆ a, W a ⊓ O r) ↔ x ∈ iSup W ∧ x ∈ O r
        simp only [Opens.mem_iSup]
        exact ⟨fun ⟨a, h1, h2⟩ ↦ ⟨⟨a, h1⟩, h2⟩, fun ⟨⟨a, h1⟩, h2⟩ ↦ ⟨a, h1, h2⟩⟩
      refine ring_section_ext (fun a ↦ W a ⊓ O r) (iSup W ⊓ O r)
        (fun a ↦ inf_le_inf_right _ (hW a)) hcov _ 0 fun a ↦ ?_
      have hle_l : W a ⊓ O r ≤ iSup W ⊓ O r := inf_le_inf_right _ (hW a)
      have hle_a : W a ⊓ O r ≤ W a := inf_le_left
      have hle_r : W a ⊓ O r ≤ O r := inf_le_right
      rw [map_sum, map_zero]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans ((sf a : genSyzSubmod O ρ (W a)).2 r)
      rw [map_mul]
      exact congr_arg₂ (· * ·)
        (ConcreteCategory.congr_hom
          (X.presheaf.map_comp (homOfLE inf_le_right).op (homOfLE hle_l).op) (ρ r i)).symm
        ((ConcreteCategory.congr_hom
          (X.presheaf.map_comp (homOfLE inf_le_left).op (homOfLE hle_l).op) (s i)).symm.trans
          ((ConcreteCategory.congr_hom
            (X.presheaf.map_comp (homOfLE (hW a)).op (homOfLE hle_a).op) (s i)).trans
            (congr_arg (X.presheaf.map (homOfLE hle_a).op) (hs i a))))
    refine ⟨(⟨s, hsyz⟩ : genSyzSubmod O ρ (iSup W)),
      fun a ↦ Subtype.ext (funext fun i ↦ hs i a),
      fun s' hs' ↦ Subtype.ext (funext fun i ↦
        ring_section_ext W (iSup W) hW rfl
          ((s' : genSyzSubmod O ρ (iSup W)).1 i) (s i)
          fun a ↦ (congr_fun (congr_arg Subtype.val (hs' a)) i).trans (hs i a).symm)⟩

/-- On any chart `O r₀` where `ρ r₀ i₀ = 1`, `genSyzSheaf O ρ` is free of rank `n - 1`. -/
noncomputable def genSyzFreeCoord {X : Scheme.{u}} {n : ℕ} (U₀ : X.Opens)
    (ρ₀ : Fin n → Γ(X, U₀)) (i₀ : Fin n) {V : U₀.toScheme.Opens}
    (a : ULift.{u} {j : Fin n // j ≠ i₀} → Γ(U₀.toScheme, V)) (i : Fin n) :
    Γ(X, U₀.ι ''ᵁ V) :=
  have hWU : U₀.ι ''ᵁ V ≤ U₀ :=
    (Set.image_subset_range _ _).trans (le_of_eq (congr_arg SetLike.coe U₀.opensRange_ι))
  if hi : i = i₀ then
    -(∑ j : {j : Fin n // j ≠ i₀},
      X.presheaf.map (homOfLE hWU).op (ρ₀ j.1) * (U₀.ι.appIso V).inv (a ⟨j⟩))
  else
    (U₀.ι.appIso V).inv (a ⟨⟨i, hi⟩⟩)

noncomputable def genSyzRestrictFreeIso {X : Scheme.{u}} {ι : Type*} {n : ℕ} (O : ι → X.Opens)
    (ρ : ∀ r : ι, Fin n → Γ(X, O r))
    (htrans : ∀ r r' : ι, ∃ t : Γ(X, O r ⊓ O r'), ∀ i : Fin n,
      X.presheaf.map (homOfLE (inf_le_right : O r ⊓ O r' ≤ O r')).op (ρ r' i) =
        t * X.presheaf.map (homOfLE inf_le_left).op (ρ r i))
    (r₀ : ι) (i₀ : Fin n) (hself : ρ r₀ i₀ = 1) :
    SheafOfModules.free (R := (O r₀).toScheme.ringCatSheaf)
      (ULift.{u} {j : Fin n // j ≠ i₀}) ≅
      (genSyzSheaf O ρ).restrict (O r₀).ι := by
  set U₀ : X.Opens := O r₀
  let F := ULift.{u} {j : Fin n // j ≠ i₀}
  have hWU : ∀ V : U₀.toScheme.Opens, U₀.ι ''ᵁ V ≤ O r₀ := fun V ↦
    (Set.image_subset_range _ _).trans (le_of_eq (congr_arg SetLike.coe U₀.opensRange_ι))
  have hisSyz : ∀ (V : U₀.toScheme.Opens) (a : F → Γ(U₀.toScheme, V)),
      genIsSyz O ρ (U₀.ι ''ᵁ V) (genSyzFreeCoord U₀ (ρ r₀) i₀ a) := fun V a ↦ by
    refine (genIsSyz_of_le O ρ htrans (hWU V) _).mpr ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hself, map_one, one_mul]
    have hi0 : genSyzFreeCoord U₀ (ρ r₀) i₀ a i₀ =
        -(∑ j : {j : Fin n // j ≠ i₀},
          X.presheaf.map (homOfLE (hWU V)).op (ρ r₀ j.1) * (U₀.ι.appIso V).inv (a ⟨j⟩)) :=
      dif_pos rfl
    have hrest : ∑ i ∈ Finset.univ.erase i₀,
        X.presheaf.map (homOfLE (hWU V)).op (ρ r₀ i) * genSyzFreeCoord U₀ (ρ r₀) i₀ a i =
        ∑ j : {j : Fin n // j ≠ i₀},
          X.presheaf.map (homOfLE (hWU V)).op (ρ r₀ j.1) * (U₀.ι.appIso V).inv (a ⟨j⟩) :=
      (Finset.sum_subtype (Finset.univ.erase i₀)
        (fun j ↦ Finset.mem_erase.trans (and_iff_left (Finset.mem_univ j))) _).trans
        (Finset.sum_congr rfl fun j _ ↦ congr_arg _ (dif_neg j.2))
    rw [hi0, hrest, neg_add_cancel]
  let fwd : piModule U₀.toScheme F ⟶ (genSyzSheaf O ρ).restrict U₀.ι :=
    { val :=
        { app := fun V ↦ ModuleCat.ofHom
            (X := (piModule U₀.toScheme F).val.obj V)
            (Y := ((genSyzSheaf O ρ).restrict U₀.ι).val.obj V)
            { toFun := fun a ↦
                (⟨genSyzFreeCoord U₀ (ρ r₀) i₀ a, hisSyz (unop V) a⟩ :
                  genSyzSubmod O ρ (U₀.ι ''ᵁ unop V))
              map_add' := fun a b ↦ Subtype.ext (funext fun i ↦ by
                have hadd : ∀ j : F, (U₀.ι.appIso (unop V)).inv ((a + b) j) =
                    (U₀.ι.appIso (unop V)).inv (a j) + (U₀.ι.appIso (unop V)).inv (b j) :=
                  fun j ↦ map_add ((U₀.ι.appIso (unop V)).inv).hom (a j) (b j)
                change genSyzFreeCoord U₀ (ρ r₀) i₀ (a + b) i =
                  genSyzFreeCoord U₀ (ρ r₀) i₀ a i + genSyzFreeCoord U₀ (ρ r₀) i₀ b i
                dsimp only [genSyzFreeCoord]
                split_ifs with hi
                · rw [← neg_add, ← Finset.sum_add_distrib]
                  exact congr_arg Neg.neg (Finset.sum_congr rfl fun j _ ↦ by
                    rw [hadd ⟨j⟩, mul_add])
                · exact hadd ⟨⟨i, hi⟩⟩)
              map_smul' := fun c a ↦ Subtype.ext (funext fun i ↦ by
                have hmul : ∀ j : F, (U₀.ι.appIso (unop V)).inv ((c • a) j) =
                    (U₀.ι.appIso (unop V)).inv c * (U₀.ι.appIso (unop V)).inv (a j) :=
                  fun j ↦ map_mul ((U₀.ι.appIso (unop V)).inv).hom c (a j)
                change genSyzFreeCoord U₀ (ρ r₀) i₀ (c • a) i =
                  (U₀.ι.appIso (unop V)).inv c * genSyzFreeCoord U₀ (ρ r₀) i₀ a i
                dsimp only [genSyzFreeCoord]
                split_ifs with hi
                · rw [mul_neg, Finset.mul_sum]
                  exact congr_arg Neg.neg (Finset.sum_congr rfl fun j _ ↦ by
                    rw [hmul ⟨j⟩]; ring)
                · exact hmul ⟨⟨i, hi⟩⟩) }
          naturality := fun {V₁ V₂} g ↦
            ModuleCat.hom_ext (LinearMap.ext fun f ↦ Subtype.ext (funext fun i ↦ by
              have hle : U₀.ι ''ᵁ unop V₂ ≤ U₀.ι ''ᵁ unop V₁ := Set.image_mono (leOfHom g.unop)
              have hnat : ∀ x : Γ(U₀.toScheme, unop V₁),
                  (U₀.ι.appIso (unop V₂)).inv (U₀.toScheme.presheaf.map g x) =
                    X.presheaf.map (homOfLE hle).op ((U₀.ι.appIso (unop V₁)).inv x) :=
                ConcreteCategory.congr_hom (Scheme.Hom.appIso_inv_naturality U₀.ι g)
              change genSyzFreeCoord U₀ (ρ r₀) i₀ (fun j ↦ U₀.toScheme.presheaf.map g (f j)) i =
                X.presheaf.map (homOfLE hle).op (genSyzFreeCoord U₀ (ρ r₀) i₀ f i)
              dsimp only [genSyzFreeCoord]
              split_ifs with hi
              · rw [map_neg, map_sum]
                refine congr_arg Neg.neg (Finset.sum_congr rfl fun j _ ↦ ?_)
                rw [map_mul, hnat (f ⟨j⟩)]
                exact congr_arg₂ (· * ·) (ConcreteCategory.congr_hom
                  (X.presheaf.map_comp _ _) (ρ r₀ j.1)) rfl
              · exact hnat (f ⟨⟨i, hi⟩⟩))) } }
  let bwd : (genSyzSheaf O ρ).restrict U₀.ι ⟶ piModule U₀.toScheme F :=
    { val :=
        { app := fun V ↦ ModuleCat.ofHom
            (X := ((genSyzSheaf O ρ).restrict U₀.ι).val.obj V)
            (Y := (piModule U₀.toScheme F).val.obj V)
            { toFun := fun a j ↦
                (U₀.ι.appIso (unop V)).hom ((a : genSyzSubmod O ρ (U₀.ι ''ᵁ unop V)).1 j.down.1)
              map_add' := fun a b ↦ funext fun j ↦ map_add _ _ _
              map_smul' := fun c a ↦ funext fun j ↦ by
                let cv : Γ(U₀.toScheme, unop V) := c
                let av : Γ(X, U₀.ι ''ᵁ unop V) :=
                  (a : genSyzSubmod O ρ (U₀.ι ''ᵁ unop V)).1 j.down.1
                change (U₀.ι.appIso (unop V)).hom ((U₀.ι.appIso (unop V)).inv cv * av) =
                  cv * (U₀.ι.appIso (unop V)).hom av
                rw [map_mul]
                exact congr_arg (· * _)
                  (ConcreteCategory.congr_hom (U₀.ι.appIso (unop V)).inv_hom_id cv) }
          naturality := fun {V₁ _} g ↦
            ModuleCat.hom_ext (LinearMap.ext fun s ↦ funext fun j ↦
              ConcreteCategory.congr_hom (Scheme.Hom.appIso_hom_naturality U₀.ι g)
                ((s : genSyzSubmod O ρ (U₀.ι ''ᵁ unop V₁)).1 j.down.1)) } }
  refine freeIsoPiModule U₀.toScheme F ≪≫ ⟨fwd, bwd, ?_, ?_⟩
  · refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V ↦
      ModuleCat.hom_ext (LinearMap.ext fun f ↦ funext fun j ↦ ?_))
    change (U₀.ι.appIso (unop V)).hom (genSyzFreeCoord U₀ (ρ r₀) i₀ f j.down.1) = f j
    dsimp only [genSyzFreeCoord]
    rw [dif_neg j.down.2]
    exact ConcreteCategory.congr_hom (U₀.ι.appIso (unop V)).inv_hom_id (f j)
  · refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V ↦
      ModuleCat.hom_ext (LinearMap.ext fun s ↦ Subtype.ext (funext fun i ↦ ?_)))
    let sv : genSyzSubmod O ρ (U₀.ι ''ᵁ unop V) := s
    have hinv : ∀ x : Γ(X, U₀.ι ''ᵁ unop V),
        (U₀.ι.appIso (unop V)).inv ((U₀.ι.appIso (unop V)).hom x) = x :=
      ConcreteCategory.congr_hom (U₀.ι.appIso (unop V)).hom_inv_id
    change genSyzFreeCoord U₀ (ρ r₀) i₀
      (fun j ↦ (U₀.ι.appIso (unop V)).hom (sv.1 j.down.1)) i = sv.1 i
    dsimp only [genSyzFreeCoord]
    split_ifs with hi
    · subst hi
      let svf : Fin n → Γ(X, U₀.ι ''ᵁ unop V) := sv.1
      have hsyz0 := (genIsSyz_of_le O ρ htrans (hWU (unop V)) svf).mp sv.2
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        hself, map_one, one_mul] at hsyz0
      have hsum : ∑ j : {j : Fin n // j ≠ i},
          X.presheaf.map (homOfLE (hWU (unop V))).op (ρ r₀ j.1) *
            (U₀.ι.appIso (unop V)).inv ((U₀.ι.appIso (unop V)).hom (svf j.1)) =
          ∑ l ∈ Finset.univ.erase i,
            X.presheaf.map (homOfLE (hWU (unop V))).op (ρ r₀ l) * svf l :=
        (Finset.sum_congr rfl fun j _ ↦ congr_arg _ (hinv (svf j.1))).trans
          (Finset.sum_subtype (Finset.univ.erase i)
            (fun l ↦ Finset.mem_erase.trans (and_iff_left (Finset.mem_univ l)))
            (fun l ↦ X.presheaf.map (homOfLE (hWU (unop V))).op (ρ r₀ l) * svf l)).symm
      rw [hsum, ← eq_neg_of_add_eq_zero_left hsyz0]
    · exact hinv (sv.1 i)

/-- A morphism of `𝒪_{Spec R}`-modules bijective on all basic opens is an isomorphism. -/
noncomputable def specModuleIsoOfBasicBijective {R : CommRingCat.{u}}
    {A B : (Spec R).Modules} (φ : A ⟶ B)
    (hbij : ∀ s : R, Function.Bijective (φ.app (PrimeSpectrum.basicOpen s))) : A ≅ B := by
  have hbij_all : ∀ U : (Spec R).Opens, Function.Bijective (φ.app U) := by
    intro U
    refine ⟨fun a b hab ↦ ?_, fun y ↦ ?_⟩
    · refine module_section_ext A
        (fun t : {t : R // PrimeSpectrum.basicOpen t ≤ U} ↦ PrimeSpectrum.basicOpen t.1)
        U (fun t ↦ t.2) (spec_basicOpen_cover U) a b fun t ↦ (hbij t.1).1 ?_
      have h1 := ConcreteCategory.congr_hom (φ.val.naturality (homOfLE t.2).op) a
      have h2 := ConcreteCategory.congr_hom (φ.val.naturality (homOfLE t.2).op) b
      exact h1.trans ((congr_arg (B.presheaf.map (homOfLE t.2).op) hab).trans h2.symm)
    · choose sf hsf using fun t : {t : R // PrimeSpectrum.basicOpen t ≤ U} ↦
        (hbij t.1).2 (B.presheaf.map (homOfLE t.2).op y)
      have hcompat : ∀ t₁ t₂ : {t : R // PrimeSpectrum.basicOpen t ≤ U},
          A.presheaf.map (homOfLE (inf_le_left :
            PrimeSpectrum.basicOpen t₁.1 ⊓ PrimeSpectrum.basicOpen t₂.1 ≤ _)).op (sf t₁) =
          A.presheaf.map (homOfLE inf_le_right).op (sf t₂) := by
        intro t₁ t₂
        let tm : R := t₁.1 * t₂.1
        have hmul : PrimeSpectrum.basicOpen tm =
            PrimeSpectrum.basicOpen t₁.1 ⊓ PrimeSpectrum.basicOpen t₂.1 :=
          PrimeSpectrum.basicOpen_mul t₁.1 t₂.1
        have hl : PrimeSpectrum.basicOpen tm ≤ PrimeSpectrum.basicOpen t₁.1 :=
          hmul.le.trans inf_le_left
        have hr : PrimeSpectrum.basicOpen tm ≤ PrimeSpectrum.basicOpen t₂.1 :=
          hmul.le.trans inf_le_right
        have heq : A.presheaf.map (homOfLE hl).op (sf t₁) =
            A.presheaf.map (homOfLE hr).op (sf t₂) := (hbij tm).1 (by
          have h1 := ConcreteCategory.congr_hom (φ.val.naturality (homOfLE hl).op) (sf t₁)
          have h2 := ConcreteCategory.congr_hom (φ.val.naturality (homOfLE hr).op) (sf t₂)
          refine h1.trans (Eq.trans ?_ h2.symm)
          change B.val.map (homOfLE hl).op (φ.app _ (sf t₁)) =
            B.val.map (homOfLE hr).op (φ.app _ (sf t₂))
          rw [hsf t₁, hsf t₂]
          exact (ConcreteCategory.congr_hom
            (B.presheaf.map_comp (homOfLE t₁.2).op (homOfLE hl).op) y).symm.trans
            (ConcreteCategory.congr_hom
              (B.presheaf.map_comp (homOfLE t₂.2).op (homOfLE hr).op) y))
        exact ((ConcreteCategory.congr_hom
          (A.presheaf.map_comp (homOfLE hl).op (eqToHom hmul.symm).op) (sf t₁)).trans
          (congr_arg (A.presheaf.map (eqToHom hmul.symm).op) heq)).trans
          (ConcreteCategory.congr_hom
            (A.presheaf.map_comp (homOfLE hr).op (eqToHom hmul.symm).op) (sf t₂)).symm
      obtain ⟨x, hx⟩ := module_section_glue A
        (fun t : {t : R // PrimeSpectrum.basicOpen t ≤ U} ↦ PrimeSpectrum.basicOpen t.1)
        U (fun t ↦ t.2) (spec_basicOpen_cover U) sf hcompat
      refine ⟨x, module_section_ext B
        (fun t : {t : R // PrimeSpectrum.basicOpen t ≤ U} ↦ PrimeSpectrum.basicOpen t.1)
        U (fun t ↦ t.2) (spec_basicOpen_cover U) (φ.app U x) y fun t ↦ ?_⟩
      exact (ConcreteCategory.congr_hom (φ.val.naturality (homOfLE t.2).op) x).symm.trans
        ((congr_arg (φ.app (PrimeSpectrum.basicOpen t.1)) (hx t)).trans (hsf t))
  haveI : ∀ U : (Spec R).Opensᵒᵖ, IsIso (φ.val.app U) := fun U ↦
    (ConcreteCategory.isIso_iff_bijective (φ.val.app U)).mpr (hbij_all (unop U))
  exact ⟨φ,
    { val :=
        { app := fun U ↦ inv (φ.val.app U)
          naturality := fun g ↦ by
            rw [IsIso.eq_inv_comp, ← Category.assoc, ← φ.val.naturality g, Category.assoc,
              ← CategoryTheory.Functor.map_comp, IsIso.hom_inv_id,
              CategoryTheory.Functor.map_id, Category.comp_id] } },
    SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U ↦ IsIso.hom_inv_id (φ.val.app U)),
    SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U ↦ IsIso.inv_hom_id (φ.val.app U))⟩

/-- On an affine chart `j : Spec k[Y_0,...,Y_{n-1}] ⟶ X` with `j^*(ρ r₁ i) = Y_i`,
`(genSyzSheaf O ρ).restrict j ≅ tilde (syzSubmod k n)`. -/
noncomputable def genSyzRestrictSpecIso (k : Type u) [Field k] (n : ℕ)
    {X : Scheme.{u}} {ι : Type*} (O : ι → X.Opens) (ρ : ∀ r : ι, Fin n → Γ(X, O r))
    (htrans : ∀ r r' : ι, ∃ t : Γ(X, O r ⊓ O r'), ∀ i : Fin n,
      X.presheaf.map (homOfLE (inf_le_right : O r ⊓ O r' ≤ O r')).op (ρ r' i) =
        t * X.presheaf.map (homOfLE inf_le_left).op (ρ r i))
    (r₁ : ι) (j : Spec (CommRingCat.of (MvPolynomial (Fin n) k)) ⟶ X) [IsOpenImmersion j]
    (hj_range : j.opensRange = O r₁)
    (hj_ratio : ∀ (V : (Spec (CommRingCat.of (MvPolynomial (Fin n) k))).Opens) (i : Fin n),
      (j.appIso V).hom
        (X.presheaf.map (homOfLE ((Set.image_subset_range _ _).trans
          (le_of_eq (congr_arg SetLike.coe hj_range)))).op (ρ r₁ i)) =
        specToOpen (CommRingCat.of (MvPolynomial (Fin n) k)) V (MvPolynomial.X i)) :
    tilde (ModuleCat.of (CommRingCat.of (MvPolynomial (Fin n) k)) (syzSubmod k n)) ≅
      (genSyzSheaf O ρ).restrict j := by
  let R : CommRingCat.{u} := CommRingCat.of (MvPolynomial (Fin n) k)
  let M : ModuleCat.{u} R := ModuleCat.of R (syzSubmod k n)
  let E' : (Spec R).Modules := (genSyzSheaf O ρ).restrict j
  have hV_le : ∀ V : (Spec R).Opens, j ''ᵁ V ≤ O r₁ := fun V ↦
    (Set.image_subset_range _ _).trans (le_of_eq (congr_arg SetLike.coe hj_range))
  let topMod : ModuleCat.{u} R := moduleSpecΓFunctor.obj E'
  let topHom : M ⟶ topMod := @ModuleCat.ofHom R _ M topMod _ _ _ _
    { toFun := fun f ↦
        (⟨fun i ↦ (j.appIso ⊤).inv (specToOpen R ⊤ (f.1 i)),
          (genIsSyz_of_le O ρ htrans (hV_le ⊤) _).mpr (by
            apply (j.appIso ⊤).commRingCatIsoToRingEquiv.injective
            change (j.appIso ⊤).hom _ = (j.appIso ⊤).hom 0
            rw [map_sum, map_zero]
            have hs0 : ∑ i : Fin n,
                (j.appIso ⊤).hom (X.presheaf.map (homOfLE (hV_le ⊤)).op (ρ r₁ i) *
                  (j.appIso ⊤).inv (specToOpen R ⊤ (f.1 i))) =
                specToOpen R ⊤ (∑ i : Fin n, MvPolynomial.X i * f.1 i) := by
              rw [map_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [map_mul, map_mul]
              exact congr_arg₂ (· * ·) (hj_ratio ⊤ i)
                (ConcreteCategory.congr_hom (j.appIso ⊤).inv_hom_id _)
            rw [hs0, f.2, map_zero])⟩ : genSyzSubmod O ρ (j ''ᵁ ⊤))
      map_add' := fun a b ↦ Subtype.ext (funext fun i ↦ by
        change (j.appIso ⊤).inv (specToOpen R ⊤ (a.1 i + b.1 i)) =
          (j.appIso ⊤).inv (specToOpen R ⊤ (a.1 i)) +
            (j.appIso ⊤).inv (specToOpen R ⊤ (b.1 i))
        rw [map_add, map_add])
      map_smul' := fun c a ↦ Subtype.ext (funext fun i ↦ by
        change (j.appIso ⊤).inv (specToOpen R ⊤ (c * a.1 i)) =
          (j.appIso ⊤).inv (specToOpen R ⊤ c) *
            (j.appIso ⊤).inv (specToOpen R ⊤ (a.1 i))
        rw [map_mul, map_mul]) }
  have hex_φ : ∃ φ : tilde M ⟶ E',
      tilde.adjunction.unit.app M ≫ moduleSpecΓFunctor.map φ = topHom :=
    ⟨(tilde.adjunction.homEquiv M E').symm topHom,
      (tilde.adjunction.homEquiv_unit M E' _).symm.trans
        ((tilde.adjunction.homEquiv M E').apply_symm_apply topHom)⟩
  let φ : tilde M ⟶ E' := hex_φ.choose
  have hunit : tilde.adjunction.unit.app M ≫ moduleSpecΓFunctor.map φ = topHom :=
    hex_φ.choose_spec
  have hφ_toOpen : ∀ (V : (Spec R).Opens) (f : syzSubmod k n) (i : Fin n),
      (j.appIso V).hom ((φ.app V ((tilde.toOpen M V) f) : genSyzSubmod O ρ _).1 i) =
        specToOpen R V (f.1 i) := by
    intro V f i
    have hle : V ≤ (⊤ : (Spec R).Opens) := le_top
    have hnat := ConcreteCategory.congr_hom (φ.val.naturality (homOfLE hle).op)
      ((tilde.toOpen M ⊤) f)
    let ztop : genSyzSubmod O ρ (j ''ᵁ ⊤) := φ.val.app (op ⊤) ((tilde.toOpen M ⊤) f)
    let zti : Γ(X, j ''ᵁ ⊤) := ztop.1 i
    have hres_i : (j.appIso V).hom
        ((φ.app V ((tilde.toOpen M V) f) : genSyzSubmod O ρ (j ''ᵁ V)).1 i) =
        (j.appIso V).hom (X.presheaf.map (homOfLE (Set.image_mono hle)).op zti) :=
      congr_arg (j.appIso V).hom (congr_fun (congr_arg Subtype.val hnat) i)
    have htop_i : (j.appIso ⊤).hom zti = specToOpen R ⊤ (f.1 i) := by
      have huf := ConcreteCategory.congr_hom hunit f
      have happ0 : zti = (j.appIso ⊤).inv (specToOpen R ⊤ (f.1 i)) :=
        congr_fun (congr_arg Subtype.val huf) i
      exact (congr_arg (j.appIso ⊤).hom happ0).trans
        (ConcreteCategory.congr_hom (j.appIso ⊤).inv_hom_id (specToOpen R ⊤ (f.1 i)))
    have hnat_j : (j.appIso V).hom (X.presheaf.map (homOfLE (Set.image_mono hle)).op zti) =
        (Spec R).presheaf.map (homOfLE hle).op ((j.appIso ⊤).hom zti) :=
      ConcreteCategory.congr_hom (Scheme.Hom.appIso_hom_naturality j (homOfLE hle).op) zti
    exact hres_i.trans (hnat_j.trans
      ((congr_arg ((Spec R).presheaf.map (homOfLE hle).op) htop_i).trans
        (specToOpen_res hle (f.1 i))))
  refine specModuleIsoOfBasicBijective φ fun s ↦ ?_
  have := syzToLoc_isLocalized k n s
  let Us := PrimeSpectrum.basicOpen s
  let eM : syzLocSubmod k n s ≃ₗ[R] tildeSecR M Us :=
    tildeBasicEquiv M s (syzToLoc k n s) (syzToLoc_isLocalized k n s)
  let eR := specBasicRingEquiv R s
  let toLoc : Γ(E', Us) → syzLocSubmod k n s := fun y ↦
    ⟨fun i ↦ eR.symm ((j.appIso Us).hom ((y : genSyzSubmod O ρ _).1 i)), by
      apply eR.injective
      rw [map_sum, map_zero]
      let yvf : Fin n → Γ(X, j ''ᵁ Us) := (y : genSyzSubmod O ρ (j ''ᵁ Us)).1
      have hsum : ∑ i : Fin n,
          eR (algebraMap (MvPolynomial (Fin n) k) (Localization.Away s) (MvPolynomial.X i) *
            eR.symm ((j.appIso Us).hom (yvf i))) =
          (j.appIso Us).hom (∑ i : Fin n,
            X.presheaf.map (homOfLE (hV_le Us)).op (ρ r₁ i) * yvf i) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, map_mul]
        exact congr_arg₂ (· * ·)
          ((specBasicRingEquiv_algebraMap R s (MvPolynomial.X i : R)).trans (hj_ratio Us i).symm)
          (eR.apply_symm_apply ((j.appIso Us).hom (yvf i)))
      exact hsum.trans (by
        rw [(genIsSyz_of_le O ρ htrans (hV_le Us) yvf).mp (y : genSyzSubmod O ρ (j ''ᵁ Us)).2]
        exact map_zero _)⟩
  have hcomp_id : ∀ x : syzLocSubmod k n s, toLoc (φ.app Us (eM x)) = x := by
    intro x
    obtain ⟨⟨f, d⟩, hfx0⟩ := IsLocalizedModule.surj (Submonoid.powers s) (syzToLoc k n s) x
    have hfx : d.1 • x = syzToLoc k n s f := hfx0
    have hud : IsUnit (algebraMap (MvPolynomial (Fin n) k) (Localization.Away s) d.1) :=
      IsLocalization.map_units _ d
    ext i
    apply hud.mul_left_cancel
    have hrhs : algebraMap (MvPolynomial (Fin n) k) (Localization.Away s) d.1 * x.1 i =
        algebraMap (MvPolynomial (Fin n) k) (Localization.Away s) (f.1 i) := by
      have h0 : (d.1 • x).1 i = (syzToLoc k n s f).1 i :=
        congr_fun (congr_arg Subtype.val hfx) i
      exact (Algebra.smul_def d.1 (x.1 i)).symm.trans h0
    rw [hrhs]
    dsimp only [toLoc]
    apply eR.injective
    rw [map_mul]
    have hlhs : eR (algebraMap (MvPolynomial (Fin n) k) (Localization.Away s) d.1) *
        eR (eR.symm ((j.appIso Us).hom ((φ.app Us (eM x) : genSyzSubmod O ρ _).1 i))) =
        specToOpen R Us d.1 *
          (j.appIso Us).hom ((φ.app Us (eM x) : genSyzSubmod O ρ _).1 i) :=
      congr_arg₂ (· * ·) (specBasicRingEquiv_algebraMap R s (d.1 : R)) (eR.apply_symm_apply _)
    rw [hlhs, specBasicRingEquiv_algebraMap R s (f.1 i : R)]
    have hsm : specToOpen R Us d.1 *
        (j.appIso Us).hom ((φ.app Us (eM x) : genSyzSubmod O ρ _).1 i) =
        (j.appIso Us).hom ((φ.app Us (eM (d.1 • x)) : genSyzSubmod O ρ _).1 i) := by
      let ex : (tilde M).val.obj (op Us) := eM x
      let cr : (Spec R).ringCatSheaf.obj.obj (op Us) := specToOpen R Us d.1
      have h1 : (eM (d.1 • x) : (tilde M).val.obj (op Us)) = cr • ex := eM.map_smul d.1 x
      have h2 : φ.val.app (op Us) (cr • ex) = cr • φ.val.app (op Us) ex :=
        (φ.val.app (op Us)).hom.map_smul cr ex
      have h12 : φ.app Us (eM (d.1 • x)) = cr • φ.val.app (op Us) ex :=
        (congr_arg (φ.val.app (op Us)) h1).trans h2
      rw [h12]
      let φi : Γ(X, j ''ᵁ Us) := (φ.app Us (eM x) : genSyzSubmod O ρ (j ''ᵁ Us)).1 i
      change _ = (j.appIso Us).hom ((j.appIso Us).inv (specToOpen R Us d.1) * φi)
      rw [map_mul]
      exact congr_arg (· * _)
        (ConcreteCategory.congr_hom (j.appIso Us).inv_hom_id (specToOpen R Us d.1)).symm
    rw [hsm, hfx, tildeBasicEquiv_apply M s (syzToLoc k n s) (syzToLoc_isLocalized k n s) f,
      hφ_toOpen Us f i]
  have htoLoc_inj : Function.Injective toLoc := fun y₁ y₂ h ↦
    Subtype.ext (funext fun i ↦
      (j.appIso Us).commRingCatIsoToRingEquiv.injective
        (eR.symm.injective (congr_fun (congr_arg Subtype.val h) i)))
  exact ⟨fun a b hab ↦ eM.symm.injective (by
      have ha : eM (eM.symm a) = a := eM.apply_symm_apply a
      have hb : eM (eM.symm b) = b := eM.apply_symm_apply b
      rw [← hcomp_id (eM.symm a), ← hcomp_id (eM.symm b), ha, hb, hab]),
    fun y ↦ ⟨eM (toLoc y), htoLoc_inj (hcomp_id (toLoc y))⟩⟩

/-- The reflexive syzygy sheaf `E = ker(𝒪_{ℙ^n}^n → 𝒪_{ℙ^n}(1))` on `ℙ^n_k`. -/
noncomputable def syzSheaf (k : Type u) [Field k] (n : ℕ) : (projSpace k n).Modules :=
  genSyzSheaf (stdOpen k n) (ratioSec k n)

/-- On `D_+(X_{i₀.castSucc})`, `syzSheaf k n` is free of finite rank `n - 1`. -/
noncomputable def syzSheafRestrictCastSuccIso (k : Type u) [Field k] (n : ℕ) (i₀ : Fin n) :
    SheafOfModules.free (R := (stdOpen k n i₀.castSucc).toScheme.ringCatSheaf)
      (ULift.{u} {j : Fin n // j ≠ i₀}) ≅
      (syzSheaf k n).restrict (stdOpen k n i₀.castSucc).ι :=
  genSyzRestrictFreeIso (stdOpen k n) (ratioSec k n) (ratioSec_transition k n)
    i₀.castSucc i₀ (ratioSec_self k n i₀)

/-- Standard open-immersion chart `Spec k[Y_0, ..., Y_{n-1}] ⟶ ℙ^n_k` onto `D_+(X_n)`. -/
noncomputable def lastChartIso (k : Type u) [Field k] (n : ℕ) :
    (stdOpen k n (Fin.last n)).toScheme ≅
      Spec (CommRingCat.of (MvPolynomial (Fin n) k)) :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
  Proj.basicOpenIsoSpec (polyGraded k n) (MvPolynomial.X (Fin.last n))
    (MvPolynomial.isHomogeneous_X k (Fin.last n)) Nat.one_pos ≪≫
    Scheme.Spec.mapIso (awayEquivMvPoly k n (Fin.last n)).symm.toCommRingCatIso.op

noncomputable def lastChartι (k : Type u) [Field k] (n : ℕ) :
    Spec (CommRingCat.of (MvPolynomial (Fin n) k)) ⟶ projSpace k n :=
  (lastChartIso k n).inv ≫ (stdOpen k n (Fin.last n)).ι

lemma lastChartι_isOpenImmersion (k : Type u) [Field k] (n : ℕ) :
    IsOpenImmersion (lastChartι k n) := by
  dsimp only [lastChartι]; infer_instance

lemma lastChartι_opensRange (k : Type u) [Field k] (n : ℕ) :
    (@Scheme.Hom.opensRange _ _ (lastChartι k n) (lastChartι_isOpenImmersion k n)) =
      stdOpen k n (Fin.last n) := by
  have := lastChartι_isOpenImmersion k n
  exact (Scheme.Hom.opensRange_comp_of_isIso _ _).trans (stdOpen k n (Fin.last n)).opensRange_ι

lemma spec_map_app_top_eq {A B : CommRingCat.{u}} (ψ : A ⟶ B) (x : A) {y : B}
    (hxy : ψ x = y) :
    (Spec.map ψ).app ⊤ ((Scheme.ΓSpecIso A).inv x) = (Scheme.ΓSpecIso B).inv y :=
  (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality ψ) x).symm.trans
    (congr_arg (Scheme.ΓSpecIso B).inv hxy)

lemma lastChartι_appIso_ratio (k : Type u) [Field k] (n : ℕ)
    (V : (Spec (CommRingCat.of (MvPolynomial (Fin n) k))).Opens) (i : Fin n) :
    letI := lastChartι_isOpenImmersion k n
    have hV : lastChartι k n ''ᵁ V ≤ stdOpen k n (Fin.last n) :=
      (Set.image_subset_range _ _).trans (le_of_eq (congr_arg SetLike.coe
        (lastChartι_opensRange k n)))
    ((lastChartι k n).appIso V).hom
      ((projSpace k n).presheaf.map (homOfLE hV).op (ratioSec k n (Fin.last n) i)) =
      specToOpen (CommRingCat.of (MvPolynomial (Fin n) k)) V (MvPolynomial.X i) := by
  let := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
  let := lastChartι_isOpenImmersion k n
  let R : CommRingCat.{u} := CommRingCat.of (MvPolynomial (Fin n) k)
  intro hV
  have htop : lastChartι k n ''ᵁ (⊤ : (Spec R).Opens) ≤ stdOpen k n (Fin.last n) :=
    (Set.image_subset_range _ _).trans (le_of_eq (congr_arg SetLike.coe
      (lastChartι_opensRange k n)))
  suffices hT : ((lastChartι k n).appIso ⊤).hom
      ((projSpace k n).presheaf.map (homOfLE htop).op (ratioSec k n (Fin.last n) i)) =
      specToOpen R ⊤ (MvPolynomial.X i) by
    have hnat := (ConcreteCategory.congr_hom
      (Scheme.Hom.appIso_hom_naturality (lastChartι k n)
        (homOfLE (le_top : V ≤ ⊤)).op)
      ((projSpace k n).presheaf.map (homOfLE htop).op (ratioSec k n (Fin.last n) i))).symm
    have hcomp : (projSpace k n).presheaf.map
        (homOfLE (Set.image_mono (le_top : V ≤ ⊤))).op
        ((projSpace k n).presheaf.map (homOfLE htop).op (ratioSec k n (Fin.last n) i)) =
        (projSpace k n).presheaf.map (homOfLE hV).op (ratioSec k n (Fin.last n) i) :=
      (ConcreteCategory.congr_hom
        ((projSpace k n).presheaf.map_comp (homOfLE htop).op
          (homOfLE (Set.image_mono (le_top : V ≤ ⊤))).op) _).symm
    have hnat' : ((lastChartι k n).appIso V).hom
        ((projSpace k n).presheaf.map (homOfLE (Set.image_mono (le_top : V ≤ ⊤))).op
          ((projSpace k n).presheaf.map (homOfLE htop).op (ratioSec k n (Fin.last n) i))) =
        (Spec R).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op
          (((lastChartι k n).appIso ⊤).hom
            ((projSpace k n).presheaf.map (homOfLE htop).op (ratioSec k n (Fin.last n) i))) :=
      hnat.symm
    exact ((congr_arg ((lastChartι k n).appIso V).hom hcomp.symm).trans
      (hnat'.trans (congr_arg ((Spec R).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op) hT))).trans
      (specToOpen_res (le_top : V ≤ ⊤) (MvPolynomial.X i))
  have hpre : lastChartι k n ⁻¹ᵁ stdOpen k n (Fin.last n) = ⊤ := by
    ext x
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    change lastChartι k n x ∈ stdOpen k n (Fin.last n)
    rw [← lastChartι_opensRange k n]
    exact ⟨x, rfl⟩
  have happ : ((lastChartι k n).appIso ⊤).hom
      ((projSpace k n).presheaf.map (homOfLE htop).op (ratioSec k n (Fin.last n) i)) =
      (Spec R).presheaf.map (eqToHom hpre.symm).op
        ((lastChartι k n).app (stdOpen k n (Fin.last n)) (ratioSec k n (Fin.last n) i)) := by
    rw [Scheme.Hom.appIso_hom']
    have hnat0 := ConcreteCategory.congr_hom
      ((lastChartι k n).naturality (homOfLE htop).op) (ratioSec k n (Fin.last n) i)
    have himg : (lastChartι k n) ⁻¹ᵁ ((lastChartι k n) ''ᵁ ⊤) = ⊤ :=
      eq_top_iff.mpr fun x _ ↦ ⟨x, trivial, rfl⟩
    refine (congr_arg ((Spec R).presheaf.map (eqToHom himg.symm).op) hnat0).trans ?_
    exact (ConcreteCategory.congr_hom ((Spec R).presheaf.map_comp
      ((Opens.map (lastChartι k n).base).map (homOfLE htop)).op (eqToHom himg.symm).op)
      ((lastChartι k n).app (stdOpen k n (Fin.last n)) (ratioSec k n (Fin.last n) i))).symm
  rw [happ]
  let g := lastChartIso k n
  let Un := stdOpen k n (Fin.last n)
  have hpre' : lastChartι k n ⁻¹ᵁ Un = g.inv ⁻¹ᵁ ⊤ := hpre
  have hcomp_app : (lastChartι k n).app Un (ratioSec k n (Fin.last n) i) =
      (Spec R).presheaf.map (eqToHom hpre').op
        (g.inv.app ⊤ (Un.topIso.inv (ratioSec k n (Fin.last n) i))) := by
    dsimp only [lastChartι]
    rw [Scheme.Hom.comp_app]
    have h1 : g.inv.app (Un.ι ⁻¹ᵁ Un) (Un.ι.app Un (ratioSec k n (Fin.last n) i)) =
        (Spec R).presheaf.map (homOfLE (by intro x _; exact trivial)).op
          (g.inv.app ⊤ (Un.topIso.inv (ratioSec k n (Fin.last n) i))) := by
      have hu : Un.ι ⁻¹ᵁ Un = ⊤ := eq_top_iff.mpr fun x _ ↦ x.2
      have htop_inv : Un.ι.app Un (ratioSec k n (Fin.last n) i) =
          Un.toScheme.presheaf.map (eqToHom hu).op
            (Un.topIso.inv (ratioSec k n (Fin.last n) i)) := by
        rw [Scheme.Opens.topIso_inv]
        exact ((ConcreteCategory.congr_hom
          (Un.toScheme.presheaf.map_comp (eqToHom hu.symm).op (eqToHom hu).op)
          (Un.ι.app Un (ratioSec k n (Fin.last n) i))).trans
          (ConcreteCategory.congr_hom (Un.toScheme.presheaf.map_id (op (Un.ι ⁻¹ᵁ Un)))
            (Un.ι.app Un (ratioSec k n (Fin.last n) i)))).symm
      exact (congr_arg (g.inv.app (Un.ι ⁻¹ᵁ Un)) htop_inv).trans
        (ConcreteCategory.congr_hom (g.inv.naturality (eqToHom hu).op)
          (Un.topIso.inv (ratioSec k n (Fin.last n) i)))
    exact h1
  rw [hcomp_app]
  have hghom : g.hom.app ⊤ ((Scheme.ΓSpecIso R).inv (MvPolynomial.X i)) =
      Un.topIso.inv (ratioSec k n (Fin.last n) i) := by
    dsimp only [g, lastChartIso, Iso.trans_hom, Scheme.Hom.comp_app,
      Proj.basicOpenIsoSpec_hom]
    have hcomp_g := ConcreteCategory.congr_hom
      (Scheme.Hom.comp_app
        (Proj.basicOpenIsoSpec (polyGraded k n) (MvPolynomial.X (Fin.last n))
          (show MvPolynomial.X (Fin.last n) ∈ polyGraded k n 1 from
            MvPolynomial.isHomogeneous_X k (Fin.last n)) Nat.one_pos).hom
        (Scheme.Spec.mapIso (awayEquivMvPoly k n (Fin.last n)).symm.toCommRingCatIso.op).hom ⊤)
      ((Scheme.ΓSpecIso R).inv (MvPolynomial.X i))
    refine hcomp_g.trans ?_
    let A : CommRingCat.{u} := CommRingCat.of
      (HomogeneousLocalization.Away (polyGraded k n) (MvPolynomial.X (Fin.last n)))
    let ψ : R ⟶ A := CommRingCat.ofHom (awayEquivMvPoly k n (Fin.last n)).symm.toRingHom
    have hsymm : (awayEquivMvPoly k n (Fin.last n)).symm (MvPolynomial.X i) =
        coordRatioAway k n (Fin.last n) i.castSucc :=
      (awayEquivMvPoly k n (Fin.last n)).symm_apply_eq.mpr (awayEquivMvPoly_last_ratio k n i).symm
    have hspec : (Spec.map ψ).app ⊤ ((Scheme.ΓSpecIso R).inv (MvPolynomial.X i)) =
        (Scheme.ΓSpecIso A).inv (coordRatioAway k n (Fin.last n) i.castSucc) :=
      spec_map_app_top_eq ψ (MvPolynomial.X i) hsymm
    let pMap := (Proj.basicOpenIsoSpec (polyGraded k n) (MvPolynomial.X (Fin.last n))
      (show MvPolynomial.X (Fin.last n) ∈ polyGraded k n 1 from
        MvPolynomial.isHomogeneous_X k (Fin.last n)) Nat.one_pos).hom
    have h1 : pMap.app ⊤ ((Scheme.ΓSpecIso A).inv (coordRatioAway k n (Fin.last n) i.castSucc)) =
        Un.topIso.inv (ratioSec k n (Fin.last n) i) := by
      have h0 := ConcreteCategory.congr_hom
        (Proj.basicOpenToSpec_app_top (polyGraded k n) (MvPolynomial.X (Fin.last n)))
        ((Scheme.ΓSpecIso A).inv (coordRatioAway k n (Fin.last n) i.castSucc))
      have hgk : (Scheme.ΓSpecIso A).hom
          ((Scheme.ΓSpecIso A).inv (coordRatioAway k n (Fin.last n) i.castSucc)) =
          coordRatioAway k n (Fin.last n) i.castSucc :=
        ConcreteCategory.congr_hom (Scheme.ΓSpecIso A).inv_hom_id _
      exact h0.trans (congr_arg Un.topIso.inv
        (congr_arg (Proj.awayToSection (polyGraded k n) (MvPolynomial.X (Fin.last n))) hgk))
    exact (congr_arg (pMap.app ⊤) hspec).trans h1
  rw [← hghom]
  have hinv_hom : g.inv.app ⊤ (g.hom.app ⊤ ((Scheme.ΓSpecIso R).inv (MvPolynomial.X i))) =
      (Scheme.ΓSpecIso R).inv (MvPolynomial.X i) := by
    exact ConcreteCategory.congr_hom (Scheme.Hom.congr_app g.inv_hom_id ⊤)
      ((Scheme.ΓSpecIso R).inv (MvPolynomial.X i))
  rw [hinv_hom]
  rfl

/-- On the last chart `D_+(X_n) ≅ Spec k[Y_0, ..., Y_{n-1}]`, `syzSheaf k n` restricts to
`tilde (syzSubmod k n)`. -/
noncomputable def syzSheafRestrictLastIso (k : Type u) [Field k] (n : ℕ) :
    letI := lastChartι_isOpenImmersion k n
    let R : CommRingCat.{u} := CommRingCat.of (MvPolynomial (Fin n) k)
    tilde (ModuleCat.of R (syzSubmod k n)) ≅
      (syzSheaf k n).restrict (lastChartι k n) :=
  letI := lastChartι_isOpenImmersion k n
  genSyzRestrictSpecIso k n (stdOpen k n) (ratioSec k n) (ratioSec_transition k n)
    (Fin.last n) (lastChartι k n) (lastChartι_opensRange k n) (lastChartι_appIso_ratio k n)

/-- `syzSheaf k n` is of finite presentation on `ℙ^n_k`. -/
lemma syzSheaf_isFinitePresentation (k : Type u) [Field k] (n : ℕ) :
    SheafOfModules.IsFinitePresentation.{u, u, u} (syzSheaf k n) := by
  let X := projSpace k n
  let E := syzSheaf k n
  let R : CommRingCat.{u} := CommRingCat.of (MvPolynomial (Fin n) k)
  let M : ModuleCat.{u} R := ModuleCat.of R (syzSubmod k n)
  let genSet : Set (syzSubmod k n) := Set.range (koszulGen k n)
  let relMap : (genSet →₀ MvPolynomial (Fin n) k) →ₗ[MvPolynomial (Fin n) k] syzSubmod k n :=
    Finsupp.linearCombination (MvPolynomial (Fin n) k) (Subtype.val : genSet → syzSubmod k n)
  have hrel_fg : (LinearMap.ker relMap).FG := IsNoetherian.noetherian _
  let relSet : Set (genSet →₀ MvPolynomial (Fin n) k) := (hrel_fg.choose : Set _)
  have : Finite genSet := Set.finite_range _
  have : Finite relSet := Finset.finite_toSet _
  let presTilde : (tilde M).Presentation :=
    presentationTilde M genSet (span_koszulGen k n) relSet hrel_fg.choose_spec
  have hpres_open : ∀ r : Fin (n + 1),
      ∃ p : (E.over (stdOpen k n r)).Presentation, p.IsFinite := by
    intro r
    let Ur := stdOpen k n r
    let eqv := Scheme.Modules.overEquiv Ur
    have hpc : PreservesColimitsOfSize.{u, u} eqv.inverse :=
      eqv.symm.toAdjunction.leftAdjoint_preservesColimits
    have hunit : SheafOfModules.unit (X.ringCatSheaf.over Ur) ≅
        eqv.inverse.obj (SheafOfModules.unit Ur.toScheme.ringCatSheaf) :=
      eqv.unitIso.app _ ≪≫
        eqv.inverse.mapIso
          ((Scheme.Modules.overFunctorEquiv Ur).app (SheafOfModules.unit X.ringCatSheaf) ≪≫
            Scheme.Modules.restrictUnitIso Ur.ι)
    have hover_iso : eqv.inverse.obj (E.restrict Ur.ι) ≅ E.over Ur :=
      eqv.inverse.mapIso ((Scheme.Modules.overFunctorEquiv Ur).symm.app E) ≪≫
        (eqv.unitIso.app (E.over Ur)).symm
    suffices hU : ∃ p : (E.restrict Ur.ι).Presentation,
        Finite p.generators.I ∧ Finite p.relations.I by
      obtain ⟨p, hfg, hfr⟩ := hU
      let p0 : (eqv.inverse.obj (E.restrict Ur.ι)).Presentation :=
        @SheafOfModules.Presentation.map _ _ _ _ _ _ _ _ _ _ _ _ _ p eqv.inverse hpc hunit
      let p' : (E.over Ur).Presentation :=
        SheafOfModules.Presentation.ofIsIso.{u, u, u} hover_iso.hom p0
      have : Finite p.generators.I := hfg
      have : Finite p.relations.I := hfr
      have hfg' : Finite p'.generators.I := by
        change Finite p.generators.I; exact hfg
      have hfr' : Finite p'.relations.I := by
        change Finite p.relations.I; exact hfr
      exact ⟨p', { isFiniteType_generators := ⟨hfg'⟩, isFiniteType_relations := ⟨hfr'⟩ }⟩
    refine Fin.lastCases
      (motive := fun r ↦ ∃ p : (E.restrict (stdOpen k n r).ι).Presentation,
        Finite p.generators.I ∧ Finite p.relations.I) ?_ ?_ r
    · have := lastChartι_isOpenImmersion k n
      let g := (lastChartIso k n).hom
      have : IsOpenImmersion g := inferInstance
      let p1 : ((tilde M).restrict g).Presentation :=
        Scheme.Modules.presentationRestrict g presTilde
      let isoR : (tilde M).restrict g ≅ E.restrict (stdOpen k n (Fin.last n)).ι :=
        (Scheme.Modules.restrictFunctor g).mapIso (syzSheafRestrictLastIso k n) ≪≫
          ((Scheme.Modules.restrictFunctorComp g (lastChartι k n)).app E).symm ≪≫
          (Scheme.Modules.restrictFunctorCongr (by simp [g, lastChartι])).app E
      let p2 : (E.restrict (stdOpen k n (Fin.last n)).ι).Presentation :=
        @SheafOfModules.Presentation.ofIsIso.{u, u, u} _ _ _ _ _ _ _ _
          isoR.hom (Iso.isIso_hom isoR) p1
      exact ⟨p2, by change Finite genSet; infer_instance,
        by change Finite relSet; infer_instance⟩
    · intro i₀
      let F := ULift.{u} {j : Fin n // j ≠ i₀}
      let pFree : (SheafOfModules.free (R := (stdOpen k n i₀.castSucc).toScheme.ringCatSheaf)
          F).Presentation :=
        { generators := SheafOfModules.free.generatingSections F
          relations :=
            { I := ULift.{u} Empty
              s := fun j ↦ Empty.elim j.down
              epi := IsZero.epi (IsZero.of_iso (isZero_zero _) (Limits.kernel.ofMono _)) _ } }
      let p2 : (E.restrict (stdOpen k n i₀.castSucc).ι).Presentation :=
        @SheafOfModules.Presentation.ofIsIso.{u, u, u} _ _ _ _ _ _ _ _
          (syzSheafRestrictCastSuccIso k n i₀).hom
          (Iso.isIso_hom (syzSheafRestrictCastSuccIso k n i₀)) pFree
      exact ⟨p2, by change Finite F; infer_instance,
        by change Finite (ULift.{u} Empty); infer_instance⟩
  choose pres hpres using hpres_open
  have hcov : (Opens.grothendieckTopology X).CoversTop
      (fun r : ULift.{u} (Fin (n + 1)) ↦ stdOpen k n r.down) := by
    rw [Opens.coversTop_iff, IsOpenCover, ← stdOpen_cover k n]
    exact le_antisymm (iSup_le fun r ↦ le_iSup (stdOpen k n) r.down)
      (iSup_le fun r ↦ le_iSup (fun x : ULift.{u} (Fin (n + 1)) ↦ stdOpen k n x.down) ⟨r⟩)
  let q : SheafOfModules.QuasicoherentData.{u, u, u, u} E :=
    { I := ULift.{u} (Fin (n + 1))
      X := fun r ↦ stdOpen k n r.down
      coversTop := hcov
      presentation := fun r ↦ pres r.down }
  have hq : SheafOfModules.QuasicoherentData.IsFinitePresentation.{u, u, u, u} q :=
    { isFinite_presentation := fun r ↦ hpres r.down }
  exact { exists_quasicoherentData := ⟨q, hq⟩ }

/-- For `n ≥ 3`, `syzSheaf k n` is a coherent reflexive sheaf on `ℙ^n_k`. -/
lemma syzSheaf_isReflexive (k : Type u) [Field k] {n : ℕ} (hn : 3 ≤ n) :
    IsReflexive (syzSheaf k n) := by
  refine ⟨syzSheaf_isFinitePresentation k n, fun U ↦ ?_⟩
  have hcov : ⨆ r : Fin (n + 1), U ⊓ stdOpen k n r = U := by
    ext x
    simp only [Opens.mem_iSup, SetLike.mem_coe]
    refine ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ?_⟩
    have htop : x ∈ ⨆ r : Fin (n + 1), stdOpen k n r := by rw [stdOpen_cover]; trivial
    obtain ⟨r, hr⟩ := Opens.mem_iSup.mp htop
    exact ⟨r, hx, hr⟩
  refine toBidual_bijective_of_cover (syzSheaf k n)
    (fun r : Fin (n + 1) ↦ U ⊓ stdOpen k n r) U (fun _ ↦ inf_le_left) hcov fun r V hV ↦ ?_
  have hVr : V ≤ stdOpen k n r := hV.trans inf_le_right
  refine Fin.lastCases ?_ ?_ r hVr
  · intro hVn
    let := lastChartι_isOpenImmersion k n
    let j := lastChartι k n
    let W : (Spec (CommRingCat.of (MvPolynomial (Fin n) k))).Opens := j ⁻¹ᵁ V
    have hjW : j ''ᵁ W = V := Opens.ext (Set.image_preimage_eq_inter_range.trans
      (Set.inter_eq_left.mpr (Set.Subset.trans hVn
        (le_of_eq (congr_arg SetLike.coe (lastChartι_opensRange k n).symm)))))
    rw [← hjW, ← toBidual_restrict_openImmersion j (syzSheaf k n) W]
    exact toBidual_bijective_of_iso (syzSheafRestrictLastIso k n) W
      (tilde_syz_toBidual_bijective k hn W)
  · intro i₀ hVi
    let Ui := stdOpen k n i₀.castSucc
    let W : Ui.toScheme.Opens := Ui.ι ⁻¹ᵁ V
    have hW : Ui.ι ''ᵁ W = V := Opens.ext (Set.image_preimage_eq_inter_range.trans
      (Set.inter_eq_left.mpr (Set.Subset.trans hVi
        (le_of_eq (congr_arg SetLike.coe Ui.opensRange_ι.symm)))))
    rw [← hW, ← toBidual_restrict_openImmersion Ui.ι (syzSheaf k n) W]
    let e := (freeIsoPiModule Ui.toScheme (ULift.{u} {j : Fin n // j ≠ i₀})).symm ≪≫
      syzSheafRestrictCastSuccIso k n i₀
    exact toBidual_bijective_of_iso e W (piModule_toBidual_bijective _ _ W)

/-- Evaluation `k[X_0, ..., X_n] →+* k[T]` sending `X_0, ..., X_{n-1} ↦ 0` and `X_n ↦ T`. -/
noncomputable def evalLastPoly (k : Type u) [Field k] (n : ℕ) :
    MvPolynomial (Fin (n + 1)) k →+* Polynomial k :=
  MvPolynomial.eval₂Hom Polynomial.C (Fin.lastCases Polynomial.X (fun _ ↦ 0))

lemma ker_evalLastPoly (k : Type u) [Field k] (n : ℕ) :
    RingHom.ker (evalLastPoly k n) =
      Ideal.span (Set.range fun i : Fin n ↦ MvPolynomial.X i.castSucc) := by
  apply le_antisymm
  · intro f hf
    rw [RingHom.mem_ker] at hf
    let s : Finset (Fin (n + 1)) := Finset.univ.image Fin.castSucc
    obtain ⟨q, r, hfr, hr⟩ := mvPoly_decomp_finset s f
    have hr_sum : r = ∑ μ ∈ r.support,
        MvPolynomial.C (MvPolynomial.coeff μ r) *
          MvPolynomial.X (Fin.last n) ^ μ (Fin.last n) := by
      conv_lhs => rw [r.as_sum]
      refine Finset.sum_congr rfl fun μ hμ ↦ ?_
      rw [MvPolynomial.monomial_eq]
      congr 1
      rw [Finsupp.prod_of_support_subset μ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
        Fin.prod_univ_castSucc]
      have h1 : ∏ i : Fin n, (MvPolynomial.X i.castSucc : MvPolynomial (Fin (n + 1)) k) ^
          μ i.castSucc = 1 :=
        Finset.prod_eq_one fun i _ ↦ by
          have hz : μ i.castSucc = 0 := hr μ (MvPolynomial.mem_support_iff.mp hμ) i.castSucc
            (Finset.mem_image_of_mem _ (Finset.mem_univ i))
          rw [hz, pow_zero]
      rw [h1, one_mul]
    have hsum_zero : evalLastPoly k n (∑ b ∈ s, MvPolynomial.X b * q b) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hb
      simp [evalLastPoly]
    have hre : evalLastPoly k n r = 0 := by
      rw [hfr, map_add, hsum_zero, zero_add] at hf
      exact hf
    have hr0 : r = 0 := by
      by_contra hne
      obtain ⟨μ, hμ⟩ := Finset.nonempty_iff_ne_empty.mpr
        (mt Finset.eq_empty_iff_forall_notMem.mp fun h ↦
          hne (MvPolynomial.ext _ _ fun ν ↦
            MvPolynomial.notMem_support_iff.mp (h ν)))
      have hpc := congr_arg (Polynomial.coeff · (μ (Fin.last n))) hre
      rw [hr_sum, map_sum, Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hpc
      simp only [evalLastPoly, map_mul, map_pow, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, Fin.lastCases_last,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hpc
      rw [Finset.sum_eq_single μ] at hpc
      · simp only [↓reduceIte, mul_one] at hpc
        exact MvPolynomial.mem_support_iff.mp hμ hpc
      · intro ν hν hne_ν
        rw [if_neg]
        · simp
        · intro heq
          apply hne_ν
          ext a
          refine Fin.lastCases heq.symm (fun i ↦ ?_) a
          rw [hr ν (MvPolynomial.mem_support_iff.mp hν) i.castSucc
              (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
            hr μ (MvPolynomial.mem_support_iff.mp hμ) i.castSucc
              (Finset.mem_image_of_mem _ (Finset.mem_univ i))]
      · intro hn; exact absurd hμ hn
    rw [hfr, hr0, add_zero]
    refine Submodule.sum_mem _ fun b hb ↦ ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hb
    rw [mul_comm]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp [RingHom.mem_ker, evalLastPoly]

/-- The isolated singular closed point `p₀ = [0 : ... : 0 : 1] ∈ ℙ^n_k`. -/
noncomputable def basePoint (k : Type u) [Field k] (n : ℕ) : projSpace k n :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
  let S : Set (MvPolynomial (Fin (n + 1)) k) :=
    Set.range fun i : Fin n ↦ MvPolynomial.X i.castSucc
  { asHomogeneousIdeal :=
      { toSubmodule := Ideal.span S
        is_homogeneous' := Ideal.homogeneous_span _ S (by
          rintro _ ⟨i, rfl⟩
          exact ⟨1, MvPolynomial.isHomogeneous_X k i.castSucc⟩) }
    isPrime := by
      change (Ideal.span S).IsPrime
      rw [← ker_evalLastPoly k n]
      refine ⟨fun htop ↦ ?_, fun {a b} hab ↦ ?_⟩
      · have := RingHom.mem_ker.mp (htop ▸ Submodule.mem_top : (1 : MvPolynomial _ k) ∈ _)
        rw [map_one] at this
        exact one_ne_zero this
      · rw [RingHom.mem_ker, map_mul] at hab
        exact (mul_eq_zero.mp hab).imp RingHom.mem_ker.mpr RingHom.mem_ker.mpr
    not_irrelevant_le := fun hle ↦ by
      have hmem : MvPolynomial.X (Fin.last n) ∈
          HomogeneousIdeal.irrelevant (polyGraded k n) := by
        rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply]
        change (MvPolynomial.decomposition.decompose'
          (MvPolynomial.X (Fin.last n) : MvPolynomial (Fin (n + 1)) k) 0 :
            MvPolynomial (Fin (n + 1)) k) = 0
        rw [MvPolynomial.decomposition.decompose'_apply]
        rw [MvPolynomial.homogeneousComponent_apply, Finset.sum_eq_zero]
        intro μ hμ
        exfalso
        have h1 := (Finset.mem_filter.mp hμ).1
        have h2 := (Finset.mem_filter.mp hμ).2
        have h3 := MvPolynomial.isHomogeneous_X k (Fin.last n) (MvPolynomial.mem_support_iff.mp h1)
        have h2w : Finsupp.weight (1 : Fin (n + 1) → ℕ) μ = Finsupp.degree μ := by
          simp only [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum, Pi.one_apply,
            smul_eq_mul, mul_one]
        exact absurd (h3.symm.trans (h2w.trans h2)) one_ne_zero
      have hker : MvPolynomial.X (Fin.last n) ∈ RingHom.ker (evalLastPoly k n) := by
        rw [ker_evalLastPoly k n]; exact hle hmem
      rw [RingHom.mem_ker] at hker
      simp only [evalLastPoly, MvPolynomial.eval₂Hom_X', Fin.lastCases_last] at hker
      exact Polynomial.X_ne_zero hker }

lemma basePoint_singleton_eq_zeroLocus (k : Type u) [Field k] (n : ℕ) :
    letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
    ({basePoint k n} : Set (projSpace k n)) =
      ProjectiveSpectrum.zeroLocus (polyGraded k n)
        (Set.range fun i : Fin n ↦ MvPolynomial.X i.castSucc) := by
  classical
  let := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
  ext q
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro rfl _ ⟨i, rfl⟩
    exact Ideal.subset_span ⟨i, rfl⟩
  · intro hsub
    apply ProjectiveSpectrum.ext
    apply HomogeneousIdeal.toIdeal_injective
    apply le_antisymm
    · intro f hf
      have hhom := q.asHomogeneousIdeal.isHomogeneous
      rw [← DirectSum.sum_support_decompose (polyGraded k n) f]
      refine Submodule.sum_mem _ fun d _ ↦ ?_
      set g : MvPolynomial (Fin (n + 1)) k := (DirectSum.decompose (polyGraded k n) f d).1
      have hg_deg : g.IsHomogeneous d := (DirectSum.decompose (polyGraded k n) f d).2
      have hg_q : g ∈ q.asHomogeneousIdeal.toIdeal := hhom d hf
      let c : k := MvPolynomial.coeff (Finsupp.single (Fin.last n) d) g
      have hdiff_ker : g - MvPolynomial.C c * MvPolynomial.X (Fin.last n) ^ d ∈
          RingHom.ker (evalLastPoly k n) := by
        rw [RingHom.mem_ker, map_sub, g.as_sum, map_sum]
        have hsum : ∑ μ ∈ g.support,
            evalLastPoly k n (MvPolynomial.monomial μ (MvPolynomial.coeff μ g)) =
            evalLastPoly k n (MvPolynomial.C c * MvPolynomial.X (Fin.last n) ^ d) := by
          simp only [evalLastPoly, map_mul, map_pow, MvPolynomial.coe_eval₂Hom,
            MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, Fin.lastCases_last]
          by_cases hmem : Finsupp.single (Fin.last n) d ∈ g.support
          · rw [Finset.sum_eq_single (Finsupp.single (Fin.last n) d)]
            · rw [MvPolynomial.monomial_eq, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
                Finsupp.prod_single_index (by simp), MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X,
                Fin.lastCases_last]
            · intro μ hμ hne
              have hex : ∃ i : Fin n, μ i.castSucc ≠ 0 := by
                by_contra hall
                simp only [not_exists] at hall
                apply hne
                have hdeg : ∑ s : Fin (n + 1), μ s = d := by
                  simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using
                    hg_deg (MvPolynomial.mem_support_iff.mp hμ)
                rw [Fin.sum_univ_castSucc,
                  Finset.sum_eq_zero (fun i _ ↦ not_not.mp (hall i)), zero_add] at hdeg
                ext a
                refine Fin.lastCases (by simp [hdeg]) (fun i ↦ by
                  simp [not_not.mp (hall i), Fin.castSucc_ne_last]) a
              obtain ⟨i, hi⟩ := hex
              rw [MvPolynomial.monomial_eq, MvPolynomial.eval₂_mul,
                Finsupp.prod_of_support_subset μ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
                MvPolynomial.eval₂_prod, Finset.prod_eq_zero (Finset.mem_univ i.castSucc), mul_zero]
              rw [MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, Fin.lastCases_castSucc, zero_pow hi]
            · intro hn; exact absurd hmem hn
          · have hc0 : c = 0 := MvPolynomial.notMem_support_iff.mp hmem
            rw [hc0, map_zero, zero_mul]
            refine Finset.sum_eq_zero fun μ hμ ↦ ?_
            have hne : μ ≠ Finsupp.single (Fin.last n) d := fun h ↦ hmem (h ▸ hμ)
            have hex : ∃ i : Fin n, μ i.castSucc ≠ 0 := by
              by_contra hall
              simp only [not_exists] at hall
              apply hne
              have hdeg : ∑ s : Fin (n + 1), μ s = d := by
                simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using
                  hg_deg (MvPolynomial.mem_support_iff.mp hμ)
              rw [Fin.sum_univ_castSucc,
                Finset.sum_eq_zero (fun i _ ↦ not_not.mp (hall i)), zero_add] at hdeg
              ext a
              refine Fin.lastCases (by simp [hdeg]) (fun i ↦ by
                simp [not_not.mp (hall i), Fin.castSucc_ne_last]) a
            obtain ⟨i, hi⟩ := hex
            rw [MvPolynomial.monomial_eq, MvPolynomial.eval₂_mul,
              Finsupp.prod_of_support_subset μ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
              MvPolynomial.eval₂_prod, Finset.prod_eq_zero (Finset.mem_univ i.castSucc), mul_zero]
            rw [MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, Fin.lastCases_castSucc, zero_pow hi]
        rw [hsum, sub_self]
      rw [ker_evalLastPoly k n] at hdiff_ker
      have hp_le_q : (basePoint k n).asHomogeneousIdeal.toIdeal ≤
          q.asHomogeneousIdeal.toIdeal := Ideal.span_le.mpr hsub
      by_cases hc : c = 0
      · change g ∈ Ideal.span _; simpa [hc] using hdiff_ker
      · exfalso
        have hterm : MvPolynomial.C c * MvPolynomial.X (Fin.last n) ^ d ∈
            q.asHomogeneousIdeal.toIdeal := by
          have := q.asHomogeneousIdeal.toIdeal.sub_mem hg_q (hp_le_q hdiff_ker)
          simpa using this
        have hpow : MvPolynomial.X (Fin.last n) ^ d ∈ q.asHomogeneousIdeal.toIdeal := by
          have := q.asHomogeneousIdeal.toIdeal.mul_mem_left (MvPolynomial.C c⁻¹) hterm
          rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at this
        have hd_pos : 0 < d := by
          by_contra hd0
          have : d = 0 := by omega
          rw [this, pow_zero] at hpow
          exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hpow isUnit_one)
        have hXn : MvPolynomial.X (Fin.last n) ∈ q.asHomogeneousIdeal.toIdeal :=
          q.isPrime.mem_of_pow_mem d hpow
        have hall : ∀ r : Fin (n + 1), q ∉ stdOpen k n r := by
          refine Fin.lastCases ?_ ?_
          · exact fun h : MvPolynomial.X (Fin.last n) ∉ q.asHomogeneousIdeal ↦ h hXn
          · intro i
            have : MvPolynomial.X i.castSucc ∈ q.asHomogeneousIdeal.toIdeal := hsub ⟨i, rfl⟩
            exact fun h : MvPolynomial.X i.castSucc ∉ q.asHomogeneousIdeal ↦ h this
        have htop : q ∈ ⨆ r : Fin (n + 1), stdOpen k n r := by rw [stdOpen_cover]; trivial
        obtain ⟨r, hr⟩ := Opens.mem_iSup.mp htop
        exact hall r hr
    · exact Ideal.span_le.mpr hsub

lemma basePoint_isClosed (k : Type u) [Field k] (n : ℕ) :
    IsClosed ({basePoint k n} : Set (projSpace k n)) := by
  let := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
  rw [basePoint_singleton_eq_zeroLocus k n]
  exact ProjectiveSpectrum.isClosed_zeroLocus (polyGraded k n) _

/-- `syzSheaf k n` is locally free of finite type on `ℙ^n_k \ {p₀}`. -/
lemma syzSheaf_isVectorBundleOutside (k : Type u) [Field k] (n : ℕ) :
    IsVectorBundleOutside (syzSheaf k n) (basePoint k n) (basePoint_isClosed k n) := by
  let := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
  let W := pointCompl (basePoint k n) (basePoint_isClosed k n)
  let EW := (syzSheaf k n).restrict W.ι
  let V : Fin n → W.toScheme.Opens := fun i ↦ W.ι ⁻¹ᵁ stdOpen k n i.castSucc
  have hVi_le : ∀ i : Fin n, stdOpen k n i.castSucc ≤ W := by
    intro i q hq hqp
    rw [Set.mem_singleton_iff] at hqp
    subst hqp
    have hmem : MvPolynomial.X i.castSucc ∈ (basePoint k n).asHomogeneousIdeal.toIdeal :=
      Ideal.subset_span ⟨i, rfl⟩
    let := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
    exact (show MvPolynomial.X i.castSucc ∉ (basePoint k n).asHomogeneousIdeal from hq) hmem
  have hV_cov : (Opens.grothendieckTopology W.toScheme).CoversTop
      (fun i : ULift.{u} (Fin n) ↦ V i.down) := by
    rw [Opens.coversTop_iff, IsOpenCover, eq_top_iff]
    intro x _
    refine Opens.mem_iSup.mpr ?_
    rcases x with ⟨q, hq⟩
    have hq' : q ∉ (ProjectiveSpectrum.zeroLocus (polyGraded k n)
        (Set.range fun i : Fin n ↦
          (MvPolynomial.X i.castSucc : MvPolynomial (Fin (n + 1)) k)) :
        Set (projSpace k n)) := by
      rw [← basePoint_singleton_eq_zeroLocus k n]; exact hq
    have hnot : ¬ ∀ i : Fin n, MvPolynomial.X i.castSucc ∈ q.asHomogeneousIdeal := fun hall ↦
      hq' (by rintro _ ⟨i, rfl⟩; exact hall i)
    rw [not_forall] at hnot
    obtain ⟨i, hi⟩ := hnot
    exact ⟨⟨i⟩, hi⟩
  let EW : W.toScheme.Modules := (syzSheaf k n).restrict W.ι
  have hgen : ∀ i : Fin n,
      ∃ g : (EW.over (V i)).GeneratingSections, g.IsFiniteType ∧ IsIso g.π := by
    intro i
    let F := ULift.{u} {j : Fin n // j ≠ i}
    let eqv := Scheme.Modules.overEquiv (V i)
    have hrange : Set.range ((V i).ι ≫ W.ι) = Set.range (stdOpen k n i.castSucc).ι := by
      ext q
      simp only [Scheme.Hom.comp_base, TopCat.hom_comp, ContinuousMap.coe_comp,
        Function.comp_apply, Set.mem_range]
      refine ⟨fun ⟨x, hx⟩ ↦ ⟨⟨q, by rw [← hx]; exact x.2⟩, rfl⟩, fun ⟨y, hy⟩ ↦ ?_⟩
      have hq : q ∈ stdOpen k n i.castSucc := hy ▸ y.2
      exact ⟨⟨⟨q, hVi_le i hq⟩, hq⟩, rfl⟩
    let u : (V i).toScheme ⟶ (stdOpen k n i.castSucc).toScheme :=
      (IsOpenImmersion.isoOfRangeEq ((V i).ι ≫ W.ι) (stdOpen k n i.castSucc).ι hrange).hom
    have : IsOpenImmersion u := inferInstance
    have hpc_pb : PreservesColimitsOfShape (Discrete F) (Scheme.Modules.pullback u) :=
      (Scheme.Modules.pullbackPushforwardAdjunction
        u).leftAdjoint_preservesColimits.preservesColimitsOfShape
    have hpc_u : PreservesColimitsOfShape (Discrete F) (Scheme.Modules.restrictFunctor u) :=
      @Limits.preservesColimitsOfShape_of_natIso _ _ _ _ _ _
        (Scheme.Modules.pullback u) (Scheme.Modules.restrictFunctor u)
        (Scheme.Modules.restrictFunctorIsoPullback u).symm hpc_pb
    have hfac : u ≫ (stdOpen k n i.castSucc).ι = (V i).ι ≫ W.ι :=
      IsOpenImmersion.isoOfRangeEq_hom_fac ((V i).ι ≫ W.ι) (stdOpen k n i.castSucc).ι hrange
    let freeIsoRestr : SheafOfModules.free (R := (V i).toScheme.ringCatSheaf) F ≅
        EW.restrict (V i).ι :=
      @SheafOfModules.mapFreeIso _ _ _ _ _ _ _ _ _ _ _ _
        (Scheme.Modules.restrictFunctor u) F hpc_u
        (Scheme.Modules.restrictUnitIso u).symm ≪≫
      (Scheme.Modules.restrictFunctor u).mapIso (syzSheafRestrictCastSuccIso k n i) ≪≫
      ((Scheme.Modules.restrictFunctorComp u (stdOpen k n i.castSucc).ι).app
        (syzSheaf k n)).symm ≪≫
      (Scheme.Modules.restrictFunctorCongr hfac).app (syzSheaf k n) ≪≫
      (Scheme.Modules.restrictFunctorComp (V i).ι W.ι).app (syzSheaf k n)
    have hpc_eqv : PreservesColimitsOfShape (Discrete F) eqv.inverse :=
      eqv.symm.toAdjunction.leftAdjoint_preservesColimits.preservesColimitsOfShape
    have hunit : SheafOfModules.unit (W.toScheme.ringCatSheaf.over (V i)) ≅
        eqv.inverse.obj (SheafOfModules.unit (V i).toScheme.ringCatSheaf) :=
      eqv.unitIso.app _ ≪≫
        eqv.inverse.mapIso
          ((Scheme.Modules.overFunctorEquiv (V i)).app
              (SheafOfModules.unit W.toScheme.ringCatSheaf) ≪≫
            Scheme.Modules.restrictUnitIso (V i).ι)
    let freeIsoOver :
        SheafOfModules.free (R := W.toScheme.ringCatSheaf.over (V i)) F ≅
          EW.over (V i) :=
      @SheafOfModules.mapFreeIso _ _ _ _ _ _ _ _ _ _ _ _ eqv.inverse F hpc_eqv hunit ≪≫
      eqv.inverse.mapIso freeIsoRestr ≪≫
      eqv.inverse.mapIso ((Scheme.Modules.overFunctorEquiv (V i)).symm.app EW) ≪≫
      (eqv.unitIso.app (EW.over (V i))).symm
    let g : (EW.over (V i)).GeneratingSections :=
      { I := F
        s := (EW.over (V i)).freeHomEquiv freeIsoOver.hom
        epi := by
          rw [Equiv.symm_apply_apply]; infer_instance }
    have hπ : g.π = freeIsoOver.hom := Equiv.symm_apply_apply _ _
    have hg_iso : IsIso g.π := by rw [hπ]; infer_instance
    exact ⟨g, ⟨show Finite F from inferInstance⟩, hg_iso⟩
  choose gen hfin hiso using hgen
  let q : SheafOfModules.LocalGeneratorsData.{u, u, u, u} EW :=
    { I := ULift.{u} (Fin n)
      X := fun i ↦ V i.down
      coversTop := hV_cov
      generators := fun i ↦ gen i.down }
  have hq1 : SheafOfModules.LocalGeneratorsData.IsLocallyFreeData.{u, u, u, u} q :=
    { isIso := fun i ↦ hiso i.down }
  have hq2 : SheafOfModules.LocalGeneratorsData.IsFiniteType.{u, u, u, u} q :=
    { isFiniteType := fun i ↦ hfin i.down }
  exact ⟨{ exists_isLocallyFreeData := ⟨q, hq1⟩ }, { exists_localGeneratorsData := ⟨q, hq2⟩ }⟩

end ProjSyz

/-! ### Section 4: Pullback to the hyperplane `V_+(X_0)` and disproof of `main` -/

section HyperplaneDisproof

/-- Finality of `Opens.map f.base` for any morphism of schemes `f : X ⟶ Y`. -/
lemma opens_map_final {X Y : Scheme.{u}} (f : X ⟶ Y) : (Opens.map f.base).Final :=
  ⟨fun V ↦
    let t : StructuredArrow V (Opens.map f.base) :=
      StructuredArrow.mk (Y := (⊤ : Y.Opens)) (homOfLE le_top)
    haveI : Nonempty (StructuredArrow V (Opens.map f.base)) := ⟨t⟩
    zigzag_isConnected fun a b ↦
      have hat : a ⟶ t := StructuredArrow.homMk (homOfLE le_top)
      have hbt : b ⟶ t := StructuredArrow.homMk (homOfLE le_top)
      Zigzag.trans (Zigzag.of_hom hat) (Zigzag.of_inv hbt)⟩

/-- Endomorphism of `SheafOfModules.unit (Spec A).ringCatSheaf` given by multiplication by `r`. -/
noncomputable def unitSmul {A : CommRingCat.{u}} (r : A) :
    SheafOfModules.unit (Spec A).ringCatSheaf ⟶ SheafOfModules.unit (Spec A).ringCatSheaf :=
  ((SheafOfModules.unit (Spec A).ringCatSheaf).unitHomEquiv).symm
    { val := fun U ↦ specToOpen A (unop U) r
      property := fun g ↦ (specToOpen_res (leOfHom g.unop) r).symm }

lemma tilde_map_smul_id_eq {A : CommRingCat.{u}} (r : A) :
    tildeSelf.inv ≫ tilde.map (ModuleCat.ofHom (r • LinearMap.id (R := A) (M := A))) ≫
      tildeSelf.hom = unitSmul r :=
  SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U ↦
    ModuleCat.hom_ext (LinearMap.ext_ring (by
      have h0 := ConcreteCategory.congr_hom
        (tilde.toOpen_map_app (ModuleCat.ofHom (r • LinearMap.id (R := A) (M := A))) (unop U))
        (1 : A)
      have h1 : (tilde.toOpen (ModuleCat.of A A) (unop U)) (1 : A) =
          (1 : Γ(Spec A, unop U)) := map_one (specToOpen A (unop U))
      have h2 : (tilde.toOpen (ModuleCat.of A A) (unop U))
          ((ModuleCat.ofHom (r • LinearMap.id (R := A) (M := A))) (1 : A)) =
          specToOpen A (unop U) r := by
        change specToOpen A (unop U) (r * 1) = specToOpen A (unop U) r
        rw [mul_one]
      have h3 : (unitSmul r).val.app U (1 : (Spec A).ringCatSheaf.obj.obj U) =
          specToOpen A (unop U) r :=
        one_mul (specToOpen A (unop U) r)
      exact (congr_arg _ h1.symm).trans (h0.trans (h2.trans h3.symm)))))

/-- Pulling back `unitSmul r` along `Spec.map π` commutes with `pullbackObjUnitToUnit`. -/
lemma pullback_unitSmul {R S : CommRingCat.{u}} (π : R ⟶ S) (r : R)
    [(SheafOfModules.pushforward.{u} (Spec.map π).toRingCatSheafHom).IsRightAdjoint] :
    (SheafOfModules.pullback.{u} (Spec.map π).toRingCatSheafHom).map (unitSmul r) ≫
        SheafOfModules.pullbackObjUnitToUnit (Spec.map π).toRingCatSheafHom =
      SheafOfModules.pullbackObjUnitToUnit (Spec.map π).toRingCatSheafHom ≫
        unitSmul (π r) := by
  let f : Spec S ⟶ Spec R := Spec.map π
  let adj := SheafOfModules.pullbackPushforwardAdjunction.{u} f.toRingCatSheafHom
  apply (adj.homEquiv _ _).injective
  have hu : (adj.homEquiv _ _) (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) =
      SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom :=
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
      f.toRingCatSheafHom
  have hr : (adj.homEquiv _ _)
      ((SheafOfModules.pullback.{u} f.toRingCatSheafHom).map (unitSmul r) ≫
        SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) =
      unitSmul r ≫ SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom :=
    (adj.homEquiv_naturality_left (unitSmul r)
      (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom)).trans
      (congr_arg (unitSmul r ≫ ·) hu)
  have hl : (adj.homEquiv _ _)
      (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom ≫ unitSmul (π r)) =
      SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom ≫
        (SheafOfModules.pushforward.{u} f.toRingCatSheafHom).map (unitSmul (π r)) :=
    (adj.homEquiv_naturality_right
      (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) (unitSmul (π r))).trans
      (congr_arg (· ≫ (SheafOfModules.pushforward.{u} f.toRingCatSheafHom).map (unitSmul (π r))) hu)
  refine hr.trans (Eq.trans ?_ hl.symm)
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U ↦
    ModuleCat.hom_ext (LinearMap.ext_ring ?_))
  have h1 : (unitSmul r ≫ SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom).val.app U
      (1 : (Spec R).ringCatSheaf.obj.obj U) = f.app (unop U) (specToOpen R (unop U) r) :=
    congr_arg (f.app (unop U)) (one_mul (specToOpen R (unop U) r))
  have h2 : (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom ≫
      (SheafOfModules.pushforward.{u} f.toRingCatSheafHom).map (unitSmul (π r))).val.app U
      (1 : (Spec R).ringCatSheaf.obj.obj U) = specToOpen S (f ⁻¹ᵁ unop U) (π r) :=
    (congr_arg (· * specToOpen S (f ⁻¹ᵁ unop U) (π r))
      (map_one (f.app (unop U)).hom)).trans (one_mul _)
  have htop : (Scheme.ΓSpecIso S).inv (π r) = f.app ⊤ ((Scheme.ΓSpecIso R).inv r) :=
    ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality π) r
  have hnat : f.app (unop U) (specToOpen R (unop U) r) =
      (Spec S).presheaf.map (homOfLE (Set.preimage_mono (le_top : unop U ≤ ⊤))).op
        (f.app ⊤ ((Scheme.ΓSpecIso R).inv r)) :=
    ConcreteCategory.congr_hom (f.naturality (homOfLE (le_top : unop U ≤ ⊤)).op)
      ((Scheme.ΓSpecIso R).inv r)
  exact h1.trans (hnat.trans ((congr_arg ((Spec S).presheaf.map
    (homOfLE (Set.preimage_mono (le_top : unop U ≤ ⊤))).op) htop.symm).trans h2.symm))

/-- Pure `SheafOfModules` morphism representing a matrix map on free modules. -/
noncomputable def tildeFreeMat {A : CommRingCat.{u}} {J I : Type u}
    (rel : ModuleCat.of A (J →₀ A) ⟶ ModuleCat.of A (I →₀ A)) :
    SheafOfModules.free (R := (Spec A).ringCatSheaf) J ⟶
      SheafOfModules.free (R := (Spec A).ringCatSheaf) I :=
  (tildeFinsupp (R := A) J).inv ≫ tilde.map rel ≫ (tildeFinsupp (R := A) I).hom

lemma tildeFinsupp_ι_inv {A : CommRingCat.{u}} (K : Type u) (a : K) :
    SheafOfModules.ιFree (R := (Spec A).ringCatSheaf) a ≫ (tildeFinsupp (R := A) K).inv =
      tildeSelf.inv ≫ tilde.map (ModuleCat.ofHom (Finsupp.lsingle (R := A) a)) :=
  IsColimit.comp_coconePointUniqueUpToIso_inv _ (coproductIsCoproduct _) ⟨a⟩

lemma tildeFinsupp_lsingle_hom {A : CommRingCat.{u}} (K : Type u) (a : K) :
    tildeSelf.inv ≫ tilde.map (ModuleCat.ofHom (Finsupp.lsingle (R := A) a)) ≫
      (tildeFinsupp (R := A) K).hom =
      SheafOfModules.ιFree (R := (Spec A).ringCatSheaf) a :=
  (Category.assoc _ _ _).symm.trans
    ((congr_arg (· ≫ (tildeFinsupp (R := A) K).hom) (tildeFinsupp_ι_inv K a).symm).trans
      ((Category.assoc _ _ _).trans
        ((congr_arg _ (tildeFinsupp (R := A) K).inv_hom_id).trans (Category.comp_id _))))

lemma tilde_sum_lsingle_hom {A : CommRingCat.{u}} {K : Type u} (s : Finset K) (c : K → A) :
    tildeSelf.inv ≫
        tilde.map (ModuleCat.ofHom (∑ i ∈ s, c i • Finsupp.lsingle (R := A) i)) ≫
        (tildeFinsupp (R := A) K).hom =
      ∑ i ∈ s, unitSmul (c i) ≫ SheafOfModules.ιFree (R := (Spec A).ringCatSheaf) i := by
  classical
  let e0 : tilde (ModuleCat.of A A) ≅ SheafOfModules.unit (Spec A).ringCatSheaf := tildeSelf
  let eK : tilde (ModuleCat.of A (K →₀ A)) ≅ SheafOfModules.free K := tildeFinsupp (R := A) K
  let wrap : (ModuleCat.of A A ⟶ ModuleCat.of A (K →₀ A)) →
      (SheafOfModules.unit (Spec A).ringCatSheaf ⟶ SheafOfModules.free K) :=
    fun g ↦ e0.inv ≫ tilde.map g ≫ eK.hom
  have hwrap0 : wrap 0 = 0 :=
    (congr_arg (fun t ↦ e0.inv ≫ t ≫ eK.hom) (tilde.map_zero)).trans
      ((congr_arg (e0.inv ≫ ·) Limits.zero_comp).trans Limits.comp_zero)
  have hwrap_add : ∀ g₁ g₂, wrap (g₁ + g₂) = wrap g₁ + wrap g₂ := fun g₁ g₂ ↦
    (congr_arg (fun t ↦ e0.inv ≫ t ≫ eK.hom) (tilde.map_add g₁ g₂)).trans
      ((congr_arg (e0.inv ≫ ·) (Preadditive.add_comp _ _ _ _ _ _)).trans
        (Preadditive.comp_add _ _ _ _ _ _))
  change wrap (ModuleCat.ofHom (∑ i ∈ s, c i • Finsupp.lsingle (R := A) i)) = _
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, ModuleCat.ofHom_zero, hwrap0]
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, ModuleCat.ofHom_add, hwrap_add, ih]
    refine congr_arg (· + _) ?_
    let m1 := ModuleCat.ofHom (c a • LinearMap.id (R := A) (M := A))
    let m2 : ModuleCat.of A A ⟶ ModuleCat.of A (K →₀ A) :=
      ModuleCat.ofHom (Finsupp.lsingle (R := A) a)
    have hfac : (ModuleCat.ofHom (c a • Finsupp.lsingle (R := A) a) :
        ModuleCat.of A A ⟶ ModuleCat.of A (K →₀ A)) = m1 ≫ m2 :=
      ModuleCat.hom_ext (LinearMap.ext_ring (by simp [m1, m2]))
    have hcomp : wrap (m1 ≫ m2) =
        (e0.inv ≫ tilde.map m1 ≫ e0.hom) ≫ (e0.inv ≫ tilde.map m2 ≫ eK.hom) := by
      dsimp only [wrap]
      refine (congr_arg (fun t ↦ e0.inv ≫ t ≫ eK.hom) (tilde.map_comp m1 m2)).trans ?_
      have hmid : tilde.map m2 ≫ eK.hom = e0.hom ≫ (e0.inv ≫ tilde.map m2 ≫ eK.hom) :=
        ((Category.assoc e0.hom e0.inv _).symm.trans
          ((congr_arg (· ≫ _) e0.hom_inv_id).trans (Category.id_comp _))).symm
      exact (congr_arg (e0.inv ≫ ·) ((Category.assoc _ _ _).trans
        (congr_arg (tilde.map m1 ≫ ·) hmid))).trans
        ((congr_arg (e0.inv ≫ ·) (Category.assoc _ _ _).symm).trans
          (Category.assoc _ _ _).symm)
    exact (congr_arg wrap hfac).trans
      (hcomp.trans (congr_arg₂ (· ≫ ·)
        (tilde_map_smul_id_eq (c a)) (tildeFinsupp_lsingle_hom K a)))

lemma tildeFreeMat_ι_of_eq {A : CommRingCat.{u}} {J I : Type u}
    (rel : ModuleCat.of A (J →₀ A) ⟶ ModuleCat.of A (I →₀ A)) (j : J)
    (s : Finset I) (c : I → A)
    (hlin : rel.hom.comp (Finsupp.lsingle j) =
      ∑ i ∈ s, c i • Finsupp.lsingle (R := A) i) :
    SheafOfModules.ιFree (R := (Spec A).ringCatSheaf) j ≫ tildeFreeMat rel =
      ∑ i ∈ s, unitSmul (c i) ≫ SheafOfModules.ιFree (R := (Spec A).ringCatSheaf) i := by
  have h1 : SheafOfModules.ιFree (R := (Spec A).ringCatSheaf) j ≫ tildeFreeMat rel =
      tildeSelf.inv ≫
        (tilde.map (ModuleCat.ofHom (Finsupp.lsingle (R := A) j)) ≫ tilde.map rel) ≫
        (tildeFinsupp (R := A) I).hom :=
    (Category.assoc _ _ _).symm.trans
      ((congr_arg (· ≫ (tilde.map rel ≫ (tildeFinsupp (R := A) I).hom))
        (tildeFinsupp_ι_inv J j)).trans
        ((Category.assoc _ _ _).trans
          (congr_arg (tildeSelf.inv ≫ ·) (Category.assoc _ _ _).symm)))
  have h2 : tilde.map (ModuleCat.ofHom (Finsupp.lsingle (R := A) j)) ≫ tilde.map rel =
      tilde.map (ModuleCat.ofHom (∑ i ∈ s, c i • Finsupp.lsingle (R := A) i)) :=
    (tilde.map_comp _ _).symm.trans
      (congr_arg tilde.map ((ModuleCat.ofHom_comp _ _).symm.trans
        (congr_arg ModuleCat.ofHom hlin)))
  exact h1.trans ((congr_arg (fun t ↦ tildeSelf.inv ≫ t ≫ (tildeFinsupp (R := A) I).hom) h2).trans
    (tilde_sum_lsingle_hom s c))

lemma tildeFreeMat_ι {A : CommRingCat.{u}} {J I : Type u}
    (rel : ModuleCat.of A (J →₀ A) ⟶ ModuleCat.of A (I →₀ A)) (j : J) :
    SheafOfModules.ιFree (R := (Spec A).ringCatSheaf) j ≫ tildeFreeMat rel =
      ∑ i ∈ (rel (Finsupp.single j 1)).support,
        unitSmul (rel (Finsupp.single j 1) i) ≫
          SheafOfModules.ιFree (R := (Spec A).ringCatSheaf) i :=
  tildeFreeMat_ι_of_eq rel j _ _ (LinearMap.ext_ring (by
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, Finsupp.lsingle_apply, Finsupp.smul_single_one]
    exact (Finsupp.sum_single (rel (Finsupp.single j 1))).symm))

/-- Pure `SheafOfModules` pullback naturality of `tildeFreeMat`. -/
lemma cancel_pullbackUnit {J K : Type u} [Category.{u} J] [Category.{u} K]
    {Jτ : GrothendieckTopology J} {Kτ : GrothendieckTopology K}
    {F : J ⥤ K} [F.IsContinuous Jτ Kτ] [F.Final]
    {R : Sheaf Jτ RingCat.{u}} {S : Sheaf Kτ RingCat.{u}}
    (φ : R ⟶ (F.sheafPushforwardContinuous RingCat.{u} Jτ Kτ).obj S)
    [(SheafOfModules.pushforward.{u} φ).IsRightAdjoint]
    {M : SheafOfModules.{u} S} (g₁ g₂ : SheafOfModules.unit S ⟶ M)
    (h : SheafOfModules.pullbackObjUnitToUnit φ ≫ g₁ =
      SheafOfModules.pullbackObjUnitToUnit φ ≫ g₂) : g₁ = g₂ :=
  (cancel_epi (SheafOfModules.pullbackObjUnitToUnit φ)).mp h

lemma additive_map_sum {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
    (G : C ⥤ D) [G.Additive] {ι : Type*} (s : Finset ι) {X Y : C} (f : ι → (X ⟶ Y)) :
    G.map (∑ i ∈ s, f i) = ∑ i ∈ s, G.map (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, G.map_zero]
  | @insert a s has ih => rw [Finset.sum_insert has, Finset.sum_insert has, G.map_add, ih]

lemma pullback_tildeFreeMat_comm {R S : CommRingCat.{u}} (π : R ⟶ S) {J I : Type u}
    [(Opens.map (Spec.map π).base).Final]
    [(SheafOfModules.pushforward.{u} (Spec.map π).toRingCatSheafHom).IsRightAdjoint]
    (relR : ModuleCat.of R (J →₀ R) ⟶ ModuleCat.of R (I →₀ R))
    (relS : ModuleCat.of S (J →₀ S) ⟶ ModuleCat.of S (I →₀ S))
    (hmat : ∀ j : J, relS (Finsupp.single j 1) =
      Finsupp.mapRange π.hom (map_zero π.hom) (relR (Finsupp.single j 1))) :
    (SheafOfModules.pullback.{u} (Spec.map π).toRingCatSheafHom).map (tildeFreeMat relR) ≫
        (SheafOfModules.pullbackObjFreeIso (Spec.map π).toRingCatSheafHom I).hom =
      (SheafOfModules.pullbackObjFreeIso (Spec.map π).toRingCatSheafHom J).hom ≫
        tildeFreeMat relS := by
  let φ := (Spec.map π).toRingCatSheafHom
  let G := SheafOfModules.pullback.{u} φ
  let pbJ := SheafOfModules.pullbackObjFreeIso φ J
  let pbI := SheafOfModules.pullbackObjFreeIso φ I
  let u := SheafOfModules.pullbackObjUnitToUnit φ
  rw [← Iso.inv_comp_eq]
  refine (SheafOfModules.freeHomEquiv _).injective (funext fun j ↦
    (SheafOfModules.unitHomEquiv _).symm.injective ?_)
  rw [SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply,
    SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply]
  refine cancel_pullbackUnit (F := Opens.map (Spec.map π).base) φ _ _ ?_
  have hιJ : (u ≫ SheafOfModules.ιFree j) ≫ pbJ.inv = G.map (SheafOfModules.ιFree j) :=
    (congr_arg (· ≫ pbJ.inv)
      (SheafOfModules.pullback_map_ιFree_comp_pullbackObjFreeIso_hom (φ := φ) (i := j)).symm).trans
      ((Category.assoc _ _ _).trans
        ((congr_arg _ pbJ.hom_inv_id).trans (Category.comp_id _)))
  have hLHS : u ≫ SheafOfModules.ιFree j ≫ pbJ.inv ≫ G.map (tildeFreeMat relR) ≫ pbI.hom =
      (G.map (SheafOfModules.ιFree j ≫ tildeFreeMat relR)) ≫ pbI.hom :=
    (Category.assoc u (SheafOfModules.ιFree j) _).symm.trans
      (((Category.assoc (u ≫ SheafOfModules.ιFree j) pbJ.inv _).symm.trans
        (congr_arg (· ≫ (G.map (tildeFreeMat relR) ≫ pbI.hom)) hιJ)).trans
        ((Category.assoc _ _ _).symm.trans
          (congr_arg (· ≫ pbI.hom) (G.map_comp _ _).symm)))
  refine hLHS.trans ?_
  have : G.Additive := by
    have := (SheafOfModules.pullbackPushforwardAdjunction.{u} φ).isLeftAdjoint
    have : G.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_isLeftAdjoint G
    have : PreservesColimitsOfSize.{0, 0} G :=
      (SheafOfModules.pullbackPushforwardAdjunction.{u} φ).leftAdjoint_preservesColimits
    have := preservesBinaryBiproducts_of_preservesBinaryCoproducts G
    exact Functor.additive_of_preservesBinaryBiproducts G
  rw [tildeFreeMat_ι relR j, additive_map_sum G, Preadditive.sum_comp]
  let vR : I →₀ R := relR (Finsupp.single j 1)
  have hS : SheafOfModules.ιFree j ≫ tildeFreeMat relS =
      ∑ i ∈ vR.support,
        unitSmul (π.hom (vR i)) ≫ SheafOfModules.ιFree (R := (Spec S).ringCatSheaf) i :=
    tildeFreeMat_ι_of_eq relS j vR.support (fun i ↦ π.hom (vR i)) (LinearMap.ext_ring (by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, Finsupp.lsingle_apply, Finsupp.smul_single_one]
      refine (hmat j).trans ?_
      classical
      ext a
      simp only [Finsupp.mapRange_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]
      by_cases ha : a ∈ vR.support
      · rw [Finset.sum_eq_single a (fun b _ hba ↦ if_neg hba) (fun h ↦ absurd ha h), if_pos rfl]
      · rw [Finset.sum_eq_zero fun b hb ↦ if_neg (fun h : b = a ↦ ha (h ▸ hb)),
          Finsupp.notMem_support_iff.mp ha, map_zero]))
  have hcomp_sum : u ≫ ∑ i ∈ vR.support,
        unitSmul (π.hom (vR i)) ≫ SheafOfModules.ιFree (R := (Spec S).ringCatSheaf) i =
      ∑ i ∈ vR.support,
        u ≫ unitSmul (π.hom (vR i)) ≫ SheafOfModules.ιFree (R := (Spec S).ringCatSheaf) i :=
    by
      classical
      induction vR.support using Finset.induction_on with
      | empty => rw [Finset.sum_empty, Finset.sum_empty, Limits.comp_zero]
      | @insert a s has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has, Preadditive.comp_add, ih]
  refine Eq.trans ?_ ((congr_arg (u ≫ ·) hS).trans hcomp_sum).symm
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (congr_arg (· ≫ pbI.hom) (G.map_comp _ _)).trans
    ((Category.assoc _ _ _).trans
      ((congr_arg _
        (SheafOfModules.pullback_map_ιFree_comp_pullbackObjFreeIso_hom (φ := φ) (i := i))).trans
        (((Category.assoc _ _ _).symm.trans
          (congr_arg (· ≫ SheafOfModules.ιFree i) (pullback_unitSmul π (vR i)))).trans
          (Category.assoc _ _ _))))

/-- Canonical isomorphism `f^* (tilde (K →₀ R)) ≅ tilde (K →₀ S)` for `f = Spec.map π`. -/
noncomputable def pullbackSpecTildeFreeIso {R S : CommRingCat.{u}} (π : R ⟶ S) (K : Type u) :
    (Scheme.Modules.pullback (Spec.map π)).obj (tilde (ModuleCat.of R (K →₀ R))) ≅
      tilde (ModuleCat.of S (K →₀ S)) :=
  haveI : (Opens.map (Spec.map π).base).Final := opens_map_final (Spec.map π)
  haveI : (SheafOfModules.pushforward.{u} (Spec.map π).toRingCatSheafHom).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map π)).isRightAdjoint
  (SheafOfModules.pullback.{u} (Spec.map π).toRingCatSheafHom).mapIso (tildeFinsupp (R := R) K) ≪≫
    SheafOfModules.pullbackObjFreeIso (Spec.map π).toRingCatSheafHom K ≪≫
    (tildeFinsupp (R := S) K).symm

/-- Naturality of `pullbackSpecTildeFreeIso` on any matrix morphism between free modules. -/
lemma conj_inv_comm {C : Type*} [Category C] {X₁ Y₁ X₂ Y₂ Z₁ Z₂ X₂' Y₂' : C}
    (eX : X₁ ≅ Y₁) (pX : Y₁ ≅ Z₁) (dX : X₂ ≅ Z₁)
    (eY : X₂' ≅ Y₂) (pY : Y₂ ≅ Z₂) (dY : Y₂' ≅ Z₂)
    (r₁ : X₁ ⟶ X₂') (m₁ : Y₁ ⟶ Y₂) (r₂ : X₂ ⟶ Y₂') (m₂ : Z₁ ⟶ Z₂)
    (hm₁ : m₁ = eX.inv ≫ r₁ ≫ eY.hom)
    (hm₂ : m₂ = dX.inv ≫ r₂ ≫ dY.hom)
    (hc : m₁ ≫ pY.hom = pX.hom ≫ m₂) :
    (dX.hom ≫ pX.inv ≫ eX.inv) ≫ r₁ = r₂ ≫ (dY.hom ≫ pY.inv ≫ eY.inv) := by
  rw [hm₁, hm₂] at hc
  have h1 : pX.inv ≫ eX.inv ≫ r₁ = (dX.inv ≫ r₂ ≫ dY.hom) ≫ pY.inv ≫ eY.inv := by
    rw [← cancel_epi pX.hom, ← Category.assoc, pX.hom_inv_id, Category.id_comp,
      ← cancel_mono eY.hom, ← cancel_mono pY.hom]
    simpa only [Category.assoc, eY.inv_hom_id, pY.inv_hom_id, Category.comp_id] using hc
  rw [Category.assoc, Category.assoc, h1, ← Category.assoc dX.hom, ← Category.assoc dX.hom,
    dX.hom_inv_id, Category.id_comp]
  simp only [Category.assoc]

lemma pullbackSpecTildeFreeIso_comm {R S : CommRingCat.{u}} (π : R ⟶ S) {J I : Type u}
    (relR : ModuleCat.of R (J →₀ R) ⟶ ModuleCat.of R (I →₀ R))
    (relS : ModuleCat.of S (J →₀ S) ⟶ ModuleCat.of S (I →₀ S))
    (hmat : ∀ j : J, relS (Finsupp.single j 1) =
      Finsupp.mapRange π.hom (map_zero π.hom) (relR (Finsupp.single j 1))) :
    (pullbackSpecTildeFreeIso π J).inv ≫
        (Scheme.Modules.pullback (Spec.map π)).map (tilde.map relR) =
      tilde.map relS ≫ (pullbackSpecTildeFreeIso π I).inv := by
  have : (Opens.map (Spec.map π).base).Final := opens_map_final (Spec.map π)
  have : (SheafOfModules.pushforward.{u} (Spec.map π).toRingCatSheafHom).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map π)).isRightAdjoint
  let φ := (Spec.map π).toRingCatSheafHom
  let G := SheafOfModules.pullback.{u} φ
  let eRJ := tildeFinsupp (R := R) J
  let eRI := tildeFinsupp (R := R) I
  let eSJ := tildeFinsupp (R := S) J
  let eSI := tildeFinsupp (R := S) I
  let pbJ := SheafOfModules.pullbackObjFreeIso φ J
  let pbI := SheafOfModules.pullbackObjFreeIso φ I
  have h1 : G.map (tildeFreeMat relR) =
      (G.mapIso eRJ).inv ≫ G.map (tilde.map relR) ≫ (G.mapIso eRI).hom :=
    (G.map_comp _ _).trans (congr_arg (G.map eRJ.inv ≫ ·) (G.map_comp _ _))
  exact conj_inv_comm (G.mapIso eRJ) pbJ eSJ (G.mapIso eRI) pbI eSI
    (G.map (tilde.map relR)) (G.map (tildeFreeMat relR)) (tilde.map relS) (tildeFreeMat relS)
    h1 rfl (pullback_tildeFreeMat_comm π relR relS hmat)

noncomputable def cokernelIsoOfCommSq {C : Type*} [Category C] [HasZeroMorphisms C]
    {A₁ B₁ A₂ B₂ : C} {r₁ : A₁ ⟶ B₁} {r₂ : A₂ ⟶ B₂}
    {s₁ : CokernelCofork r₁} (hc₁ : IsColimit s₁)
    {s₂ : CokernelCofork r₂} (hc₂ : IsColimit s₂)
    (eA : A₁ ≅ A₂) (eB : B₁ ≅ B₂) (hsq : eA.inv ≫ r₁ = r₂ ≫ eB.inv) :
    s₁.pt ≅ s₂.pt where
  hom := hc₁.desc (CokernelCofork.ofπ (eB.hom ≫ s₂.π) (by
    have hsq' : r₁ ≫ eB.hom = eA.hom ≫ r₂ := by
      rw [← cancel_epi eA.inv, ← Category.assoc, hsq, Category.assoc, eB.inv_hom_id,
        Category.comp_id, eA.inv_hom_id_assoc]
    rw [← Category.assoc, hsq', Category.assoc, CokernelCofork.condition, comp_zero]))
  inv := hc₂.desc (CokernelCofork.ofπ (eB.inv ≫ s₁.π) (by
    rw [← Category.assoc, ← hsq, Category.assoc, CokernelCofork.condition, comp_zero]))
  hom_inv_id := Cofork.IsColimit.hom_ext hc₁ (by
    rw [← Category.assoc, Cofork.IsColimit.π_desc hc₁, CokernelCofork.π_ofπ,
      Category.assoc, Cofork.IsColimit.π_desc hc₂, CokernelCofork.π_ofπ,
      Iso.hom_inv_id_assoc, Category.comp_id])
  inv_hom_id := Cofork.IsColimit.hom_ext hc₂ (by
    rw [← Category.assoc, Cofork.IsColimit.π_desc hc₂, CokernelCofork.π_ofπ,
      Category.assoc, Cofork.IsColimit.π_desc hc₁, CokernelCofork.π_ofπ,
      Iso.inv_hom_id_assoc, Category.comp_id])

noncomputable def pullbackSpecTildeSyzIso (k : Type u) [Field k] (n : ℕ) :
    let R : CommRingCat.{u} := CommRingCat.of (MvPolynomial (Fin n) k)
    let S : CommRingCat.{u} := CommRingCat.of (MvPolynomial (Fin (n - 1)) k)
    let f : Spec S ⟶ Spec R := Spec.map (CommRingCat.ofHom (quotZeroHom k n))
    (Scheme.Modules.pullback f).obj (tilde (ModuleCat.of R (syzSubmod k n))) ≅
      tilde (ModuleCat.of S (quotSyz k n)) := by
  let R : CommRingCat.{u} := CommRingCat.of (MvPolynomial (Fin n) k)
  let S : CommRingCat.{u} := CommRingCat.of (MvPolynomial (Fin (n - 1)) k)
  let π := quotZeroHom k n
  let f : Spec S ⟶ Spec R := Spec.map (CommRingCat.ofHom π)
  let M : ModuleCat.{u} R := ModuleCat.of R (syzSubmod k n)
  let Q : ModuleCat.{u} S := ModuleCat.of S (quotSyz k n)
  let I := ULift.{u} (Fin n × Fin n)
  let J : Type u := ↑(syzRelFinset k n : Set ((Fin n × Fin n) →₀ MvPolynomial (Fin n) k))
  let eI_R : (I →₀ MvPolynomial (Fin n) k) ≃ₗ[MvPolynomial (Fin n) k]
      ((Fin n × Fin n) →₀ MvPolynomial (Fin n) k) :=
    Finsupp.lcongr Equiv.ulift (LinearEquiv.refl _ _)
  let eJ_R : (J →₀ MvPolynomial (Fin n) k) ≃ₗ[MvPolynomial (Fin n) k]
      (J →₀ MvPolynomial (Fin n) k) := LinearEquiv.refl _ _
  let eI_S : (I →₀ MvPolynomial (Fin (n - 1)) k) ≃ₗ[MvPolynomial (Fin (n - 1)) k]
      ((Fin n × Fin n) →₀ MvPolynomial (Fin (n - 1)) k) :=
    Finsupp.lcongr Equiv.ulift (LinearEquiv.refl _ _)
  let eJ_S : (J →₀ MvPolynomial (Fin (n - 1)) k) ≃ₗ[MvPolynomial (Fin (n - 1)) k]
      (J →₀ MvPolynomial (Fin (n - 1)) k) := LinearEquiv.refl _ _
  let relR : ModuleCat.of R (J →₀ MvPolynomial (Fin n) k) ⟶
      ModuleCat.of R (I →₀ MvPolynomial (Fin n) k) :=
    ModuleCat.ofHom (eI_R.symm.toLinearMap.comp
      ((Finsupp.linearCombination (MvPolynomial (Fin n) k) Subtype.val).comp eJ_R.toLinearMap))
  let genR : ModuleCat.of R (I →₀ MvPolynomial (Fin n) k) ⟶ M :=
    ModuleCat.ofHom
      ((Finsupp.linearCombination (MvPolynomial (Fin n) k) (koszulGen k n)).comp eI_R.toLinearMap)
  have hexR : Function.Exact relR genR := by
    intro x
    constructor
    · intro hx
      have hker : eI_R x ∈ LinearMap.ker
          (Finsupp.linearCombination (MvPolynomial (Fin n) k) (koszulGen k n)) := hx
      rw [← syzRelFinset_span k n,
        ← Subtype.range_coe
          (s := (syzRelFinset k n : Set ((Fin n × Fin n) →₀ MvPolynomial (Fin n) k))),
        ← Finsupp.range_linearCombination] at hker
      obtain ⟨y, hy⟩ := hker
      refine ⟨eJ_R.symm y, ?_⟩
      change eI_R.symm (Finsupp.linearCombination (MvPolynomial (Fin n) k) Subtype.val
        (eJ_R (eJ_R.symm y))) = x
      rw [eJ_R.apply_symm_apply, hy, eI_R.symm_apply_apply]
    · rintro ⟨y, rfl⟩
      have hmem : Finsupp.linearCombination (MvPolynomial (Fin n) k) Subtype.val (eJ_R y) ∈
          LinearMap.ker (Finsupp.linearCombination (MvPolynomial (Fin n) k) (koszulGen k n)) := by
        let sRel : Set ((Fin n × Fin n) →₀ MvPolynomial (Fin n) k) := ↑(syzRelFinset k n)
        have hr : LinearMap.range (Finsupp.linearCombination (MvPolynomial (Fin n) k)
            (Subtype.val : sRel → _)) = Submodule.span (MvPolynomial (Fin n) k) sRel :=
          (Finsupp.range_linearCombination _).trans
            (congr_arg (Submodule.span (MvPolynomial (Fin n) k))
              (Subtype.range_coe (s := sRel)))
        rw [← syzRelFinset_span k n, ← hr]
        exact ⟨eJ_R y, rfl⟩
      change (Finsupp.linearCombination (MvPolynomial (Fin n) k) (koszulGen k n))
        (eI_R (eI_R.symm _)) = 0
      rw [eI_R.apply_symm_apply]
      exact hmem
  have hsurjR : Function.Surjective genR := fun m ↦ by
    have hm : m ∈ LinearMap.range
        (Finsupp.linearCombination (MvPolynomial (Fin n) k) (koszulGen k n)) := by
      rw [Finsupp.range_linearCombination, span_koszulGen]
      trivial
    obtain ⟨x, rfl⟩ := hm
    exact ⟨eI_R.symm x, by simp [genR]⟩
  have hcompR : relR ≫ genR = 0 :=
    ModuleCat.hom_ext (LinearMap.ext fun x ↦ (hexR (relR x)).mpr ⟨x, rfl⟩)
  let hcolimR := ModuleCat.isColimitCokernelCofork relR genR hexR hsurjR
  haveI : PreservesColimitsOfSize.{0, 0} (tilde.functor (R := R)) :=
    Adjunction.leftAdjoint_preservesColimits tilde.adjunction
  haveI : PreservesColimitsOfSize.{0, 0} (Scheme.Modules.pullback f) :=
    Adjunction.leftAdjoint_preservesColimits (Scheme.Modules.pullbackPushforwardAdjunction f)
  let hcolimTildeR :=
    isColimitOfPreserves (tilde.functor (R := R) ⋙ Scheme.Modules.pullback f) hcolimR
  let relS : ModuleCat.of S (J →₀ MvPolynomial (Fin (n - 1)) k) ⟶
      ModuleCat.of S (I →₀ MvPolynomial (Fin (n - 1)) k) :=
    ModuleCat.ofHom
      (eI_S.symm.toLinearMap.comp ((syzRelMap k n).comp eJ_S.toLinearMap))
  let genS : ModuleCat.of S (I →₀ MvPolynomial (Fin (n - 1)) k) ⟶ Q :=
    ModuleCat.ofHom ((Submodule.mkQ (LinearMap.range (syzRelMap k n))).comp eI_S.toLinearMap)
  have hexS : Function.Exact relS genS := by
    intro x
    constructor
    · intro hx
      have hmem : eI_S x ∈ LinearMap.range (syzRelMap k n) :=
        (Submodule.Quotient.mk_eq_zero _).mp hx
      obtain ⟨y, hy⟩ := hmem
      refine ⟨eJ_S.symm y, ?_⟩
      change eI_S.symm (syzRelMap k n (eJ_S (eJ_S.symm y))) = x
      rw [eJ_S.apply_symm_apply, hy, eI_S.symm_apply_apply]
    · rintro ⟨y, rfl⟩
      change Submodule.Quotient.mk (eI_S (eI_S.symm (syzRelMap k n (eJ_S y)))) = 0
      rw [eI_S.apply_symm_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨eJ_S y, rfl⟩
  have hsurjS : Function.Surjective genS := fun q ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    refine ⟨eI_S.symm x, ?_⟩
    change Submodule.Quotient.mk (eI_S (eI_S.symm x)) = Submodule.Quotient.mk x
    rw [eI_S.apply_symm_apply]
  let hcolimS := ModuleCat.isColimitCokernelCofork relS genS hexS hsurjS
  haveI : PreservesColimitsOfSize.{0, 0} (tilde.functor (R := S)) :=
    Adjunction.leftAdjoint_preservesColimits tilde.adjunction
  let hcolimTildeS := isColimitOfPreserves (tilde.functor (R := S)) hcolimS
  let isoFree := fun K : Type u ↦ pullbackSpecTildeFreeIso (CommRingCat.ofHom π) K
  have hsq : (isoFree J).inv ≫ (Scheme.Modules.pullback f).map (tilde.map relR) =
      tilde.map relS ≫ (isoFree I).inv :=
    pullbackSpecTildeFreeIso_comm (CommRingCat.ofHom π) relR relS fun j ↦ by
      ext ⟨p⟩
      simp [relR, relS, eI_R, eJ_R, eI_S, eJ_S, syzRelMap, π]
  let hcolimR' := CokernelCofork.mapIsColimit _ hcolimR
    (tilde.functor (R := R) ⋙ Scheme.Modules.pullback f)
  let hcolimS' := CokernelCofork.mapIsColimit _ hcolimS (tilde.functor (R := S))
  exact cokernelIsoOfCommSq hcolimR' hcolimS' (isoFree J) (isoFree I) hsq

lemma basePoint_mem_hyperplane (k : Type u) [Field k] {n : ℕ} (hn : 3 ≤ n) :
    basePoint k n ∈
      (hyperplaneClosed k n (MvPolynomial.X 0) : Set (projSpace k n)) := by
  let := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
  change ({MvPolynomial.X (0 : Fin (n + 1))} : Set (MvPolynomial (Fin (n + 1)) k)) ⊆
    ((basePoint k n).asHomogeneousIdeal.toIdeal : Set (MvPolynomial (Fin (n + 1)) k))
  rw [Set.singleton_subset_iff]
  have h0 : (0 : Fin (n + 1)) = (⟨0, by omega⟩ : Fin n).castSucc := rfl
  rw [h0]
  exact Ideal.subset_span ⟨⟨0, by omega⟩, rfl⟩

/-- Preimage of `V_+(X_0)` under `lastChartι k n` is `V(Y_0) ⊆ Spec k[Y_0, ..., Y_{n-1}]`. -/
lemma lastChartι_preimage_hyperplane (k : Type u) [Field k] {n : ℕ} (hn : 3 ≤ n) :
    lastChartι k n ⁻¹'
      (hyperplaneClosed k n (MvPolynomial.X 0) : Set (projSpace k n)) =
      PrimeSpectrum.zeroLocus
        ({MvPolynomial.X (⟨0, by omega⟩ : Fin n)} : Set (MvPolynomial (Fin n) k)) := by
  let := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
  let R : CommRingCat.{u} := CommRingCat.of (MvPolynomial (Fin n) k)
  let j := lastChartι k n
  let := lastChartι_isOpenImmersion k n
  let i0 : Fin n := ⟨0, by omega⟩
  have h0 : (0 : Fin (n + 1)) = i0.castSucc := rfl
  have hcompl : (hyperplaneClosed k n (MvPolynomial.X 0) : Set (projSpace k n))ᶜ =
      (stdOpen k n i0.castSucc : Set (projSpace k n)) := by
    ext q
    simp only [Set.mem_compl_iff, SetLike.mem_coe, stdOpen, h0]
    exact not_congr (by
      change ({MvPolynomial.X i0.castSucc} : Set (MvPolynomial (Fin (n + 1)) k)) ⊆
        (q.asHomogeneousIdeal.toIdeal : Set _) ↔ _
      exact Set.singleton_subset_iff)
  apply compl_inj_iff.mp
  change (j ⁻¹' (hyperplaneClosed k n (MvPolynomial.X 0) : Set (projSpace k n))ᶜ) = _
  rw [hcompl]
  have hbasic_compl : (PrimeSpectrum.zeroLocus
      ({(MvPolynomial.X i0 : MvPolynomial (Fin n) k)} : Set (MvPolynomial (Fin n) k)))ᶜ =
      (PrimeSpectrum.basicOpen (MvPolynomial.X i0 : MvPolynomial (Fin n) k) :
        Set (PrimeSpectrum (MvPolynomial (Fin n) k))) := by
    ext x; exact not_congr Set.singleton_subset_iff
  refine Eq.trans ?_ hbasic_compl.symm
  have hfac : j = Spec.map (CommRingCat.ofHom (awayEquivMvPoly k n (Fin.last n)).toRingHom) ≫
      Proj.awayι (polyGraded k n) (MvPolynomial.X (Fin.last n))
        (MvPolynomial.isHomogeneous_X k (Fin.last n)) Nat.one_pos := by
    exact Category.assoc
      (Scheme.Spec.mapIso (awayEquivMvPoly k n (Fin.last n)).symm.toCommRingCatIso.op).inv
      (Proj.basicOpenIsoSpec (polyGraded k n) (MvPolynomial.X (Fin.last n))
        (show MvPolynomial.X (Fin.last n) ∈ polyGraded k n 1 from
          MvPolynomial.isHomogeneous_X k (Fin.last n)) Nat.one_pos).inv
      (stdOpen k n (Fin.last n)).ι
  change (j ⁻¹ᵁ stdOpen k n i0.castSucc : Set (Spec R)) = _
  rw [hfac]
  have hpre_away := Proj.awayι_preimage_basicOpen (polyGraded k n)
    (f := MvPolynomial.X (Fin.last n))
    (MvPolynomial.isHomogeneous_X k (Fin.last n)) Nat.one_pos
    (g := MvPolynomial.X i0.castSucc)
    (MvPolynomial.isHomogeneous_X k i0.castSucc) Nat.one_pos
  change ((Spec.map (CommRingCat.ofHom (awayEquivMvPoly k n (Fin.last n)).toRingHom)) ⁻¹ᵁ
    ((Proj.awayι (polyGraded k n) (MvPolynomial.X (Fin.last n)) _ Nat.one_pos) ⁻¹ᵁ
      Proj.basicOpen (polyGraded k n) (MvPolynomial.X i0.castSucc)) : Set (Spec R)) = _
  rw [hpre_away]
  have helem : HomogeneousLocalization.Away.isLocalizationElem
      (𝒜 := polyGraded k n)
      (MvPolynomial.isHomogeneous_X k (Fin.last n))
      (MvPolynomial.isHomogeneous_X k i0.castSucc) =
      coordRatioAway k n (Fin.last n) i0.castSucc := by
    ext
    dsimp only [HomogeneousLocalization.Away.isLocalizationElem, HomogeneousLocalization.Away.mk,
      coordRatioAway]
    rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk]
    let xn : MvPolynomial (Fin (n + 1)) k := MvPolynomial.X (Fin.last n)
    let d1 : Submonoid.powers xn := ⟨xn ^ 1, ⟨1, rfl⟩⟩
    let d2 : Submonoid.powers xn := ⟨xn, ⟨1, pow_one xn⟩⟩
    change Localization.mk (MvPolynomial.X i0.castSucc ^ 1) d1 =
      Localization.mk (MvPolynomial.X i0.castSucc) d2
    have hd : d1 = d2 := Subtype.ext (pow_one xn)
    rw [pow_one, hd]
  rw [helem]
  ext p
  simp only [SetLike.mem_coe]
  change awayEquivMvPoly k n (Fin.last n) (coordRatioAway k n (Fin.last n) i0.castSucc) ∉
      p.asIdeal ↔ MvPolynomial.X i0 ∉ p.asIdeal
  rw [awayEquivMvPoly_last_ratio]

/-- Given a commutative square `openChart ≫ ι = πMap ≫ chartι` with `openChart` and `chartι`
open immersions, `((pullback ι).obj E).restrict openChart` is isomorphic to
`(pullback πMap).obj (E.restrict chartι)`. -/
noncomputable def restrictPullbackCommIso {W Y V X : Scheme.{u}}
    (openChart : W ⟶ Y) [IsOpenImmersion openChart] (ι : Y ⟶ X)
    (πMap : W ⟶ V) (chartι : V ⟶ X) [IsOpenImmersion chartι]
    (hcomm : openChart ≫ ι = πMap ≫ chartι) (E : X.Modules) :
    ((Scheme.Modules.pullback ι).obj E).restrict openChart ≅
      (Scheme.Modules.pullback πMap).obj (E.restrict chartι) :=
  (Scheme.Modules.restrictFunctorIsoPullback openChart).app ((Scheme.Modules.pullback ι).obj E) ≪≫
    (Scheme.Modules.pullbackComp openChart ι).app E ≪≫
    (Scheme.Modules.pullbackCongr hcomm).app E ≪≫
    ((Scheme.Modules.pullbackComp πMap chartι).app E).symm ≪≫
    (Scheme.Modules.pullback πMap).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback chartι).symm.app E)

/-- Construct a ring isomorphism `Γ(X, U) ⧸ J ≃+* S` from a surjective ring map `q : R →+* S`
and a ring equivalence `θ : Γ(X, U) ≃+* R` with `Ideal.map θ J = RingHom.ker q`. -/
noncomputable def quotRingEquivOfMapEqKer {A R S : Type u} [CommRing A] [CommRing R] [CommRing S]
    (J : Ideal A) (θ : A ≃+* R) (q : R →+* S) (hq : Function.Surjective q)
    (hmap : Ideal.map θ.toRingHom J = RingHom.ker q) :
    { e : (A ⧸ J) ≃+* S // ∀ a : A, e (Ideal.Quotient.mk J a) = q (θ a) } := by
  have hker : RingHom.ker (q.comp θ.toRingHom) = J := by
    ext a
    rw [RingHom.mem_ker, RingHom.comp_apply, ← RingHom.mem_ker, ← hmap]
    exact ⟨fun h ↦ by
      obtain ⟨b, hb, hba⟩ := (Ideal.mem_map_iff_of_surjective _ θ.surjective).mp h
      exact θ.injective hba ▸ hb,
      fun h ↦ Ideal.mem_map_of_mem θ.toRingHom h⟩
  exact ⟨(Ideal.quotEquivOfEq hker.symm).trans
    (RingHom.quotientKerEquivOfSurjective (hq.comp θ.surjective)), fun _ ↦ rfl⟩

/-- Pull back a vanishing ideal along a ring isomorphism `θ : Γ(X, U) ≃+* B` when the
corresponding `Spec B ⟶ X` pulls `Z` back to `zeroLocus {b}` for a prime ideal `(b)`. -/
lemma vanishingIdeal_map_eq_span {X : Scheme.{u}} (Z : TopologicalSpace.Closeds X)
    (Uaff : X.affineOpens) {B : Type u} [CommRing B]
    (specIso : Spec (CommRingCat.of B) ≅ Spec Γ(X, Uaff.1))
    (θ : Γ(X, Uaff.1) ≃+* B)
    (hθ : Spec.map (CommRingCat.ofHom θ.toRingHom) = specIso.hom)
    (b : B) (hprime : (Ideal.span ({b} : Set B)).IsPrime)
    (hpre : specIso.hom ⁻¹' (Uaff.2.fromSpec ⁻¹' (Z : Set X)) =
      PrimeSpectrum.zeroLocus ({b} : Set B)) :
    Ideal.map θ.toRingHom ((Scheme.IdealSheafData.vanishingIdeal Z).ideal Uaff) =
      Ideal.span ({b} : Set B) := by
  have hvan : PrimeSpectrum.vanishingIdeal (PrimeSpectrum.zeroLocus ({b} : Set B)) =
      Ideal.span ({b} : Set B) := by
    rw [← PrimeSpectrum.zeroLocus_span, PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical,
      hprime.isRadical.radical]
  have hmem_map : ∀ (a : Γ(X, Uaff.1)) (p : Spec (CommRingCat.of B)),
      a ∈ (specIso.hom p).asIdeal ↔ θ a ∈ p.asIdeal := fun a p ↦ by
    rw [← hθ]; rfl
  change Ideal.map θ.toRingHom
    (PrimeSpectrum.vanishingIdeal (Uaff.2.fromSpec ⁻¹' (Z : Set X))) = _
  rw [← hvan, ← hpre]
  ext f
  rw [Ideal.mem_map_iff_of_surjective θ.toRingHom θ.surjective]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, ha, rfl⟩
    refine (@PrimeSpectrum.mem_vanishingIdeal B _ _ _).mpr fun p hp ↦
      (hmem_map a p).mp ((@PrimeSpectrum.mem_vanishingIdeal Γ(X, Uaff.1) _ _ a).mp ha
        (specIso.hom p) hp)
  · intro hf
    refine ⟨θ.symm f, (@PrimeSpectrum.mem_vanishingIdeal Γ(X, Uaff.1) _ _ _).mpr fun q hq ↦ ?_,
      θ.apply_symm_apply f⟩
    let p : Spec (CommRingCat.of B) := specIso.inv q
    have hpq : specIso.hom p = q := by
      change (specIso.inv ≫ specIso.hom) q = q
      rw [specIso.inv_hom_id]
      rfl
    have hpf : f ∈ p.asIdeal :=
      (@PrimeSpectrum.mem_vanishingIdeal B _ _ f).mp hf p
        (show specIso.hom p ∈ Uaff.2.fromSpec ⁻¹' (Z : Set X) by rwa [hpq])
    rw [← hpq, hmem_map, θ.apply_symm_apply]
    exact hpf

/-- Commutativity of the open affine chart of `I.subscheme` with `I.subschemeι`. -/
lemma subscheme_openChart_comm {X : Scheme.{u}} (I : X.IdealSheafData)
    (Uaff : X.affineOpens) {R Rbar : CommRingCat.{u}}
    (specIso : Spec R ≅ Spec Γ(X, Uaff.1))
    (chartι : Spec R ⟶ X) (hfac : specIso.hom ≫ Uaff.2.fromSpec = chartι)
    (qMap : Spec Rbar ⟶ Spec (CommRingCat.of (Γ(X, Uaff.1) ⧸ I.ideal Uaff)))
    (πMap : Spec Rbar ⟶ Spec R)
    (hsq : qMap ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal Uaff))) =
      πMap ≫ specIso.hom) :
    (qMap ≫ I.subschemeCover.f Uaff) ≫ I.subschemeι = πMap ≫ chartι := by
  have hglue : I.glueDataObjι Uaff ≫ Uaff.1.ι =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal Uaff))) ≫ Uaff.2.fromSpec := rfl
  refine (Category.assoc qMap (I.subschemeCover.f Uaff) I.subschemeι).trans ?_
  refine (congr_arg (qMap ≫ ·)
    ((I.subschemeCover_map_subschemeι Uaff).trans hglue)).trans ?_
  rw [← Category.assoc, hsq, Category.assoc, hfac]

/-- Construct the affine open immersion `Spec S ⟶ (vanishingIdeal Z).subscheme` fitting into
a commutative square with `Spec.map (ofHom q) ≫ chartι` when `Z` pulls back to `V(b)` for a
prime principal ideal `(b) = ker q`. -/
lemma exists_affine_subscheme_openChart {X : Scheme.{u}} (Z : TopologicalSpace.Closeds X)
    (U : X.Opens) (hAff : IsAffineOpen U) {B C : Type u} [CommRing B] [CommRing C]
    (chartIso : U.toScheme ≅ Spec (CommRingCat.of B))
    (chartι : Spec (CommRingCat.of B) ⟶ X) (hchartι : chartι = chartIso.inv ≫ U.ι)
    (q : B →+* C) (hq : Function.Surjective q) (b : B)
    (hker : RingHom.ker q = Ideal.span ({b} : Set B))
    (hprime : (Ideal.span ({b} : Set B)).IsPrime)
    (hpre : chartι ⁻¹' (Z : Set X) =
      (PrimeSpectrum.zeroLocus ({b} : Set B) : Set (Spec (CommRingCat.of B)))) :
    ∃ (openChart : Spec (CommRingCat.of C) ⟶
        (Scheme.IdealSheafData.vanishingIdeal Z).subscheme),
      IsOpenImmersion openChart ∧
        openChart ≫ (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι =
          Spec.map (CommRingCat.ofHom q) ≫ chartι := by
  let Rb : CommRingCat.{u} := CommRingCat.of B
  let Rc : CommRingCat.{u} := CommRingCat.of C
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  let Uaff : X.affineOpens := ⟨U, hAff⟩
  let specIso : Spec Rb ≅ Spec Γ(X, Uaff.1) := chartIso.symm ≪≫ hAff.isoSpec
  have hspec_fac : specIso.hom ≫ Uaff.2.fromSpec = chartι := by
    change (chartIso.inv ≫ hAff.isoSpec.hom) ≫ hAff.fromSpec = chartι
    simp [IsAffineOpen.isoSpec_hom, hchartι]
  let ffSpec := Functor.FullyFaithful.ofFullyFaithful Scheme.Spec
  let θ : Γ(X, Uaff.1) ≃+* B := (ffSpec.preimageIso specIso).unop.commRingCatIsoToRingEquiv
  have hθ_hom : Spec.map (CommRingCat.ofHom θ.toRingHom) = specIso.hom :=
    ffSpec.map_preimage specIso.hom
  have hideal : Ideal.map θ.toRingHom (I.ideal Uaff) = Ideal.span ({b} : Set B) :=
    vanishingIdeal_map_eq_span Z Uaff specIso θ hθ_hom b hprime (by
      rw [← Set.preimage_comp, ← TopCat.coe_comp, ← Scheme.Hom.comp_base, hspec_fac]
      exact hpre)
  obtain ⟨qEquiv, hq_mk⟩ := quotRingEquivOfMapEqKer (I.ideal Uaff) θ q hq
    (hideal.trans hker.symm)
  let qIso : Spec Rc ≅ Spec (CommRingCat.of (Γ(X, Uaff.1) ⧸ I.ideal Uaff)) :=
    Scheme.Spec.mapIso qEquiv.toCommRingCatIso.op
  have hopen_q : IsOpenImmersion qIso.hom := inferInstance
  have hopen_cov : IsOpenImmersion (I.subschemeCover.f Uaff) := I.subschemeCover.map_prop Uaff
  refine ⟨qIso.hom ≫ I.subschemeCover.f Uaff,
    @IsOpenImmersion.comp _ _ _ qIso.hom (I.subschemeCover.f Uaff) hopen_q hopen_cov, ?_⟩
  have hsq : qIso.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal Uaff))) =
      Spec.map (CommRingCat.ofHom q) ≫ specIso.hom := by
    rw [← hθ_hom]
    change Spec.map (CommRingCat.ofHom qEquiv.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal Uaff))) =
      Spec.map (CommRingCat.ofHom q) ≫ Spec.map (CommRingCat.ofHom θ.toRingHom)
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congr_arg Spec.map (CommRingCat.hom_ext (RingHom.ext hq_mk))
  exact subscheme_openChart_comm I Uaff specIso chartι hspec_fac qIso.hom
    (Spec.map (CommRingCat.ofHom q)) hsq

/-- Transfer non-surjectivity of `toBidualApp` on `⊤` from a retract of a sheaf isomorphic to
the pullback of `E.restrict chartι`, along a commutative open-chart square. -/
lemma not_isReflexive_of_openChart_comm {X : Scheme.{u}}
    (I : X.IdealSheafData) (E : X.Modules) {R Rbar : CommRingCat.{u}}
    (openChart : Spec Rbar ⟶ I.subscheme) [IsOpenImmersion openChart]
    (πMap : Spec Rbar ⟶ Spec R) (chartι : Spec R ⟶ X) [IsOpenImmersion chartι]
    (hcomm : openChart ≫ I.subschemeι = πMap ≫ chartι)
    (F₀ : (Spec R).Modules) (syzIso : F₀ ≅ E.restrict chartι)
    (Q₀ M₀ : (Spec Rbar).Modules)
    (pbIso : (Scheme.Modules.pullback πMap).obj F₀ ≅ Q₀)
    (β : M₀ ⟶ Q₀) (α : Q₀ ⟶ M₀) (hret : β ≫ α = 𝟙 M₀)
    (hnot : ¬ Function.Surjective (toBidualApp M₀ ⊤)) :
    ¬ IsReflexive ((Scheme.Modules.pullback I.subschemeι).obj E) := fun hRefl ↦
  let EH := (Scheme.Modules.pullback I.subschemeι).obj E
  have h1 : Function.Bijective (toBidualApp (EH.restrict openChart) ⊤) :=
    (toBidual_restrict_openImmersion openChart EH ⊤).mpr (hRefl.2 (openChart ''ᵁ ⊤))
  have h2 : Function.Bijective
      (toBidualApp ((Scheme.Modules.pullback πMap).obj (E.restrict chartι)) ⊤) :=
    toBidual_bijective_of_iso
      (restrictPullbackCommIso openChart I.subschemeι πMap chartι hcomm E) ⊤ h1
  have h3 : Function.Bijective (toBidualApp ((Scheme.Modules.pullback πMap).obj F₀) ⊤) :=
    toBidual_bijective_of_iso ((Scheme.Modules.pullback πMap).mapIso syzIso.symm) ⊤ h2
  have h4 : Function.Bijective (toBidualApp Q₀ ⊤) :=
    toBidual_bijective_of_iso pbIso ⊤ h3
  hnot (toBidual_retract_surj β α hret ⊤ h4.2)

lemma not_isReflexive_of_affineSyzChart (k : Type u) [Field k] {n : ℕ} (hn : 3 ≤ n)
    {X : Scheme.{u}} (Z : TopologicalSpace.Closeds X) (E : X.Modules)
    (U : X.Opens) (hAff : IsAffineOpen U)
    (chartIso : U.toScheme ≅ Spec (CommRingCat.of (MvPolynomial (Fin n) k)))
    (chartι : Spec (CommRingCat.of (MvPolynomial (Fin n) k)) ⟶ X)
    [IsOpenImmersion chartι]
    (hchartι : chartι = chartIso.inv ≫ U.ι)
    (hpre : chartι ⁻¹' (Z : Set X) =
      (PrimeSpectrum.zeroLocus
        ({MvPolynomial.X (⟨0, by omega⟩ : Fin n)} : Set (MvPolynomial (Fin n) k)) :
        Set (Spec (CommRingCat.of (MvPolynomial (Fin n) k)))))
    (syzIso : tilde (ModuleCat.of (CommRingCat.of (MvPolynomial (Fin n) k)) (syzSubmod k n)) ≅
      E.restrict chartι) :
    ¬ IsReflexive
      ((Scheme.Modules.pullback (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι).obj E) := by
  have hprime :
      (Ideal.span ({MvPolynomial.X (⟨0, by omega⟩ : Fin n)} :
        Set (MvPolynomial (Fin n) k))).IsPrime := by
    rw [← ker_quotZeroHom k (by omega)]
    refine ⟨fun htop ↦ ?_, fun {a b} hab ↦ ?_⟩
    · have := RingHom.mem_ker.mp (htop ▸ Submodule.mem_top : (1 : MvPolynomial _ k) ∈ _)
      rw [map_one] at this; exact one_ne_zero this
    · rw [RingHom.mem_ker, map_mul] at hab
      exact (mul_eq_zero.mp hab).imp RingHom.mem_ker.mpr RingHom.mem_ker.mpr
  obtain ⟨openChart, hOpen, hcomm⟩ := exists_affine_subscheme_openChart Z U hAff chartIso
    chartι hchartι (quotZeroHom k n) (quotZeroHom_surjective k (by omega))
    (MvPolynomial.X (⟨0, by omega⟩ : Fin n)) (ker_quotZeroHom k (by omega)) hprime hpre
  obtain ⟨α, β, hαβ⟩ := quotSyz_has_retract k hn
  let Rbar : CommRingCat.{u} := CommRingCat.of (MvPolynomial (Fin (n - 1)) k)
  have hret : tilde.map (ModuleCat.ofHom β) ≫ tilde.map (ModuleCat.ofHom α) =
      𝟙 (tilde (ModuleCat.of Rbar (maxId k (n - 1)))) := by
    rw [← tilde.map_comp, ← ModuleCat.ofHom_comp, hαβ, ModuleCat.ofHom_id, tilde.map_id]
  exact @not_isReflexive_of_openChart_comm _ (Scheme.IdealSheafData.vanishingIdeal Z) E _ Rbar
    openChart hOpen (Spec.map (CommRingCat.ofHom (quotZeroHom k n))) chartι _ hcomm
    _ syzIso _ _ (pullbackSpecTildeSyzIso k n)
    (tilde.map (ModuleCat.ofHom β)) (tilde.map (ModuleCat.ofHom α)) hret
    (tilde_maxId_not_toBidual_surj k (m := n - 1) (by omega))

/-- For every `n ≥ 3`, pulling back `syzSheaf k n` to the hyperplane `V_+(X_0)` is not
reflexive. -/
lemma not_isReflexive_hyperplanePullback (k : Type u) [Field k] {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsReflexive
      ((Scheme.Modules.pullback (hyperplaneInclusion k n (MvPolynomial.X 0))).obj
        (syzSheaf k n)) := by
  let := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
  let := lastChartι_isOpenImmersion k n
  exact not_isReflexive_of_affineSyzChart k hn
    (hyperplaneClosed k n (MvPolynomial.X 0)) (syzSheaf k n)
    (stdOpen k n (Fin.last n))
    (Proj.isAffineOpen_basicOpen (polyGraded k n) (MvPolynomial.X (Fin.last n))
      (MvPolynomial.isHomogeneous_X k (Fin.last n)) Nat.one_pos)
    (lastChartIso k n) (lastChartι k n) rfl
    (lastChartι_preimage_hyperplane k hn)
    (syzSheafRestrictLastIso k n)

end HyperplaneDisproof

end Mo379491Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_379491.main) := by
  intro hmain
  obtain ⟨N, hN⟩ := hmain (AlgebraicClosure (ULift ℚ))
  let n : ℕ := max N 3
  have hn3 : 3 ≤ n := le_max_right N 3
  exact Mo379491Proof.not_isReflexive_hyperplanePullback (AlgebraicClosure (ULift ℚ)) hn3
    (hN n (le_max_left N 3)
      (Mo379491Proof.syzSheaf _ n)
      (Mo379491Proof.syzSheaf_isReflexive _ hn3)
      (Mo379491Proof.basePoint _ n)
      (Mo379491Proof.basePoint_isClosed _ n)
      (Mo379491Proof.syzSheaf_isVectorBundleOutside _ n)
      (MvPolynomial.X 0)
      (MvPolynomial.isHomogeneous_X _ 0)
      (MvPolynomial.X_ne_zero 0)
      (Mo379491Proof.basePoint_mem_hyperplane _ hn3))
