import OMAStatements.S_arxiv_1804_02424
import Mathlib

namespace OMA_H_S
open scoped nonZeroDivisors
open OMA.S_arxiv_1804_02424

variable {A K : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]

lemma dual_unit (I : (FractionalIdeal A⁰ K)ˣ) :
    divDual (I : FractionalIdeal A⁰ K) = ((I⁻¹ : (FractionalIdeal A⁰ K)ˣ) : FractionalIdeal A⁰ K) := by
  unfold divDual
  exact (FractionalIdeal.right_inverse_eq K _ _ I.mul_inv).symm

lemma unit_divisorial (I : (FractionalIdeal A⁰ K)ˣ) :
    IsDivisorial (I : FractionalIdeal A⁰ K) := by
  refine ⟨I.ne_zero, ?_⟩
  unfold divClose
  rw [dual_unit, dual_unit, inv_inv]

lemma unit_principal [IsLocalRing A] (I : (FractionalIdeal A⁰ K)ˣ) :
    I ∈ (toPrincipalIdeal A K).range := by
  classical
  have h := I.mul_inv
  have : ∃ x ∈ (I : FractionalIdeal A⁰ K), ∃ y ∈ ((I⁻¹ : (FractionalIdeal A⁰ K)ˣ) : FractionalIdeal A⁰ K), ∃ u : Aˣ, x * y = algebraMap A K u := by
    by_contra hc
    push Not at hc
    have key : ∀ z ∈ (I : FractionalIdeal A⁰ K) * ((I⁻¹ : (FractionalIdeal A⁰ K)ˣ) : FractionalIdeal A⁰ K), ∃ a ∈ IsLocalRing.maximalIdeal A, algebraMap A K a = z := by
      intro z hz
      refine FractionalIdeal.mul_induction_on hz ?_ ?_
      · intro x hx y hy
        have hxy : x * y ∈ (1 : FractionalIdeal A⁰ K) := by
          rw [← h]; exact FractionalIdeal.mul_mem_mul hx hy
        obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff _).1 hxy
        refine ⟨a, ?_, ha⟩
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        rintro ⟨u, rfl⟩
        exact hc x hx y hy u ha.symm
      · rintro x y ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a + b, add_mem ha hb, map_add _ _ _⟩
    obtain ⟨a, ha, ha1⟩ := key 1 (by rw [h]; exact FractionalIdeal.one_mem_one _)
    have : a = 1 := IsFractionRing.injective A K (by rw [ha1, map_one])
    subst this
    exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).2 ha)
  obtain ⟨x, hx, y, hy, u, hu⟩ := this
  have hu0 : algebraMap A K u ≠ 0 := (u.isUnit.map (algebraMap A K)).ne_zero
  have hx0 : x ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hu; exact hu0 hu.symm
  refine ⟨Units.mk0 x hx0, ?_⟩
  apply Units.ext
  rw [coe_toPrincipalIdeal]
  apply le_antisymm
  · exact FractionalIdeal.spanSingleton_le_iff_mem.2 hx
  · intro z hz
    have hzy : z * y ∈ (1 : FractionalIdeal A⁰ K) := by
      rw [← h]; exact FractionalIdeal.mul_mem_mul hz hy
    obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff _).1 hzy
    change z ∈ FractionalIdeal.spanSingleton A⁰ x
    rw [FractionalIdeal.mem_spanSingleton]
    refine ⟨a * ↑u⁻¹, ?_⟩
    rw [Algebra.smul_def, map_mul]
    have h1 : algebraMap A K ↑u⁻¹ * algebraMap A K u = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    calc algebraMap A K a * algebraMap A K ↑u⁻¹ * x
        = (z * y) * algebraMap A K ↑u⁻¹ * x := by rw [ha]
      _ = z * (algebraMap A K ↑u⁻¹ * (x * y)) := by ring
      _ = z := by rw [hu, h1, mul_one]

lemma mne (X Y : FractionalIdeal A⁰ K) (hX : X ≠ 0) (hY : Y ≠ 0) : X * Y ≠ 0 := by
  intro h0
  have nz : ∀ Z : FractionalIdeal A⁰ K, Z ≠ 0 → ∃ z ∈ Z, z ≠ 0 := by
    intro Z hZ
    by_contra hc
    push Not at hc
    apply hZ
    exact FractionalIdeal.eq_zero_iff.2 hc
  obtain ⟨x, hx, x0⟩ := nz X hX
  obtain ⟨y, hy, y0⟩ := nz Y hY
  have := FractionalIdeal.mul_mem_mul hx hy
  rw [h0, FractionalIdeal.mem_zero_iff] at this
  exact mul_ne_zero x0 y0 this

lemma dual_ne (I : FractionalIdeal A⁰ K) (h : I ≠ 0) : divDual I ≠ 0 := by
  unfold divDual
  obtain ⟨d, hd, hd'⟩ := I.isFractional
  intro h0
  have : algebraMap A K d ∈ (1 / I : FractionalIdeal A⁰ K) := by
    rw [FractionalIdeal.mem_div_iff_of_ne_zero h]
    intro y hy
    obtain ⟨a, ha⟩ := hd' y hy
    rw [FractionalIdeal.mem_one_iff]
    exact ⟨a, by rw [ha, Algebra.smul_def]⟩
  rw [h0, FractionalIdeal.mem_zero_iff] at this
  exact nonZeroDivisors.ne_zero hd (IsFractionRing.injective A K (by rw [this, map_zero]))

lemma le_dual (I J : FractionalIdeal A⁰ K) (h : J ≠ 0) : I ≤ divDual J ↔ I * J ≤ 1 :=
  FractionalIdeal.le_div_iff_mul_le h

lemma le_close (I : FractionalIdeal A⁰ K) (h : I ≠ 0) : I ≤ divClose I := by
  unfold divClose
  rw [le_dual _ _ (dual_ne I h), mul_comm]
  exact (le_dual _ _ h).1 le_rfl

lemma dual_close (I : FractionalIdeal A⁰ K) (h : I ≠ 0) : divDual (divClose I) = divDual I := by
  have hc : divClose I ≠ 0 := dual_ne _ (dual_ne _ h)
  apply le_antisymm
  · rw [le_dual _ _ h]
    exact le_trans (mul_le_mul_right (le_close I h) _) ((le_dual _ _ hc).1 le_rfl)
  · exact le_close _ (dual_ne _ h)

lemma close_mul (X Y : FractionalIdeal A⁰ K) (hX : X ≠ 0) (hY : Y ≠ 0) :
    divClose (divClose X * Y) = divClose (X * Y) := by
  have hc : divClose X ≠ 0 := dual_ne _ (dual_ne _ hX)
  have key : ∀ Z : FractionalIdeal A⁰ K, Z ≠ 0 → ∀ T : FractionalIdeal A⁰ K,
      (T ≤ divDual (Z * Y) ↔ T * Y ≤ divDual Z) := by
    intro Z hZ T
    rw [le_dual _ _ (mne _ _ hZ hY), le_dual _ _ hZ, mul_assoc, mul_comm Y Z]
  have : divDual (divClose X * Y) = divDual (X * Y) := by
    apply eq_of_forall_le_iff
    intro T
    rw [key _ hc, key _ hX, dual_close X hX]
  unfold divClose at this ⊢
  rw [this]

end OMA_H_S

open scoped nonZeroDivisors TensorProduct
open OMA.S_arxiv_1804_02424 OMA_H_S

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_02424.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A K _ _ _ _ _
    refine ⟨fun I => ⟨dual_unit I, unit_divisorial I⟩, ?_⟩
    intro _
    refine ⟨unit_principal, ?_⟩
    refine ⟨fun a b => ?_⟩
    have : ∀ c : ClassGroup A, c = 1 := by
      intro c
      refine ClassGroup.induction (FractionRing A) (fun I => ?_) c
      exact (ClassGroup.mk_eq_one_iff (K := FractionRing A)).2 (by
        obtain ⟨x, hx⟩ := unit_principal (K := FractionRing A) I
        rw [← hx, coe_toPrincipalIdeal, FractionalIdeal.coe_spanSingleton]
        exact ⟨⟨_, rfl⟩⟩)
    rw [this a, this b]
  · intro A K _ _ _ _ _ _ W hdiv h1 hmul hdual hunit
    classical
    have ne : ∀ I : W, I.1 ≠ 0 := fun I => (hdiv _ I.2).1
    let mulI : Mul W := ⟨fun I J => ⟨divClose (I.1 * J.1), hmul _ I.2 _ J.2⟩⟩
    let oneI : One W := ⟨⟨1, h1⟩⟩
    let invI : Inv W := ⟨fun I => ⟨divDual I.1, (hdual _ I.2).1⟩⟩
    have massoc : ∀ a b c : W, a * b * c = a * (b * c) := by
      intro a b c
      apply Subtype.ext
      change divClose (divClose (a.1 * b.1) * c.1) = divClose (a.1 * divClose (b.1 * c.1))
      rw [close_mul _ _ (mne _ _ (ne a) (ne b)) (ne c), mul_comm a.1 (divClose _),
        close_mul _ _ (mne _ _ (ne b) (ne c)) (ne a), mul_comm (b.1 * c.1), mul_assoc]
    have mone : ∀ a : W, 1 * a = a := by
      intro a
      apply Subtype.ext
      change divClose (1 * a.1) = a.1
      rw [one_mul]; exact (hdiv _ a.2).2
    have minv : ∀ a : W, a⁻¹ * a = 1 := by
      intro a
      apply Subtype.ext
      change divClose (divDual a.1 * a.1) = 1
      rw [mul_comm]; exact (hdual _ a.2).2
    have mcomm : ∀ a b : W, a * b = b * a := by
      intro a b
      apply Subtype.ext
      change divClose (a.1 * b.1) = divClose (b.1 * a.1)
      rw [mul_comm]
    let G : Group W := Group.ofLeftAxioms massoc mone minv
    let inst : CommGroup W := { G with mul_comm := mcomm }
    refine ⟨inst, ?_⟩
    intro _
    refine ⟨fun _ _ => rfl, rfl, ?_⟩
    have prinU : ∀ x : Kˣ, IsUnit (FractionalIdeal.spanSingleton A⁰ (x : K)) := by
      intro x
      exact ⟨toPrincipalIdeal A K x, coe_toPrincipalIdeal x⟩
    have uprin : ∀ I : FractionalIdeal A⁰ K, IsUnit I → ∃ x : Kˣ, I = FractionalIdeal.spanSingleton A⁰ (x : K) := by
      rintro I ⟨u, rfl⟩
      obtain ⟨x, hx⟩ := unit_principal u
      exact ⟨x, by rw [← hx, coe_toPrincipalIdeal]⟩
    have mulu : ∀ a b : W, IsUnit a.1 → IsUnit b.1 → (a * b).1 = a.1 * b.1 := by
      intro a b ha hb
      obtain ⟨u, hu⟩ := ha.mul hb
      change divClose (a.1 * b.1) = a.1 * b.1
      rw [← hu]; exact (unit_divisorial u).2
    let S : Subgroup W :=
      { carrier := {I | IsUnit I.1}
        mul_mem' := fun {a b} ha hb => by
          change IsUnit (a * b).1
          rw [mulu a b ha hb]; exact ha.mul hb
        one_mem' := isUnit_one
        inv_mem' := fun {a} ha => by
          obtain ⟨u, hu⟩ := ha
          change IsUnit (divDual a.1)
          rw [← hu, dual_unit]; exact Units.isUnit _ }
    have q1 : ∀ I : W, (QuotientGroup.mk I : W ⧸ S) = 1 ↔ IsUnit I.1 := fun I =>
      QuotientGroup.eq_one_iff I
    have tors : (∀ x : W ⧸ S, ∃ n : ℕ, 0 < n ∧ x ^ n = 1) ↔
        (∀ I : W, ∃ n : ℕ, 0 < n ∧ IsUnit (I ^ n).1) := by
      constructor
      · intro h I
        obtain ⟨n, hn, e⟩ := h (QuotientGroup.mk I)
        exact ⟨n, hn, (q1 _).1 (by rw [QuotientGroup.mk_pow]; exact e)⟩
      · intro h x
        obtain ⟨I, rfl⟩ := QuotientGroup.mk_surjective x
        obtain ⟨n, hn, e⟩ := h I
        exact ⟨n, hn, by rw [← QuotientGroup.mk_pow]; exact (q1 _).2 e⟩
    have sub : Subsingleton (W ⧸ S) ↔ ∀ I : W, IsUnit I.1 := by
      constructor
      · intro h I
        exact (q1 I).1 (Subsingleton.elim _ _)
      · intro h
        refine ⟨fun a b => ?_⟩
        obtain ⟨I, rfl⟩ := QuotientGroup.mk_surjective a
        obtain ⟨J, rfl⟩ := QuotientGroup.mk_surjective b
        rw [(q1 I).2 (h I), (q1 J).2 (h J)]
    refine ⟨S, S, fun I => ?_, fun I => Iff.rfl, le_rfl, rfl, ⟨MulEquiv.refl _⟩, Iff.rfl, tors, Iff.rfl, sub⟩
    constructor
    · exact fun h => uprin _ h
    · rintro ⟨x, hx⟩
      change IsUnit I.1
      rw [hx]; exact prinU x
  · intro M _
    have : IsLocalizedModule (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ M 1) :=
      (isLocalizedModule_iff_isBaseChange (nonZeroDivisors ℤ) ℚ _).2 (TensorProduct.isBaseChange ℤ M ℚ)
    have e : ∀ m : M, (TensorProduct.mk ℤ ℚ M 1) m = 0 ↔ ∃ c : nonZeroDivisors ℤ, c • m = 0 :=
      fun m => IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ M 1)
    constructor
    · intro h
      have z : ∀ t : TensorProduct ℤ ℚ M, t = 0 := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => rfl
        | tmul q m =>
          obtain ⟨n, hn, hm⟩ := h m
          have : (TensorProduct.mk ℤ ℚ M 1) m = 0 :=
            (e m).2 ⟨⟨(n : ℤ), mem_nonZeroDivisors_of_ne_zero (by omega)⟩, by
              change (n : ℤ) • m = 0
              rw [natCast_zsmul]; exact hm⟩
          have h2 : q ⊗ₜ[ℤ] m = q • ((1 : ℚ) ⊗ₜ[ℤ] m) := by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          rw [h2]
          change q • (TensorProduct.mk ℤ ℚ M 1) m = 0
          rw [this, smul_zero]
        | add a b ha hb => rw [ha, hb, add_zero]
      exact ⟨fun a b => by rw [z a, z b]⟩
    · intro h x
      obtain ⟨⟨c, hc⟩, hx⟩ := (e x).1 (Subsingleton.elim ((TensorProduct.mk ℤ ℚ M 1) x) 0)
      have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
      change c • x = 0 at hx
      refine ⟨c.natAbs, by omega, ?_⟩
      rw [← natCast_zsmul]
      rcases Int.natAbs_eq c with h1 | h1
      · rw [← h1]; exact hx
      · have : (c.natAbs : ℤ) = -c := by omega
        rw [this, neg_smul, hx, neg_zero]
