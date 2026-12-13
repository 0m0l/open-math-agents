import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R2
import Mathlib

/-!
# A stopping test for finite 2-descent using successive Selmer orders

Use the local conditions in the registered cohomology group. At each dyadic
level the Selmer group is the quotient of the torsion-valued locally trivial
one-cocycles by the coboundaries of torsion-valued zero-cochains. The Kummer
count is proved below from the homogeneous cochain complex. It separates the
contribution from ground-field points from the torsion in the registered
Tate–Shafarevich group, even when geometric coboundaries form an infinite set.

Two consecutive Selmer orders and an explicit finite list of points suffice
to stop: distinct multiples of those points modulo the next power of two
certify a lower bound on the growth of the point quotients. If it accounts for
the entire growth of the Selmer orders, all later dyadic layers stabilize.
The lower bound uses neither a basis nor a previously certified rank.

The geometric halving, descent, and locally constant orbit calculations are
adapted from the Apache-2.0 reduction Rat.weakBSD.R3.H2.R3, credited to
ancientastronauttheorist. The complex's concrete cokernel and kernel
comparisons are adapted from carterleffen's Rat.weakBSD.R1.H2.R1.H1 proof.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R2_H2_R2

section

variable {B Z H : Type*} [AddCommGroup B] [AddCommGroup Z] [AddCommGroup H]

variable (d : B →+ Z) (f : Z →+ H) (L : AddSubgroup H) (m : ℕ)

/-- Kummer exactness for the torsion subcomplex of an exact pair of differentials. -/
theorem kummer_count
    (hz : ∀ b, f (d b) = 0) (hex : ∀ z, f z = 0 → ∃ b, d b = z)
    (hf : Function.Surjective f) (hm : ∀ x : B, ∃ y, m • y = x) :
    let C := L.comap f ⊓ (nsmulAddMonoidHom m).ker
    let N := ((nsmulAddMonoidHom m).ker.map d).comap C.subtype
    Nat.card (C ⧸ N) = Nat.card (d.ker ⧸ (nsmulAddMonoidHom (α := d.ker) m).range) *
      Nat.card (nsmulAddMonoidHom (α := L) m).ker := by
  let C := (L.comap f ⊓ (nsmulAddMonoidHom m).ker : AddSubgroup Z)
  let N := (((nsmulAddMonoidHom m).ker.map d).comap ((L.comap f ⊓ (nsmulAddMonoidHom m).ker : AddSubgroup Z)).subtype)
  let q : C →+ C ⧸ N := QuotientAddGroup.mk' N
  let p : C →+ (nsmulAddMonoidHom (α := L) m).ker :=
    { toFun := fun z => ⟨⟨f z.val, z.2.1⟩, Subtype.ext (by
        change m • f z.val = 0
        rw [← map_nsmul, show m • z.val = 0 from z.2.2, map_zero])⟩
      map_zero' := Subtype.ext (Subtype.ext f.map_zero)
      map_add' := fun _ _ => Subtype.ext (Subtype.ext (f.map_add _ _)) }
  let π : C ⧸ N →+ (nsmulAddMonoidHom (α := L) m).ker := QuotientAddGroup.lift N p (by
    rintro x ⟨t,ht,hx⟩
    apply Subtype.ext
    apply Subtype.ext
    change f x.val = 0
    rw [← (show d t = x.val from hx), hz])
  have onto : Function.Surjective π := by
    intro x
    obtain ⟨z,hz'⟩ := hf x.1.1
    have h0 : f (m • z) = 0 := by rw [map_nsmul,hz']; exact congrArg Subtype.val x.2
    obtain ⟨b,hb⟩ := hex _ h0
    obtain ⟨t,ht⟩ := hm b
    have hlocal : f (z - d t) = x.1.1 := by rw [map_sub,hz,sub_zero,hz']
    have htors : m • (z - d t) = 0 := by rw [nsmul_sub, ← map_nsmul, ht, hb, sub_self]
    exact ⟨q ⟨z-d t, (show f (z - d t) ∈ L from hlocal.symm ▸ x.1.2), htors⟩, Subtype.ext (Subtype.ext hlocal)⟩
  let D := ((nsmulAddMonoidHom (α := Z) m).ker).comap d
  let c : D →+ C := (d.comp D.subtype).codRestrict C (fun b => by
    exact ⟨show f (d b.val) ∈ L from (hz b.val).symm ▸ L.zero_mem, b.2⟩)
  let s : D →+ π.ker := (q.comp c).codRestrict π.ker (fun b => by
    apply Subtype.ext
    apply Subtype.ext
    exact hz b.val)
  let mult : D →+ d.ker :=
    ((nsmulAddMonoidHom (α := B) m).comp D.subtype).codRestrict _ (fun b => by
      change d (m • b.val) = 0
      rw [map_nsmul]
      exact b.2)
  let t : D →+ (d.ker ⧸ (nsmulAddMonoidHom (α := d.ker) m).range) :=
    (QuotientAddGroup.mk' (nsmulAddMonoidHom (α := d.ker) m).range).comp mult
  have hs : Function.Surjective s := by
    rintro ⟨u,hu⟩
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective N u
    have h0 : f z.val = 0 := congrArg (fun a : (nsmulAddMonoidHom (α := L) m).ker => a.1.1) hu
    obtain ⟨b,hb⟩ := hex _ h0
    exact ⟨⟨b, show d b ∈ (nsmulAddMonoidHom (α := Z) m).ker from hb.symm ▸ z.2.2⟩,
      Subtype.ext (congrArg q (Subtype.ext hb))⟩
  have ht : Function.Surjective t := by
    intro u
    obtain ⟨v,rfl⟩ := QuotientAddGroup.mk'_surjective _ u
    obtain ⟨b,hb⟩ := hm v.val
    have h0 : m • d b = 0 := by rw [← map_nsmul,hb]; exact v.2
    refine ⟨⟨b,h0⟩,?_⟩
    exact congrArg (QuotientAddGroup.mk' _) (Subtype.ext hb)
  have keq : s.ker = t.ker := by
    ext b
    change s b = 0 ↔ t b = 0
    constructor
    · intro h
      have hq : q (c b) = 0 := congrArg Subtype.val h
      obtain ⟨v,hv,he⟩ := (QuotientAddGroup.eq_zero_iff ..).mp hq
      have hd : d (b.val - v) = 0 := by rw [map_sub, show d v = d b.val from he, sub_self]
      apply (QuotientAddGroup.eq_zero_iff ..).mpr
      exact ⟨⟨b.val-v,hd⟩, Subtype.ext (by
        change m • (b.val-v) = m • b.val
        rw [nsmul_sub, show m • v = 0 from hv, sub_zero])⟩
    · intro h
      obtain ⟨v,hv⟩ := (QuotientAddGroup.eq_zero_iff ..).mp h
      apply Subtype.ext
      apply (QuotientAddGroup.eq_zero_iff ..).mpr
      refine ⟨b.val-v.val, ?_, ?_⟩
      · change m • (b.val-v.val) = 0
        rw [nsmul_sub, show m • v.val = m • b.val from congrArg Subtype.val hv, sub_self]
      · change d (b.val-v.val) = d b.val
        rw [map_sub, show d v.val = 0 from v.2, sub_zero]
  have hcard : Nat.card π.ker = Nat.card ((d.ker ⧸ (nsmulAddMonoidHom (α := d.ker) m).range)) := by
    rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective s hs).toEquiv,
        ← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective t ht).toEquiv, keq]
  have h := π.ker.card_mul_index
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr onto,
    Nat.card_congr AddSubgroup.topEquiv.toEquiv, hcard] at h
  exact h.symm

end

section
variable {A : Type*} [AddCommGroup A]

lemma plateau_stable (k : ℕ) (h : ∀ x : A, (2^(k+1) : ℕ) • x = 0 → (2^k : ℕ) • x = 0) :
    ∀ n (x : A), (2^n : ℕ) • x = 0 → (2^k : ℕ) • x = 0 := by
  intro n
  induction n with
  | zero =>
    intro x hx
    obtain rfl : x = 0 := by simpa using hx
    exact smul_zero _
  | succ n ih =>
    intro x hx
    apply h
    rw [pow_succ, mul_smul]
    apply ih
    rwa [← mul_smul, ← pow_succ]

lemma missing_of_plateau (k : ℕ) [Finite ((nsmulAddMonoidHom (α := A) (2^(k+1))).ker)]
    (hc : Nat.card ((nsmulAddMonoidHom (α := A) (2^(k+1))).ker) ≤ Nat.card ((nsmulAddMonoidHom (α := A) (2^k)).ker)) :
    ∃ n : ℕ, ¬ 2^n ∣ Nat.card ((nsmulAddMonoidHom (α := A) (2^n)).ker) := by
  let inc : (nsmulAddMonoidHom (α := A) (2^k)).ker → (nsmulAddMonoidHom (α := A) (2^(k+1))).ker := fun x =>
    ⟨x.val, by change (2^(k+1) : ℕ) • x.val = 0
               rw [pow_succ',mul_smul,show (2^k:ℕ) • x.val = 0 from x.2,smul_zero]⟩
  have hi : Function.Injective inc := fun _ _ h => Subtype.ext (congrArg (fun z : (nsmulAddMonoidHom (α := A) (2^(k+1))).ker => z.val) h)
  have hs : ∀ x : A, (2^(k+1):ℕ) • x = 0 → (2^k:ℕ) • x = 0 := by
    intro x hx
    obtain ⟨y,hy⟩ := (hi.bijective_of_nat_card_le hc).2 ⟨x,hx⟩
    exact (show y.val = x from congrArg Subtype.val hy) ▸ y.2
  have : Finite ((nsmulAddMonoidHom (α := A) (2^k)).ker) := Finite.of_injective inc hi
  have small (n : ℕ) (hn : Nat.card ((nsmulAddMonoidHom (α := A) (2^k)).ker) < 2^n) :
      ¬ 2^n ∣ Nat.card ((nsmulAddMonoidHom (α := A) (2^n)).ker) := by
    let j : (nsmulAddMonoidHom (α := A) (2^n)).ker → (nsmulAddMonoidHom (α := A) (2^k)).ker := fun x => ⟨x.val, plateau_stable k hs n _ x.2⟩
    have hj : Function.Injective j := fun _ _ h =>
      Subtype.ext (congrArg (fun z : (nsmulAddMonoidHom (α := A) (2^k)).ker => z.val) h)
    have : Finite ((nsmulAddMonoidHom (α := A) (2^n)).ker) := Finite.of_injective j hj
    have bound := Nat.card_le_card_of_injective j hj
    exact fun hd => (not_lt_of_ge (Nat.le_of_dvd Nat.card_pos hd)) (bound.trans_lt hn)
  let M := Nat.card ((nsmulAddMonoidHom (α := A) (2^k)).ker)
  exact ⟨Nat.log 2 M + 1, small _ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) M)⟩

/-- A family of distinct mP modulo 2m bounds the growth of the point
quotients. Representatives of all kernel cosets attain the bound. -/
theorem point_bounds (m : ℕ) [Finite ((A ⧸ (nsmulAddMonoidHom (α := A) (m*2)).range))] :
    (∀ (t : ℕ) (P : Fin t → A),
      Function.Injective (fun i => (QuotientAddGroup.mk' _ (m • P i) : (A ⧸ (nsmulAddMonoidHom (α := A) (m*2)).range))) →
      t * Nat.card ((A ⧸ (nsmulAddMonoidHom (α := A) m).range)) ≤ Nat.card ((A ⧸ (nsmulAddMonoidHom (α := A) (m*2)).range))) ∧
    (∃ (t : ℕ) (P : Fin t → A),
      Function.Injective (fun i => (QuotientAddGroup.mk' _ (m • P i) : (A ⧸ (nsmulAddMonoidHom (α := A) (m*2)).range))) ∧
      t * Nat.card ((A ⧸ (nsmulAddMonoidHom (α := A) m).range)) = Nat.card ((A ⧸ (nsmulAddMonoidHom (α := A) (m*2)).range))) := by
  classical
  let qm := QuotientAddGroup.mk' (nsmulAddMonoidHom (α := A) m).range
  let qn := QuotientAddGroup.mk' (nsmulAddMonoidHom (α := A) (m*2)).range
  let r : (A ⧸ (nsmulAddMonoidHom (α := A) (m*2)).range) →+ (A ⧸ (nsmulAddMonoidHom (α := A) m).range) :=
    QuotientAddGroup.lift _ qm (by
      rintro _ ⟨x,rfl⟩
      apply (QuotientAddGroup.eq_zero_iff ..).mpr
      exact ⟨2 • x, (mul_smul m 2 x).symm⟩)
  have hr : Function.Surjective r := by
    intro u
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective _ u
    exact ⟨qn x,rfl⟩
  have prod := r.ker.card_mul_index
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hr,
    Nat.card_congr AddSubgroup.topEquiv.toEquiv] at prod
  constructor
  · intro t P hinj
    let inject : Fin t → r.ker := fun i => ⟨qn (m • P i), by
      apply (QuotientAddGroup.eq_zero_iff ..).mpr
      exact ⟨P i,rfl⟩⟩
    have hcard : t ≤ Nat.card r.ker := by
      rw [← Nat.card_fin t]
      exact Nat.card_le_card_of_injective inject (fun _ _ h => hinj (congrArg Subtype.val h))
    exact (Nat.mul_le_mul_right _ hcard).trans_eq prod
  · have cover (z : r.ker) : ∃ P : A, qn (m • P) = z.val := by
      obtain ⟨z,hz⟩ := z
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective _ z
      obtain ⟨P,hP⟩ := (QuotientAddGroup.eq_zero_iff ..).mp (show qm x = 0 from hz)
      exact ⟨P,congrArg qn hP⟩
    letI := Fintype.ofFinite r.ker
    let e := (Fintype.equivFin r.ker).symm
    refine ⟨Fintype.card r.ker,fun i => (cover (e i)).choose,?_,?_⟩
    · intro i j h
      apply e.injective
      apply Subtype.ext
      exact (cover (e i)).choose_spec.symm.trans (h.trans (cover (e j)).choose_spec)
    · rw [← Nat.card_eq_fintype_card]
      exact prod

/-- Finite doubling fibres propagate finite local descent to every dyadic level. -/
theorem finite_torsion_layers (h₂ : Finite ((nsmulAddMonoidHom (α := A) 2).ker)) (n : ℕ) :
    Finite ((nsmulAddMonoidHom (α := A) (2^n)).ker) := by
  induction n with
  | zero =>
    have h : (nsmulAddMonoidHom (α := A) (2^0)).ker = ⊥ := by ext; simp [AddMonoidHom.mem_ker]
    rw [h]; infer_instance
  | succ n ih =>
    let f : (nsmulAddMonoidHom (α := A) (2^(n+1))).ker →+ (nsmulAddMonoidHom (α := A) (2^n)).ker :=
      ((nsmulAddMonoidHom (α := A) 2).comp ((nsmulAddMonoidHom (α := A) (2^(n+1))).ker).subtype).codRestrict _
        (fun z => by
          change (2^n : ℕ) • ((2 : ℕ) • z.val) = 0
          rw [← mul_smul,← pow_succ]
          exact z.2)
    have hker : Finite f.ker := by
      apply Finite.of_injective (fun z : f.ker => (⟨z.1.1, congrArg Subtype.val z.2⟩ : (nsmulAddMonoidHom (α := A) 2).ker))
      exact fun x y h => Subtype.ext (Subtype.ext (congrArg (fun u : (nsmulAddMonoidHom (α := A) 2).ker => u.val) h))
    exact f.finite_iff_finite_ker_range.mpr ⟨hker,inferInstance⟩

theorem finite_local_levels {B Z H : Type*} [AddCommGroup B] [AddCommGroup Z] [AddCommGroup H]
    (d : B →+ Z) (f : Z →+ H) (L : AddSubgroup H)
    (h₂ : Finite (nsmulAddMonoidHom (α := L.comap f) 2).ker) (n : ℕ) :
    let T := L.comap f ⊓ (nsmulAddMonoidHom (α := Z) (2^n)).ker
    let N := ((nsmulAddMonoidHom (α := B) (2^n)).ker.map d).comap T.subtype
    Finite (T ⧸ N) := by
  let A := L.comap f
  let T := A ⊓ (nsmulAddMonoidHom (α := Z) (2^n)).ker
  let N := ((nsmulAddMonoidHom (α := B) (2^n)).ker.map d).comap T.subtype
  let V := (nsmulAddMonoidHom (α := A) (2^n)).ker
  have : Finite V := finite_torsion_layers (A := A) h₂ n
  let lift (z : T) : V :=
    ⟨⟨z.val,z.2.1⟩, Subtype.ext (show (2^n : ℕ) • z.val = 0 from z.2.2)⟩
  have : Finite T := Finite.of_injective lift (fun x y h =>
    Subtype.ext (congrArg (fun a : V => a.val.val) h))
  exact Finite.of_surjective (QuotientAddGroup.mk' N) (QuotientAddGroup.mk'_surjective N)

end

open CategoryTheory Limits ContinuousCohomology TopRep WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
universe u v w

theorem div2_four_ne_zero {Ω : Type*} [Field Ω] (h2 : (2 : Ω) ≠ 0) : (4 : Ω) ≠ 0 := by
  have : (4 : Ω) = 2 * 2 := by norm_num
  rw [this]
  exact mul_ne_zero h2 h2

theorem div2_equation_iff {Ω : Type*} [Field Ω] {W : Affine Ω} {e₁ e₂ e₃ : Ω}
    (hb2 : W.b₂ = -4 * (e₁ + e₂ + e₃)) (hb4 : W.b₄ = 2 * (e₁ * e₂ + e₁ * e₃ + e₂ * e₃))
    (hb6 : W.b₆ = -4 * (e₁ * e₂ * e₃)) (h2 : (2 : Ω) ≠ 0) (x y : Ω) :
    W.Equation x y ↔ (2 * y + W.a₁ * x + W.a₃) ^ 2 = 4 * ((x - e₁) * (x - e₂) * (x - e₃)) := by
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆] at hb2 hb4 hb6
  rw [Affine.equation_iff]
  constructor
  · intro h
    linear_combination 4 * h + x ^ 2 * hb2 + 2 * x * hb4 + hb6
  · intro h
    apply mul_left_cancel₀ (div2_four_ne_zero h2)
    linear_combination h - x ^ 2 * hb2 - 2 * x * hb4 - hb6

theorem div2_Δ_eq {Ω : Type*} [Field Ω] {W : Affine Ω} {e₁ e₂ e₃ : Ω}
    (hb2 : W.b₂ = -4 * (e₁ + e₂ + e₃)) (hb4 : W.b₄ = 2 * (e₁ * e₂ + e₁ * e₃ + e₂ * e₃))
    (hb6 : W.b₆ = -4 * (e₁ * e₂ * e₃)) :
    W.Δ = 16 * ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃)) ^ 2 := by
  have h8 := W.b_relation
  rw [WeierstrassCurve.Δ, hb2, hb4, hb6] at *
  linear_combination (-4 * (e₁ + e₂ + e₃) ^ 2) * h8

theorem div2_exists_half {Ω : Type*} [Field Ω] {W : Affine Ω} [W.IsElliptic] {e₁ e₂ e₃ : Ω}
    (hb2 : W.b₂ = -4 * (e₁ + e₂ + e₃)) (hb4 : W.b₄ = 2 * (e₁ * e₂ + e₁ * e₃ + e₂ * e₃))
    (hb6 : W.b₆ = -4 * (e₁ * e₂ * e₃)) (h2 : (2 : Ω) ≠ 0)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) {x y : Ω} (h : W.Nonsingular x y)
    {s₁ s₂ s₃ : Ω} (hs₁ : s₁ ^ 2 = x - e₁) (hs₂ : s₂ ^ 2 = x - e₂) (hs₃ : s₃ ^ 2 = x - e₃)
    (hy : 2 * y + W.a₁ * x + W.a₃ = 2 * (s₁ * s₂ * s₃)) :
    ∃ hQ : W.Nonsingular (x + s₁ * s₂ + s₁ * s₃ + s₂ * s₃)
      ((s₁ + s₂) * (s₁ + s₃) * (s₂ + s₃) - (W.a₁ * (x + s₁ * s₂ + s₁ * s₃ + s₂ * s₃) + W.a₃) / 2),
      2 • Affine.Point.some _ _ hQ = Affine.Point.some x y h := by
  have heqiff := div2_equation_iff hb2 hb4 hb6 h2
  obtain rfl : e₁ = x - s₁ ^ 2 := by rw [hs₁]; ring
  obtain rfl : e₂ = x - s₂ ^ 2 := by rw [hs₂]; ring
  obtain rfl : e₃ = x - s₃ ^ 2 := by rw [hs₃]; ring
  have h4 := div2_four_ne_zero h2
  obtain ⟨α, hα⟩ : ∃ α, W.a₁ = 2 * α := ⟨W.a₁ / 2, by field_simp⟩
  obtain ⟨β, hβ⟩ : ∃ β, W.a₃ = 2 * β := ⟨W.a₃ / 2, by field_simp⟩
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄] at hb2 hb4
  rw [hα] at hb2
  rw [hα, hβ] at hb4
  have ha2 : W.a₂ = -(x - s₁ ^ 2 + (x - s₂ ^ 2) + (x - s₃ ^ 2)) - α ^ 2 :=
    mul_left_cancel₀ h4 (by linear_combination hb2)
  have ha4 : W.a₄ = (x - s₁ ^ 2) * (x - s₂ ^ 2) + (x - s₁ ^ 2) * (x - s₃ ^ 2) +
      (x - s₂ ^ 2) * (x - s₃ ^ 2) - 2 * α * β :=
    mul_left_cancel₀ h2 (by linear_combination hb4)
  have hyv : y = s₁ * s₂ * s₃ - α * x - β := by
    rw [hα, hβ] at hy
    exact mul_left_cancel₀ h2 (by linear_combination hy)
  set xQ := x + s₁ * s₂ + s₁ * s₃ + s₂ * s₃ with hxQ
  have hYQ : (s₁ + s₂) * (s₁ + s₃) * (s₂ + s₃) - (W.a₁ * xQ + W.a₃) / 2 =
      (s₁ + s₂) * (s₁ + s₃) * (s₂ + s₃) - α * xQ - β := by
    rw [hα, hβ]
    field_simp
    ring
  set yQ := (s₁ + s₂) * (s₁ + s₃) * (s₂ + s₃) - (W.a₁ * xQ + W.a₃) / 2 with hyQ
  have hsum : ∀ {a b : Ω}, a ^ 2 ≠ b ^ 2 → a + b ≠ 0 := by
    intro a b hab h0
    apply hab
    rw [eq_neg_of_add_eq_zero_left h0]
    ring
  have hP : (s₁ + s₂) * (s₁ + s₃) * (s₂ + s₃) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (hsum fun hh ↦ h12 ?_) (hsum fun hh ↦ h13 ?_))
      (hsum fun hh ↦ h23 ?_) <;> rw [hh]
  have hEq : W.Equation xQ yQ := by
    rw [heqiff, hYQ, hα, hβ, hxQ]
    ring
  have hQ : W.Nonsingular xQ yQ :=
    (Affine.equation_iff_nonsingular_of_Δ_ne_zero W.isUnit_Δ.ne_zero).mp hEq
  have hD : yQ - W.negY xQ yQ = 2 * ((s₁ + s₂) * (s₁ + s₃) * (s₂ + s₃)) := by
    rw [Affine.negY, hYQ, hα, hβ]
    ring
  have hne : yQ ≠ W.negY xQ yQ := fun hh ↦ by
    have h0 : yQ - W.negY xQ yQ = 0 := sub_eq_zero.mpr hh
    rw [hD] at h0
    exact mul_ne_zero h2 hP h0
  have hL : W.slope xQ xQ yQ yQ = s₁ + s₂ + s₃ - α := by
    rw [Affine.slope_of_Y_ne rfl hne, div_eq_iff (sub_ne_zero.mpr hne), hD, ha2, ha4, hYQ, hα,
      hxQ]
    ring
  refine ⟨hQ, ?_⟩
  rw [two_nsmul, Affine.Point.add_self_of_Y_ne hne]
  simp only [Affine.Point.some.injEq, Affine.addX, Affine.addY, Affine.negAddY, Affine.negY, hL]
  constructor
  · rw [ha2, hα, hxQ]
    ring
  · rw [ha2, hYQ, hyv, hα, hβ, hxQ]
    ring

theorem div2_exists_vieta {Ω : Type*} [Field Ω] [IsAlgClosed Ω] (c₂ c₁ c₀ : Ω) :
    ∃ e₁ e₂ e₃ : Ω, c₂ = -(e₁ + e₂ + e₃) ∧ c₁ = e₁ * e₂ + e₁ * e₃ + e₂ * e₃ ∧
      c₀ = -(e₁ * e₂ * e₃) := by
  obtain ⟨e₁, h₁⟩ := IsAlgClosed.exists_root
    (Polynomial.C (1 : Ω) * Polynomial.X ^ 3 + Polynomial.C c₂ * Polynomial.X ^ 2 +
      Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀)
    (by rw [Polynomial.degree_cubic one_ne_zero]; norm_num)
  obtain ⟨e₂, h₂⟩ := IsAlgClosed.exists_root
    (Polynomial.C (1 : Ω) * Polynomial.X ^ 2 + Polynomial.C (c₂ + e₁) * Polynomial.X +
      Polynomial.C (c₁ + e₁ * c₂ + e₁ ^ 2))
    (by rw [Polynomial.degree_quadratic one_ne_zero]; norm_num)
  simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X] at h₁ h₂
  refine ⟨e₁, e₂, -c₂ - e₁ - e₂, by ring, ?_, ?_⟩
  · linear_combination h₂
  · linear_combination h₁ - e₁ * h₂

theorem div2_two_nsmul_eq {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {W : Affine Ω} [W.IsElliptic]
    (h2 : (2 : Ω) ≠ 0) (P : W.Point) : ∃ Q : W.Point, 2 • Q = P := by
  obtain ⟨e₁, e₂, e₃, h₂, h₁, h₀⟩ := div2_exists_vieta (W.b₂ / 4) (W.b₄ / 2) (W.b₆ / 4)
  have h4 := div2_four_ne_zero h2
  rw [div_eq_iff h4] at h₂ h₀
  rw [div_eq_iff h2] at h₁
  have hb2 : W.b₂ = -4 * (e₁ + e₂ + e₃) := by linear_combination h₂
  have hb4 : W.b₄ = 2 * (e₁ * e₂ + e₁ * e₃ + e₂ * e₃) := by linear_combination h₁
  have hb6 : W.b₆ = -4 * (e₁ * e₂ * e₃) := by linear_combination h₀
  have hΔ : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
  have h12 : e₁ ≠ e₂ := by
    rintro rfl
    apply hΔ
    rw [div2_Δ_eq hb2 hb4 hb6]
    ring
  have h13 : e₁ ≠ e₃ := by
    rintro rfl
    apply hΔ
    rw [div2_Δ_eq hb2 hb4 hb6]
    ring
  have h23 : e₂ ≠ e₃ := by
    rintro rfl
    apply hΔ
    rw [div2_Δ_eq hb2 hb4 hb6]
    ring
  cases P with
  | zero => exact ⟨0, smul_zero 2⟩
  | some x y h =>
    obtain ⟨s₁, hs₁⟩ := IsAlgClosed.exists_pow_nat_eq (x - e₁) two_pos
    obtain ⟨s₂, hs₂⟩ := IsAlgClosed.exists_pow_nat_eq (x - e₂) two_pos
    obtain ⟨s₃, hs₃⟩ := IsAlgClosed.exists_pow_nat_eq (x - e₃) two_pos
    have heq := (div2_equation_iff hb2 hb4 hb6 h2 x y).mp ((Affine.nonsingular_iff x y).mp h).1
    have hsq : (2 * y + W.a₁ * x + W.a₃) ^ 2 = (2 * (s₁ * s₂ * s₃)) ^ 2 := by
      rw [heq, ← hs₁, ← hs₂, ← hs₃]
      ring
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with hy | hy
    · obtain ⟨hQ, hQ2⟩ := div2_exists_half hb2 hb4 hb6 h2 h12 h13 h23 h hs₁ hs₂ hs₃ hy
      exact ⟨_, hQ2⟩
    · have hs₁' : (-s₁) ^ 2 = x - e₁ := by rw [neg_sq, hs₁]
      obtain ⟨hQ, hQ2⟩ :=
        div2_exists_half hb2 hb4 hb6 h2 h12 h13 h23 h hs₁' hs₂ hs₃ (by rw [hy]; ring)
      exact ⟨_, hQ2⟩

theorem iota_descent {F : Type*} [Field F] [DecidableEq F] (E : WeierstrassCurve.Affine F) (K : Type*) [Field K] [Algebra F K]
    [DecidableEq K] [IsGalois F K] :
    ∃ ι : E.Point →+ Affine.Point (E⁄K),
      Function.Injective ι ∧
      (∀ (σ : K ≃ₐ[F] K) (P : E.Point), Affine.Point.map (W' := E) σ.toAlgHom (ι P) = ι P) ∧
      (∀ X : Affine.Point (E⁄K),
        (∀ σ : K ≃ₐ[F] K, Affine.Point.map (W' := E) σ.toAlgHom X = X) →
          ∃ R : E.Point, ι R = X) := by
  refine ⟨Affine.Point.map (W' := E) (F := F) (Algebra.ofId F K),
    Affine.Point.map_injective _, fun σ P => ?_, fun X hX => ?_⟩
  · refine (Affine.Point.map_map (W' := E) (f := Algebra.ofId F K) (g := σ.toAlgHom)
      (P : (E⁄F).Point)).trans ?_
    rw [Subsingleton.elim (σ.toAlgHom.comp (Algebra.ofId F K)) (Algebra.ofId F K)]
    rfl
  · rcases X with _ | ⟨x, y, h⟩
    · exact ⟨0, rfl⟩
    · have hxy : ∀ σ : K ≃ₐ[F] K, σ x = x ∧ σ y = y := fun σ => by
        have hσ := hX σ
        rw [Affine.Point.map_some, Affine.Point.some.injEq] at hσ
        exact hσ
      obtain ⟨a, rfl⟩ :=
        (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr fun σ => (hxy σ).1
      obtain ⟨b, rfl⟩ :=
        (InfiniteGalois.mem_range_algebraMap_iff_fixed y).mpr fun σ => (hxy σ).2
      have h' : (E⁄F).Nonsingular a b :=
        (E.baseChange_nonsingular (Algebra.ofId F K).injective a b).mp h
      exact ⟨Affine.Point.some a b h', rfl⟩

theorem ocl_coordinate_locallyConstant {K : Type*} [Field K] (x : AlgebraicClosure K) :
    IsLocallyConstant (fun σ : Gal(AlgebraicClosure K/K) ↦ σ x) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro σ
  have ho := stabilizer_isOpen_of_isIntegral (K := K) x
  have hc : Continuous (fun τ : Gal(AlgebraicClosure K/K) ↦ σ⁻¹ * τ) :=
    continuous_const.mul continuous_id
  have h := (ho.preimage hc).mem_nhds (x := σ) (by simp)
  filter_upwards [h] with τ ht
  change ((σ⁻¹ * τ) x) = x at ht
  simpa using congrArg σ ht

theorem ocl_orbit_locallyConstant {K : Type*} [Field K] (E : WeierstrassCurve.Affine K)
    (Q : Affine.Point (E⁄(AlgebraicClosure K))) :
    IsLocallyConstant (fun σ : Field.absoluteGaloisGroup K ↦
      Affine.Point.map (W' := E) σ.toAlgHom Q) := by
  cases Q with
  | zero => exact IsLocallyConstant.const _
  | some x y h =>
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro σ
    filter_upwards [(ocl_coordinate_locallyConstant x).eventually_eq σ,
      (ocl_coordinate_locallyConstant y).eventually_eq σ] with τ hx hy
    simp only [Affine.Point.map_some, Affine.Point.some.injEq]
    exact ⟨hx, hy⟩

section Complex

variable {k : Type u} [Ring k] [TopologicalSpace k]
  (K : CochainComplex (TopModuleCat.{w} k) ℕ) (i : ℕ)

theorem iCycles_injective : Function.Injective (K.iCycles i) := by
  let e := IsLimit.conePointUniqueUpToIso (K.cyclesIsKernel i (i + 1) (by simp))
    (TopModuleCat.isLimitKer (K.d i (i + 1)))
  have he : CategoryStruct.comp e.hom (TopModuleCat.kerι (K.d i (i + 1))) = K.iCycles i :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero
  intro a b h
  have key (a) : (e.hom a).1 = K.iCycles i a :=
    (TopModuleCat.kerι_apply _ _).symm.trans
      ((ConcreteCategory.comp_apply _ _ _).symm.trans (ConcreteCategory.congr_hom he a))
  have h1 : e.hom a = e.hom b := Subtype.ext ((key a).trans (h.trans (key b).symm))
  calc a = e.inv (e.hom a) := by
        rw [← ConcreteCategory.comp_apply, e.hom_inv_id, ConcreteCategory.id_apply]
    _ = e.inv (e.hom b) := by rw [h1]
    _ = b := by rw [← ConcreteCategory.comp_apply, e.hom_inv_id, ConcreteCategory.id_apply]

section

variable (e' : K.homology (i + 1) ≅ TopModuleCat.coker (K.toCycles i (i + 1)))
  (he' : CategoryStruct.comp (K.homologyπ (i + 1)) e'.hom =
    TopModuleCat.cokerπ (K.toCycles i (i + 1)))

include he' in
private theorem surj_aux : Function.Surjective (K.homologyπ (i + 1)) := by
  intro x
  obtain ⟨z, hz⟩ := TopModuleCat.cokerπ_surjective (K.toCycles i (i + 1)) (e'.hom x)
  refine ⟨z, ?_⟩
  have h1 : e'.hom (K.homologyπ (i + 1) z) = e'.hom x := (ConcreteCategory.congr_hom he' z).trans hz
  calc K.homologyπ (i + 1) z = e'.inv (e'.hom (K.homologyπ (i + 1) z)) := by
        rw [← ConcreteCategory.comp_apply e'.hom, e'.hom_inv_id, ConcreteCategory.id_apply]
    _ = e'.inv (e'.hom x) := by rw [h1]
    _ = x := by rw [← ConcreteCategory.comp_apply, e'.hom_inv_id, ConcreteCategory.id_apply]

include he' in
private theorem zero_aux (z : K.cycles (i + 1)) (h : K.homologyπ (i + 1) z = 0) :
    ∃ b : K.X i, K.toCycles i (i + 1) b = z := by
  have h1 : (K.toCycles i (i + 1)).hom.range.mkQ z = e'.hom (K.homologyπ (i + 1) z) :=
    (ConcreteCategory.congr_hom he' z).symm
  rw [h, map_zero] at h1
  have h2 : z ∈ (K.toCycles i (i + 1)).hom.range := (Submodule.Quotient.mk_eq_zero _).mp h1
  exact h2

end

private theorem cokerIso_spec :
    CategoryStruct.comp (K.homologyπ (i + 1)) ((IsColimit.coconePointUniqueUpToIso (K.homologyIsCokernel i (i + 1) (by simp)) (TopModuleCat.isColimitCoker (K.toCycles i (i + 1))))).hom =
      TopModuleCat.cokerπ (K.toCycles i (i + 1)) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (K.homologyIsCokernel i (i + 1) (by simp))
    (TopModuleCat.isColimitCoker (K.toCycles i (i + 1))) WalkingParallelPair.one

theorem homologyπ_surjective : Function.Surjective (K.homologyπ (i + 1)) :=
  surj_aux K i _ (cokerIso_spec K i)

theorem exists_toCycles_of_homologyπ_eq_zero (z : K.cycles (i + 1))
    (h : K.homologyπ (i + 1) z = 0) : ∃ b : K.X i, K.toCycles i (i + 1) b = z :=
  zero_aux K i _ (cokerIso_spec K i) z h

end Complex

open CategoryTheory Limits ContinuousCohomology TopRep WeierstrassCurve

variable {K : Type*} [Field K] [NumberField K] (E : Affine K)

omit [NumberField K] in
/-- A homogeneous zero-cochain is its equivariant orbit, determined by its value at 1. -/
theorem orbit_equiv : Nonempty (((homogeneousCochains E.galoisRepresentation).X 0) ≃+ E.galoisRepresentation) := by
  let X := E.galoisRepresentation
  let eval : (homogeneousCochains E.galoisRepresentation).X 0 →+ X :=
    { toFun := fun b => b.1 1
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have orb (b : (homogeneousCochains E.galoisRepresentation).X 0) (g : Field.absoluteGaloisGroup K) : X.ρ g (b.1 1) = b.1 g := by
    have h : X.ρ g (b.1 (g⁻¹ * g)) = b.1 g := DFunLike.congr_fun (b.2 g) g
    simpa using h
  refine ⟨AddEquiv.ofBijective eval ⟨?_,?_⟩⟩
  · intro b c h
    apply Subtype.ext
    ext g
    exact (orb b g).symm.trans ((congrArg (X.ρ g) h).trans (orb c g))
  · intro P
    have h : IsLocallyConstant (fun g : Field.absoluteGaloisGroup K => (X.ρ g P : X)) :=
      ocl_orbit_locallyConstant E P
    let u : C(Field.absoluteGaloisGroup K, X) := ⟨fun g => X.ρ g P,h.continuous⟩
    have hu : u ∈ ((TopRep.resolution' X).X 0).ρ.invariants := by
      intro g
      ext s
      change X.ρ g (X.ρ (g⁻¹ * s) P) = X.ρ s P
      rw [← show X.ρ (g * (g⁻¹ * s)) P = X.ρ g (X.ρ (g⁻¹ * s) P) by rw [map_mul]; rfl,
        mul_inv_cancel_left]
    exact ⟨⟨u,hu⟩, show X.ρ 1 P = P by rw [map_one]; rfl⟩

theorem divide_cochain [E.IsElliptic] (n : ℕ) (x : (homogeneousCochains E.galoisRepresentation).X 0) :
    ∃ y, (2^n : ℕ) • y = x := by
  obtain ⟨e⟩ := orbit_equiv E
  have : (E⁄(AlgebraicClosure K)).IsElliptic :=
    inferInstanceAs (E.map (algebraMap K (AlgebraicClosure K))).IsElliptic
  induction n generalizing x with
  | zero => exact ⟨x,by simp⟩
  | succ n ih =>
    obtain ⟨v,hv⟩ := div2_two_nsmul_eq (W := E⁄(AlgebraicClosure K)) two_ne_zero (e x)
    let v' : E.galoisRepresentation := v
    have hv' : (2 : ℕ) • v' = e x := hv
    obtain ⟨u,hu⟩ := ih (e.symm v')
    refine ⟨u, e.injective ?_⟩
    rw [pow_succ',mul_smul,hu,map_nsmul,e.apply_symm_apply]
    exact hv'

/-- Constant equivariant zero-cochains are exactly the points over the ground field. -/
theorem points_equiv_kernel [DecidableEq K] :
    Nonempty (E.Point ≃+ (((ConcreteCategory.hom ((homogeneousCochains E.galoisRepresentation).toCycles 0 1)).toLinearMap.toAddMonoidHom)).ker) := by
  let C := (homogeneousCochains E.galoisRepresentation)
  let X := E.galoisRepresentation
  have : IsGalois K (AlgebraicClosure K) := IsGalois.mk
  obtain ⟨ι, hi, hfix, hdesc⟩ := iota_descent E (AlgebraicClosure K)
  let c (P : E.Point) : C.X 0 := ⟨ContinuousMap.const _ (ι P), fun g => by
    ext s
    exact hfix g P⟩
  have hd (b : C.X 0) (s t : Field.absoluteGaloisGroup K) :
      ((C.d 0 1).hom b).1 s t = b.1 t - b.1 s := by
    rw [homogeneousCochains.d_apply]
    rfl
  have hc (P : E.Point) : ((ConcreteCategory.hom ((homogeneousCochains E.galoisRepresentation).toCycles 0 1)).toLinearMap.toAddMonoidHom) (c P) = 0 := by
    apply iCycles_injective C 1
    rw [map_zero]
    change C.iCycles 1 (C.toCycles 0 1 (c P)) = 0
    rw [show C.iCycles 1 (C.toCycles 0 1 (c P)) = C.d 0 1 (c P) from
      ConcreteCategory.congr_hom (C.toCycles_i 0 1) (c P)]
    apply Subtype.ext
    ext s t
    exact (hd _ s t).trans (sub_self _)
  let j : E.Point →+ (((ConcreteCategory.hom ((homogeneousCochains E.galoisRepresentation).toCycles 0 1)).toLinearMap.toAddMonoidHom)).ker :=
    { toFun := fun P => ⟨c P,hc P⟩
      map_zero' := by apply Subtype.ext; apply Subtype.ext; ext g; exact ι.map_zero
      map_add' := by intro p q; apply Subtype.ext; apply Subtype.ext; ext g; exact ι.map_add p q }
  refine ⟨AddEquiv.ofBijective j ⟨?_,?_⟩⟩
  · intro p q h
    exact hi (congrArg (fun b : (((ConcreteCategory.hom ((homogeneousCochains E.galoisRepresentation).toCycles 0 1)).toLinearMap.toAddMonoidHom)).ker => b.val.1 1) h)
  · rintro ⟨b,hb⟩
    have hdb : C.d 0 1 b = 0 := by
      rw [← show C.iCycles 1 (C.toCycles 0 1 b) = C.d 0 1 b from
        ConcreteCategory.congr_hom (C.toCycles_i 0 1) b, show C.toCycles 0 1 b = 0 from hb,map_zero]
    have hconst (g : Field.absoluteGaloisGroup K) : b.1 g = b.1 1 := by
      apply sub_eq_zero.mp
      rw [← hd b 1 g]
      exact congrArg (fun u : C.X 1 => u.1 1 g) hdb
    have hfixed (g : Field.absoluteGaloisGroup K) : X.ρ g (b.1 1) = b.1 1 := by
      have hg : X.ρ g (b.1 (g⁻¹ * g)) = b.1 g := DFunLike.congr_fun (b.2 g) g
      simpa using hg.trans (hconst g)
    obtain ⟨P,hP⟩ := hdesc (b.1 1) hfixed
    refine ⟨P, Subtype.ext (Subtype.ext ?_)⟩
    ext g
    exact hP.trans (hconst g).symm

variable {U V : Type*} [AddCommGroup U] [AddCommGroup V]

theorem quotient_card_of_equiv (e : U ≃+ V) (m : ℕ) :
    Nat.card ((U ⧸ (nsmulAddMonoidHom (α := U) m).range)) = Nat.card ((V ⧸ (nsmulAddMonoidHom (α := V) m).range)) := by
  apply Nat.card_congr
  refine (QuotientAddGroup.congr _ _ e ?_).toEquiv
  ext v
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨e x, (map_nsmul e m x).symm⟩
  · rintro ⟨x,rfl⟩
    refine ⟨m • e.symm x, ⟨e.symm x,rfl⟩, ?_⟩
    exact (map_nsmul e m _).trans (congrArg (m • ·) (e.apply_symm_apply x))

variable {F : Type*} [Field F] [NumberField F] [DecidableEq F] (W : Affine F)

/-- Exact cardinal identity for the local conditions in the registered problem. -/
theorem curve_count [W.IsElliptic] (n : ℕ) :
    let C := homogeneousCochains W.galoisRepresentation
    let d := (ConcreteCategory.hom (C.toCycles 0 1)).toLinearMap.toAddMonoidHom
    let f := (ConcreteCategory.hom (π W.galoisRepresentation 1)).toLinearMap.toAddMonoidHom
    let S (m : ℕ) :=
      let Z := W.tateShafarevich.comap f ⊓ (nsmulAddMonoidHom m).ker
      Z ⧸ ((nsmulAddMonoidHom m).ker.map d).comap Z.subtype
    Nat.card (S (2^n)) =
      Nat.card ((W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) (2^n)).range)) * Nat.card ((nsmulAddMonoidHom (α := W.tateShafarevich) (2^n)).ker) := by
  dsimp only
  obtain ⟨e⟩ := points_equiv_kernel W
  rw [quotient_card_of_equiv e]
  exact kummer_count _ _ _ _
    (fun b => ConcreteCategory.congr_hom ((homogeneousCochains W.galoisRepresentation).toCycles_comp_homologyπ 0 1) b)
    (exists_toCycles_of_homologyπ_eq_zero (homogeneousCochains W.galoisRepresentation) 0)
    (homologyπ_surjective (homogeneousCochains W.galoisRepresentation) 0) (divide_cochain W n)

/-- A finite list of point cosets accounting for the entire Selmer growth
forces the adjacent torsion layers to coincide. -/
theorem stop_of_counts {A G : Type*} [AddCommGroup A] [AddCommGroup G]
    (S : ℕ → ℕ) (counts : ∀ n, S n =
      Nat.card (G ⧸ (nsmulAddMonoidHom (α := G) (2^n)).range) *
      Nat.card (nsmulAddMonoidHom (α := A) (2^n)).ker)
    (k t : ℕ) (positive : 0 < S (k+1)) (P : Fin t → G)
    (hP : Function.Injective (fun i => (QuotientAddGroup.mk' _ ((2^k : ℕ) • P i) :
      G ⧸ (nsmulAddMonoidHom (α := G) ((2^k)*2)).range)))
    (hS : S (k+1) ≤ t * S k) :
    ∃ n : ℕ, ¬ 2^n ∣ Nat.card (nsmulAddMonoidHom (α := A) (2^n)).ker := by
  let m := 2^k
  let u := Nat.card (G ⧸ (nsmulAddMonoidHom (α := G) m).range)
  let v := Nat.card (G ⧸ (nsmulAddMonoidHom (α := G) (m*2)).range)
  let a := Nat.card (nsmulAddMonoidHom (α := A) m).ker
  let b := Nat.card (nsmulAddMonoidHom (α := A) (m*2)).ker
  rw [counts,pow_succ] at positive
  have pos : 0 < v*b := positive
  have : Finite (G ⧸ (nsmulAddMonoidHom (α := G) (m*2)).range) :=
    Nat.finite_of_card_ne_zero (Nat.pos_of_mul_pos_right pos).ne'
  have : Finite (nsmulAddMonoidHom (α := A) (2^(k+1))).ker := by
    rw [pow_succ]
    exact Nat.finite_of_card_ne_zero (Nat.pos_of_mul_pos_left pos).ne'
  have grow : t*u ≤ v := (point_bounds (A := G) m).1 t P hP
  rw [counts,counts,pow_succ] at hS
  have hba : v*b ≤ v*a := by
    calc v*b ≤ t*(u*a) := hS
         _ = (t*u)*a := (Nat.mul_assoc ..).symm
         _ ≤ v*a := Nat.mul_le_mul_right _ grow
  apply missing_of_plateau k
  rw [pow_succ]
  exact Nat.le_of_mul_le_mul_left hba (Nat.pos_of_mul_pos_right pos)

/-- The first layer of locally trivial torsion-valued cocycles is finite. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    let K := E.twoTorsionPolynomial.toPoly.SplittingField
    letI : NumberField K := NumberField.of_module_finite ℚ _
    let W := (E.baseChange K).toAffine
    let f := (ConcreteCategory.hom (π W.galoisRepresentation 1)).toLinearMap.toAddMonoidHom
    Finite ((nsmulAddMonoidHom (α := (W.tateShafarevich.comap f)) 2).ker)

/-- The arithmetic stopping assertion compares consecutive finite Selmer groups
with cosets witnessed by finitely many ground-field points. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    let K := E.twoTorsionPolynomial.toPoly.SplittingField
    letI : NumberField K := NumberField.of_module_finite ℚ _
    let W := (E.baseChange K).toAffine
    let C := homogeneousCochains W.galoisRepresentation
    let d := (ConcreteCategory.hom (C.toCycles 0 1)).toLinearMap.toAddMonoidHom
    let f := (ConcreteCategory.hom (π W.galoisRepresentation 1)).toLinearMap.toAddMonoidHom
    let S (m : ℕ) :=
      let Z := W.tateShafarevich.comap f ⊓ (nsmulAddMonoidHom m).ker
      Z ⧸ ((nsmulAddMonoidHom m).ker.map d).comap Z.subtype
    ∃ (k t : ℕ) (P : Fin t → W.Point),
      Function.Injective (fun i => (QuotientAddGroup.mk' _ ((2^k : ℕ) • P i) :
        (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) ((2^k)*2)).range))) ∧
      Nat.card (S (2^(k+1))) ≤ t * Nat.card (S (2^k))

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R2.H2 := by
  intro hfin hstop E _
  let K := E.twoTorsionPolynomial.toPoly.SplittingField
  letI : NumberField K := NumberField.of_module_finite ℚ _
  let W := (E.baseChange K).toAffine
  have : W.IsElliptic := inferInstanceAs (E.map (algebraMap ℚ K)).IsElliptic
  obtain ⟨k,t,P,hP,hS⟩ := hstop E
  let C := homogeneousCochains W.galoisRepresentation
  let d := (ConcreteCategory.hom (C.toCycles 0 1)).toLinearMap.toAddMonoidHom
  let f := (ConcreteCategory.hom (π W.galoisRepresentation 1)).toLinearMap.toAddMonoidHom
  let S (m : ℕ) :=
    let Z := W.tateShafarevich.comap f ⊓ (nsmulAddMonoidHom m).ker
    Z ⧸ ((nsmulAddMonoidHom m).ker.map d).comap Z.subtype
  have : Finite (S (2^(k+1))) := finite_local_levels d f W.tateShafarevich (hfin E) (k+1)
  exact stop_of_counts (fun n => Nat.card (S (2^n))) (curve_count W) k t Nat.card_pos P hP hS

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R2_H2_R2
