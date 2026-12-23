import OMAStatements.S_mo_488064
import Mathlib

namespace OMA.P_mo_488064

open SkewMonoidAlgebra

noncomputable section

private theorem groupTwo {G : Type*} [Group G] [Fintype G] (h : Fintype.card G = 2) :
    ∃ g : G, g ≠ 1 ∧ g * g = 1 ∧ ∀ i : G, i = 1 ∨ i = g := by
  have hn : Nat.card G = 2 := by simpa [Nat.card_eq_fintype_card] using h
  obtain ⟨g, hg, hu⟩ := (Nat.card_eq_two_iff' (1 : G)).mp hn
  have hall (i : G) : i = 1 ∨ i = g := by
    by_cases hi : i = 1
    · exact Or.inl hi
    · exact Or.inr (hu i hi)
  refine ⟨g, hg, (hall _).resolve_right ?_, hall⟩
  intro hgg
  exact hg (mul_left_cancel (hgg.trans (mul_one g).symm))

section Coordinates

variable {A G : Type*} [Ring A] [Group G] [MulSemiringAction G A]

private abbrev pair (g : G) (a b : A) : SkewMonoidAlgebra A G := single 1 a + single g b

private theorem pair_one (g : G) (hg : g ≠ 1) (a b : A) : (pair g a b).coeff 1 = a := by
  classical
  simp [pair, coeff_add, hg, Ne.symm hg]

private theorem pair_gen (g : G) (hg : g ≠ 1) (a b : A) : (pair g a b).coeff g = b := by
  classical
  simp [pair, coeff_add, hg, Ne.symm hg]

private theorem pair_ext (g : G) (hg : g ≠ 1) (hall : ∀ i : G, i = 1 ∨ i = g)
    (z : SkewMonoidAlgebra A G) : pair g (z.coeff 1) (z.coeff g) = z := by
  ext i
  rcases hall i with rfl | rfl
  · exact pair_one _ hg _ _
  · exact pair_gen _ hg _ _

private theorem pair_mul (g : G) (hgg : g * g = 1) (a b c d : A) :
    pair g a b * pair g c d = pair g (a * c + b * (g • d)) (a * d + b * (g • c)) := by
  simp only [pair, add_mul, mul_add, single_mul_single, one_mul, mul_one, one_smul, hgg,
    single_add]
  abel

private theorem pair_add (g : G) (a b c d : A) :
    pair g a b + pair g c d = pair g (a + c) (b + d) := by
  simp only [pair, single_add]
  abel

private theorem pair_sub (g : G) (a b c d : A) :
    pair g a b - pair g c d = pair g (a - c) (b - d) := by
  apply sub_eq_iff_eq_add.mpr
  simp only [pair_add, sub_add_cancel]

end Coordinates

section Corners

variable {A : Type*} [Ring A]

private theorem centralGenerator [IsSemisimpleRing A] (I : Ideal A) [I.IsTwoSided] :
    ∃ e : A, IsIdempotentElem e ∧ IsMulCentral e ∧ ∀ a, a ∈ I ↔ a * e = a := by
  obtain ⟨e, he, hI⟩ := IsSemisimpleRing.ideal_eq_span_idempotent I
  have hmem (a : A) : a ∈ I ↔ a * e = a := by
    rw [hI, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨a, rfl⟩
      rw [mul_assoc, he.eq]
    · exact fun ha => ⟨a, ha⟩
  have heI : e ∈ I := (hmem e).mpr he.eq
  have her (a : A) : (e * a) * e = e * a :=
    (hmem _).mp (I.mul_mem_right a heI)
  refine ⟨e, he, ?_, hmem⟩
  have hz (a : A) : a * e - e * a = 0 := by
    let x := a * e - e * a
    have hleft : e * x = 0 := by
      dsimp [x]
      rw [mul_sub, ← mul_assoc e a e, her, ← mul_assoc e e a, he.eq, sub_self]
    have hright : x * e = x := by
      dsimp [x]
      rw [sub_mul, mul_assoc a e e, he.eq, her]
    have hx (y : A) : (y * x) * (y * x) = 0 := by
      have hy : x * y * e = x * y :=
        (hmem _).mp (I.mul_mem_right y ((hmem _).mpr hright))
      have hxy : x * y * x = 0 := by
        rw [← hy, mul_assoc, hleft, mul_zero]
      calc
        (y * x) * (y * x) = y * (x * y * x) := by noncomm_ring
        _ = 0 := by rw [hxy, mul_zero]
    have hj : x ∈ Ring.jacobson A := by
      rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
      intro y
      refine ⟨1 - y * x, ?_⟩
      rw [Submodule.mem_bot]
      calc
        (1 - y * x) * y * x + (1 - y * x) - 1 = -((y * x) * (y * x)) := by
          noncomm_ring
        _ = 0 := by rw [hx, neg_zero]
    simpa [IsSemisimpleRing.jacobson_eq_bot] using hj
  exact Semigroup.mem_center_iff.mpr fun a => sub_eq_zero.mp (hz a)

private def cornerMap {e : A} (he : IsIdempotentElem e) (hc : IsMulCentral e) :
    A →+* he.Corner where
  toFun x := ⟨e * x, (Subsemigroup.mem_corner_iff_mul_left he hc).mpr (by
    rw [← mul_assoc, he.eq])⟩
  map_zero' := Subtype.ext (mul_zero _)
  map_one' := Subtype.ext (mul_one _)
  map_add' _ _ := Subtype.ext (mul_add _ _ _)
  map_mul' x y := Subtype.ext (show e * (x * y) = (e * x) * (e * y) from by
    rw [← mul_assoc e x y, ← mul_assoc (e * x) e y, mul_assoc e x e,
      ← (hc.comm x).eq, ← mul_assoc e e x, he.eq])

private theorem cornerMap_surjective {e : A} (he : IsIdempotentElem e) (hc : IsMulCentral e) :
    Function.Surjective (cornerMap he hc) := by
  intro x
  exact ⟨x.1, Subtype.ext ((Subsemigroup.mem_corner_iff_mul_left he hc).mp x.2)⟩

private abbrev cornerAlgebra (k : Type*) [CommRing k] [Algebra k A] {e : A}
    (he : IsIdempotentElem e) (hc : IsMulCentral e) : Algebra k he.Corner :=
  ((cornerMap he hc).comp (algebraMap k A)).toAlgebra' fun r x => by
    obtain ⟨a, rfl⟩ := cornerMap_surjective he hc x
    exact (Commute.map (Algebra.commutes r a) (cornerMap he hc)).eq

private theorem compl_idem {e : A} (he : IsIdempotentElem e) : IsIdempotentElem (1 - e) := by
  change (1 - e) * (1 - e) = 1 - e
  calc
    (1 - e) * (1 - e) = 1 - e - e + e * e := by noncomm_ring
    _ = 1 - e := by rw [he.eq]; abel

private theorem compl_central {e : A} (hc : IsMulCentral e) : IsMulCentral (1 - e) := by
  exact Semigroup.mem_center_iff.mpr fun a => by
    simp [mul_sub, sub_mul, (hc.comm a).eq]

private def cornerSplit {e : A} (he : IsIdempotentElem e) (hc : IsMulCentral e) :
    A ≃+* he.Corner × (compl_idem he).Corner := by
  let p := cornerMap he hc
  let q := cornerMap (compl_idem he) (compl_central hc)
  refine RingEquiv.ofBijective (p.prod q) ⟨?_, ?_⟩
  · intro x y h
    have hp : e * x = e * y := congrArg (fun z => z.1.1) h
    have hq : (1 - e) * x = (1 - e) * y := congrArg (fun z => z.2.1) h
    have hsum (z : A) : e * z + (1 - e) * z = z := by
      rw [← add_mul, show e + (1 - e) = 1 by abel, one_mul]
    rw [← hsum x, ← hsum y, hp, hq]
  · rintro ⟨a, b⟩
    have ha := (Subsemigroup.mem_corner_iff_mul_left he hc).mp a.2
    have hb := (Subsemigroup.mem_corner_iff_mul_left (compl_idem he) (compl_central hc)).mp b.2
    have hqa : (1 - e) * a.1 = 0 := by rw [sub_mul, one_mul, ha, sub_self]
    have hpb : e * b.1 = 0 := by
      have h := hb
      rw [sub_mul, one_mul, sub_eq_self] at h
      exact h
    refine ⟨a.1 + b.1, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · change e * (a.1 + b.1) = a.1
      rw [mul_add, ha, hpb, add_zero]
    · change (1 - e) * (a.1 + b.1) = b.1
      rw [mul_add, hqa, hb, zero_add]

end Corners

section Radical

variable {A G : Type*} [Ring A] [Group G] [MulSemiringAction G A]
variable [IsSemisimpleRing A] [IsArtinianRing (SkewMonoidAlgebra A G)]

private theorem radical_disjoint {a : A}
    (ha : single (1 : G) a ∈ Ring.jacobson (SkewMonoidAlgebra A G)) : a = 0 := by
  let f : A →+* SkewMonoidAlgebra A G := singleOneRingHom
  have hf : Function.Injective f := by
    intro x y h
    change single (1 : G) x = single (1 : G) y at h
    simpa using congrArg (fun z : SkewMonoidAlgebra A G => z.coeff 1) h
  have hj : a ∈ Ring.jacobson A := by
    rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
    intro y
    have hfy : f (y * a) ∈ Ring.jacobson (SkewMonoidAlgebra A G) := by
      rw [map_mul]
      exact Ideal.mul_mem_left _ (f y) ha
    obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson_bot
      (R := SkewMonoidAlgebra A G)
    rw [Ideal.jacobson_bot] at hn
    have hz := Ideal.pow_mem_pow hfy n
    rw [hn, Ideal.zero_eq_bot, Submodule.mem_bot, ← map_pow f] at hz
    have hp : IsNilpotent (y * a) := ⟨n, hf (hz.trans (map_zero f).symm)⟩
    obtain ⟨u, hu⟩ := hp.isUnit_one_add
    refine ⟨(↑u⁻¹ : A), ?_⟩
    rw [Submodule.mem_bot]
    have hinv : (↑u⁻¹ : A) * (1 + y * a) = 1 := by
      rw [← hu]
      simp
    calc
      (↑u⁻¹ : A) * y * a + ↑u⁻¹ - 1 = (↑u⁻¹ : A) * (1 + y * a) - 1 := by
        noncomm_ring
      _ = 0 := by rw [hinv, sub_self]
  simpa [IsSemisimpleRing.jacobson_eq_bot] using hj

private theorem radical_support (g : G) (hg : g ≠ 1) (hgg : g * g = 1)
    (hall : ∀ i : G, i = 1 ∨ i = g) (h₂ : ∀ a : A, a + a = 0) :
    ∃ e c : A, IsIdempotentElem e ∧ IsMulCentral e ∧ g • e = e ∧
      c * (g • c) = e ∧ (∀ a, c * (g • a) = a * c) ∧
      ∀ z ∈ Ring.jacobson (SkewMonoidAlgebra A G), pair g e 0 * z = z := by
  let J := Ring.jacobson (SkewMonoidAlgebra A G)
  let I : Ideal A :=
    { carrier := {a | ∃ b, pair g a b ∈ J}
      zero_mem' := ⟨0, by simp [pair]⟩
      add_mem' := by
        rintro a d ⟨b, hb⟩ ⟨f, hf⟩
        exact ⟨b + f, pair_add g a b d f ▸ J.add_mem hb hf⟩
      smul_mem' := by
        rintro a d ⟨b, hb⟩
        refine ⟨a * b, ?_⟩
        simpa [pair_mul, hgg] using J.mul_mem_left (pair g a 0) hb }
  have : I.IsTwoSided := ⟨by
    rintro a d ⟨b, hb⟩
    refine ⟨b * (g • d), ?_⟩
    simpa [pair_mul, hgg] using Ideal.mul_mem_right (pair g d 0) J hb⟩
  have hswap {a b : A} (h : pair g a b ∈ J) : pair g b a ∈ J := by
    simpa [pair_mul, hgg] using Ideal.mul_mem_right (pair g 0 1) J h
  have hact {a b : A} (h : pair g a b ∈ J) : pair g (g • a) (g • b) ∈ J := by
    apply hswap
    simpa [pair_mul, hgg] using J.mul_mem_left (pair g 0 1) h
  have hone {a : A} (h : pair g a 0 ∈ J) : a = 0 := by
    apply radical_disjoint (G := G)
    simpa [pair] using h
  have hunique {a b d : A} (hb : pair g a b ∈ J) (hd : pair g a d ∈ J) : b = d := by
    have hs := J.sub_mem hb hd
    rw [pair_sub, sub_self] at hs
    exact sub_eq_zero.mp (hone (hswap hs))
  obtain ⟨e, he, hec, hI⟩ := centralGenerator I
  obtain ⟨c, hn⟩ : ∃ c, pair g e c ∈ J := (hI e).mpr he.eq
  have hc : c * e = c := (hI c).mp ⟨e, hswap hn⟩
  have hac (a : A) : g • (g • a) = a := by rw [← mul_smul, hgg, one_smul]
  have hge : g • e = e := by
    have h := (hI (g • e)).mp ⟨g • c, hact hn⟩
    have h' : e * (g • e) = e := by
      simpa only [smul_mul', hac] using congrArg (fun a : A => g • a) h
    calc
      g • e = (g • e) * e := h.symm
      _ = e * (g • e) := (hec.comm (g • e)).eq.symm
      _ = e := h'
  have hleft : e * c = c := (hec.comm c).eq.trans hc
  have hcc : c * (g • c) = e := by
    have hj := J.mul_mem_left (pair g e c) hn
    simp only [pair_mul g hgg, he.eq, hge, hc, hleft, h₂] at hj
    exact add_left_cancel ((hone hj).trans (h₂ e).symm)
  have hcomm (a : A) : c * (g • a) = a * c := by
    have hl := J.mul_mem_left (pair g a 0) hn
    have hr := Ideal.mul_mem_right (pair g a 0) J hn
    simp only [pair_mul, hgg, smul_zero, mul_zero, zero_mul, add_zero, zero_add] at hl hr
    rw [(hec.comm a).eq] at hr
    exact hunique hr hl
  refine ⟨e, c, he, hec, hge, hcc, hcomm, ?_⟩
  intro z hz
  rw [← pair_ext g hg hall z] at hz ⊢
  obtain ⟨ha, hb⟩ : (z.coeff 1) * e = z.coeff 1 ∧ (z.coeff g) * e = z.coeff g :=
    ⟨(hI _).mp ⟨_, hz⟩, (hI _).mp ⟨_, hswap hz⟩⟩
  simp [pair_mul, hgg, (hec.comm (z.coeff 1)).eq, (hec.comm (z.coeff g)).eq, ha, hb]

end Radical

section DualNumbers

variable {k A G : Type*} [CommRing k] [Ring A] [Algebra k A]
variable [Group G] [MulSemiringAction G A] [SMulCommClass G k A]

private theorem skew_idem (g : G) (hgg : g * g = 1) {e : A}
    (he : IsIdempotentElem e) : IsIdempotentElem (pair g e 0) := by
  change pair g e 0 * pair g e 0 = pair g e 0
  simp [pair_mul, hgg, he.eq]

private theorem skew_central (g : G) (hg : g ≠ 1) (hgg : g * g = 1)
    (hall : ∀ i : G, i = 1 ∨ i = g) {e : A} (hec : IsMulCentral e) (hge : g • e = e) :
    IsMulCentral (pair g e 0) := by
  apply Semigroup.mem_center_iff.mpr
  intro z
  rw [← pair_ext g hg hall z]
  simp [pair_mul, hgg, hge, (hec.comm (z.coeff 1)).eq, (hec.comm (z.coeff g)).eq]

private def dualCornerEquiv (g : G) (hg : g ≠ 1) (hgg : g * g = 1)
    (hall : ∀ i : G, i = 1 ∨ i = g) (h₂ : ∀ a : A, a + a = 0)
    {e c : A} (he : IsIdempotentElem e) (hec : IsMulCentral e) (hge : g • e = e)
    (hcc : c * (g • c) = e) (hcomm : ∀ a, c * (g • a) = a * c) :
    letI := cornerAlgebra k he hec
    letI := cornerAlgebra k (skew_idem g hgg he) (skew_central g hg hgg hall hec hge)
    TrivSqZeroExt he.Corner he.Corner ≃ₐ[k] (skew_idem g hgg he).Corner := by
  let he' := skew_idem g hgg he
  let hc' := skew_central g hg hgg hall hec hge
  letI := cornerAlgebra k he hec
  letI := cornerAlgebra k he' hc'
  have hleft (x : he.Corner) : e * x.1 = x.1 :=
    (Subsemigroup.mem_corner_iff_mul_left he hec).mp x.2
  have hright (x : he.Corner) : x.1 * e = x.1 :=
    (Subsemigroup.mem_corner_iff_mul_right he hec).mp x.2
  have hcc' : (g • c) * c = e := by
    have h := congrArg (fun a : A => g • a) hcc
    rw [smul_mul', ← mul_smul, hgg, one_smul, hge] at h
    exact h
  let f : TrivSqZeroExt he.Corner he.Corner →ₐ[k] he'.Corner :=
    { toFun := fun x => ⟨pair g (x.fst.1 + x.snd.1) (x.snd.1 * c),
        (Subsemigroup.mem_corner_iff_mul_left he' hc').mpr (by
          change pair g e 0 * pair g (x.fst.1 + x.snd.1) (x.snd.1 * c) =
            pair g (x.fst.1 + x.snd.1) (x.snd.1 * c)
          simp only [pair_mul g hgg, zero_mul, add_zero, mul_add, ← mul_assoc, hleft])⟩
      map_one' := Subtype.ext (show pair g (e + 0) (0 * c) = pair g e 0 by simp)
      map_zero' := Subtype.ext (show pair g ((0 : A) + 0) (0 * c) = 0 by simp [pair])
      map_add' := by
        intro x y
        apply Subtype.ext
        change pair g ((x.fst.1 + y.fst.1) + (x.snd.1 + y.snd.1))
            ((x.snd.1 + y.snd.1) * c) =
          pair g (x.fst.1 + x.snd.1) (x.snd.1 * c) + pair g (y.fst.1 + y.snd.1) (y.snd.1 * c)
        rw [pair_add, add_mul]
        congr 1
        abel
      map_mul' := by
        intro x y
        apply Subtype.ext
        let a := x.fst.1
        let b := x.snd.1
        let d := y.fst.1
        let t := y.snd.1
        change pair g (a * d + (a * t + b * d)) ((a * t + b * d) * c) =
          pair g (a + b) (b * c) * pair g (d + t) (t * c)
        have haux (z : A) : b * c * (g • z) = b * z * c := by
          rw [mul_assoc, hcomm, ← mul_assoc]
        have haux₂ : b * c * (g • (t * c)) = b * t := by
          rw [smul_mul', ← mul_assoc, haux, mul_assoc, hcc, mul_assoc b t e,
            show t * e = t from hright y.snd]
        rw [pair_mul g hgg, haux₂, haux (d + t)]
        congr 1
        · calc
            a * d + (a * t + b * d) =
                a * d + (a * t + b * d) + (b * t + b * t) := by rw [h₂, add_zero]
            _ = (a + b) * (d + t) + b * t := by
              simp only [add_mul, mul_add]
              abel
        · calc
            (a * t + b * d) * c =
                (a * t + b * d + (b * t + b * t)) * c := by rw [h₂, add_zero]
            _ = (a + b) * (t * c) + b * (d + t) * c := by noncomm_ring
      commutes' := fun r => Subtype.ext (show
        pair g (e * algebraMap k A r + 0) (0 * c) =
          pair g e 0 * single 1 (algebraMap k A r) from by
          simpa [pair, single_mul_single]) }
  refine AlgEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    have h' : pair g (x.fst.1 + x.snd.1) (x.snd.1 * c) =
        pair g (y.fst.1 + y.snd.1) (y.snd.1 * c) := congrArg Subtype.val h
    have h₁ := congrArg (fun z : SkewMonoidAlgebra A G => z.coeff 1) h'
    have h₂' := congrArg (fun z : SkewMonoidAlgebra A G => z.coeff g) h'
    simp only [pair_one g hg] at h₁
    simp only [pair_gen g hg] at h₂'
    have hsnd : x.snd.1 = y.snd.1 := by
      have hmul := congrArg (fun b : A => b * (g • c)) h₂'
      simpa only [mul_assoc, hcc, hright] using hmul
    have hfst : x.fst.1 = y.fst.1 := add_right_cancel (hsnd ▸ h₁)
    exact TrivSqZeroExt.ext (Subtype.ext hfst) (Subtype.ext hsnd)
  · intro z
    let a := z.1.coeff 1
    let b := z.1.coeff g
    have hz : pair g e 0 * pair g a b = pair g a b := by
      simpa only [a, b, pair_ext g hg hall] using
        (Subsemigroup.mem_corner_iff_mul_left he' hc').mp z.2
    simp only [pair_mul, hgg, zero_mul, add_zero] at hz
    have ha : e * a = a := by
      simpa only [pair_one g hg] using
        congrArg (fun z : SkewMonoidAlgebra A G => z.coeff 1) hz
    have hb : e * b = b := by
      simpa only [pair_gen g hg] using
        congrArg (fun z : SkewMonoidAlgebra A G => z.coeff g) hz
    let v := b * (g • c)
    have hv : e * v = v := by dsimp [v]; rw [← mul_assoc, hb]
    have hu : e * (a - v) = a - v := by rw [mul_sub, ha, hv]
    refine ⟨⟨⟨a - v, (Subsemigroup.mem_corner_iff_mul_left he hec).mpr hu⟩,
      ⟨v, (Subsemigroup.mem_corner_iff_mul_left he hec).mpr hv⟩⟩, Subtype.ext ?_⟩
    change pair g (a - v + v) (v * c) = z.1
    rw [sub_add_cancel, show v * c = b by
      dsimp [v]
      rw [mul_assoc, hcc', ← (hec.comm b).eq, hb]]
    exact pair_ext g hg hall _

end DualNumbers

end

end OMA.P_mo_488064

open OMA.P_mo_488064

theorem OMA.solution : type_of% @OMA.S_mo_488064.main := by
  classical
  intro k A G _ _ _ _ _ _ _ _ _ _ hG
  let R := SkewMonoidAlgebra A G
  letI : Module.Finite k R := Module.Finite.equiv
    ((SkewMonoidAlgebra.coeffLinearEquiv (S := k)).trans (Finsupp.linearEquivFunOnFinite k A G)).symm
  letI : IsArtinianRing R := IsArtinianRing.of_finite k R
  obtain ⟨g, hg, hgg, hall⟩ := groupTwo hG
  have ht : (2 : A) = 0 := by
    have hk : (2 : k) = 0 := CharP.cast_eq_zero k 2
    calc
      (2 : A) = algebraMap k A 2 := (map_ofNat (algebraMap k A) 2).symm
      _ = 0 := by rw [hk, map_zero]
  have h₂ (a : A) : a + a = 0 := by rw [← two_mul, ht, zero_mul]
  obtain ⟨e, c, he, hec, hge, hcc, hcomm, hJ⟩ :=
    radical_support g hg hgg hall h₂
  let E := pair g e 0
  let he' : IsIdempotentElem E := skew_idem g hgg he
  let hc' : IsMulCentral E := skew_central g hg hgg hall hec hge
  let hp := compl_idem he'
  let hpc := compl_central hc'
  letI := cornerAlgebra k he hec
  letI := cornerAlgebra k he' hc'
  letI := cornerAlgebra k hp hpc
  have hs₁ : IsSemisimpleRing he.Corner :=
    (cornerMap he hec).isSemisimpleRing_of_surjective (cornerMap_surjective he hec)
  let q := cornerMap hp hpc
  have hq (z : R) (hz : z ∈ Ring.jacobson R) : q z = 0 := by
    apply Subtype.ext
    change (1 - E) * z = 0
    rw [sub_mul, one_mul, hJ z hz, sub_self]
  let q' := Ideal.Quotient.lift (Ring.jacobson R) q hq
  have hqs : Function.Surjective q' := by
    intro z
    obtain ⟨x, hx⟩ := cornerMap_surjective hp hpc z
    exact ⟨Ideal.Quotient.mk _ x, hx⟩
  have hs₂ : IsSemisimpleRing hp.Corner := q'.isSemisimpleRing_of_surjective hqs
  let split : R ≃ₐ[k] he'.Corner × hp.Corner :=
    { cornerSplit he' hc' with commutes' := fun _ => rfl }
  let dual := dualCornerEquiv (k := k) g hg hgg hall h₂ he hec hge hcc hcomm
  exact ⟨he.Corner, hp.Corner, inferInstance, inferInstance, inferInstance, inferInstance,
    hs₁, hs₂, ⟨split.trans (AlgEquiv.prodCongr dual.symm (AlgEquiv.refl : hp.Corner ≃ₐ[k] hp.Corner))⟩⟩
