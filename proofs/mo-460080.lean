import OMAStatements.S_mo_460080
import Mathlib

namespace OMA.X_mo_460080
open OMA.S_mo_460080

section
variable (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]

lemma ext2 {x y : TruncatedWittVector p 2 R} (h0 : x.coeff 0 = y.coeff 0)
    (h1 : x.coeff 1 = y.coeff 1) : x = y :=
  TruncatedWittVector.ext (Fin.forall_fin_two.2 ⟨h0, h1⟩)

lemma coeff0_add (x y : TruncatedWittVector p 2 R) :
    (x + y).coeff 0 = x.coeff 0 + y.coeff 0 := by
  obtain ⟨X, rfl⟩ := WittVector.truncate_surjective p 2 R x
  obtain ⟨Y, rfl⟩ := WittVector.truncate_surjective p 2 R y
  rw [← map_add, WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_truncate]
  exact WittVector.add_coeff_zero X Y

lemma teich_coeff0 (a : R) : (teich p a).coeff 0 = a := by
  unfold teich
  rw [WittVector.coeff_truncate]
  exact WittVector.teichmuller_coeff_zero p a

lemma teich_mul (a b : R) : teich p (a * b) = teich p a * teich p b := by
  simp [teich, map_mul]

lemma teich_zero : teich p (0 : R) = 0 := by
  simp [teich, WittVector.teichmuller_zero]

lemma teich_one : teich p (1 : R) = 1 := by
  simp [teich]

variable [CharP R p]

lemma mulp_coeff0 (u : TruncatedWittVector p 2 R) : (u * p).coeff 0 = 0 := by
  obtain ⟨U, rfl⟩ := WittVector.truncate_surjective p 2 R u
  rw [← map_natCast (WittVector.truncate (p := p) (R := R) 2) p, ← map_mul,
    WittVector.coeff_truncate]
  exact WittVector.mul_charP_coeff_zero U

lemma mulp_coeff1 (u : TruncatedWittVector p 2 R) : (u * p).coeff 1 = u.coeff 0 ^ p := by
  obtain ⟨U, rfl⟩ := WittVector.truncate_surjective p 2 R u
  rw [← map_natCast (WittVector.truncate (p := p) (R := R) 2) p, ← map_mul,
    WittVector.coeff_truncate, WittVector.coeff_truncate]
  exact WittVector.mul_charP_coeff_succ U 0

lemma mulp_congr {u v : TruncatedWittVector p 2 R} (h : u.coeff 0 = v.coeff 0) :
    u * p = v * p := by
  apply ext2
  · rw [mulp_coeff0, mulp_coeff0]
  · rw [mulp_coeff1, mulp_coeff1, h]

lemma p_mul_p : (p : TruncatedWittVector p 2 R) * p = 0 := by
  have h : ((p : TruncatedWittVector p 2 R)).coeff 0 = (0 : TruncatedWittVector p 2 R).coeff 0 := by
    have h1 := mulp_coeff0 p (1 : TruncatedWittVector p 2 R)
    have h2 := mulp_coeff0 p (0 : TruncatedWittVector p 2 R)
    rw [one_mul] at h1
    rw [zero_mul] at h2
    rw [h1, h2]
  rw [mulp_congr p h, zero_mul]

/-- The second layer as an additive map. -/
noncomputable def lam : R →+ TruncatedWittVector p 2 R where
  toFun b := layer p b
  map_zero' := by simp [layer, teich_zero]
  map_add' x y := by
    unfold layer
    rw [← add_mul]
    apply mulp_congr
    rw [coeff0_add, teich_coeff0, teich_coeff0, teich_coeff0]

lemma lam_apply (b : R) : lam p b = teich p b * p := rfl

lemma lam_coeff0 (b : R) : (lam p b).coeff 0 = 0 := mulp_coeff0 p _

lemma lam_coeff1 (b : R) : (lam p b).coeff 1 = b ^ p := by
  rw [lam_apply, mulp_coeff1, teich_coeff0]

lemma teich_mul_lam (r b : R) : teich p r * lam p b = lam p (r * b) := by
  rw [lam_apply, lam_apply, teich_mul, mul_assoc]

lemma lam_mul_teich (s a : R) : lam p s * teich p a = lam p (s * a) := by
  rw [lam_apply, lam_apply, teich_mul]; ring

lemma lam_mul_lam (s b : R) : lam p s * lam p b = 0 := by
  rw [lam_apply, lam_apply]
  linear_combination (teich p s * teich p b) * p_mul_p (R := R) p

lemma digits_eq (a b : R) : digits p a b = teich p a + lam p b := rfl

variable [PerfectRing R p]

lemma digits_surj (x : TruncatedWittVector p 2 R) : ∃ a b, x = teich p a + lam p b := by
  obtain ⟨b, hb⟩ := (PerfectRing.bijective_frobenius (R := R) (p := p)).2
    ((x - teich p (x.coeff 0)).coeff 1)
  refine ⟨x.coeff 0, b, ?_⟩
  have h0 : (x - teich p (x.coeff 0)).coeff 0 = 0 := by
    have := coeff0_add p (x - teich p (x.coeff 0)) (teich p (x.coeff 0))
    rw [sub_add_cancel, teich_coeff0] at this
    exact (add_eq_right.1 this.symm)
  have : x - teich p (x.coeff 0) = lam p b := by
    apply ext2
    · rw [h0, lam_coeff0]
    · rw [lam_coeff1, ← hb]
  rw [← this]; ring

lemma digits_inj {a b a' b' : R} (h : teich p a + lam p b = teich p a' + lam p b') :
    a = a' ∧ b = b' := by
  have h0 := congrArg (fun x => x.coeff 0) h
  simp only [coeff0_add, teich_coeff0, lam_coeff0, add_zero] at h0
  subst h0
  refine ⟨rfl, ?_⟩
  have h1 := congrArg (fun x => x.coeff 1) (add_left_cancel h)
  simp only [lam_coeff1] at h1
  exact (PerfectRing.bijective_frobenius (R := R) (p := p)).1 h1

variable [IsDomain R] [ValuationRing R]

lemma carry_aux (a t : R) : ∃ c, (∀ I : Ideal R, a ∈ I → c ∈ I) ∧
    teich p a + teich p (a * t) = teich p (a + a * t) + lam p c := by
  obtain ⟨e, c', h⟩ := digits_surj p (teich p (1 : R) + teich p t)
  have h0 := congrArg (fun x => x.coeff 0) h
  simp only [coeff0_add, teich_coeff0, lam_coeff0, add_zero] at h0
  subst h0
  refine ⟨a * c', fun I ha => I.mul_mem_right _ ha, ?_⟩
  rw [← teich_mul_lam, show a + a * t = a * (1 + t) by ring, teich_mul, teich_mul]
  rw [teich_one] at h
  linear_combination teich p a * h

lemma carry (a a' : R) : ∃ c, (∀ I : Ideal R, a ∈ I → a' ∈ I → c ∈ I) ∧
    teich p a + teich p a' = teich p (a + a') + lam p c := by
  rcases ValuationRing.cond a a' with ⟨t, rfl | rfl⟩
  · obtain ⟨c, hc, h⟩ := carry_aux p a t
    exact ⟨c, fun I ha _ => hc I ha, h⟩
  · obtain ⟨c, hc, h⟩ := carry_aux p a' t
    refine ⟨c, fun I _ ha => hc I ha, ?_⟩
    rw [add_comm (teich p (a' * t)), add_comm (a' * t)]; exact h

lemma data_unique {K : Ideal (TruncatedWittVector p 2 R)} {d1 d2 : IdealData R}
    (h1 : Represents p d1 K) (h2 : Represents p d2 K) : d1 = d2 := by
  have hI : ∀ d : IdealData R, Represents p d K →
      ∀ a, a ∈ d.residueIdeal ↔ ∃ b, digits p a b ∈ K := by
    intro d h a
    constructor
    · intro ha
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (d.secondDigit ⟨a, ha⟩)
      exact ⟨b, (h a b).2 ⟨ha, hb⟩⟩
    · rintro ⟨b, hb⟩
      obtain ⟨ha, -⟩ := (h a b).1 hb
      exact ha
  have hJ : ∀ d : IdealData R, Represents p d K →
      ∀ b, b ∈ d.layerIdeal ↔ digits p 0 b ∈ K := by
    intro d h b
    rw [h 0 b]
    constructor
    · intro hb
      refine ⟨d.residueIdeal.zero_mem, ?_⟩
      have : (⟨0, d.residueIdeal.zero_mem⟩ : d.residueIdeal) = 0 := rfl
      rw [this, map_zero]; exact Ideal.Quotient.eq_zero_iff_mem.2 hb
    · rintro ⟨ha, hb⟩
      have : (⟨0, ha⟩ : d.residueIdeal) = 0 := rfl
      rw [this, map_zero] at hb; exact Ideal.Quotient.eq_zero_iff_mem.1 hb
  have e1 : d1.residueIdeal = d2.residueIdeal := by
    ext a; exact (hI _ h1 a).trans (hI _ h2 a).symm
  have e2 : d1.layerIdeal = d2.layerIdeal := by
    ext b; exact (hJ _ h1 b).trans (hJ _ h2 b).symm
  obtain ⟨I1, J1, le1, φ1⟩ := d1
  obtain ⟨I2, J2, le2, φ2⟩ := d2
  dsimp only at e1 e2
  subst e1 e2
  have : φ1 = φ2 := by
    ext ⟨a, ha⟩
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (φ1 ⟨a, ha⟩)
    obtain ⟨ha', hb'⟩ := (h2 a b).1 ((h1 a b).2 ⟨ha, hb⟩)
    rw [← hb]; exact hb'
  subst this
  rfl

theorem classifies_exists (K : Ideal (TruncatedWittVector p 2 R)) :
    ∃ data : IdealData R, Represents p data K := by
  let J : Ideal R :=
    { carrier := {b | lam p b ∈ K}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        rw [map_add]; exact K.add_mem hx hy
      smul_mem' := fun r x hx => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul] at hx ⊢
        rw [← teich_mul_lam]; exact K.mul_mem_left _ hx }
  let I : Ideal R :=
    { carrier := {a | ∃ b, teich p a + lam p b ∈ K}
      zero_mem' := ⟨0, by simp [teich_zero]⟩
      add_mem' := by
        rintro a a' ⟨b, hb⟩ ⟨b', hb'⟩
        obtain ⟨c, -, hc⟩ := carry p a a'
        refine ⟨b + b' + c, ?_⟩
        have := K.add_mem hb hb'
        convert this using 1
        rw [map_add, map_add]
        linear_combination -hc
      smul_mem' := by
        rintro r a ⟨b, hb⟩
        refine ⟨r * b, ?_⟩
        have := K.mul_mem_left (teich p r) hb
        rwa [mul_add, ← teich_mul, teich_mul_lam] at this }
  have hJ : ∀ b, b ∈ J ↔ lam p b ∈ K := fun b => Iff.rfl
  have hI : ∀ a, a ∈ I ↔ ∃ b, teich p a + lam p b ∈ K := fun a => Iff.rfl
  have hle : I ≤ J := by
    intro a ha
    obtain ⟨b, hb⟩ := (hI a).1 ha
    rw [hJ]
    have := K.mul_mem_left (lam p 1) hb
    rwa [mul_add, lam_mul_teich, lam_mul_lam, add_zero, one_mul] at this
  have hwd : ∀ a b b', teich p a + lam p b ∈ K → teich p a + lam p b' ∈ K →
      Ideal.Quotient.mk J b = Ideal.Quotient.mk J b' := by
    intro a b b' h h'
    rw [Ideal.Quotient.eq, hJ, map_sub]
    have := K.sub_mem h h'
    rwa [add_sub_add_left_eq_sub] at this
  let f : I → R ⧸ J := fun a => Ideal.Quotient.mk J (Classical.choose ((hI a.1).1 a.2))
  have hf : ∀ (a : I) (b : R), teich p a.1 + lam p b ∈ K → f a = Ideal.Quotient.mk J b :=
    fun a b hb => hwd a.1 _ _ (Classical.choose_spec ((hI a.1).1 a.2)) hb
  have hf' : ∀ (a : I), ∃ b, teich p a.1 + lam p b ∈ K ∧ f a = Ideal.Quotient.mk J b :=
    fun a => ⟨_, Classical.choose_spec ((hI a.1).1 a.2), rfl⟩
  let φ : I →ₗ[R] R ⧸ J :=
    { toFun := f
      map_add' := by
        intro x y
        obtain ⟨b, hb, hfb⟩ := hf' x
        obtain ⟨b', hb', hfb'⟩ := hf' y
        obtain ⟨c, hcI, hc⟩ := carry p x.1 y.1
        have hcJ : c ∈ J := hle (hcI I x.2 y.2)
        have h1 : teich p (x + y : I).1 + lam p (b + b' + c) ∈ K := by
          have := K.add_mem hb hb'
          convert this using 1
          rw [map_add, map_add]
          show teich p (x.1 + y.1) + _ = _
          linear_combination -hc
        rw [hf _ _ h1, hfb, hfb', map_add, map_add, Ideal.Quotient.eq_zero_iff_mem.2 hcJ,
          add_zero]
      map_smul' := by
        intro r x
        obtain ⟨b, hb, hfb⟩ := hf' x
        have h1 : teich p (r • x : I).1 + lam p (r * b) ∈ K := by
          have := K.mul_mem_left (teich p r) hb
          rwa [mul_add, ← teich_mul, teich_mul_lam] at this
        rw [hf _ _ h1, hfb, map_mul]
        rfl }
  refine ⟨⟨I, J, hle, φ⟩, ?_⟩
  intro a b
  show teich p a + lam p b ∈ K ↔ ∃ ha : a ∈ I, Ideal.Quotient.mk J b = f ⟨a, ha⟩
  constructor
  · intro h
    exact ⟨⟨b, h⟩, (hf ⟨a, ⟨b, h⟩⟩ b h).symm⟩
  · rintro ⟨ha, hb⟩
    obtain ⟨b', hb', hfb'⟩ := hf' ⟨a, ha⟩
    rw [hfb', Ideal.Quotient.eq, hJ, map_sub] at hb
    have := K.add_mem hb' hb
    rwa [add_assoc, add_sub_cancel] at this

theorem ideal_exists (data : IdealData R) :
    ∃ K : Ideal (TruncatedWittVector p 2 R), Represents p data K := by
  obtain ⟨I, J, hle, φ⟩ := data
  let K : Ideal (TruncatedWittVector p 2 R) :=
    { carrier := {x | ∃ a b, x = teich p a + lam p b ∧
        ∃ ha : a ∈ I, Ideal.Quotient.mk J b = φ ⟨a, ha⟩}
      zero_mem' := by
        refine ⟨0, 0, by simp [teich_zero], I.zero_mem, ?_⟩
        have : (⟨0, I.zero_mem⟩ : I) = 0 := rfl
        rw [this, map_zero, map_zero]
      add_mem' := by
        rintro _ _ ⟨a, b, rfl, ha, hb⟩ ⟨a', b', rfl, ha', hb'⟩
        obtain ⟨c, hcI, hc⟩ := carry p a a'
        refine ⟨a + a', b + b' + c, ?_, I.add_mem ha ha', ?_⟩
        · rw [map_add, map_add]; linear_combination hc
        · have : (⟨a + a', I.add_mem ha ha'⟩ : I) = ⟨a, ha⟩ + ⟨a', ha'⟩ := rfl
          rw [this, map_add φ, ← hb, ← hb', map_add, map_add,
            Ideal.Quotient.eq_zero_iff_mem.2 (hle (hcI I ha ha')), add_zero]
      smul_mem' := by
        rintro w _ ⟨a, b, rfl, ha, hb⟩
        obtain ⟨r, s, rfl⟩ := digits_surj p w
        refine ⟨r * a, r * b + s * a, ?_, I.mul_mem_left r ha, ?_⟩
        · rw [smul_eq_mul, map_add, teich_mul, ← teich_mul_lam, ← lam_mul_teich]
          linear_combination lam_mul_lam p s b
        · have : (⟨r * a, I.mul_mem_left r ha⟩ : I) = r • ⟨a, ha⟩ := rfl
          rw [this, map_smul φ, ← hb, map_add, map_mul,
            Ideal.Quotient.eq_zero_iff_mem.2 (hle (I.mul_mem_left s ha)), add_zero]
          rfl }
  refine ⟨K, ?_⟩
  intro a b
  show (∃ a' b', teich p a + lam p b = teich p a' + lam p b' ∧
        ∃ ha : a' ∈ I, Ideal.Quotient.mk J b' = φ ⟨a', ha⟩) ↔ _
  constructor
  · rintro ⟨a', b', h, ha', hb'⟩
    obtain ⟨rfl, rfl⟩ := digits_inj p h
    exact ⟨ha', hb'⟩
  · rintro ⟨ha, hb⟩
    exact ⟨a, b, rfl, ha, hb⟩

theorem classifies : Classifies p R := by
  constructor
  · intro K
    obtain ⟨d, hd⟩ := classifies_exists p K
    exact ⟨d, hd, fun d' hd' => data_unique p hd' hd⟩
  · intro data
    obtain ⟨K, hK⟩ := ideal_exists p data
    refine ⟨K, hK, fun K' hK' => ?_⟩
    ext x
    obtain ⟨a, b, rfl⟩ := digits_surj p x
    exact (hK' a b).trans (hK a b).symm

end

theorem valuation_case (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p] [PerfectRing F p]
    (Γ : Type*) [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) :
    Classifies p v.valuationSubring := by
  haveI : CharP v.valuationSubring p :=
    inferInstanceAs (CharP v.valuationSubring.toSubring p)
  haveI : PerfectRing v.valuationSubring p := by
    apply PerfectRing.ofSurjective
    intro x
    obtain ⟨y, hy⟩ := (PerfectRing.bijective_frobenius (R := F) (p := p)).2 x.1
    have hy' : y ^ p = x.1 := hy
    have hmem : y ∈ v.valuationSubring := by
      rw [Valuation.mem_valuationSubring_iff]
      have hx : v x.1 ≤ 1 := (Valuation.mem_valuationSubring_iff v x.1).1 x.2
      rw [← hy', map_pow] at hx
      exact (pow_le_one_iff (Fact.out : p.Prime).ne_zero).1 hx
    exact ⟨⟨y, hmem⟩, Subtype.ext hy'⟩
  exact classifies p

end OMA.X_mo_460080

theorem OMA.solution : type_of% @OMA.S_mo_460080.main := by
  intro p _
  exact ⟨fun R _ _ _ _ _ => OMA.X_mo_460080.classifies p,
    fun F _ _ _ Γ _ v => OMA.X_mo_460080.valuation_case p F Γ v⟩
