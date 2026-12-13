import OMAStatements.S_mo_250872
/- References:
S. Hamid Hassanzadeh, Symbolic powers of prime ideals, MathOverflow (2016), https://mathoverflow.net/questions/250872
-/

namespace OMA.SymbolicDepth

open TrivSqZeroExt
variable {S : Type*} [CommRing S]

abbrev Q (z : S) := QuadraticAlgebra S z 0
abbrev T (z : S) := TrivSqZeroExt (Q z) (Q z)

def lattice (x y z : S) : Subalgebra S (T z) where
  carrier := {r | x ∣ r.fst.im ∧ x ∣ r.snd.re - y * r.snd.im}
  zero_mem' := by simp
  one_mem' := by
    change x ∣ (0 : S) ∧ x ∣ 0-y*0
    simp
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    change x ∣ a.fst.im + b.fst.im ∧ x ∣ a.snd.re + b.snd.re - y * (a.snd.im + b.snd.im)
    exact ⟨dvd_add ha hb, by convert dvd_add ha' hb' using 1 <;> ring⟩
  mul_mem' := by
    rintro a b ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ ⟨⟨k, hk⟩, ⟨l, hl⟩⟩
    have hs₁ : a.snd.re = x * j + y * a.snd.im := sub_eq_iff_eq_add.mp hj
    have hs₂ : b.snd.re = x * l + y * b.snd.im := sub_eq_iff_eq_add.mp hl
    constructor
    · change x ∣ (a.fst * b.fst).im
      rw [QuadraticAlgebra.im_mul, hi, hk]
      exact ⟨a.fst.re * k + i * b.fst.re, by ring⟩
    · change x ∣ (a.fst * b.snd + a.snd * b.fst).re -
        y * (a.fst * b.snd + a.snd * b.fst).im
      simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
        QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, hi, hk, hs₁, hs₂]
      exact ⟨a.fst.re * l + b.fst.re * j +
        (z - y^2) * (i * b.snd.im + k * a.snd.im) -
        x * y * (i * l + k * j), by ring⟩
  algebraMap_mem' r := by
    change x ∣ (0 : S) ∧ x ∣ 0 - y * 0
    simp

abbrev R (x y z : S) := ↥(lattice x y z)

def pack (x y z a b u v : S) : R x y z :=
  ⟨⟨⟨a, x * b⟩, ⟨x * u + y * v, v⟩⟩,
    ⟨dvd_mul_right _ _, ⟨u, by
      change x*u+y*v-y*v = x*u
      ring⟩⟩⟩

theorem pack_surj (x y z : S) (r : R x y z) :
    ∃ a b u v, pack x y z a b u v = r := by
  obtain ⟨⟨b, hb⟩, ⟨u, hu⟩⟩ := r.property
  exact ⟨r.val.fst.re, b, u, r.val.snd.im, Subtype.ext
    (TrivSqZeroExt.ext (QuadraticAlgebra.ext rfl hb.symm)
      (QuadraticAlgebra.ext (sub_eq_iff_eq_add.mp hu).symm rfl))⟩

theorem pack_eq [IsDomain S] {x y z a b u v a' b' u' v' : S} (hx : x ≠ 0)
    (h : pack x y z a b u v = pack x y z a' b' u' v') :
    a = a' ∧ b = b' ∧ u = u' ∧ v = v' := by
  have ha := congrArg (fun r : R x y z => r.val.fst.re) h
  have hb := congrArg (fun r : R x y z => r.val.fst.im) h
  have hu := congrArg (fun r : R x y z => r.val.snd.re) h
  have hv := congrArg (fun r : R x y z => r.val.snd.im) h
  change x * b = x * b' at hb
  change x * u + y * v = x * u' + y * v' at hu
  change v = v' at hv
  rw [hv] at hu
  exact ⟨ha, mul_left_cancel₀ hx hb, mul_left_cancel₀ hx (add_right_cancel hu), hv⟩

def packing (x y z : S) : ((S × S) × (S × S)) →ₗ[S] R x y z where
  toFun p := pack x y z p.1.1 p.1.2 p.2.1 p.2.2
  map_add' a b := by
    apply Subtype.ext
    apply TrivSqZeroExt.ext <;> apply QuadraticAlgebra.ext
    · rfl
    · change x * (a.1.2 + b.1.2) = x * a.1.2 + x * b.1.2
      ring
    · change x * (a.2.1 + b.2.1) + y * (a.2.2 + b.2.2) =
        (x * a.2.1 + y * a.2.2) + (x * b.2.1 + y * b.2.2)
      ring
    · rfl
  map_smul' c a := by
    apply Subtype.ext
    apply TrivSqZeroExt.ext <;> apply QuadraticAlgebra.ext
    · rfl
    · change x * (c * a.1.2) = c * (x * a.1.2)
      ring
    · change x * (c * a.2.1) + y * (c * a.2.2) = c * (x * a.2.1 + y * a.2.2)
      ring
    · rfl

theorem packing_surj (x y z : S) : Function.Surjective (packing x y z) := by
  intro r
  obtain ⟨a,b,u,v,rfl⟩ := pack_surj x y z r
  exact ⟨((a,b),(u,v)), rfl⟩

noncomputable def packingEquiv [IsDomain S] (x y z : S) (hx : x ≠ 0) :
    ((S × S) × (S × S)) ≃ₗ[S] R x y z :=
  LinearEquiv.ofBijective (packing x y z)
    ⟨by
      rintro ⟨⟨a,b⟩,⟨u,v⟩⟩ ⟨⟨a',b'⟩,⟨u',v'⟩⟩ h
      obtain ⟨rfl,rfl,rfl,rfl⟩ := pack_eq hx h
      rfl, packing_surj x y z⟩

instance instFinite (x y z : S) : Module.Finite S (R x y z) :=
  Module.Finite.of_surjective (packing x y z) (packing_surj x y z)

instance instNoetherian [IsNoetherianRing S] (x y z : S) : IsNoetherianRing (R x y z) :=
  IsNoetherianRing.of_finite S (R x y z)

end OMA.SymbolicDepth

namespace OMA.SymbolicDepth

open Ideal TrivSqZeroExt
variable {S : Type*} [CommRing S] {x y z : S}

def s (z : S) : Q z := ⟨0, 1⟩

theorem s_mul (q : Q z) : s z * q = ⟨z * q.im, q.re⟩ := by
  apply QuadraticAlgebra.ext <;>
    simp [s, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, mul_comm]

theorem s_sq (z : S) : s z ^ 2 = algebraMap S (Q z) z := by
  rw [pow_two, s_mul]
  apply QuadraticAlgebra.ext <;> simp [s, QuadraticAlgebra.algebraMap_re,
    QuadraticAlgebra.algebraMap_im]

theorem s_dvd (q : Q z) : s z ∣ q ↔ z ∣ q.re := by
  constructor
  · rintro ⟨a, rfl⟩
    rw [s_mul]
    exact dvd_mul_right _ _
  · rintro ⟨a, ha⟩
    exact ⟨⟨q.im, a⟩, by rw [s_mul]; exact QuadraticAlgebra.ext ha rfl⟩

theorem s_dvd_mul (hz : Prime z) (a b : Q z) :
    s z ∣ a * b → s z ∣ a ∨ s z ∣ b := by
  simp only [s_dvd, QuadraticAlgebra.re_mul]
  intro h
  have h' : z ∣ (a.re * b.re + z * a.im * b.im) - z * a.im * b.im :=
    dvd_sub h ((dvd_mul_right z a.im).trans (dvd_mul_right _ b.im))
  exact hz.dvd_or_dvd (by simpa only [add_sub_cancel_right] using h')

theorem s_cancel [IsDomain S] (hz : z ≠ 0) {a b : Q z}
    (h : s z * a = s z * b) : a = b := by
  simp only [s_mul] at h
  exact QuadraticAlgebra.ext (congrArg QuadraticAlgebra.im h)
    (mul_left_cancel₀ hz (congrArg QuadraticAlgebra.re h))

theorem s_pow_cancel [IsDomain S] (hz : Prime z) {a b : Q z}
    (ha : ¬ s z ∣ a) (n : ℕ) (h : s z ^ n ∣ a * b) : s z ^ n ∣ b := by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    have hb : s z ∣ b := (s_dvd_mul hz a b ((dvd_pow_self _ (by omega : n+1 ≠ 0)).trans h)).resolve_left ha
    obtain ⟨c, rfl⟩ := hb
    obtain ⟨d, hd⟩ := h
    have hh : a * c = s z ^ n * d := s_cancel hz.ne_zero (by
      simpa only [pow_succ', mul_assoc, mul_left_comm] using hd)
    obtain ⟨d', hd'⟩ := ih (show s z ^ n ∣ a * c from ⟨d, hh⟩)
    exact ⟨d', by rw [hd', pow_succ', mul_assoc]⟩

def J (x y z : S) (n : ℕ) : Ideal (R x y z) where
  carrier := {r | s z ^ (n+1) ∣ r.val.fst ∧ s z ^ n ∣ r.val.snd}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change s z ^ (n+1) ∣ a.val.fst ∧ s z ^ n ∣ a.val.snd at ha
    change s z ^ (n+1) ∣ b.val.fst ∧ s z ^ n ∣ b.val.snd at hb
    exact ⟨dvd_add ha.1 hb.1, dvd_add ha.2 hb.2⟩
  smul_mem' a b hb := by
    rcases hb with ⟨h₁,h₂⟩
    change s z ^ (n + 1) ∣ a.val.fst * b.val.fst ∧
      s z ^ n ∣ a.val.fst * b.val.snd + a.val.snd * b.val.fst
    exact ⟨h₁.trans (dvd_mul_left _ _), dvd_add (h₂.trans (dvd_mul_left _ _))
      ((show s z ^ n ∣ s z ^ (n+1) by rw [pow_succ]; exact dvd_mul_right _ _).trans
        (h₁.trans (dvd_mul_left _ _)))⟩

theorem mem_J {r : R x y z} {n : ℕ} :
    r ∈ J x y z n ↔ s z ^ (n+1) ∣ r.val.fst ∧ s z ^ n ∣ r.val.snd := Iff.rfl

abbrev P (x y z : S) := J x y z 0

theorem mem_P {a : R x y z} : a ∈ P x y z ↔ s z ∣ a.val.fst := by
  simp only [P, mem_J, Nat.zero_add, pow_one, pow_zero, one_dvd, and_true]

theorem prime_P (x y : S) (hz : Prime z) : (P x y z).IsPrime := by
  constructor
  · intro h
    have h1 : (1 : R x y z) ∈ P x y z := by
      rw [h]
      exact Submodule.mem_top
    have h2 : z ∣ (1 : S) := (s_dvd _).mp (mem_P.mp h1)
    exact hz.not_isUnit (isUnit_of_dvd_one h2)
  · intro a b h
    exact (s_dvd_mul hz a.val.fst b.val.fst (mem_P.mp h)).imp mem_P.mpr mem_P.mpr

def ipow {B : Type*} [CommRing B] (I : Ideal B) (n : ℕ) : Ideal B :=
  I ^ n

theorem ipow_one {B : Type*} [CommRing B] (I : Ideal B) : ipow I 1 = I := pow_one I

theorem ipow_succ {B : Type*} [CommRing B] (I : Ideal B) (n : ℕ) :
    ipow I (n+1) = ipow I n * I := pow_succ I n

theorem powers_le (x y z : S) (n : ℕ) :
    ipow (P x y z) (n+1) ≤ J x y z n := by
  induction n with
  | zero => rw [ipow_one]
  | succ n ih =>
    rw [ipow_succ]
    apply Ideal.mul_le.mpr
    intro a ha b hb
    obtain ⟨ha₁, ha₂⟩ := mem_J.mp (ih ha)
    have hb₁ := mem_P.mp hb
    change s z ^ (n + 1 + 1) ∣ a.val.fst * b.val.fst ∧
      s z ^ (n+1) ∣ a.val.fst * b.val.snd + a.val.snd * b.val.fst
    refine ⟨?_, dvd_add (ha₁.trans (dvd_mul_right _ _)) ?_⟩
    · rw [pow_succ]
      exact mul_dvd_mul ha₁ hb₁
    · rw [pow_succ]
      exact mul_dvd_mul ha₂ hb₁

theorem J_saturated [IsDomain S] (hz : Prime z) {a b : R x y z} (ha : a ∉ P x y z)
    (n : ℕ) (hab : a * b ∈ J x y z n) : b ∈ J x y z n := by
  have hau := mt mem_P.mpr ha
  obtain ⟨h₁, h₂⟩ := mem_J.mp hab
  have hb := s_pow_cancel hz hau (n+1) h₁
  refine ⟨hb, s_pow_cancel hz hau n ?_⟩
  change s z ^ n ∣ a.val.fst * b.val.snd + a.val.snd * b.val.fst at h₂
  have h₃ : s z ^ n ∣ a.val.snd * b.val.fst :=
    ((show s z ^ n ∣ s z ^ (n+1) by rw [pow_succ]; exact dvd_mul_right _ _).trans hb).trans
      (dvd_mul_left _ _)
  simpa only [add_sub_cancel_right] using dvd_sub h₂ h₃

theorem reScalar_mul (c : S) (q : Q z) :
    (algebraMap S (Q z) c * q).re = c * q.re := by
  simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im]

theorem imScalar_mul (c : S) (q : Q z) :
    (algebraMap S (Q z) c * q).im = c * q.im := by
  simp [QuadraticAlgebra.im_mul, QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im]

theorem scalar_mul_T (c : S) (r : T z) :
    algebraMap S (T z) c * r =
      ⟨⟨c*r.fst.re, c*r.fst.im⟩, ⟨c*r.snd.re, c*r.snd.im⟩⟩ := by
  apply TrivSqZeroExt.ext
  · change algebraMap S (Q z) c * r.fst = _
    exact QuadraticAlgebra.ext (reScalar_mul _ _) (imScalar_mul _ _)
  · change algebraMap S (Q z) c * r.snd + 0 * r.fst = _
    rw [zero_mul, add_zero]
    exact QuadraticAlgebra.ext (reScalar_mul _ _) (imScalar_mul _ _)

def liftX (x y z : S) (r : T z) : R x y z :=
  ⟨(algebraMap S (T z) x) * r, by
    rw [scalar_mul_T]
    change x ∣ x * r.fst.im ∧ x ∣ x * r.snd.re - y * (x * r.snd.im)
    exact ⟨dvd_mul_right _ _, ⟨r.snd.re - y*r.snd.im, by ring⟩⟩⟩

theorem clear_X {a : R x y z} (n : ℕ) (ha : a ∈ J x y z n) :
    (algebraMap S (R x y z) x) ^ (n+2) * a ∈
      ipow (P x y z) (n+1) := by
  obtain ⟨⟨b, hb⟩, ⟨c, hc⟩⟩ := mem_J.mp ha
  let t := liftX x y z (inl (s z))
  have ht : t ∈ P x y z := mem_P.mpr (by
    change s z ∣ algebraMap S (Q z) x * s z
    exact dvd_mul_left _ _)
  let r := liftX x y z (inl b)
  let v := liftX x y z (inr c)
  have hv : v ∈ P x y z := mem_P.mpr (by
    change s z ∣ algebraMap S (Q z) x * 0
    simp)
  have h₁ : t ^ (n+1) * r ∈ ipow (P x y z) (n+1) :=
    Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow ht _)
  have h₂ : t ^ n * v ∈ ipow (P x y z) (n+1) := by
    rw [ipow_succ]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow ht _) hv
  have h₂' := Ideal.mul_mem_left _ (algebraMap S (R x y z) x) h₂
  have heq : (algebraMap S (R x y z) x) ^ (n+2) * a =
      t ^ (n+1) * r + algebraMap S (R x y z) x * (t ^ n * v) := by
    apply Subtype.ext
    have ht' : t.val = (algebraMap S (T z) x) * inl (s z) := rfl
    have hr' : r.val = (algebraMap S (T z) x) * inl b := rfl
    have hv' : v.val = (algebraMap S (T z) x) * inr c := rfl
    change (algebraMap S (T z) x) ^ (n+2) * a.val =
      t.val ^ (n+1) * r.val + algebraMap S (T z) x * (t.val ^ n * v.val)
    rw [ht', hr', hv', mul_pow, mul_pow]
    have ha' : a.val = (inl (s z ^ (n+1)) : T z) * inl b + (inl (s z ^ n) : T z) * inr c := by
      apply TrivSqZeroExt.ext
      · change a.val.fst = s z^(n+1)*b + s z^n*0
        simpa using hb
      · change a.val.snd = s z^(n+1)*0 + 0*b + (s z^n*c + 0*0)
        simpa using hc
    rw [ha']
    have hp (k : ℕ) : (inl (s z) : T z) ^ k = inl (s z ^ k) :=
      ((inlAlgHom (Q z) (Q z) (Q z)).map_pow (s z) k).symm
    simp only [hp, pow_succ (algebraMap S (T z) x) n,
      pow_succ (algebraMap S (T z) x) (n+1)]
    ring
  rw [heq]
  exact Ideal.add_mem _ h₁ h₂'

theorem mem_symbolic [IsDomain S] (hz : Prime z) (hx : ¬ z ∣ x)
    [hP : (P x y z).IsPrime] {a : R x y z} (n : ℕ) :
    a ∈ (P x y z).symbolicPower (n+1) ↔ a ∈ J x y z n := by
  let P₀ := P x y z
  let L := Localization.AtPrime P₀
  let f := algebraMap (R x y z) L
  change f a ∈ (ipow P₀ (n+1)).map f ↔ _
  have hf : IsLocalization.mk' L a (1 : P₀.primeCompl) = f a := by
    simpa only [Submonoid.coe_one, map_one, mul_one, one_mul] using
      (IsLocalization.mk'_spec L a (1 : P₀.primeCompl))
  rw [← hf, IsLocalization.mk'_mem_map_algebraMap_iff P₀.primeCompl L]
  constructor
  · rintro ⟨d, hd, hda⟩
    exact J_saturated hz hd n (powers_le x y z n hda)
  · intro ha
    have hx' : algebraMap S (R x y z) x ∉ P₀ := by
      rw [mem_P, s_dvd]
      exact hx
    let d : P₀.primeCompl := ⟨algebraMap S (R x y z) x, hx'⟩ ^ (n+2)
    exact ⟨d, d.property, clear_X n ha⟩

end OMA.SymbolicDepth

namespace OMA.SymbolicDepth

open Ideal IsLocalRing RingTheory.Sequence
open scoped Pointwise

theorem smulTop_mem {B M : Type*} [CommRing B] [AddCommGroup M] [Module B M]
    {r : B} {m : M} :
    m ∈ r • (⊤ : Submodule B M) ↔ ∃ u : M, r • u = m := by
  simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]

theorem reg_no_unit {B M : Type*} [CommRing B] [AddCommGroup M] [Module B M]
    {a : B} {rs : List B} (h : IsRegular M (a :: rs)) : ¬ IsUnit a := by
  obtain ⟨_, ht⟩ := ((isRegular_cons_iff M a rs).mp h)
  letI := ht.nontrivial
  rintro ⟨u, rfl⟩
  have heq : (u : B) • (⊤ : Submodule B M) = ⊤ := by
    ext m
    refine ⟨fun _ => trivial, fun _ => smulTop_mem.mpr ⟨(↑u⁻¹ : B) • m, ?_⟩⟩
    simp [smul_smul]
  obtain ⟨a, b, hab⟩ := exists_pair_ne (QuotSMulTop (↑u : B) M)
  exact hab ((Submodule.Quotient.subsingleton_iff.mpr heq).elim a b)

theorem depth_le_one_of_socle {B M : Type*} [CommRing B] [IsLocalRing B]
    [AddCommGroup M] [Module B M] {x : B} (hx : IsSMulRegular M x)
    (w : M) (hw : ¬ ∃ t : M, x • t = w)
    (hann : ∀ a ∈ maximalIdeal B, ∃ t : M, x • t = a • w) : Module.depth B M ≤ 1 := by
  unfold Module.depth
  apply sSup_le
  rintro _ ⟨rs, h, rfl⟩
  cases rs with
  | nil => simp
  | cons a rs =>
    cases rs with
    | nil => simp
    | cons b rs =>
      exfalso
      have ha : a ∈ maximalIdeal B := by
        simpa only [mem_maximalIdeal, mem_nonunits_iff] using reg_no_unit h
      obtain ⟨hareg, htail⟩ := (isRegular_cons_iff M a (b :: rs)).mp h
      have hb : b ∈ maximalIdeal B := by
        simpa only [mem_maximalIdeal, mem_nonunits_iff] using reg_no_unit htail
      obtain ⟨hbreg, _⟩ := (isRegular_cons_iff (QuotSMulTop a M) b rs).mp htail
      obtain ⟨u, hu⟩ := hann a ha
      obtain ⟨v, hv⟩ := hann b hb
      have huv : b • u = a • v := hx (by
        change x • (b • u) = x • (a • v)
        rw [smul_comm x b, smul_comm x a, hu, hv, smul_comm b a])
      have h0 : (Submodule.Quotient.mk u : QuotSMulTop a M) = 0 := hbreg (by
        change b • (Submodule.Quotient.mk u : QuotSMulTop a M) =
          b • (0 : QuotSMulTop a M)
        rw [← Submodule.Quotient.mk_smul, smul_zero, Submodule.Quotient.mk_eq_zero]
        exact smulTop_mem.mpr ⟨v, huv.symm⟩)
      have hum : u ∈ a • (⊤ : Submodule B M) := by
        rwa [← Submodule.Quotient.mk_eq_zero]
      obtain ⟨t, ht⟩ := smulTop_mem.mp hum
      exact hw ⟨t, hareg (by
        change a • (x • t) = a • w
        rw [smul_comm a x, ht, hu])⟩

theorem depth_ge_two {B M : Type*} [CommRing B] [IsLocalRing B] [AddCommGroup M]
    [Module B M] [Module.Finite B M] {x y : B}
    (hx : x ∈ maximalIdeal B) (hy : y ∈ maximalIdeal B)
    (hxr : IsSMulRegular M x) (hyr : IsSMulRegular (QuotSMulTop x M) y)
    [Nontrivial M] : 2 ≤ Module.depth B M := by
  have hmem : ∀ a ∈ [x, y], a ∈ maximalIdeal B := by
    simpa using And.intro hx hy
  have hreg : IsRegular M [x, y] :=
    IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal M hmem
      ((isWeaklyRegular_cons_iff M x [y]).mpr
        ⟨hxr, (isWeaklyRegular_singleton_iff _ _).mpr hyr⟩)
  exact le_sSup (show (2 : ℕ∞) ∈ {(rs.length : ℕ∞) | (rs : List B) (_ : IsRegular M rs)} from
    ⟨[x,y], hreg, rfl⟩)

theorem ring_depth_dim_bound {B : Type*} [CommRing B] [IsNoetherianRing B] [IsLocalRing B]
    {rs : List B} (hreg : IsRegular B rs) :
    (rs.length : WithBot ℕ∞) ≤ ringKrullDim B := by
  have hp : Ideal.ofList rs ≠ ⊤ := by simpa using Ne.symm hreg.2
  letI : Nontrivial (B ⧸ Ideal.ofList rs) := Ideal.Quotient.nontrivial_iff.mpr hp
  rw [← ringKrullDim_add_length_eq_ringKrullDim_of_isRegular rs hreg]
  simpa only [zero_add] using add_le_add_left
    (ringKrullDim_nonneg_of_nontrivial (R := B ⧸ Ideal.ofList rs)) (↑rs.length : WithBot ℕ∞)

theorem depth_eq_three {B : Type*} [CommRing B] [IsNoetherianRing B] [IsLocalRing B]
    (hd : ringKrullDim B ≤ 3) {rs : List B} (hreg : IsRegular B rs) (hlen : rs.length = 3) :
    ringKrullDim B = Module.depth B B := by
  have hd₁ : (3 : WithBot ℕ∞) ≤ ringKrullDim B := by
    simpa [hlen] using ring_depth_dim_bound hreg
  have hh : Module.depth B B = 3 := by
    apply le_antisymm
    · unfold Module.depth
      apply sSup_le
      rintro _ ⟨xs, hxs, rfl⟩
      have hh := (ring_depth_dim_bound hxs).trans hd
      exact WithBot.coe_le_coe.mp (show ((xs.length : ℕ∞) : WithBot ℕ∞) ≤
        ((3 : ℕ∞) : WithBot ℕ∞) from hh)
    · unfold Module.depth
      apply le_sSup
      exact ⟨rs, hreg, by simp [hlen]⟩
  rw [hh]
  exact le_antisymm hd hd₁

theorem cm_of_regular_three {B : Type*} [CommRing B] [IsNoetherianRing B] [IsLocalRing B]
    (hd : ringKrullDim B ≤ 3) {a b c : B}
    (hm : ∀ u ∈ [a,b,c], u ∈ maximalIdeal B) (hr : IsRegular B [a,b,c]) :
    IsCohenMacaulayRing B := by
  intro P hP
  have hp : P = maximalIdeal B := IsLocalRing.eq_maximalIdeal hP
  have hu : P.primeCompl ≤ IsUnit.submonoid B := by
    intro u hu
    change IsUnit u
    by_contra h
    exact hu (hp.symm ▸ (by simpa [mem_maximalIdeal, mem_nonunits_iff] using h :
      u ∈ maximalIdeal B))
  letI : IsNoetherianRing (Localization.AtPrime P) :=
    IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
  let e : B ≃+* Localization.AtPrime P :=
    (IsLocalization.atUnits B P.primeCompl (S := Localization.AtPrime P) hu).toRingEquiv
  apply depth_eq_three (rs := [a,b,c].map (algebraMap B (Localization.AtPrime P)))
  · rwa [← RingEquiv.ringKrullDim e]
  · exact hr.toIsWeaklyRegular.isRegular_of_isLocalization_of_mem (Localization.AtPrime P) P
      (fun r hr => hp.symm ▸ hm r hr)
  · simp

end OMA.SymbolicDepth

namespace OMA.SymbolicDepth

open Ideal TrivSqZeroExt PowerSeries IsLocalRing
open scoped Pointwise
variable {S : Type*} [CommRing S] {x y z : S}

theorem scalar_pack (c a b u v : S) :
    algebraMap S (R x y z) c * pack x y z a b u v =
      pack x y z (c*a) (c*b) (c*u) (c*v) := by
  rw [← Algebra.smul_def]
  exact ((packing x y z).map_smul c ((a,b),(u,v))).symm

theorem pack_sub (a b u v a' b' u' v' : S) :
    pack x y z a b u v - pack x y z a' b' u' v' =
      pack x y z (a-a') (b-b') (u-u') (v-v') := by
  exact ((packing x y z).map_sub ((a,b),(u,v)) ((a',b'),(u',v'))).symm

theorem s_pow_even (q : Q z) (k : ℕ) :
    s z ^ (2*k) ∣ q ↔ z^k ∣ q.re ∧ z^k ∣ q.im := by
  rw [pow_mul, s_sq, ← map_pow]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨⟨a.re, reScalar_mul _ _⟩, ⟨a.im, imScalar_mul _ _⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    let c : Q z := ⟨a,b⟩
    exact ⟨c, QuadraticAlgebra.ext (ha.trans (reScalar_mul (z^k) c).symm)
      (hb.trans (imScalar_mul (z^k) c).symm)⟩

theorem s_pow_odd (q : Q z) (k : ℕ) :
    s z ^ (2*k+1) ∣ q ↔ z^(k+1) ∣ q.re ∧ z^k ∣ q.im := by
  rw [pow_succ, pow_mul, s_sq, ← map_pow]
  have he (a : Q z) :
      (algebraMap S (Q z) (z^k) * s z) * a = ⟨z^(k+1)*a.im,z^k*a.re⟩ := by
    rw [mul_assoc, s_mul, pow_succ]
    apply QuadraticAlgebra.ext
    · simp only [reScalar_mul, mul_assoc]
    · exact imScalar_mul _ _
  constructor
  · rintro ⟨a, rfl⟩
    rw [he]
    exact ⟨dvd_mul_right _ _, dvd_mul_right _ _⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨⟨b,a⟩, by rw [he]; exact QuadraticAlgebra.ext ha hb⟩

variable {A : Type*} [CommRing A]

abbrev PS (A : Type*) [CommRing A] := PowerSeries A
noncomputable abbrev Rps (x y : A) := R (C x) (C y) (X : PS A)

noncomputable def augmentation (x y : A) : Rps x y →+* A where
  toFun r := constantCoeff r.val.fst.re
  map_zero' := by exact map_zero constantCoeff
  map_one' := by exact map_one constantCoeff
  map_add' a b := by exact map_add constantCoeff a.val.fst.re b.val.fst.re
  map_mul' a b := by
    change constantCoeff (a.val.fst * b.val.fst).re =
      constantCoeff a.val.fst.re * constantCoeff b.val.fst.re
    simp [QuadraticAlgebra.re_mul]

theorem unit_add_square_zero {D : Type*} [CommRing D] {a d : D}
    (ha : IsUnit a) (hd : d*d = 0) : IsUnit (a + d) := by
  obtain ⟨u,rfl⟩ := ha
  let v : D := ↑u⁻¹ * d
  have hv : v*v = 0 := by
    dsimp [v]
    calc
      (↑u⁻¹ * d) * (↑u⁻¹ * d) = (↑u⁻¹ * ↑u⁻¹) * (d*d) := by ring
      _ = 0 := by rw [hd, mul_zero]
  have h₁ : (1+v)*(1-v) = 1 := by linear_combination -hv
  have h₂ : (1-v)*(1+v) = 1 := by rw [mul_comm, h₁]
  have hu : IsUnit (1+v) := ⟨⟨1+v,1-v,h₁,h₂⟩,rfl⟩
  convert u.isUnit.mul hu using 1
  simp [v, mul_add, ← mul_assoc]

theorem unit_iff_aug (x y : A) (r : Rps x y) : IsUnit r ↔ IsUnit (augmentation x y r) := by
  constructor
  · exact fun h => h.map (augmentation x y)
  · intro h
    obtain ⟨a,b,u,v,rfl⟩ := pack_surj _ _ _ r
    let r := pack (C x) (C y) X a b u v
    let r' := pack (C x) (C y) X a (-b) 0 0
    let d := a*a - X*(C x*b)*(C x*b)
    have hd : IsUnit d := PowerSeries.isUnit_iff_constantCoeff.mpr (by
      change IsUnit (constantCoeff (a*a - X*(C x*b)*(C x*b)))
      change IsUnit (constantCoeff a) at h
      simpa only [map_sub, map_mul, constantCoeff_X, zero_mul, sub_zero] using h.mul h)
    let e := r*r' - algebraMap (PS A) (Rps x y) d
    have he : e.val.fst = 0 := by
      apply QuadraticAlgebra.ext
      · change ((⟨a, C x*b⟩ : Q X) * ⟨a, C x*(-b)⟩).re - d = 0
        simp only [QuadraticAlgebra.re_mul, d]
        ring
      · change ((⟨a, C x*b⟩ : Q X) * ⟨a, C x*(-b)⟩).im - 0 = 0
        simp only [QuadraticAlgebra.im_mul]
        ring
    have he' : e*e = 0 := by
      apply Subtype.ext
      apply TrivSqZeroExt.ext <;> simp [fst_mul, snd_mul, he]
    have hu := unit_add_square_zero (hd.map (algebraMap (PS A) (Rps x y))) he'
    have hr : IsUnit (r*r') := by simpa [e, add_sub_cancel] using hu
    exact isUnit_of_mul_isUnit_left hr

instance local_lattice [IsLocalRing A] (x y : A) : IsLocalRing (Rps x y) := by
  refine IsLocalRing.of_nonunits_add fun f g hf hg hfg => ?_
  have hf' : augmentation x y f ∈ maximalIdeal A := by
    simpa only [mem_maximalIdeal, mem_nonunits_iff, ← unit_iff_aug] using hf
  have hg' : augmentation x y g ∈ maximalIdeal A := by
    simpa only [mem_maximalIdeal, mem_nonunits_iff, ← unit_iff_aug] using hg
  have ht := (maximalIdeal A).add_mem hf' hg'
  rw [← map_add, mem_maximalIdeal, mem_nonunits_iff, ← unit_iff_aug] at ht
  exact ht hfg

theorem mem_max_aug [IsLocalRing A] {x y : A} {r : Rps x y} :
    r ∈ maximalIdeal (Rps x y) ↔ augmentation x y r ∈ maximalIdeal A := by
  simp only [mem_maximalIdeal, mem_nonunits_iff, unit_iff_aug]

theorem mem_max_scalar [IsLocalRing A] {x y : A} {a : PS A} :
    algebraMap (PS A) (Rps x y) a ∈ maximalIdeal (Rps x y) ↔
      constantCoeff a ∈ maximalIdeal A := mem_max_aug

theorem dvd_X_pow_C_mul [IsDomain A] {c : A} (hc : c ≠ 0) (k : ℕ) (f : PS A) :
    (X : PS A)^k ∣ C c * f ↔ (X : PS A)^k ∣ f := by
  rw [PowerSeries.X_pow_dvd_iff, PowerSeries.X_pow_dvd_iff]
  simp only [coeff_C_mul, mul_eq_zero, hc, false_or]

theorem mem_J_odd [IsDomain A] {x y : A} (hx : x ≠ 0) (k : ℕ) (a b u v : PS A) :
    pack (C x) (C y) X a b u v ∈ J (C x) (C y) X (2*k) ↔
    (X : PS A)^(k+1) ∣ a ∧ (X : PS A)^k ∣ b ∧
      (X : PS A)^k ∣ u ∧ (X : PS A)^k ∣ v := by
  change (s (X : PS A))^(2*k+1) ∣ (⟨a, C x*b⟩ : Q X) ∧
    (s (X : PS A))^(2*k) ∣ (⟨C x*u+C y*v,v⟩ : Q X) ↔ _
  rw [s_pow_odd, s_pow_even, and_assoc]
  change (X : PS A)^(k+1) ∣ a ∧ (X : PS A)^k ∣ C x*b ∧
    ((X : PS A)^k ∣ C x*u+C y*v ∧ (X : PS A)^k ∣ v) ↔ _
  rw [dvd_X_pow_C_mul hx]
  constructor
  · rintro ⟨ha,hb,hu,hv⟩
    have hy := hv.trans (dvd_mul_left v (C y))
    exact ⟨ha,hb,(dvd_X_pow_C_mul hx k u).mp
      (by simpa only [add_sub_cancel_right] using dvd_sub hu hy),hv⟩
  · rintro ⟨ha,hb,hu,hv⟩
    exact ⟨ha,hb,dvd_add ((dvd_X_pow_C_mul hx k u).mpr hu) (hv.trans (dvd_mul_left v (C y))),hv⟩

theorem mem_J_even [IsDomain A] {x y : A} (hx : x ≠ 0) (k : ℕ) (a b u v : PS A) :
    pack (C x) (C y) X a b u v ∈ J (C x) (C y) X (2*k+1) ↔
    (X : PS A)^(k+1) ∣ a ∧ (X : PS A)^(k+1) ∣ b ∧
      (X : PS A)^(k+1) ∣ C x*u+C y*v ∧ (X : PS A)^k ∣ v := by
  change (s (X : PS A))^(2*k+1+1) ∣ (⟨a, C x*b⟩ : Q X) ∧
    (s (X : PS A))^(2*k+1) ∣ (⟨C x*u+C y*v,v⟩ : Q X) ↔ _
  rw [show 2*k+1+1 = 2*(k+1) by omega, s_pow_even, s_pow_odd]
  change ((X : PS A)^(k+1) ∣ a ∧ (X : PS A)^(k+1) ∣ C x*b) ∧
    ((X : PS A)^(k+1) ∣ C x*u+C y*v ∧ (X : PS A)^k ∣ v) ↔ _
  rw [dvd_X_pow_C_mul hx, and_assoc]

theorem ps_X_prime [IsDomain A] : Prime (X : PS A) := by
  refine ⟨PowerSeries.X_ne_zero, ?_, ?_⟩
  · intro h
    have h' := h.map (constantCoeff (R := A))
    rw [constantCoeff_X] at h'
    exact not_isUnit_zero h'
  · intro a b h
    rw [X_dvd_iff, map_mul, mul_eq_zero] at h
    exact h.imp X_dvd_iff.mpr X_dvd_iff.mpr

end OMA.SymbolicDepth

namespace OMA.SymbolicDepth

open Ideal PowerSeries IsLocalRing RingTheory.Sequence TrivSqZeroExt
open scoped Pointwise

theorem smul_injective_from_zero {B M : Type*} [CommRing B] [AddCommGroup M] [Module B M]
    {x : B} (h : ∀ a : M, x • a = 0 → a = 0) : IsSMulRegular M x := by
  intro a b e
  apply sub_eq_zero.mp
  exact h _ (by rw [smul_sub]; exact sub_eq_zero.mpr e)

noncomputable def qDepth {B : Type*} [CommRing B] (I : Ideal B) : ℕ∞ :=
  Module.depth B (B ⧸ I)

def qRegular {B : Type*} [CommRing B] (I : Ideal B) (x : B) : Prop :=
  IsSMulRegular (B ⧸ I) x

def qRegularNext {B : Type*} [CommRing B] (I : Ideal B) (x y : B) : Prop :=
  IsSMulRegular (QuotSMulTop x (B ⧸ I)) y

theorem quotient_regular {B : Type*} [CommRing B] {I : Ideal B} {x : B}
    (hx : ∀ a, x*a ∈ I → a ∈ I) : qRegular I x := by
  unfold qRegular
  apply smul_injective_from_zero
  intro a ha
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [Ideal.Quotient.eq_zero_iff_mem]
  apply hx
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
  exact ha

theorem quotient_mod_smul_regular {B : Type*} [CommRing B] {I : Ideal B} {x y : B}
    (h : ∀ a b, y*a - x*b ∈ I → ∃ c, a-x*c ∈ I) :
    qRegularNext I x y := by
  unfold qRegularNext
  apply smul_injective_from_zero
  intro a ha
  induction a using Submodule.Quotient.induction_on with
  | _ a =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at ha
    rw [Submodule.Quotient.mk_eq_zero]
    obtain ⟨b, hb⟩ := smulTop_mem.mp ha
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
    have hh : y*a - x*b ∈ I := (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp
      (by simpa only [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_mul] using hb.symm)
    obtain ⟨c,hc⟩ := h a b hh
    refine smulTop_mem.mpr ⟨Ideal.Quotient.mk I c, ?_⟩
    have hh' := (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr hc
    simpa only [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_mul] using hh'.symm

theorem qDepth_ge_two {B : Type*} [CommRing B] [IsLocalRing B]
    (I : Ideal B) (hi : I ≠ ⊤) {x y : B}
    (hx : x ∈ maximalIdeal B) (hy : y ∈ maximalIdeal B)
    (hxr : qRegular I x) (hyr : qRegularNext I x y) :
    2 ≤ qDepth I := by
  letI : Nontrivial (B ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hi
  exact depth_ge_two hx hy hxr hyr

theorem qDepth_le_one {B : Type*} [CommRing B] [IsLocalRing B]
    (I : Ideal B) {x w : B} (hx : qRegular I x)
    (hn : ∀ b : B, w-x*b ∉ I)
    (ha : ∀ a ∈ maximalIdeal B, ∃ b : B, a*w-x*b ∈ I) :
    qDepth I ≤ 1 := by
  apply depth_le_one_of_socle hx (Ideal.Quotient.mk I w)
  · rintro ⟨a,ha⟩
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
    apply hn a
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp
    simpa only [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_mul] using ha.symm
  · intro a ham
    obtain ⟨b,hb⟩ := ha a ham
    refine ⟨Ideal.Quotient.mk I b, ?_⟩
    have he := (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr hb
    simpa only [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_mul] using he.symm

variable {A : Type*} [CommRing A] [IsDomain A] {x y : A}

theorem coefficient_lift (hx : Prime x) (hxy : ¬x ∣ y) (k : ℕ) (a b : PS A)
    (h : (X : PS A)^k ∣ C y*a - C x*b) :
    ∃ d : PS A, (X : PS A)^k ∣ a-C x*d := by
  classical
  have hdiv : ∀ i < k, x ∣ coeff i a := by
    intro i hi
    have he := X_pow_dvd_iff.mp h i hi
    simp only [map_sub, coeff_C_mul, sub_eq_zero] at he
    exact (hx.dvd_or_dvd ⟨_,he⟩).resolve_left hxy
  let d := PowerSeries.mk (fun i => if hi : i < k then Classical.choose (hdiv i hi) else 0)
  refine ⟨d, X_pow_dvd_iff.mpr fun i hi => ?_⟩
  rw [map_sub, coeff_C_mul, sub_eq_zero, show coeff i d =
    Classical.choose (hdiv i hi) by simp [d, coeff_mk, hi]]
  exact Classical.choose_spec (hdiv i hi)

noncomputable abbrev rx (x y : A) : Rps x y := algebraMap (PS A) (Rps x y) (C x)
noncomputable abbrev ry (x y : A) : Rps x y := algebraMap (PS A) (Rps x y) (C y)
noncomputable abbrev rz (x y : A) : Rps x y := algebraMap (PS A) (Rps x y) (X : PS A)

theorem rx_regular (hx : x ≠ 0) (n : ℕ) :
    qRegular (J (C x) (C y) X n) (rx x y) := by
  apply quotient_regular
  intro a ha
  refine J_saturated (ps_X_prime (A := A)) ?_ n ha
  rw [mem_P, s_dvd, X_dvd_iff]
  change constantCoeff (C x) ≠ 0
  rwa [constantCoeff_C]

theorem ry_regular_odd (hx : Prime x) (hxy : ¬x ∣ y) (k : ℕ) :
    qRegularNext (J (C x) (C y) X (2*k)) (rx x y) (ry x y) := by
  apply quotient_mod_smul_regular
  intro a b
  obtain ⟨a₁,a₂,a₃,a₄,rfl⟩ := pack_surj _ _ _ a
  obtain ⟨b₁,b₂,b₃,b₄,rfl⟩ := pack_surj _ _ _ b
  unfold rx ry
  simp only [scalar_pack, pack_sub, mem_J_odd hx.ne_zero]
  rintro ⟨h₁,h₂,h₃,h₄⟩
  obtain ⟨d₁, hd₁⟩ := coefficient_lift hx hxy (k+1) a₁ b₁ h₁
  obtain ⟨d₂, hd₂⟩ := coefficient_lift hx hxy k a₂ b₂ h₂
  obtain ⟨d₃, hd₃⟩ := coefficient_lift hx hxy k a₃ b₃ h₃
  obtain ⟨d₄, hd₄⟩ := coefficient_lift hx hxy k a₄ b₄ h₄
  exact ⟨pack _ _ _ d₁ d₂ d₃ d₄, by
    simpa only [scalar_pack, pack_sub, mem_J_odd hx.ne_zero] using
      (show _ ∧ _ ∧ _ ∧ _ from ⟨hd₁,hd₂,hd₃,hd₄⟩)⟩

theorem depth_odd [IsLocalRing A] (hx : Prime x) (hxy : ¬x ∣ y)
    (hxm : x ∈ maximalIdeal A) (hym : y ∈ maximalIdeal A) (k : ℕ) :
    2 ≤ qDepth (J (C x) (C y) X (2*k)) := by
  have hi : J (C x) (C y) X (2*k) ≠ ⊤ := by
    intro he
    have hmem : pack (C x) (C y) X 1 0 0 0 ∈ J (C x) (C y) X (2*k) := by
      rw [he]
      exact Submodule.mem_top
    have hd := (mem_J_odd hx.ne_zero k 1 0 0 0).mp hmem
    have hc := X_pow_dvd_iff.mp hd.1 0 (by omega)
    simpa using hc
  apply qDepth_ge_two _ hi (x := rx x y) (y := ry x y)
  · exact mem_max_scalar.mpr (by simpa using hxm)
  · exact mem_max_scalar.mpr (by simpa using hym)
  · exact rx_regular hx.ne_zero (2*k)
  · exact ry_regular_odd hx hxy k

noncomputable abbrev witness (x y : A) (k : ℕ) : Rps x y :=
  pack (C x) (C y) X 0 0 (X^k) 0

theorem even_witness_nonzero [IsLocalRing A] (hx : x ≠ 0)
    (hxm : x ∈ maximalIdeal A) (hym : y ∈ maximalIdeal A) (k : ℕ) (a : Rps x y) :
    witness x y k - rx x y*a ∉ J (C x) (C y) X (2*k+1) := by
  obtain ⟨a₁,a₂,a₃,a₄,rfl⟩ := pack_surj _ _ _ a
  unfold witness rx
  simp only [scalar_pack, pack_sub, mem_J_even hx]
  rintro ⟨_,_,hdvd,_⟩
  have hc := X_pow_dvd_iff.mp hdvd k (Nat.lt_succ_self k)
  simp only [map_add, coeff_C_mul, map_sub, coeff_X_pow, if_pos rfl, if_true, map_zero] at hc
  have hc' : x * (1 - (x*coeff k a₃+y*coeff k a₄)) = 0 := by
    linear_combination hc
  have he : (1 : A) = x*coeff k a₃+y*coeff k a₄ :=
    sub_eq_zero.mp ((mul_eq_zero.mp hc').resolve_left hx)
  have h₁ := (maximalIdeal A).mul_mem_right (coeff k a₃) hxm
  have h₂ := (maximalIdeal A).mul_mem_right (coeff k a₄) hym
  have hone : (1 : A) ∈ maximalIdeal A := by
    rw [he]
    exact (maximalIdeal A).add_mem h₁ h₂
  exact (maximalIdeal.isMaximal A).ne_top (Ideal.eq_top_of_isUnit_mem _ hone isUnit_one)

theorem even_witness_ann [IsLocalRing A] (hx : x ≠ 0)
    (hgen : ∀ a ∈ maximalIdeal A, ∃ b c : A, a = x*b + y*c)
    (k : ℕ) (a : Rps x y) (ha : a ∈ maximalIdeal (Rps x y)) :
    ∃ b : Rps x y, a*witness x y k - rx x y*b ∈ J (C x) (C y) X (2*k+1) := by
  have hm := mem_max_aug.mp ha
  obtain ⟨b,c,hbc⟩ := hgen _ hm
  let b' := pack (C x) (C y) X 0 0 ((X : PS A)^k*C b) ((X : PS A)^k*C c)
  refine ⟨b', ?_⟩
  let f := a.val.fst.re
  have hbc' : constantCoeff f = x*b+y*c := hbc
  have hg : (X : PS A) ∣ f - (C x*C b+C y*C c) := by
    rw [X_dvd_iff]
    simp [hbc']
  have h₁ : (X : PS A)^(k+1) ∣ C x*X^k * (f - (C x*C b+C y*C c)) := by
    rw [pow_succ, mul_comm (C x) _, mul_assoc]
    exact mul_dvd_mul (dvd_refl _) (hg.trans (dvd_mul_left _ _))
  have h₂ : (X : PS A)^k ∣
      a.val.fst.im * (C x*X^k) - C x*(X^k*C c) := by
    exact ⟨a.val.fst.im * C x - C x * C c, by ring⟩
  have hw : (a*witness x y k).val =
      ⟨0, ⟨f*(C x*X^k), a.val.fst.im*(C x*X^k)⟩⟩ := by
    apply TrivSqZeroExt.ext
    · change a.val.fst * (⟨0, C x*0⟩ : Q X) = 0
      have hz : (⟨0, C x*0⟩ : Q X) = 0 := by
        apply QuadraticAlgebra.ext <;> simp
      rw [hz, mul_zero]
    · change a.val.fst * (⟨C x*X^k+C y*0, 0⟩ : Q X) +
        a.val.snd * (⟨0, C x*0⟩ : Q X) = _
      have hz : (⟨0, C x*0⟩ : Q X) = 0 := by
        apply QuadraticAlgebra.ext <;> simp
      rw [hz, mul_zero, add_zero]
      apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, f]
  change (s (X : PS A))^(2*k+1+1) ∣ (a*witness x y k-rx x y*b').val.fst ∧
    (s (X : PS A))^(2*k+1) ∣ (a*witness x y k-rx x y*b').val.snd
  rw [show 2*k+1+1 = 2*(k+1) by omega, s_pow_even, s_pow_odd]
  unfold rx b'
  rw [scalar_pack]
  have hv : (a*witness x y k -
      pack (C x) (C y) X (C x*0) (C x*0) (C x*(X^k*C b)) (C x*(X^k*C c))).val =
      (a*witness x y k).val -
      (pack (C x) (C y) X (C x*0) (C x*0) (C x*(X^k*C b)) (C x*(X^k*C c))).val := rfl
  rw [hv, hw]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · change (X : PS A)^(k+1) ∣ (0 : PS A) - C x*0
    simp
  · change (X : PS A)^(k+1) ∣ (0 : PS A) - C x*(C x*0)
    simp
  · convert h₁ using 1
    change f*(C x*X^k) -
        (C x*(C x*(X^k*C b))+C y*(C x*(X^k*C c))) = _
    ring
  · exact h₂

theorem depth_even [IsLocalRing A] (hx : x ≠ 0) (hxm : x ∈ maximalIdeal A)
    (hym : y ∈ maximalIdeal A)
    (hgen : ∀ a ∈ maximalIdeal A, ∃ b c : A, a = x*b + y*c) (k : ℕ) :
    qDepth (J (C x) (C y) X (2*k+1)) ≤ 1 :=
  qDepth_le_one _ (rx_regular hx (2*k+1))
    (even_witness_nonzero hx hxm hym k) (even_witness_ann hx hgen k)

end OMA.SymbolicDepth

namespace OMA.SymbolicDepth

open Ideal PowerSeries IsLocalRing RingTheory.Sequence
open scoped Pointwise

theorem max_ps_iff {D : Type*} [CommRing D] [IsLocalRing D] (f : PS D) :
    f ∈ maximalIdeal (PS D) ↔ constantCoeff f ∈ maximalIdeal D := by
  simp only [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff]

theorem ps_X_in_max (D : Type*) [CommRing D] [IsLocalRing D] :
    (X : PS D) ∈ maximalIdeal (PS D) := by
  rw [max_ps_iff, constantCoeff_X]
  exact (maximalIdeal D).zero_mem

theorem max_span_ps_le {D : Type*} [CommRing D] [IsLocalRing D] [IsNoetherianRing D] :
    (maximalIdeal (PS D)).spanFinrank ≤ (maximalIdeal D).spanFinrank + 1 := by
  have he : (maximalIdeal (PS D)).map constantCoeff = maximalIdeal D := by
    refine le_antisymm ((map_le_iff_le_comap).mpr fun f hf => (max_ps_iff f).mp hf) ?_
    intro a ha
    have hca : C a ∈ maximalIdeal (PS D) := (max_ps_iff _).mpr (by simpa using ha)
    simpa using Ideal.mem_map_of_mem constantCoeff hca
  have h := PowerSeries.spanFinrank_le_spanFinrank_map_constantCoeff_add_one_of_X_mem
    (I := maximalIdeal (PS D)) (ps_X_in_max D)
  rwa [he] at h

theorem power_weak {D : Type*} [CommRing D] [IsDomain D] (rs : List D)
    (hr : IsWeaklyRegular D rs) : IsWeaklyRegular (PS D) (X :: rs.map C) := by
  let q : PS D →+* D := constantCoeff
  letI : Module (PS D) D := Module.compHom D q
  let f : PS D →ₗ[PS D] D :=
    { toFun := q
      map_add' := q.map_add
      map_smul' := fun a b => q.map_mul a b }
  have hsurj : Function.Surjective f := fun d => ⟨C d, constantCoeff_C d⟩
  have hker : f.ker = (X : PS D) • (⊤ : Submodule (PS D) (PS D)) := by
    rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]
    ext r
    rw [Ideal.mem_span_singleton, X_dvd_iff, LinearMap.mem_ker]
    rfl
  let e : QuotSMulTop (X : PS D) (PS D) ≃ₗ[PS D] D :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans (f.quotKerEquivOfSurjective hsurj)
  apply IsWeaklyRegular.cons (IsSMulRegular.of_ne_zero PowerSeries.X_ne_zero)
  apply (e.toAddEquiv.isWeaklyRegular_congr
    (List.forall₂_map_left_iff.mpr (List.forall₂_same.mpr (fun d _ m => ?_)))).mpr hr
  change e (C d • m) = d * e m
  rw [map_smul]
  change q (C d) * e m = d * e m
  rw [show q (C d) = d from constantCoeff_C d]

theorem integral_dim_le {D E : Type*} [CommRing D] [CommRing E] [Algebra D E]
    [Algebra.IsIntegral D E] : ringKrullDim E ≤ ringKrullDim D := by
  refine Order.krullDim_le_of_strictMono (fun P : PrimeSpectrum E =>
    PrimeSpectrum.comap (algebraMap D E) P) ?_
  intro P Q hPQ
  change P.asIdeal.comap (algebraMap D E) < Q.asIdeal.comap (algebraMap D E)
  haveI : P.asIdeal.IsPrime := P.isPrime
  exact Ideal.IsIntegral.comap_lt_comap (R := D) hPQ

abbrev Coeff1 := PS ℚ
abbrev Coeff2 := PS Coeff1
abbrev Base := PS Coeff2
noncomputable abbrev X₀ : Coeff2 := X
noncomputable abbrev Y₀ : Coeff2 := C (X : Coeff1)
noncomputable abbrev Counterexample := Rps X₀ Y₀

theorem x₀_mem : X₀ ∈ maximalIdeal Coeff2 := ps_X_in_max Coeff1

theorem y₀_mem : Y₀ ∈ maximalIdeal Coeff2 := by
  apply (max_ps_iff _).mpr
  rw [constantCoeff_C]
  exact ps_X_in_max ℚ

theorem max_coeff2 (a : Coeff2) (ha : a ∈ maximalIdeal Coeff2) :
    ∃ b c, a = X₀*b + Y₀*c := by
  have hm := (max_ps_iff _).mp ((max_ps_iff a).mp ha)
  have hzero : constantCoeff (constantCoeff a) = 0 := by
    simpa [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_ne_zero] using hm
  obtain ⟨c,hc⟩ := X_dvd_iff.mpr hzero
  have hdiv : (X : Coeff2) ∣ a - C (constantCoeff a) :=
    X_dvd_iff.mpr (by simp)
  obtain ⟨b,hb⟩ := hdiv
  refine ⟨b,C c,?_⟩
  have hh := sub_eq_iff_eq_add.mp hb
  simpa only [hc, map_mul] using hh

theorem counterexample_dim : ringKrullDim Counterexample ≤ 3 := by
  have hfield : (maximalIdeal ℚ).spanFinrank = 0 := by
    have he : maximalIdeal ℚ = ⊥ := by
      ext t
      simp [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_ne_zero]
    rw [he]
    simp
  have h1 := max_span_ps_le (D := ℚ)
  have h2 := max_span_ps_le (D := Coeff1)
  have h3 := max_span_ps_le (D := Coeff2)
  have hb : (maximalIdeal Base).spanFinrank ≤ 3 := by
    change (maximalIdeal (PS Coeff2)).spanFinrank ≤ 3
    change (maximalIdeal Coeff1).spanFinrank ≤ _ at h1
    change (maximalIdeal Coeff2).spanFinrank ≤ _ at h2
    omega
  letI : Algebra.IsIntegral Base Counterexample := Algebra.IsIntegral.of_finite Base Counterexample
  refine (integral_dim_le (D := Base) (E := Counterexample)).trans
    ((ringKrullDim_le_spanFinrank_maximalIdeal Base).trans ?_)
  exact_mod_cast hb

theorem counterexample_CM : IsCohenMacaulayRing Counterexample := by
  let rs : List Base := [X, C X₀, C Y₀]
  have h1 : IsWeaklyRegular Coeff1 [(X : Coeff1)] := by
    apply (isWeaklyRegular_singleton_iff _ _).mpr
    exact IsSMulRegular.of_ne_zero PowerSeries.X_ne_zero
  have h2 : IsWeaklyRegular Coeff2 [X₀,Y₀] := by
    simpa only [List.map_cons,List.map_nil] using power_weak [(X : Coeff1)] h1
  have h3 : IsWeaklyRegular Base rs := by
    simpa only [List.map_cons,List.map_nil] using power_weak [X₀,Y₀] h2
  let e := packingEquiv (C X₀) (C Y₀) (X : Base) (by
    intro hz
    have h := congrArg (constantCoeff (R := Coeff2)) hz
    simpa [X₀] using h)
  let line := Module.Basis.singleton Unit Base
  let pair := line.prod line
  letI : Module.Free Base Counterexample := Module.Free.of_basis ((pair.prod pair).map e)
  have hw : IsWeaklyRegular Counterexample (rs.map (algebraMap Base Counterexample)) :=
    h3.of_flat
  change IsWeaklyRegular Counterexample [rz X₀ Y₀, rx X₀ Y₀, ry X₀ Y₀] at hw
  have hmem : ∀ a ∈ [rz X₀ Y₀, rx X₀ Y₀, ry X₀ Y₀], a ∈ maximalIdeal Counterexample := by
    intro a ha
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact mem_max_scalar.mpr (by simpa using (maximalIdeal Coeff2).zero_mem)
    · exact mem_max_scalar.mpr (by simpa using x₀_mem)
    · exact mem_max_scalar.mpr (by simpa using y₀_mem)
  exact cm_of_regular_three counterexample_dim hmem
    (IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal Counterexample hmem hw)

end OMA.SymbolicDepth

open OMA.SymbolicDepth

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_250872.main) := by
  intro h
  let P₀ : Ideal Counterexample := P (PowerSeries.C X₀) (PowerSeries.C Y₀) PowerSeries.X
  letI : P₀.IsPrime := prime_P _ _ (ps_X_prime (A := Coeff2))
  obtain ⟨N,hN⟩ := h Counterexample counterexample_CM P₀
  have hx : Prime X₀ := ps_X_prime
  have hxy : ¬X₀ ∣ Y₀ := by
    rw [PowerSeries.X_dvd_iff, PowerSeries.constantCoeff_C]
    exact PowerSeries.X_ne_zero
  have hz : ¬(PowerSeries.X : Base) ∣ PowerSeries.C X₀ := by
    rw [PowerSeries.X_dvd_iff, PowerSeries.constantCoeff_C]
    exact hx.ne_zero
  have he (n : ℕ) : P₀.symbolicPower (n+1) =
      J (PowerSeries.C X₀) (PowerSeries.C Y₀) PowerSeries.X n :=
    by
      ext a
      exact mem_symbolic (ps_X_prime (A := Coeff2)) hz n
  have hodd := hN (2*N+1) (by omega)
  have heven := hN (2*N+1+1) (by omega)
  change qDepth (P₀.symbolicPower (2*N+1)) = qDepth (P₀.symbolicPower N) at hodd
  change qDepth (P₀.symbolicPower (2*N+1+1)) = qDepth (P₀.symbolicPower N) at heven
  rw [he] at hodd heven
  have hle : (2 : ℕ∞) ≤ 1 := (depth_odd hx hxy x₀_mem y₀_mem N).trans
    ((hodd.trans heven.symm).le.trans (depth_even hx.ne_zero x₀_mem y₀_mem max_coeff2 N))
  norm_num at hle
