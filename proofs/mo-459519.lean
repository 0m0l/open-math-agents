import OMAStatements.S_mo_459519
import Mathlib

-- Problem: mo-459519
-- Upstream: https://mathoverflow.net/questions/459519
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_459519
open OMA.S_mo_459519
variable {α β : Type}

abbrev cr (R : CommRingData α) : CommRing α :=
  letI : Add α := ⟨R.add⟩
  letI : Mul α := ⟨R.mul⟩
  letI : Neg α := ⟨R.neg⟩
  letI : Zero α := ⟨R.zero⟩
  letI : One α := ⟨R.one⟩
  CommRing.ofMinimalAxioms R.add_assoc R.zero_add R.add_left_neg R.mul_assoc
    R.mul_comm R.one_mul R.left_distrib

lemma nm (R : CommRingData α) (n : ℕ) (x : α) :
    letI := cr R
    natMul R n x = (n : α) * x := by
  let := cr R
  induction n with
  | zero => simp [natMul]; rfl
  | succ n ih =>
    rw [natMul, ih, Nat.cast_succ, add_mul, one_mul]
    rfl

lemma fs (R : CommRingData α) {n : ℕ} (f : Fin n → α) :
    letI := cr R
    finSum R f = ∑ i, f i := by
  let := cr R
  induction n with
  | zero => simp [finSum]; rfl
  | succ n ih => rw [finSum, ih, Fin.sum_univ_castSucc]; rfl

lemma down (R : CommRingData α) (m n : ℕ) (h : m ≤ n) :
    HasGoldieDimAtLeast R n → HasGoldieDimAtLeast R m := by
  let := cr R
  induction h with
  | refl => exact id
  | @step n _ ih =>
    rintro ⟨I, hn, hi⟩
    apply ih
    refine ⟨fun i => I i.castSucc, fun i => hn _, ?_⟩
    intro f hf hs i
    have H := hi (Fin.snoc f (0 : α)) (by
      intro j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · rw [Fin.snoc_last]; exact (I _).zero_mem
      · rw [Fin.snoc_castSucc]; exact hf k) (by
        rw [fs, Fin.sum_univ_castSucc, Fin.snoc_last, add_zero]
        simp only [Fin.snoc_castSucc]
        rwa [← fs]) i.castSucc
    rwa [Fin.snoc_castSucc] at H

def principal (R : CommRingData α) (a : α) : IdealData R := by
  letI := cr R
  exact {
    mem := fun x => ∃ r : α, r * a = x
    zero_mem := ⟨0, zero_mul a⟩
    add_mem := by rintro _ _ ⟨r,rfl⟩ ⟨s,rfl⟩; exact ⟨r+s, add_mul r s a⟩
    neg_mem := by rintro _ ⟨r,rfl⟩; exact ⟨-r, neg_mul r a⟩
    mul_mem := by rintro t _ ⟨r,rfl⟩; exact ⟨t*r, mul_assoc t r a⟩ }

lemma inter (R : CommRingData α) (h : R.one ≠ R.zero) :
    IsUniformRing R ↔ ∀ I J : IdealData R, NonzeroIdeal R I → NonzeroIdeal R J →
      ∃ z, I.mem z ∧ J.mem z ∧ z ≠ R.zero := by
  let := cr R
  constructor
  · intro hu I J hi hj
    by_contra hn
    apply hu.2
    refine ⟨![I,J], ?_, ?_⟩
    · intro i; fin_cases i
      · exact hi
      · exact hj
    intro f hf hs i
    rw [fs, Fin.sum_univ_two] at hs
    have he : f 0 = -f 1 := eq_neg_of_add_eq_zero_left hs
    have hz : f 0 = 0 := by
      by_contra nz
      exact hn ⟨_, hf 0, he.symm ▸ J.neg_mem (hf 1), nz⟩
    rw [hz, zero_add] at hs
    fin_cases i
    · exact hz
    · exact hs
  · rintro H
    refine ⟨h, ?_⟩
    rintro ⟨I, hn, hi⟩
    obtain ⟨z,hz,hz',nz⟩ := H _ _ (hn 0) (hn 1)
    exact nz (hi ![z,-z] (by
      intro i; fin_cases i
      · exact hz
      · exact (I 1).neg_mem hz') (by rw [fs, Fin.sum_univ_two]; exact add_neg_cancel z) 0)

lemma common (R : CommRingData α) (h : R.one ≠ R.zero) :
    IsUniformRing R ↔ ∀ a b, a ≠ R.zero → b ≠ R.zero →
      ∃ r s, R.mul r a = R.mul s b ∧ R.mul r a ≠ R.zero := by
  rw [inter R h]
  constructor
  · intro H a b ha hb
    obtain ⟨z,⟨r,hr⟩,⟨s,hs⟩,nz⟩ := H (principal R a) (principal R b)
      ⟨a,⟨_,R.one_mul a⟩,ha⟩ ⟨b,⟨_,R.one_mul b⟩,hb⟩
    exact ⟨r,s,hr.trans hs.symm,fun e => nz (hr.symm.trans e)⟩
  · rintro H I J ⟨a,ia,ha⟩ ⟨b,jb,hb⟩
    obtain ⟨r,s,e,nz⟩ := H a b ha hb
    exact ⟨_, I.mul_mem r ia, e.symm ▸ J.mul_mem s jb,nz⟩

lemma cop (R : CommRingData α) (k : ℕ) (m : Fin k → ℕ)
    (_ : ∀ i, 2 ≤ m i) (hc : ∀ i j, i ≠ j → Nat.gcd (m i) (m j) = 1)
    (hx : ∀ i, ∃ x, x ≠ R.zero ∧ natMul R (m i) x = R.zero) :
    HasGoldieDimAtLeast R k := by
  let := cr R
  choose x hn hz using hx
  refine ⟨fun i => principal R (x i), fun i => ⟨_,⟨_,R.one_mul _⟩,hn i⟩, ?_⟩
  intro f hf hs i
  have kill (j) : (m j : α) * f j = 0 := by
    obtain ⟨r,hr⟩ := hf j
    rw [← hr, mul_left_comm]
    have h := hz j
    rw [nm] at h
    rw [h]; exact mul_zero _
  let t := Finset.univ.erase i
  let d := ∏ j ∈ t, m j
  have hd : (d : α) * f i = 0 := by
    rw [fs] at hs
    have H := congrArg (fun y : α => (d : α) * y) hs
    change (d : α) * (∑ j, f j) = (d : α) * 0 at H
    rw [Finset.mul_sum, mul_zero, Finset.sum_eq_single i] at H
    · exact H
    · intro j hj ne
      obtain ⟨c,he⟩ := Finset.dvd_prod_of_mem m (show j ∈ t from Finset.mem_erase.mpr ⟨ne,hj⟩)
      change d = _ at he
      rw [he, Nat.cast_mul, mul_comm (m j : α), mul_assoc, kill, mul_zero]
    · simp
  have h : (m i).Coprime d :=
    Nat.Coprime.prod_right fun j hj => hc i j (Finset.mem_erase.mp hj).1.symm
  obtain ⟨a,b,hab⟩ := h.isCoprime
  have he := congrArg (fun n : ℤ => (n : α)) hab
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] at he
  change f i = 0
  rw [← one_mul (f i), ← he, add_mul, mul_assoc, mul_assoc, kill, hd, mul_zero,
    mul_zero, add_zero]

lemma bound (p e : ℕ) (R : CommRingData α) (A : CommRingData β)
    (φ : RingHomData R A) (_ : 2 ≤ p) (ha : A.one ≠ A.zero)
    (ht : ∀ a, natMul A p a = A.zero → a = A.zero)
    (hk : ∃ x, x ≠ R.zero ∧ φ.toFun x = A.zero)
    (he : ∀ x, φ.toFun x = A.zero → natMul R (p ^ e) x = R.zero) :
    HasGoldieDimAtLeast R 2 := by
  let := cr R
  let := cr A
  have map (n : ℕ) (x) : φ.toFun (natMul R n x) = natMul A n (φ.toFun x) := by
    induction n with
    | zero => exact φ.map_zero
    | succ n ih => rw [natMul, φ.map_add, ih, natMul]
  have inj (n : ℕ) (a) (h : natMul A (p^n) a = A.zero) : a = A.zero := by
    rw [nm, Nat.cast_pow] at h
    induction n generalizing a with
    | zero => rwa [pow_zero, one_mul] at h
    | succ n ih =>
      rw [pow_succ, mul_assoc] at h
      apply ht
      rw [nm]
      exact ih _ h
  have nr : R.one ≠ R.zero := fun h =>
    ha (φ.map_one.symm.trans ((congrArg φ.toFun h).trans φ.map_zero))
  by_contra no
  obtain ⟨x,nx,hx⟩ := hk
  have nz : natMul R (p^e) R.one ≠ R.zero := by
    intro h
    have H := congrArg φ.toFun h
    rw [map, φ.map_one, φ.map_zero] at H
    exact ha (inj e _ H)
  obtain ⟨r,s,eq,ne⟩ := (common R nr).mp ⟨nr,no⟩ _ _ nz nx
  have H : R.mul r (natMul R (p^e) R.one) = natMul R (p^e) r := by
    rw [nm, nm, show R.one = (1 : α) from rfl, mul_one]
    exact mul_comm _ _
  rw [H] at eq ne
  apply ne
  apply he
  apply inj e
  rw [← map, eq, φ.map_mul, hx]
  exact mul_zero _

variable {M : Type} [AddCommGroup M]

def extR (u : α ≃ ℤ × M) : CommRingData α where
  zero := u.symm 0
  one := u.symm (1,0)
  add x y := u.symm (u x + u y)
  neg x := u.symm (-u x)
  mul x y := u.symm ((u x).1 * (u y).1, (u x).1 • (u y).2 + (u y).1 • (u x).2)
  add_assoc := by intros; simp [add_assoc]
  add_comm := by intros; rw [add_comm]
  zero_add := by intros; simp
  add_left_neg := by intros; simp
  mul_assoc := by intros; simp [mul_assoc, mul_smul, smul_add]; module
  mul_comm := by intros; rw [mul_comm, add_comm]
  one_mul := by intros; simp
  left_distrib := by intros; simp [mul_add, smul_add, add_smul]; module

lemma en (u : α ≃ ℤ × M) (n : ℕ) (x) :
    u (natMul (extR u) n x) = n • u x := by
  induction n with
  | zero => simp [natMul, extR]
  | succ n ih =>
    rw [natMul, succ_nsmul]
    change u (u.symm (_ + _)) = _
    rw [Equiv.apply_symm_apply, ih]

lemma es (u : α ≃ ℤ × M) {k : ℕ} (f : Fin k → α) :
    u (finSum (extR u) f) = ∑ i, u (f i) := by
  induction k with
  | zero => simp [finSum, extR]
  | succ k ih =>
    rw [finSum, Fin.sum_univ_castSucc]
    change u (u.symm (_ + _)) = _
    rw [Equiv.apply_symm_apply, ih]; rfl

lemma infR {B : ℕ → Type} [∀ i, AddCommGroup (B i)] [∀ i, Nontrivial (B i)]
    (u : α ≃ ℤ × ((i : ℕ) → B i)) : HasInfiniteGoldieDim (extR u) := by
  classical
  intro k
  choose b hb using fun i => exists_ne (0 : B i)
  let x (i : Fin k) := u.symm (0, Pi.single i.val (b i.val))
  refine ⟨fun i => principal (extR u) (x i), ?_, ?_⟩
  · intro i
    refine ⟨_,⟨_,(extR u).one_mul (x i)⟩, ?_⟩
    intro h
    have H := congrArg (fun y => (u y).2 i.val) h
    simp [x, extR, hb] at H
  intro f hf hs i
  have H (j) : (u (f j)).1 = 0 ∧ ∀ l, l ≠ j.val → (u (f j)).2 l = 0 := by
    obtain ⟨r,hr⟩ := hf j
    change (extR u).mul r (x j) = f j at hr
    rw [← hr]
    simp [extR, x]
    intro l hl
    simp [Pi.single_eq_of_ne hl]
  apply u.injective
  simp only [extR, Equiv.apply_symm_apply]
  refine Prod.ext (H i).1 ?_
  funext l
  by_cases hl : l = i.val
  · subst l
    have h := congrArg u hs
    rw [es] at h
    have E := congrArg (fun y : ℤ × ((i : ℕ) → B i) => y.2 i.val) h
    simp only [Prod.snd_sum, Finset.sum_apply, extR, Equiv.apply_symm_apply] at E
    rw [Finset.sum_eq_single i] at E
    · exact E
    · exact fun j _ ne => (H j).2 _ (fun e => ne (Fin.ext e.symm))
    · simp
  · exact (H i).2 l hl

lemma fm {n : ℕ} [NeZero n] (a b : ℤ) (x y : Fin n) :
    (a • y + b • x : Fin n).val =
      ((a * (y.val : ℤ) + b * (x.val : ℤ)) % (n : ℤ)).toNat := by
  have v (z : Fin n) : (ZMod.finEquiv n z).val = z.val := by
    cases n with
    | zero => exact Fin.elim0 z
    | succ => rfl
  have c (z : Fin n) : ZMod.finEquiv n z = ((z.val : ℤ) : ZMod n) := by
    rw [Int.cast_natCast, ← v z, ZMod.natCast_zmod_val]
  rw [← v, map_add, map_zsmul, map_zsmul, c y, c x, zsmul_eq_mul, zsmul_eq_mul,
    ← Int.cast_mul, ← Int.cast_mul, ← Int.cast_add, ← ZMod.val_intCast, Int.toNat_natCast]

lemma integral : ∃ S : CommRingData SIntNorm, S.add = sIntAdd ∧ S.neg = sIntNeg ∧
    S.mul = sIntMul ∧ HasInfiniteGoldieDim S := by
  have h (i) : 2 ≤ sylvester i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      rw [sylvester]
      have := Nat.mul_pos (show 0 < sylvester i by omega) (show 0 < sylvester i - 1 by omega)
      omega
  let inst (i) : NeZero (sylvester i) := ⟨by have := h i; omega⟩
  let nt (i) : Nontrivial (Fin (sylvester i)) :=
    ⟨⟨⟨0,by have := h i; omega⟩,⟨1,h i⟩,by simp⟩⟩
  let u : SIntNorm ≃ ℤ × ((i : ℕ) → Fin (sylvester i)) := Equiv.refl _
  refine ⟨extR u, rfl, rfl, ?_, infR u⟩
  funext x y
  refine Prod.ext rfl ?_
  funext i
  exact Fin.ext (fm x.1 y.1 (x.2 i) (y.2 i))

noncomputable section

def base (v : β ≃ ℤ) : CommRingData β where
  zero := v.symm 0
  one := v.symm 1
  add a b := v.symm (v a + v b)
  neg a := v.symm (-v a)
  mul a b := v.symm (v a * v b)
  add_assoc := by intros; simp [add_assoc]
  add_comm := by intros; rw [add_comm]
  zero_add := by intros; simp
  add_left_neg := by intros; simp
  mul_assoc := by intros; simp [mul_assoc]
  mul_comm := by intros; rw [mul_comm]
  one_mul := by intros; simp
  left_distrib := by intros; simp [mul_add]

def aug (u : α ≃ ℤ × M) (v : β ≃ ℤ) : RingHomData (extR u) (base v) where
  toFun x := v.symm (u x).1
  map_zero := by simp [extR, base]
  map_one := by simp [extR, base]
  map_add := by intros; simp [extR, base]
  map_mul := by intros; simp [extR, base]

lemma extension (u : α ≃ ℤ × M) (v : β ≃ ℤ) (p : ℕ)
    (nz : ∃ z : M, z ≠ 0) (tor : ∀ z : M, ∃ e : ℕ, p^e • z = 0) :
    IsPLocalTorsionExtension p (extR u) (base v) (aug u v) := by
  obtain ⟨z,hz⟩ := nz
  refine ⟨fun q => ⟨u.symm (v q,0), by simp [aug]⟩,
    ⟨u.symm (0,z), by simp [extR,hz], by simp [aug,base]⟩, ?_, ?_⟩
  · intro x y hx hy
    simp [aug,base] at hx hy
    simp [extR,hx,hy]
  · intro x hx
    simp [aug,base] at hx
    obtain ⟨e,he⟩ := tor (u x).2
    refine ⟨e,u.injective ?_⟩
    rw [en]
    exact Prod.ext (by simp [extR,hx]) (by simp [extR,he])

def zv (p : ℕ) : Zp p ≃ ℤ := by
  have : Countable (ZpRep p) :=
    Function.Injective.countable (f := fun x : ZpRep p => (x.num,x.den))
      (by rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩; simp)
  have : Countable (Zp p) := by unfold Zp; infer_instance
  let : Encodable (Zp p) := Encodable.ofCountable _
  have : Infinite (Zp p) := by
    apply Infinite.of_injective (fun a : ℤ =>
      Quotient.mk (zpSetoid p) ⟨a,1,by decide,by simp⟩)
    intro a b h
    have H := Quotient.exact h
    change a * (↑(1 : ℕ) : ℤ) = b * ↑(1 : ℕ) at H
    simpa using H
  let := Denumerable.ofEncodableOfInfinite (Zp p)
  exact (Denumerable.eqv _).trans (Denumerable.eqv ℤ).symm

lemma uniform (u : α ≃ ℤ × M) (z : M) (nz : z ≠ 0)
    (soc : ∀ y : M, y ≠ 0 → ∃ n : ℤ, n • y = z)
    (faith : ∀ a : ℤ, a ≠ 0 → ∃ y : M, a • y ≠ 0) :
    IsUniformRing (extR u) := by
  apply (common _ (by simp [extR])).mpr
  have H (x) (hx : x ≠ (extR u).zero) :
      ∃ r, (extR u).mul r x = u.symm (0,z) := by
    by_cases h : (u x).1 = 0
    · have h' : (u x).2 ≠ 0 := by
        intro he
        apply hx
        apply u.injective
        simp only [extR, Equiv.apply_symm_apply]
        exact Prod.ext h he
      obtain ⟨n,hn⟩ := soc _ h'
      exact ⟨u.symm (n,0), by simp [extR,h,hn]⟩
    · obtain ⟨y,hy⟩ := faith _ h
      obtain ⟨n,hn⟩ := soc _ hy
      exact ⟨u.symm (0,n • y), by simp [extR,smul_comm (u x).1 n y,hn]⟩
  intro a b ha hb
  obtain ⟨r,hr⟩ := H a ha
  obtain ⟨s,hs⟩ := H b hb
  exact ⟨r,s,hr.trans hs.symm, by rw [hr]; simp [extR,nz]⟩

abbrev C := AddCircle (1 : ℚ)

def tors (p : ℕ) : AddSubgroup C where
  carrier := {y | ∃ e : ℕ, p^e • y = 0}
  zero_mem' := ⟨0,smul_zero _⟩
  add_mem' := by
    rintro a b ⟨m,hm⟩ ⟨n,hn⟩
    refine ⟨m+n, ?_⟩
    rw [smul_add, pow_add, mul_smul, mul_smul, hn, smul_zero, add_zero, smul_comm, hm, smul_zero]
  neg_mem' := by rintro a ⟨m,hm⟩; exact ⟨m,by rw [smul_neg,hm,neg_zero]⟩

lemma circleZero (a : ℤ) (d : ℕ) (hd : 0 < d) :
    (((a : ℚ) / d : ℚ) : C) = 0 ↔ (d : ℤ) ∣ a := by
  rw [AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul, mul_one, eq_div_iff (show (d : ℚ) ≠ 0 by positivity)]
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨n, by rw [mul_comm]; exact_mod_cast hn.symm⟩
  · rintro ⟨n,rfl⟩
    exact ⟨n, by push_cast; ring⟩

variable {p : ℕ}

lemma reprC (d : ℕ) (hd : 0 < d) (y : C) (h : d • y = 0) :
    ∃ a : ℤ, y = (((a : ℚ) / d : ℚ) : C) := by
  induction y using QuotientAddGroup.induction_on with
  | _ y =>
    change d • (y : C) = 0 at h
    rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at h
    obtain ⟨a,ha⟩ := h
    rw [zsmul_eq_mul, mul_one, nsmul_eq_mul] at ha
    refine ⟨a, ?_⟩
    have e : y = a / (d : ℚ) := by
      rw [eq_div_iff (by positivity), mul_comm, ha]
    exact congrArg (fun q : ℚ => (q : C)) e

def frac (hp : 2 ≤ p) (a : ℤ) (e : ℕ) : tors p :=
  ⟨(((a : ℚ) / (p : ℚ)^e : ℚ) : C), e, by
    have h : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
    rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
    refine ⟨a, ?_⟩
    rw [zsmul_eq_mul, mul_one, nsmul_eq_mul, Nat.cast_pow]
    field_simp⟩

lemma feq (hp : 2 ≤ p) (x y : PruferRep) :
    frac hp x.num x.exp = frac hp y.num y.exp ↔ pruferEquiv p x y := by
  have h : 0 < p := by omega
  rw [Subtype.ext_iff]
  unfold pruferEquiv
  rw [← circleZero _ _ (pow_pos h _)]
  change ((_ : ℚ) : C) = ((_ : ℚ) : C) ↔ _
  rw [← sub_eq_zero, ← AddCircle.coe_sub]
  push_cast
  rw [pow_add]
  field_simp

def pv (hp : 2 ≤ p) : Prufer p hp ≃ tors p := by
  let f : Prufer p hp → tors p := Quotient.lift (fun x => frac hp x.num x.exp)
    (fun x y h => (feq hp x y).mpr h)
  apply Equiv.ofBijective f
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    exact fun a b h => Quotient.sound ((feq hp a b).mp h)
  · rintro ⟨y,e,he⟩
    obtain ⟨a,ha⟩ := reprC _ (pow_pos (show p > 0 by omega) e) y he
    refine ⟨Quotient.mk (pruferSetoid p hp) ⟨a,e⟩, Subtype.ext ?_⟩
    rw [Nat.cast_pow] at ha
    exact ha.symm

lemma fzero (hp : 2 ≤ p) (a : ℤ) (e : ℕ) :
    frac hp a e = 0 ↔ ((p^e : ℕ) : ℤ) ∣ a := by
  rw [Subtype.ext_iff, ← circleZero _ _ (pow_pos (show p > 0 by omega) e), Nat.cast_pow]
  rfl

lemma faithful (hp : 2 ≤ p) (a : ℤ) (ha : a ≠ 0) :
    ∃ y : tors p, a • y ≠ 0 := by
  let e := a.natAbs
  refine ⟨frac hp 1 e, ?_⟩
  have H : a • frac hp 1 e = frac hp a e := by
    apply Subtype.ext
    change a • (((1 : ℚ) / (p : ℚ)^e : ℚ) : C) = _
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul, ← mul_div_assoc, mul_one]
    rfl
  rw [H, ne_eq, fzero, Int.natCast_dvd]
  intro hd
  exact (not_le_of_gt (show e < p ^ e from Nat.lt_pow_self hp)) (Nat.le_of_dvd
    (Int.natAbs_pos.mpr ha) hd)

lemma socle (hp : IsPrimeNat p) (y : tors p) (hy : y ≠ 0) :
    ∃ n : ℤ, n • y = frac hp.1 1 1 := by
  have prime := Nat.prime_def.mpr hp
  let z := frac hp.1 1 1
  have hz : (p : ℤ) • z = 0 := by
    rw [Nat.cast_smul_eq_nsmul]
    apply Subtype.ext
    have H := (show p^1 • (z : C) = 0 from by
      change p^1 • (((↑(1 : ℤ) : ℚ) / (p : ℚ)^1 : ℚ) : C) = 0
      rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
      refine ⟨1, ?_⟩
      have := prime.pos
      simp [nsmul_eq_mul, this.ne'])
    rw [pow_one] at H
    exact H
  obtain ⟨e,he⟩ := y.property
  have H : p^e • y = 0 := Subtype.ext he
  clear he
  induction e generalizing y with
  | zero => simp at H; contradiction
  | succ e ih =>
    rw [pow_succ, mul_smul] at H
    by_cases h : p • y = 0
    · obtain ⟨a,ha⟩ := reprC p prime.pos (y : C) (congrArg Subtype.val h)
      have eq : y = a • z := by
        apply Subtype.ext
        change (y : C) = a • (((↑(1 : ℤ) : ℚ) / (p : ℚ)^1 : ℚ) : C)
        rw [ha, ← AddCircle.coe_zsmul, zsmul_eq_mul]
        rw [Int.cast_one, pow_one, ← mul_div_assoc, mul_one]
      have nd : ¬ (p : ℤ) ∣ a := by
        rintro ⟨k,rfl⟩
        rw [eq, mul_comm, mul_smul, hz, smul_zero] at hy
        contradiction
      have cp : IsCoprime (p : ℤ) a := by
        rw [Int.isCoprime_iff_gcd_eq_one]
        change Nat.gcd (p : ℤ).natAbs a.natAbs = 1
        rw [Int.natAbs_natCast]
        exact prime.coprime_iff_not_dvd.mpr (mt Int.natCast_dvd.mpr nd)
      obtain ⟨b,c,hbc⟩ := cp
      refine ⟨c, ?_⟩
      have E := congrArg (fun t : ℤ => t • z) hbc
      change (b * (p : ℤ) + c * a) • z = (1 : ℤ) • z at E
      rw [add_smul, mul_smul, hz, smul_zero, zero_add, mul_smul, one_smul] at E
      rw [eq]
      exact E
    · obtain ⟨n,hn⟩ := ih _ h H
      exact ⟨n * p, by rw [mul_smul, Nat.cast_smul_eq_nsmul, hn]⟩

lemma bn (v : β ≃ ℤ) (n : ℕ) (x) :
    v (natMul (base v) n x) = (n : ℤ) * v x := by
  induction n with
  | zero => simp [natMul,base]
  | succ n ih =>
    rw [natMul]
    change v (v.symm (_ + _)) = _
    rw [Equiv.apply_symm_apply, ih, Nat.cast_succ, add_mul, one_mul]

end
end OMA.Aux_mo_459519

open OMA.S_mo_459519 OMA.Aux_mo_459519

theorem OMA.solution : type_of% @OMA.S_mo_459519.main := by
  refine ⟨fun R => down R, fun R h => ⟨inter R h, common R h⟩,
    fun R => cop R, integral, fun p => bound p, ?_⟩
  intro p hp
  have prime := Nat.prime_def.mpr hp
  let : NeZero p := ⟨prime.ne_zero⟩
  let : Fact p.Prime := ⟨prime⟩
  let v := zv p
  let u := Equiv.prodCongr v (pv hp.1)
  let w := Equiv.prodCongr v (Equiv.arrowCongr (Equiv.refl ℕ) (ZMod.finEquiv p).toEquiv)
  have nz : frac hp.1 1 1 ≠ 0 := by
    rw [ne_eq, fzero, pow_one]
    exact fun h => prime.not_dvd_one (Int.natCast_dvd.mp h)
  refine ⟨base v, extR u, extR w, aug u v, aug w v, by simp [base], ?_,
    extension u v p ⟨_,nz⟩ ?_, uniform u _ nz (socle hp) (faithful hp.1),
    extension w v p (exists_ne _) ?_, infR (B := fun _ => ZMod p) w⟩
  · intro a ha
    have H := congrArg v ha
    rw [bn] at H
    simp [base, prime.ne_zero] at H
    apply v.injective
    simpa [base] using H
  · intro z
    obtain ⟨e,he⟩ := z.property
    exact ⟨e,Subtype.ext he⟩
  · intro z
    refine ⟨1, ?_⟩
    funext i
    simp [nsmul_eq_mul]
