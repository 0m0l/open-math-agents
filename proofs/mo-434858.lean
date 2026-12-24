import OMAStatements.S_mo_434858

namespace OMA.X_mo_434858

open scoped BigOperators

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

abbrev V := ℤ_[2]
abbrev F := ℚ_[2]
abbrev Sq (S : Type*) [CommRing S] := TrivSqZeroExt S (Fin 2 → S)

noncomputable section

abbrev intoF : V →+* F := algebraMap V F

def sqMk {S : Type*} [CommRing S] (a : S) (b : Fin 2 → S) : Sq S := ⟨a,b⟩

@[simp] lemma sqMk_fst {S : Type*} [CommRing S] (a : S) (b : Fin 2 → S) : (sqMk a b).fst = a := rfl

@[simp] lemma sqMk_snd {S : Type*} [CommRing S] (a : S) (b : Fin 2 → S) : (sqMk a b).snd = b := rfl

lemma sq_snd_mul {S : Type*} [CommRing S] (a b : Sq S) (i : Fin 2) :
    (a*b).snd i = a.fst * b.snd i + b.fst * a.snd i := by
  rw [TrivSqZeroExt.snd_mul, IsCentralScalar.op_smul_eq_smul]
  rfl

def sqMap {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T) : Sq S →+* Sq T where
  toFun a := sqMk (f a.fst) (fun i => f (a.snd i))
  map_one' := by
    apply TrivSqZeroExt.ext
    · exact map_one f
    · funext i
      exact map_zero f
  map_zero' := by
    apply TrivSqZeroExt.ext
    · exact map_zero f
    · funext i
      exact map_zero f
  map_add' a b := by
    apply TrivSqZeroExt.ext
    · exact map_add f a.fst b.fst
    · funext i
      exact map_add f (a.snd i) (b.snd i)
  map_mul' a b := by
    apply TrivSqZeroExt.ext
    · exact map_mul f a.fst b.fst
    · funext i
      simp only [sq_snd_mul, sqMk_fst, sqMk_snd, map_add, map_mul]

@[simp] lemma sqMap_fst {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T) (a : Sq S) :
    (sqMap f a).fst = f a.fst := rfl

@[simp] lemma sqMap_snd {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T) (a : Sq S) (i : Fin 2) :
    (sqMap f a).snd i = f (a.snd i) := rfl

@[simp] lemma sq_fst_two {S : Type*} [CommRing S] : (2 : Sq S).fst = 2 :=
  TrivSqZeroExt.fst_natCast 2

abbrev insertSq : Sq V →+* Sq F := sqMap intoF

lemma insertSq_injective : Function.Injective insertSq := by
  intro a b h
  apply TrivSqZeroExt.ext
  · exact Subtype.coe_injective (congrArg TrivSqZeroExt.fst h)
  · funext i
    exact Subtype.coe_injective (congrArg (fun a : Sq F => a.snd i) h)

structure Twist where
  lift : F →ₐ[ℚ] Sq F
  fst_lift : ∀ a : F, (lift a).fst = a
  source : Fin 2 → V
  snd_source : ∀ i j, (lift ((source i : V) : F)).snd j = if i = j then 1 else 0

def Twist.ring (D : Twist) : Subring (Sq V) := D.lift.toRingHom.range.comap insertSq

variable (D : Twist)

abbrev R := D.ring
abbrev σ : R D →+* Sq V := Subring.subtype _

lemma Twist.lift_fst (a : Sq V) : a ∈ D.ring ↔ D.lift (a.fst : F) = insertSq a := by
  change (∃ x : F, D.lift x = insertSq a) ↔ _
  constructor
  · rintro ⟨x, hx⟩
    have he := congrArg TrivSqZeroExt.fst hx
    rw [D.fst_lift, sqMap_fst, PadicInt.algebraMap_apply] at he
    simpa only [he] using hx
  · intro h
    exact ⟨_, h⟩

lemma Twist.fst_nonzero {r : R D} (hr : r ≠ 0) : (σ D r).fst ≠ 0 := by
  intro hz
  apply hr
  apply Subtype.ext
  apply insertSq_injective
  have h := (D.lift_fst r.val).mp r.prop
  change r.val.fst = 0 at hz
  rw [hz, PadicInt.coe_zero, map_zero] at h
  simpa only [Subring.coe_zero, map_zero] using h.symm

lemma Twist.two_pow_dvd_mem {a : Sq V} {n : ℕ} (ha : (2 : Sq V) ^ n * a ∈ D.ring) :
    a ∈ D.ring := by
  change ∃ b : F, D.lift b = insertSq ((2 : Sq V) ^ n * a) at ha
  obtain ⟨b, hb⟩ := ha
  have h₂ : insertSq (2 : Sq V) = 2 := map_natCast insertSq 2
  rw [map_mul, map_pow, h₂] at hb
  have he := congrArg TrivSqZeroExt.fst hb
  rw [D.fst_lift] at he
  have he' : b = (2 : F)^n * (a.fst : F) := by
    simpa [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_pow, sq_fst_two] using he
  have hthree : D.lift (2 : F) = 2 := map_natCast D.lift 2
  rw [he', map_mul, map_pow, hthree] at hb
  apply (D.lift_fst a).mpr
  apply (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr ?_).mul_left_cancel hb
  rw [TrivSqZeroExt.fst_pow, sq_fst_two]
  exact isUnit_iff_ne_zero.mpr (pow_ne_zero n (by norm_num))

lemma Twist.unit_of_fst_unit (r : R D) (hr : IsUnit (σ D r).fst) : IsUnit r := by
  let u := (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr hr).unit
  let s : Sq V := ↑u⁻¹
  have hmul : σ D r * s = 1 := by
    change σ D r * ↑u⁻¹ = 1
    rw [← (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr hr).unit_spec]
    exact u.mul_inv
  have hF : (σ D r).fst ≠ 0 := hr.ne_zero
  have hs : s ∈ D.ring := by
    have hx := (D.lift_fst r.val).mp r.prop
    have hc := congrArg insertSq hmul
    rw [map_mul, map_one] at hc
    change insertSq r.val * insertSq s = 1 at hc
    rw [← hx] at hc
    refine ⟨(r.val.fst : F)⁻¹, ?_⟩
    apply (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr ?_).mul_left_cancel (show
      D.lift (r.val.fst : F) * D.lift ((r.val.fst : F)⁻¹) =
        D.lift (r.val.fst : F) * insertSq s from ?_)
    · rw [D.fst_lift]
      exact isUnit_iff_ne_zero.mpr (PadicInt.coe_ne_zero.mpr hF)
    · have hn : (r.val.fst : F) ≠ 0 := PadicInt.coe_ne_zero.mpr hF
      rw [← map_mul, mul_inv_cancel₀ hn, map_one, hc]
  refine isUnit_iff_exists_inv.mpr ⟨⟨s, hs⟩, ?_⟩
  exact Subtype.ext hmul

abbrev modRing (n : ℕ) := Sq (ZMod (2 ^ n))

abbrev reduce (n : ℕ) : R D →+* modRing n :=
  (sqMap (PadicInt.toZModPow (p := 2) n)).comp (σ D)

abbrev residues : R D →+* ZMod 2 :=
  (TrivSqZeroExt.fstHom (ZMod 2) (ZMod 2) _).toRingHom.comp (reduce D 1)

lemma residue_surjective : Function.Surjective (residues D) := by
  intro b
  refine ⟨(b.val : R D), ?_⟩
  rw [map_natCast, ZMod.natCast_zmod_val]

lemma residue_ne_zero_iff (r : R D) : residues D r ≠ 0 ↔ IsUnit r := by
  constructor
  · intro h
    apply D.unit_of_fst_unit
    change PadicInt.toZModPow (p := 2) 1 (σ D r).fst ≠ 0 at h
    by_contra hu
    apply h
    apply RingHom.mem_ker.mp
    rw [PadicInt.ker_toZModPow, pow_one, ← PadicInt.maximalIdeal_eq_span_p]
    exact hu
  · intro h
    exact (h.map (residues D)).ne_zero

instance : IsLocalRing (R D) := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro r
  rw [← residue_ne_zero_iff, ← residue_ne_zero_iff, map_sub, map_one]
  by_cases h : residues D r = 0
  · right
    simpa [h]
  · exact Or.inl h

set_option maxHeartbeats 800000 in
lemma maximal_eq : IsLocalRing.maximalIdeal (R D) = RingHom.ker (residues D) :=
  (IsLocalRing.ker_eq_maximalIdeal _ (residue_surjective D)).symm


lemma appr_mod (a : V) (n : ℕ) :
    PadicInt.toZModPow (p := 2) n (a - ((PadicInt.toZModPow n a).val : V)) = 0 := by
  rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]

def generator (n : ℕ) (i : Fin 2) : R D :=
  ⟨⟨D.source i - ((PadicInt.toZModPow n (D.source i)).val : V),
    fun j => if i = j then 1 else 0⟩, by
    apply (D.lift_fst _).mpr
    apply TrivSqZeroExt.ext
    · exact D.fst_lift _
    · funext j
      change (D.lift ((D.source i : F) - ((PadicInt.toZModPow n (D.source i)).val : F))).snd j =
        intoF (if i = j then 1 else 0)
      rw [map_sub, map_natCast]
      have hz := congrFun (TrivSqZeroExt.snd_natCast (R := F) (M := Fin 2 → F)
        (PadicInt.toZModPow n (D.source i)).val) j
      simp only [TrivSqZeroExt.snd_sub, Pi.sub_apply, hz, Pi.zero_apply, sub_zero, D.snd_source]
      split_ifs <;> simp⟩

lemma reduce_generator (n : ℕ) (i : Fin 2) :
    reduce D n (generator D n i) = TrivSqZeroExt.inr (fun j => if i=j then 1 else 0) := by
  apply TrivSqZeroExt.ext
  · exact appr_mod _ _
  · funext j
    change PadicInt.toZModPow (p := 2) n (if i=j then (1 : V) else 0) = _
    by_cases h : i = j <;> simp [h, TrivSqZeroExt.snd_inr]

lemma reduce_surj (n : ℕ) : Function.Surjective (reduce D n) := by
  intro b
  refine ⟨(b.fst.val : R D) + ∑ i : Fin 2, (b.snd i).val * generator D n i, ?_⟩
  rw [map_add, map_natCast, map_sum]
  simp only [map_mul, map_natCast, reduce_generator]
  apply TrivSqZeroExt.ext
  · change ((b.fst.val : modRing n) + ∑ i : Fin 2,
      ((b.snd i).val : modRing n) * TrivSqZeroExt.inr (fun j => if i = j then 1 else 0)).fst = _
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_mul,
      TrivSqZeroExt.fst_inr, mul_zero, Finset.sum_const_zero, add_zero]
    exact (TrivSqZeroExt.fst_natCast _).trans (ZMod.natCast_zmod_val _)
  · funext j
    change ((b.fst.val : modRing n) + ∑ i : Fin 2,
      ((b.snd i).val : modRing n) * TrivSqZeroExt.inr (fun j => if i = j then 1 else 0)).snd j = _
    have hf (m : ℕ) : (m : modRing n).fst = (m : ZMod (2^n)) := TrivSqZeroExt.fst_natCast m
    have hs (m : ℕ) (i : Fin 2) : (m : modRing n).snd i = 0 :=
      congrFun (TrivSqZeroExt.snd_natCast m) i
    simp only [TrivSqZeroExt.snd_add, Pi.add_apply, TrivSqZeroExt.snd_sum,
      sq_snd_mul, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
      zero_mul, add_zero, hf, hs, zero_add,
      Finset.sum_apply, ZMod.natCast_zmod_val, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single j]
    · simp only [ite_true]
    · intro i _ hij
      rw [if_neg hij]
    · simp

lemma reduce_ker (n : ℕ) :
    RingHom.ker (reduce D n) = Ideal.span {(2 : R D)^n} := by
  ext a
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  constructor
  · intro h
    have hf := congrArg TrivSqZeroExt.fst h
    have hs (i : Fin 2) := congrArg (fun b : modRing n => b.snd i) h
    change PadicInt.toZModPow (p := 2) n a.val.fst = 0 at hf
    change ∀ i : Fin 2, PadicInt.toZModPow (p := 2) n (a.val.snd i) = 0 at hs
    simp only [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hf hs
    obtain ⟨c, hc⟩ := hf
    choose v hv using hs
    let d : Sq V := sqMk c v
    have hd : (2 : Sq V)^n * d = a.val := by
      apply TrivSqZeroExt.ext
      · change ((2 : Sq V)^n * d).fst = _
        rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_pow, sq_fst_two]
        change (2 : V)^n * c = a.val.fst
        exact hc.symm
      · funext i
        change ((2 : Sq V)^n * d).snd i = _
        have hpow : (2 : Sq V)^n = ((2^n : ℕ) : Sq V) := (Nat.cast_pow 2 n).symm
        have hsnd : ((2 : Sq V)^n).snd = 0 := by
          rw [hpow]
          exact TrivSqZeroExt.snd_natCast _
        rw [sq_snd_mul, TrivSqZeroExt.fst_pow, sq_fst_two, hsnd, Pi.zero_apply, mul_zero, add_zero]
        exact (hv i).symm
    have hdmem : d ∈ D.ring := D.two_pow_dvd_mem (hd ▸ a.prop)
    exact ⟨⟨d,hdmem⟩,Subtype.ext hd.symm⟩
  · rintro ⟨d, rfl⟩
    have hpow : (2 : R D)^n = ((2^n : ℕ) : R D) := (Nat.cast_pow 2 n).symm
    rw [map_mul, hpow, map_natCast]
    have hzero : ((2^n : ℕ) : modRing n) = 0 := by
      apply TrivSqZeroExt.ext
      · exact ZMod.natCast_self _
      · funext i
        rw [TrivSqZeroExt.snd_natCast, TrivSqZeroExt.snd_zero]
    rw [hzero, zero_mul]

abbrev first : R D →+* V := (TrivSqZeroExt.fstHom V V _).toRingHom.comp (σ D)

lemma first_injective : Function.Injective (first D) := by
  intro a b hab
  apply Subtype.ext
  apply insertSq_injective
  change a.val.fst = b.val.fst at hab
  rw [← (D.lift_fst a.val).mp a.prop, ← (D.lift_fst b.val).mp b.prop, hab]

instance : IsDomain (R D) := (first_injective D).isDomain (first D)

lemma two_nonzero : (2 : R D) ≠ 0 := by
  intro h
  have h' := congrArg (first D) h
  rw [map_zero, show first D 2 = 2 from map_natCast (first D) 2] at h'
  exact (Nat.cast_ne_zero.mpr (by decide : 2 ≠ 0) : (2 : V) ≠ 0) h'

lemma two_nonunit : ¬ IsUnit (2 : R D) := by
  rw [← residue_ne_zero_iff, show residues D 2 = 2 from map_natCast (residues D) 2]
  exact not_not_intro (ZMod.natCast_self 2)

lemma clearBound {x : F} {N : ℕ} {b : ℝ} (hb : 0 < b) (hx : ‖x‖ ≤ b)
    (hN : (2 : ℝ) ^ (-(N : ℤ)) < b⁻¹) : ‖(2 : F)^N * x‖ ≤ 1 := by
  change ‖(2 : F)^N * x‖ ≤ 1
  have hm : ‖(2 : F)^N * x‖ = ‖(2 : F)^N‖ * ‖x‖ := norm_mul _ _
  rw [hm, show ‖(2 : F)^N‖ = (2 : ℝ)^(-(N : ℤ)) from Padic.norm_p_pow N]
  calc
    _ ≤ b⁻¹ * b := mul_le_mul hN.le hx (norm_nonneg _) (inv_nonneg.mpr hb.le)
    _ = 1 := inv_mul_cancel₀ hb.ne'

lemma clearSquare (a : Sq F) : ∃ (n : ℕ) (s : Sq V), insertSq s = (2 : Sq F)^n * a := by
  let b : ℝ := 1 + ‖a.fst‖ + ∑ i, ‖a.snd i‖
  have hsum : 0 ≤ ∑ i : Fin 2, ‖a.snd i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hb : 0 < b := by dsimp [b]; linarith [norm_nonneg a.fst]
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt 2 (inv_pos.mpr hb)
  have hf : ‖a.fst‖ ≤ b := by dsimp [b]; linarith
  have hs (i : Fin 2) : ‖a.snd i‖ ≤ b := by
    have hi := Finset.single_le_sum (f := fun i : Fin 2 => ‖a.snd i‖)
      (fun i _ => norm_nonneg (a.snd i)) (Finset.mem_univ i)
    dsimp [b]
    linarith [norm_nonneg a.fst]
  have hp : ‖(2 : F)^n * a.fst‖ ≤ 1 := clearBound hb hf hn
  have hq (i : Fin 2) : ‖(2 : F)^n * a.snd i‖ ≤ 1 := clearBound hb (hs i) hn
  refine ⟨n, sqMk ⟨_, hp⟩ (fun i => ⟨_, hq i⟩), ?_⟩
  have hnzero : ((2 : Sq F)^n).snd = 0 := by
    rw [show (2 : Sq F)^n = ((2^n : ℕ) : Sq F) from (Nat.cast_pow 2 n).symm]
    exact TrivSqZeroExt.snd_natCast _
  apply TrivSqZeroExt.ext
  · change (2 : F)^n * a.fst = ((2 : Sq F)^n * a).fst
    rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_pow, sq_fst_two]
  · funext i
    change (2 : F)^n * a.snd i = ((2 : Sq F)^n * a).snd i
    rw [sq_snd_mul, TrivSqZeroExt.fst_pow, sq_fst_two, hnzero, Pi.zero_apply, mul_zero, add_zero]

lemma dvd_two_pow {a : R D} (ha : a ≠ 0) : ∃ n : ℕ, a ∣ (2 : R D)^n := by
  have hx := (D.lift_fst a.val).mp a.prop
  have ha' : (a.val.fst : F) ≠ 0 := PadicInt.coe_ne_zero.mpr (D.fst_nonzero ha)
  obtain ⟨n, s, hs⟩ := clearSquare (D.lift ((a.val.fst : F)⁻¹))
  have h2F : D.lift (2 : F) = 2 := map_natCast D.lift 2
  have h2V : insertSq (2 : Sq V) = 2 := map_natCast insertSq 2
  have hsmem : s ∈ D.ring := by
    refine ⟨(2 : F)^n * (a.val.fst : F)⁻¹, ?_⟩
    rw [hs]
    change D.lift ((2 : F)^n * (a.val.fst : F)⁻¹) = _
    rw [map_mul, map_pow, h2F]
  refine ⟨n, ⟨⟨s,hsmem⟩, Subtype.ext (insertSq_injective ?_)⟩⟩
  change insertSq ((2 : Sq V)^n) = insertSq (a.val * s)
  rw [map_mul, map_pow, h2V, hs, ← hx, mul_left_comm, ← map_mul, mul_inv_cancel₀ ha', map_one, mul_one]

instance (n : ℕ) : Finite (modRing n) :=
  Finite.of_injective (fun a : modRing n => (a.fst, a.snd)) (fun _ _ h =>
    TrivSqZeroExt.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

instance : IsNoetherianRing (R D) := by
  apply (isNoetherianRing_iff_ideal_fg _).2
  intro I
  by_cases he : I = ⊥
  · exact he ▸ Submodule.fg_bot
  obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot he
  obtain ⟨n,hn⟩ := dvd_two_pow D hx0
  have hmem : (2 : R D)^n ∈ I := Ideal.mem_of_dvd I hn hx
  apply Ideal.fg_of_fg_map_of_fg_inf_ker_of_surjective (f := reduce D n) _ _ (reduce_surj D n)
  · exact IsNoetherian.noetherian _
  · rw [reduce_ker, inf_eq_right.mpr ((Ideal.span_singleton_le_iff_mem I).mpr hmem)]
    exact Submodule.fg_span_singleton _

lemma max_pow_two_le : IsLocalRing.maximalIdeal (R D) ^ 2 ≤ Ideal.span {(2 : R D)} := by
  rw [← pow_one (2 : R D), ← reduce_ker, pow_two]
  apply Ideal.mul_le.mpr
  intro a ha b hb
  rw [maximal_eq] at ha hb
  rw [RingHom.mem_ker, map_mul]
  have ha' : (reduce D 1 a).fst = 0 := RingHom.mem_ker.mp ha
  have hb' : (reduce D 1 b).fst = 0 := RingHom.mem_ker.mp hb
  apply TrivSqZeroExt.ext
  · simp only [TrivSqZeroExt.fst_mul, ha', zero_mul, TrivSqZeroExt.fst_zero]
  · funext i
    rw [sq_snd_mul, ha', hb', zero_mul, zero_mul, add_zero, TrivSqZeroExt.snd_zero, Pi.zero_apply]

lemma krull_dim : ringKrullDim (R D) = 1 := by
  refine ringKrullDim_eq_one_iff_of_isLocalRing_isDomain.mpr ⟨?_,?_⟩
  · intro h
    apply two_nonunit D
    obtain ⟨y,hy⟩ := h.mul_inv_cancel (two_nonzero D)
    exact isUnit_iff_exists_inv.mpr ⟨y, hy⟩
  · intro x hx y hy
    obtain ⟨n,hn⟩ := dvd_two_pow D hx
    have h₂ : y ^ 2 ∈ (Ideal.span {(2 : R D)} : Ideal (R D)) :=
      max_pow_two_le D (Ideal.pow_mem_pow hy 2)
    obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp h₂
    refine Ideal.mem_radical_iff.mpr ⟨2*n, Ideal.mem_span_singleton.mpr ?_⟩
    rw [pow_mul, hz, mul_pow]
    exact dvd_mul_of_dvd_left hn _

lemma frac_uncountable : ¬ Countable F := by
  intro hct
  have hd (x : F) : Dense ({x}ᶜ : Set F) := by
    rw [Metric.dense_iff]
    intro y r hr
    by_cases hxy : y = x
    · subst y
      obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt 2 hr
      refine ⟨x + (2 : F)^n, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact (Padic.norm_p_pow n).trans_lt hn
      · change x + (2 : F)^n ≠ x
        exact fun h => (pow_ne_zero n (by norm_num : (2 : F) ≠ 0)) (add_left_cancel (h.trans (add_zero x).symm))
    · exact ⟨y, Metric.mem_ball_self hr, hxy⟩
  have h := dense_iInter_of_isOpen (f := fun x : F => ({x}ᶜ : Set F))
    (fun _ => isOpen_compl_singleton) hd
  obtain ⟨x,hx⟩ := h.nonempty
  exact (Set.mem_iInter.mp hx x) rfl

lemma basis_nontrivial {ι : Type*} {x : ι → F} (hx : IsTranscendenceBasis ℚ x) : Nontrivial ι := by
  by_contra! h
  haveI : Subsingleton ι := h
  haveI : Countable (MvPolynomial ι ℚ) := by
    apply Cardinal.mk_le_aleph0_iff.mp
    exact MvPolynomial.cardinalMk_le_max_lift.trans (by simp)
  let P := Algebra.adjoin ℚ (Set.range x)
  haveI : Countable P := hx.1.aevalEquiv.symm.injective.countable
  haveI : Algebra.IsAlgebraic P F := hx.isAlgebraic
  apply frac_uncountable
  have hc := Algebraic.countable P F
  rwa [show { x : F | IsAlgebraic P x } = Set.univ from Set.eq_univ_of_forall
    (fun x => Algebra.IsAlgebraic.isAlgebraic x), Set.countable_univ_iff] at hc

abbrev projQ : Sq F →ₐ[ℚ] F := TrivSqZeroExt.fstHom ℚ F _

lemma exists_twist : Nonempty Twist := by
  classical
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' ℚ F
  haveI := basis_nontrivial hx
  obtain ⟨i₀,i₁,hi⟩ := exists_pair_ne ι
  let e : Fin 2 ↪ ι := Function.Embedding.embFinTwo hi
  have hex (j : Fin 2) : ∃ n : ℕ, ‖(2 : F)^n * x (e j)‖ ≤ 1 := by
    let b := 1 + ‖x (e j)‖
    have hb : 0 < b := by dsimp [b]; linarith [norm_nonneg (x (e j))]
    obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt 2 (inv_pos.mpr hb)
    exact ⟨n, clearBound hb (by dsimp [b]; linarith) hn⟩
  choose n hn using hex
  let value (i : ι) : Sq F := sqMk (x i) (fun j => if i = e j then ((2 : F)^n j)⁻¹ else 0)
  let eval : MvPolynomial ι ℚ →ₐ[ℚ] Sq F := MvPolynomial.aeval value
  have hcomp : projQ.comp eval = MvPolynomial.aeval x := by
    ext i
    simp only [AlgHom.comp_apply, eval, MvPolynomial.aeval_X]
    rfl
  let P := MvPolynomial ι ℚ
  let K := FractionRing P
  have hunit (p : nonZeroDivisors P) : IsUnit (eval p) := by
    apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
    apply isUnit_iff_ne_zero.mpr
    change (projQ.comp eval) p ≠ 0
    rw [hcomp]
    exact fun h => (mem_nonZeroDivisors_iff_ne_zero.mp p.prop) (hx.1 (h.trans (map_zero _).symm))
  let j : K →+* Sq F := IsLocalization.lift hunit
  let E := IntermediateField.adjoin ℚ (Set.range x)
  letI : Algebra ℚ K := OreLocalization.instAlgebra
  letI : Algebra ℚ E := E.algebra'
  let fieldAlg : K ≃ₐ[ℚ] E := hx.1.aevalEquivField
  let fieldEq : K ≃+* E := fieldAlg.toRingEquiv
  let τ : E →+* Sq F := j.comp fieldEq.symm.toRingHom
  have hproj : projQ.toRingHom.comp j = (IntermediateField.val E).toRingHom.comp fieldEq.toRingHom := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors P)
    apply RingHom.ext
    intro p
    change ((projQ.toRingHom) (j (algebraMap P K p))) = ((fieldEq (algebraMap P K p) : E) : F)
    rw [show j (algebraMap P K p) = eval p from IsLocalization.lift_eq hunit p]
    exact (AlgHom.congr_fun hcomp p).trans (hx.1.aevalEquivField_algebraMap_apply_coe p).symm
  have hval (y : E) : (τ y).fst = (y : F) := by
    change projQ (j (fieldEq.symm y)) = (y : F)
    have h := RingHom.congr_fun hproj (fieldEq.symm y)
    change projQ (j (fieldEq.symm y)) = ((fieldEq (fieldEq.symm y) : E) : F) at h
    rw [RingEquiv.apply_symm_apply] at h
    exact h
  letI : Algebra E (Sq F) := τ.toAlgebra
  let π : Sq F →ₐ[E] F :=
    { projQ.toRingHom with commutes' := fun y => hval y }
  have hπsurj : Function.Surjective π := fun a => ⟨sqMk a 0,rfl⟩
  have hπnil : IsNilpotent (RingHom.ker π.toRingHom) := by
    refine ⟨2, ?_⟩
    let I : Ideal (Sq F) := RingHom.ker projQ.toRingHom
    change I ^ (2 : ℕ) = ⊥
    refine (pow_two I).trans (le_antisymm (Ideal.mul_le.mpr ?_) bot_le)
    intro a ha b hb
    rw [Ideal.mem_bot]
    have ha' : a.fst = 0 := RingHom.mem_ker.mp ha
    have hb' : b.fst = 0 := RingHom.mem_ker.mp hb
    apply TrivSqZeroExt.ext
    · simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_zero, ha', zero_mul]
    · funext k
      rw [sq_snd_mul, ha', hb', zero_mul, zero_mul, add_zero, TrivSqZeroExt.snd_zero, Pi.zero_apply]
  haveI : Algebra.IsAlgebraic E F := hx.isAlgebraic_field
  haveI : Algebra.IsSeparable E F := inferInstance
  haveI : Algebra.FormallyEtale E F := Algebra.FormallyEtale.of_isSeparable E F
  let θ := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id E F) π hπsurj hπnil
  have hθalg : ∀ q : ℚ, θ (algebraMap ℚ F q) = algebraMap ℚ (Sq F) q := by
    intro q
    exact RingHom.map_rat_algebraMap θ.toRingHom q
  let θQ : F →ₐ[ℚ] Sq F := { θ.toRingHom with commutes' := hθalg }
  let y (j : Fin 2) : V := ⟨(2 : F)^n j * x (e j), hn j⟩
  refine ⟨⟨θQ, fun a => Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id E F) π hπsurj hπnil a,
    y, ?_⟩⟩
  intro i k
  let z : E := fieldEq (algebraMap P K (MvPolynomial.X (e i)))
  have hz : (z : F) = x (e i) := by
    exact (hx.1.aevalEquivField_algebraMap_apply_coe (MvPolynomial.X (e i))).trans
      (MvPolynomial.aeval_X _ _)
  have hz' : θQ (x (e i)) = value (e i) := by
    calc
      θQ (x (e i)) = τ z := by
        rw [← hz]
        exact θ.commutes z
      _ = eval (MvPolynomial.X (e i)) := by
        change j (fieldEq.symm (fieldEq _)) = _
        rw [RingEquiv.symm_apply_apply]
        exact IsLocalization.lift_eq hunit _
      _ = value (e i) := MvPolynomial.aeval_X _ _
  change (θQ ((2 : F)^n i * x (e i))).snd k = _
  rw [map_mul, hz', map_pow, show θQ (2 : F) = 2 from map_natCast θQ 2, sq_snd_mul,
    TrivSqZeroExt.fst_pow, sq_fst_two, sqMk_snd]
  have hzero : ((2 : Sq F)^n i).snd = 0 := by
    rw [show (2 : Sq F)^n i = ((2^n i : ℕ) : Sq F) from (Nat.cast_pow 2 (n i)).symm]
    exact TrivSqZeroExt.snd_natCast _
  rw [hzero, Pi.zero_apply, mul_zero, add_zero]
  by_cases h : i = k
  · subst k
    rw [if_pos rfl, if_pos rfl]
    exact mul_inv_cancel₀ (pow_ne_zero _ (by norm_num))
  · rw [if_neg (fun he => h (e.injective he)), if_neg h, mul_zero]

section Factor

open Polynomial
open scoped Polynomial PowerSeries

lemma split_poly_V (p : V[X]) (hp : p.Monic) : ∃ f g : V[X],
    f.Monic ∧ g.Monic ∧ p = f * g ∧
      f.map (IsLocalRing.residue V) = X ^ f.natDegree ∧ IsUnit (g.coeff 0) := by
  have hne : (p : V⟦X⟧).map (IsLocalRing.residue V) ≠ 0 := by
    rw [← polynomial_map_coe]
    exact_mod_cast (hp.map (IsLocalRing.residue V)).ne_zero
  obtain ⟨f,g,h⟩ := PowerSeries.exists_isWeierstrassFactorization hne
  let H := h.isDistinguishedAt.algEquivQuotient
  have hdiv : f ∣ p := by
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply H.injective
    rw [map_zero]
    change Ideal.Quotient.mk _ (p : V⟦X⟧) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.mem_span_singleton.mpr ⟨g,h.eq_mul⟩
  obtain ⟨q,hq⟩ := hdiv
  have hfg : (f : V⟦X⟧) * g = (f : V⟦X⟧) * (q : V⟦X⟧) := by
    rw [← h.eq_mul, hq, Polynomial.coe_mul]
  have hfn : (f : V⟦X⟧) ≠ 0 := by exact_mod_cast h.isDistinguishedAt.monic.ne_zero
  have hqg := mul_left_cancel₀ hfn hfg
  refine ⟨f,q,h.isDistinguishedAt.monic, h.isDistinguishedAt.monic.of_mul_monic_left (hq ▸ hp), hq, ?_, ?_⟩
  · exact h.isDistinguishedAt.map_eq_X_pow
  · rw [← Polynomial.constantCoeff_coe, ← hqg]
    exact PowerSeries.isUnit_iff_constantCoeff.mp h.isUnit

lemma coprime_of_mod {S T : Type*} [CommRing S] [CommRing T] [Nontrivial T]
    (r : S →+* T) (hunit : ∀ a, IsUnit (r a) → IsUnit a)
    {f g : S[X]} (hf : f.Monic) (hg : g.Monic) (h : IsCoprime (f.map r) (g.map r)) :
    IsCoprime f g := by
  apply (isUnit_resultant_iff_isCoprime hf).mp
  apply hunit
  rw [← hf.natDegree_map r, ← hg.natDegree_map r, ← resultant_map_map]
  exact (isUnit_resultant_iff_isCoprime (hf.map r)).mpr h

lemma split_poly_coprime {S k : Type*} [CommRing S] [Field k] (r : S →+* k)
    (hunit : ∀ a, IsUnit (r a) → IsUnit a) {f g : S[X]} (hf : f.Monic) (hg : g.Monic)
    (hfm : f.map r = X ^ f.natDegree) (hgc : IsUnit (g.coeff 0)) : IsCoprime f g := by
  apply coprime_of_mod r hunit hf hg
  rw [hfm]
  apply IsCoprime.pow_left
  apply irreducible_X.coprime_iff_not_dvd.mpr
  rw [X_dvd_iff, coeff_map]
  exact (hgc.map r).ne_zero

lemma padic_unit_of_residue (a : V) (h : IsUnit (IsLocalRing.residue V a)) : IsUnit a := by
  by_contra ha
  exact h.ne_zero ((IsLocalRing.residue_eq_zero_iff a).mpr ha)

end Factor

section LiftFactor

open Polynomial
open scoped Polynomial

def polyOfAdd {S T : Type*} [Semiring S] [Semiring T] (f : S →+ T) (p : S[X]) : T[X] :=
  ⟨AddMonoidAlgebra.ofCoeff (Finsupp.mapRange f f.map_zero p.toFinsupp.coeff)⟩

@[simp] lemma polyOfAdd_coeff {S T : Type*} [Semiring S] [Semiring T]
    (f : S →+ T) (p : S[X]) (i : ℕ) : (polyOfAdd f p).coeff i = f (p.coeff i) := by
  rw [polyOfAdd, coeff_ofFinsupp, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.mapRange_apply, coeff]

def delta (i : Fin 2) : V →+ F where
  toFun x := (D.lift (x : F)).snd i
  map_zero' := by rw [PadicInt.coe_zero, map_zero, TrivSqZeroExt.snd_zero, Pi.zero_apply]
  map_add' x y := by rw [PadicInt.coe_add, map_add, TrivSqZeroExt.snd_add, Pi.add_apply]

def coord (i : Fin 2) : R D →+ V where
  toFun r := r.val.snd i
  map_zero' := by rfl
  map_add' a b := by rfl

lemma delta_mul (i : Fin 2) (a b : V) :
    delta D i (a*b) = intoF a * delta D i b + intoF b * delta D i a := by
  change (D.lift ((a*b : V) : F)).snd i = _
  rw [PadicInt.coe_mul, map_mul, sq_snd_mul, D.fst_lift, D.fst_lift]
  rfl

lemma delta_one (i : Fin 2) : delta D i 1 = 0 := by
  change (D.lift ((1 : V) : F)).snd i = 0
  rw [PadicInt.coe_one, map_one, TrivSqZeroExt.snd_one, Pi.zero_apply]

lemma deltaPoly_mul (i : Fin 2) (f g : V[X]) :
    polyOfAdd (delta D i) (f*g) = f.map intoF * polyOfAdd (delta D i) g +
      g.map intoF * polyOfAdd (delta D i) f := by
  ext n
  simp only [polyOfAdd_coeff, coeff_add, coeff_mul, coeff_map, map_sum, delta_mul,
    Finset.sum_add_distrib]
  congr 1
  exact Finset.Nat.sum_antidiagonal_swap (n := n)
    (f := fun x => intoF (g.coeff x.1) * delta D i (f.coeff x.2))

lemma deltaPoly_degree (i : Fin 2) {f : V[X]} (hf : f.Monic) :
    (polyOfAdd (delta D i) f).degree < (f.map intoF).degree := by
  rw [degree_eq_natDegree (hf.map intoF).ne_zero, hf.natDegree_map, degree_lt_iff_coeff_zero]
  intro n hn
  rw [polyOfAdd_coeff]
  rcases eq_or_lt_of_le hn with rfl | hlt
  · rw [hf.coeff_natDegree, delta_one]
  · rw [coeff_eq_zero_of_natDegree_lt hlt, map_zero]

lemma delta_first (p : V[X]) {q : (R D)[X]} (hp : q.map (first D) = p) (i : Fin 2) :
    polyOfAdd (delta D i) p = (polyOfAdd (coord D i) q).map intoF := by
  rw [← hp]
  ext n
  simp only [polyOfAdd_coeff, coeff_map]
  exact congrArg (fun s : Sq F => s.snd i) ((D.lift_fst _).mp (q.coeff n).prop)

lemma delta_rem {f g : V[X]} (hf : f.Monic) (hcop : IsCoprime f g) (i : Fin 2) :
    ∃ b : V[X], ∀ h : V[X], (polyOfAdd (delta D i) (f*g) = h.map intoF) →
      polyOfAdd (delta D i) f = ((b*h) %ₘ f).map intoF := by
  obtain ⟨a,b,hab⟩ := hcop
  refine ⟨b, fun h he => ?_⟩
  let F₁ := f.map intoF
  let G₁ := g.map intoF
  let A₁ := a.map intoF
  let B₁ := b.map intoF
  let df := polyOfAdd (delta D i) f
  let dg := polyOfAdd (delta D i) g
  have hcop' : A₁ * F₁ + B₁ * G₁ = 1 := by
    simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one] using
      congrArg (Polynomial.map intoF) hab
  have he' : h.map intoF = F₁ * dg + G₁ * df := he.symm.trans (deltaPoly_mul D i f g)
  have hdiv : F₁ ∣ B₁ * h.map intoF - df := by
    refine ⟨B₁ * dg - A₁ * df, ?_⟩
    linear_combination B₁ * he' + df * hcop'
  rw [map_modByMonic intoF hf, Polynomial.map_mul]
  change df = (B₁ * h.map intoF) %ₘ F₁
  rw [modByMonic_eq_of_dvd_sub (hf.map intoF) hdiv]
  exact ((modByMonic_eq_self_iff (hf.map intoF)).mpr (deltaPoly_degree D i hf)).symm

lemma lift_monic_factor {f g : V[X]} (hf : f.Monic) (hcop : IsCoprime f g)
    {p : (R D)[X]} (hp : p.map (first D) = f*g) :
    ∃ f₀ : (R D)[X], f₀.map (first D) = f ∧ f₀.Monic := by
  classical
  have hfints (i : Fin 2) : ∃ a : V[X], polyOfAdd (delta D i) f = a.map intoF := by
    obtain ⟨b,hb⟩ := delta_rem D hf hcop i
    exact ⟨_, hb _ (delta_first D _ hp i)⟩
  choose a ha using hfints
  have hmem (n : ℕ) : sqMk (f.coeff n) (fun i => (a i).coeff n) ∈ D.ring := by
    apply (D.lift_fst _).mpr
    apply TrivSqZeroExt.ext
    · exact D.fst_lift _
    · funext i
      have h := congrArg (fun p : F[X] => p.coeff n) (ha i)
      change delta D i (f.coeff n) = intoF ((a i).coeff n)
      simpa only [polyOfAdd_coeff, coeff_map] using h
  let f₀ := ∑ n ∈ f.support, monomial n (⟨sqMk (f.coeff n) (fun i => (a i).coeff n),hmem n⟩ : R D)
  have he : f₀.map (first D) = f := by
    rw [Polynomial.map_sum]
    simp only [Polynomial.map_monomial]
    change (∑ n ∈ f.support, monomial n (f.coeff n)) = f
    exact f.sum_monomial_eq
  have hinj := first_injective D
  refine ⟨f₀, he, ?_⟩
  apply hinj
  rw [← leadingCoeff_map_of_injective hinj, he, hf.leadingCoeff, map_one]

lemma split_poly_R (p : (R D)[X]) (hp : p.Monic) : ∃ f g : (R D)[X],
    f.Monic ∧ g.Monic ∧ IsCoprime f g ∧ p = f * g ∧
      f.map (residues D) = X ^ f.natDegree ∧ IsUnit (g.coeff 0) := by
  let q := p.map (first D)
  obtain ⟨f,g,hf,hg,hq,hfm,hgc⟩ := split_poly_V q (hp.map _)
  have hcop := split_poly_coprime (IsLocalRing.residue V) padic_unit_of_residue hf hg hfm hgc
  obtain ⟨f₀,hff,hfm₀⟩ := lift_monic_factor D hf hcop hq
  obtain ⟨g₀,hgg,hgm₀⟩ := lift_monic_factor D hg hcop.symm (hq.trans (mul_comm _ _))
  have hq₀ : p = f₀ * g₀ := Polynomial.map_injective _ (first_injective D) (by
    rw [Polynomial.map_mul, hff, hgg]; exact hq)
  let k : V →+* ZMod 2 := PadicInt.toZModPow (p := 2) 1
  have hker : IsLocalRing.maximalIdeal V ≤ RingHom.ker k := by
    rw [PadicInt.ker_toZModPow, pow_one, PadicInt.maximalIdeal_eq_span_p]
  let κ : IsLocalRing.ResidueField V →+* ZMod 2 := Ideal.Quotient.lift _ k hker
  have hcomp : κ.comp (IsLocalRing.residue V) = k := rfl
  have hfm' : f₀.map (residues D) = X ^ f₀.natDegree := by
    change f₀.map (k.comp (first D)) = _
    rw [← Polynomial.map_map]
    change (f₀.map (first D)).map k = _
    rw [hff]
    rw [← hcomp, ← Polynomial.map_map, hfm, Polynomial.map_pow, Polynomial.map_X,
      ← hff, hfm₀.natDegree_map]
  have hgc' : IsUnit (g₀.coeff 0) := by
    apply (residue_ne_zero_iff D _).mp
    change k (first D (g₀.coeff 0)) ≠ 0
    rw [← coeff_map, hgg]
    exact (hgc.map k).ne_zero
  refine ⟨f₀,g₀,hfm₀,hgm₀,?_,hq₀,hfm',hgc'⟩
  apply split_poly_coprime (residues D) (fun a h => (residue_ne_zero_iff D a).mp h.ne_zero)
    hfm₀ hgm₀ hfm' hgc'

end LiftFactor

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

section Socle

variable {S : Type*} [CommRing S] [IsLocalRing S]

abbrev K (S : Type*) [CommRing S] [IsLocalRing S] := OMA.S_mo_434858.residueFieldModule S

abbrev unitClass (S : Type*) [CommRing S] [IsLocalRing S] : K S :=
  (1 : IsLocalRing.ResidueField S)

def socleSub (M : ModuleCat S) : Submodule S M where
  carrier := { x | ∀ a ∈ IsLocalRing.maximalIdeal S, a • x = 0 }
  zero_mem' := by simp
  add_mem' ha hb a ha' := by rw [smul_add, ha a ha', hb a ha', add_zero]
  smul_mem' b x hx a ha := by rw [smul_comm a b, hx a ha, smul_zero]

lemma homOne_mem_socle (M : ModuleCat S) (f : K S ⟶ M) : f (unitClass S) ∈ socleSub M := by
  intro a ha
  change a • f.hom (unitClass S) = 0
  rw [← map_smul f.hom]
  have haz : a • unitClass S = 0 := by
    change IsLocalRing.residue S a * 1 = 0
    rw [mul_one, (IsLocalRing.residue_eq_zero_iff a).mpr ha]
  rw [haz, map_zero]

def socleHom (M : ModuleCat S) (x : socleSub M) : K S ⟶ M :=
  ModuleCat.ofHom ((IsLocalRing.maximalIdeal S).liftQ
    (LinearMap.toSpanSingleton S M x.val) (by intro a ha; exact x.prop a ha))

@[simp] lemma socleHom_apply_one (M : ModuleCat S) (x : socleSub M) : socleHom M x (unitClass S) = x.val := by
  change (IsLocalRing.maximalIdeal S).liftQ (LinearMap.toSpanSingleton S M x.val) _
    (Submodule.Quotient.mk 1) = x.val
  exact one_smul _ _

lemma hom_zero_of_socle (M : ModuleCat S) (h : Subsingleton (socleSub M)) : Subsingleton (K S ⟶ M) := by
  refine ⟨fun f g => ?_⟩
  have he : f (unitClass S) = g (unitClass S) := congrArg Subtype.val
    (h.allEq ⟨f (unitClass S), homOne_mem_socle M f⟩ ⟨g (unitClass S), homOne_mem_socle M g⟩)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
  have ha : IsLocalRing.residue S a = a • (1 : IsLocalRing.ResidueField S) := by
    change IsLocalRing.residue S a = IsLocalRing.residue S a * 1
    rw [mul_one]
  rw [ha]
  change f.hom (a • unitClass S) = g.hom (a • unitClass S)
  rw [map_smul, map_smul]
  exact congrArg (a • ·) he

lemma socle_zero_of_ext0 [HasExt (ModuleCat S)] (M : ModuleCat S)
    (h : Subsingleton (Ext (K S) M 0)) : Subsingleton (socleSub M) := by
  haveI : Subsingleton (K S ⟶ M) := Ext.addEquiv₀.symm.injective.subsingleton
  exact (show Function.Injective (socleHom M) from fun x y hxy => by
    apply Subtype.ext
    have he := congrArg (fun f : K S ⟶ M => f (unitClass S)) hxy
    simpa only [socleHom_apply_one] using he).subsingleton

lemma ext0_zero_of_socle [HasExt (ModuleCat S)] (M : ModuleCat S)
    (h : Subsingleton (socleSub M)) : Subsingleton (Ext (K S) M 0) := by
  haveI := hom_zero_of_socle M h
  exact Ext.addEquiv₀.injective.subsingleton

variable (S)

abbrev smulMap (M : ModuleCat S) (a : S) : M →ₗ[S] M := a • LinearMap.id

abbrev truncated (M : ModuleCat S) (a : S) := ModuleCat.of S (M ⧸ LinearMap.range (smulMap S M a))

abbrev multSeq (M : ModuleCat S) (a : S) : ShortComplex (ModuleCat S) :=
  ModuleCat.shortComplexOfCompEqZero (smulMap S M a) (LinearMap.range (smulMap S M a)).mkQ
    (LinearMap.exact_map_mkQ_range _).linearMap_comp_eq_zero

lemma multSeq_exact (M : ModuleCat S) (a : S) (ha : Function.Injective (smulMap S M a)) :
    (multSeq S M a).ShortExact :=
  ModuleCat.shortComplex_shortExact _ (LinearMap.exact_map_mkQ_range _) ha (Submodule.mkQ_surjective _)

lemma injective_into_ext1 [HasExt (ModuleCat S)] (M : ModuleCat S) (a : S)
    (ha : Function.Injective (smulMap S M a)) (h : Subsingleton (Ext (K S) M 0)) :
    ∃ f : socleSub (truncated S M a) → Ext (K S) M 1, Function.Injective f := by
  let hseq := multSeq_exact S M a ha
  let δ := hseq.extClass.postcomp (K S) (by rfl : 0 + 1 = 1)
  have hd : Function.Injective δ := by
    rw [← AddMonoidHom.ker_eq_bot_iff, AddSubgroup.eq_bot_iff_forall]
    intro x hx
    obtain ⟨y,hy⟩ := Ext.covariant_sequence_exact₃ (K S) hseq x (by rfl) hx
    have h0 : y = 0 := h.allEq _ _
    rw [h0, Ext.zero_comp] at hy
    exact hy.symm
  refine ⟨fun x => δ (Ext.mk₀ (socleHom _ x)), hd.comp (Ext.addEquiv₀.symm.injective.comp ?_)⟩
  intro x y he
  apply Subtype.ext
  exact (socleHom_apply_one _ x).symm.trans
    ((congrArg (fun f : K S ⟶ truncated S M a => f (unitClass S)) he).trans
      (socleHom_apply_one _ y))

end Socle


open Polynomial
open scoped Polynomial

universe u

abbrev cutR (l n : ℕ) (h : l ≤ n) : modRing n →+* modRing l :=
  sqMap (ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2^l)))

lemma cutR_reduce (l n : ℕ) (h : l ≤ n) (a : R D) :
    cutR l n h (reduce D n a) = reduce D l a := by
  apply TrivSqZeroExt.ext
  · exact RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow l n h) a.val.fst
  · funext i
    exact RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow l n h) (a.val.snd i)

structure Data where
  Carrier : Type u
  [ring : CommRing Carrier]
  [localRing : IsLocalRing Carrier]
  [noetherian : IsNoetherianRing Carrier]
  [domain : IsDomain Carrier]
  reduce : (n : ℕ) → Carrier →+* modRing n
  reduce_surj : ∀ n, Function.Surjective (reduce n)
  reduce_ker : ∀ n, RingHom.ker (reduce n) = Ideal.span {(2 : Carrier)^n}
  cutR_reduce : ∀ l n (h : l ≤ n) a, cutR l n h (reduce n a) = reduce l a
  maximal_eq : IsLocalRing.maximalIdeal Carrier = RingHom.ker
    ((TrivSqZeroExt.fstHom (ZMod 2) (ZMod 2) _).toRingHom.comp (reduce 1))
  two_nonzero : (2 : Carrier) ≠ 0
  max_pow_two_le : IsLocalRing.maximalIdeal Carrier ^ 2 ≤ Ideal.span {(2 : Carrier)}
  dvd_two_pow : ∀ {a : Carrier}, a ≠ 0 → ∃ n : ℕ, a ∣ (2 : Carrier)^n
  krull_dim : ringKrullDim Carrier = 1
  generator : (n : ℕ) → Fin 2 → Carrier
  reduce_generator : ∀ n i, reduce n (generator n i) = TrivSqZeroExt.inr (fun j => if i=j then 1 else 0)
  split_poly_R : ∀ (p : Carrier[X]), p.Monic → ∃ f g : Carrier[X],
    f.Monic ∧ g.Monic ∧ IsCoprime f g ∧ p = f * g ∧
    f.map ((TrivSqZeroExt.fstHom (ZMod 2) (ZMod 2) _).toRingHom.comp (reduce 1)) =
      Polynomial.X ^ f.natDegree ∧ IsUnit (g.coeff 0)

def dataOfEquiv {S : Type u} [CommRing S] (e : S ≃+* R D) : Data.{u} := by
  letI : IsLocalRing S := e.symm.isLocalRing
  letI : IsNoetherianRing S := isNoetherianRing_of_ringEquiv _ e.symm
  letI : IsDomain S := e.injective.isDomain e
  let reduceS (n : ℕ) := (reduce D n).comp e.toRingHom
  have hmax : IsLocalRing.maximalIdeal S = RingHom.ker ((residues D).comp e.toRingHom) := by
    exact (IsLocalRing.ker_eq_maximalIdeal ((residues D).comp e.toRingHom)
      ((residue_surjective D).comp e.surjective)).symm
  have hker (n : ℕ) : RingHom.ker (reduceS n) = Ideal.span {(2 : S)^n} := by
    rw [← RingHom.comap_ker, reduce_ker]
    ext x
    rw [Ideal.mem_comap, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    change (2 : R D)^n ∣ e x ↔ (2 : S)^n ∣ x
    rw [← show e ((2 : S)^n) = (2 : R D)^n by rw [map_pow, show e 2 = 2 from map_natCast e 2]]
    exact (map_dvd_iff e)
  refine {
    Carrier := S
    reduce := reduceS
    reduce_surj := fun n => (reduce_surj D n).comp e.surjective
    reduce_ker := hker
    cutR_reduce := fun l n h a => cutR_reduce D l n h (e a)
    maximal_eq := hmax
    two_nonzero := ?_
    max_pow_two_le := ?_
    dvd_two_pow := ?_
    krull_dim := ?_
    generator := fun n i => e.symm (generator D n i)
    reduce_generator := ?_
    split_poly_R := ?_ }
  · intro hz
    have h := congrArg e hz
    rw [map_zero, show e 2 = 2 from map_natCast e 2] at h
    exact two_nonzero D h
  · rw [pow_two, ← pow_one (2 : S), ← hker]
    apply Ideal.mul_le.mpr
    intro a ha b hb
    rw [RingHom.mem_ker]
    have ha' : e a ∈ IsLocalRing.maximalIdeal (R D) := by
      rwa [hmax, RingHom.mem_ker, RingHom.comp_apply, ← RingHom.mem_ker, ← maximal_eq] at ha
    have hb' : e b ∈ IsLocalRing.maximalIdeal (R D) := by
      rwa [hmax, RingHom.mem_ker, RingHom.comp_apply, ← RingHom.mem_ker, ← maximal_eq] at hb
    have hc := max_pow_two_le D (by rw [pow_two]; exact Ideal.mul_mem_mul ha' hb')
    rw [← pow_one (2 : R D), ← reduce_ker, RingHom.mem_ker] at hc
    change reduce D 1 (e (a*b)) = 0
    rwa [map_mul]
  · intro a ha
    have ha' : e a ≠ 0 := fun hz => ha (e.injective (hz.trans (map_zero e).symm))
    obtain ⟨n,hn⟩ := dvd_two_pow D ha'
    refine ⟨n,(map_dvd_iff e).mp ?_⟩
    rw [map_pow, show e 2 = 2 from map_natCast e 2]
    exact hn
  · rw [e.ringKrullDim, krull_dim D]
  · intro n i
    change reduce D n (e (e.symm (generator D n i))) = _
    rw [e.apply_symm_apply, reduce_generator]
  · intro p hp
    obtain ⟨f,g,hf,hg,hc,hp',hfm,hg0⟩ := split_poly_R D (p.map e.toRingHom) (hp.map _)
    let f' := f.map e.symm.toRingHom
    let g' := g.map e.symm.toRingHom
    have hf' : f'.Monic := hf.map _
    have hg' : g'.Monic := hg.map _
    have hsym : e.toRingHom.comp e.symm.toRingHom = RingHom.id _ :=
      RingHom.ext (fun x => e.apply_symm_apply x)
    have hsym' : e.symm.toRingHom.comp e.toRingHom = RingHom.id _ :=
      RingHom.ext (fun x => e.symm_apply_apply x)
    have heq : p = f'*g' := by
      have h := congrArg (Polynomial.map e.symm.toRingHom) hp'
      rw [Polynomial.map_mul, Polynomial.map_map, hsym', Polynomial.map_id] at h
      exact h
    refine ⟨f',g',hf',hg',hc.map (Polynomial.mapRingHom e.symm.toRingHom),heq, ?_,?_⟩
    · change f'.map ((residues D).comp e.toRingHom) = _
      rw [← Polynomial.map_map, show f'.map e.toRingHom = f by
        change (f.map e.symm.toRingHom).map e.toRingHom = f
        rw [Polynomial.map_map, hsym, Polynomial.map_id], hfm, hf.natDegree_map]
    · rw [Polynomial.coeff_map]
      exact hg0.map e.symm.toRingHom

namespace Lifted

abbrev R (D : Data.{u}) := D.Carrier
instance (D : Data.{u}) : CommRing (R D) := D.ring
instance (D : Data.{u}) : IsLocalRing (R D) := D.localRing
instance (D : Data.{u}) : IsNoetherianRing (R D) := D.noetherian
instance (D : Data.{u}) : IsDomain (R D) := D.domain

variable (D : Data.{u})

abbrev reduce := D.reduce
abbrev reduce_surj := D.reduce_surj
abbrev reduce_ker := D.reduce_ker
abbrev cutR_reduce := D.cutR_reduce
abbrev maximal_eq := D.maximal_eq
abbrev two_nonzero := D.two_nonzero
abbrev max_pow_two_le := D.max_pow_two_le
abbrev dvd_two_pow {a : R D} := @Data.dvd_two_pow D a
abbrev krull_dim := D.krull_dim
abbrev generator := D.generator
abbrev reduce_generator := D.reduce_generator
abbrev split_poly_R := D.split_poly_R

abbrev residues : R D →+* ZMod 2 :=
  (TrivSqZeroExt.fstHom (ZMod 2) (ZMod 2) _).toRingHom.comp (reduce D 1)

lemma residue_ne_zero_iff (r : R D) : residues D r ≠ 0 ↔ IsUnit r := by
  have h : residues D r = 0 ↔ ¬ IsUnit r := by
    rw [← RingHom.mem_ker, ← maximal_eq]
    rfl
  exact h.not.trans not_not

lemma residue_surjective : Function.Surjective (residues D) := by
  intro b
  exact ⟨b.val, (map_natCast (residues D) b.val).trans (ZMod.natCast_zmod_val _)⟩

lemma two_mem_max : (2 : R D) ∈ IsLocalRing.maximalIdeal (R D) := by
  rw [maximal_eq, RingHom.mem_ker]
  exact (map_natCast (residues D) 2).trans (ZMod.natCast_self 2)

lemma quotient_one_mem (a : R D) :
    (Submodule.Quotient.mk a : truncated (R D) (ModuleCat.of (R D) (R D)) 2) = 0 ↔
      reduce D 1 a = 0 := by
  rw [← RingHom.mem_ker, reduce_ker, pow_one]
  rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton, LinearMap.mem_range]
  exact ⟨fun ⟨b, h⟩ => ⟨b,h.symm⟩, fun ⟨b,h⟩ => ⟨b,h.symm⟩⟩

lemma gen_mul_zero_of_max (a : R D) (ha : a ∈ IsLocalRing.maximalIdeal (R D)) (i : Fin 2) :
    reduce D 1 (a * generator D 1 i) = 0 := by
  rw [maximal_eq] at ha
  have ha' : (reduce D 1 a).fst = 0 := RingHom.mem_ker.mp ha
  rw [map_mul, reduce_generator]
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_mul, ha', zero_mul, TrivSqZeroExt.fst_zero]
  · funext j
    rw [sq_snd_mul, TrivSqZeroExt.fst_inr, ha', zero_mul, zero_mul, add_zero,
      TrivSqZeroExt.snd_zero, Pi.zero_apply]

lemma quotient_one_gen_ne_zero (i : Fin 2) :
    (Submodule.Quotient.mk (generator D 1 i) : truncated (R D) (ModuleCat.of (R D) (R D)) 2) ≠ 0 := by
  intro hz
  have hm := congrArg (fun b : modRing 1 => b.snd i) ((quotient_one_mem D _).mp hz)
  rw [reduce_generator, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_zero, Pi.zero_apply, if_pos rfl] at hm
  exact (one_ne_zero : (1 : ZMod 2) ≠ 0) hm

lemma ext0_zero_ring [HasExt (ModuleCat (R D))] :
    Subsingleton (Ext (K (R D)) (ModuleCat.of (R D) (R D)) 0) := by
  apply ext0_zero_of_socle
  refine ⟨fun x y => ?_⟩
  have hz (z : socleSub (ModuleCat.of (R D) (R D))) : z.val = 0 := by
    have he := z.prop _ (two_mem_max D)
    change (2 : R D) * z.val = 0 at he
    exact (mul_eq_zero.mp he).resolve_left (two_nonzero D)
  exact Subtype.ext ((hz x).trans (hz y).symm)

lemma ext1_nonzero_ring [HasExt (ModuleCat (R D))] :
    ¬ Subsingleton (Ext (K (R D)) (ModuleCat.of (R D) (R D)) 1) := by
  let M := ModuleCat.of (R D) (R D)
  let Q := truncated (R D) M 2
  have hr : Function.Injective (smulMap (R D) M 2) := fun a b h =>
    mul_left_cancel₀ (two_nonzero D) h
  obtain ⟨f,hf⟩ := injective_into_ext1 (R D) M 2 hr (ext0_zero_ring D)
  let x : socleSub Q := ⟨Submodule.Quotient.mk (generator D 1 0), fun a ha =>
    (quotient_one_mem D _).mpr (gen_mul_zero_of_max D a ha 0)⟩
  intro hs
  exact quotient_one_gen_ne_zero D 0 (congrArg Subtype.val (hf (hs.allEq (f x) (f 0))))

lemma cm [HasExt (ModuleCat (R D))] : OMA.S_mo_434858.IsCohenMacaulayLocalRing (R D) := by
  refine ⟨1, krull_dim D, ?_⟩
  unfold OMA.S_mo_434858.extDepth
  refine le_antisymm ?_ ?_
  · apply sInf_le
    exact ⟨1,rfl,ext1_nonzero_ring D⟩
  · apply le_sInf
    rintro _ ⟨n,rfl,hn⟩
    have hn0 : n ≠ 0 := fun he => hn (he ▸ ext0_zero_ring D)
    exact WithTop.coe_le_coe.mpr (Nat.one_le_iff_ne_zero.mpr hn0)


section Obstruction

variable {D : Data.{u}} (M : ModuleCat.{u} (R D))

abbrev Q (n : ℕ) := truncated (R D) M ((2 : R D)^n)
abbrev qmk (n : ℕ) : M →ₗ[R D] Q M n := (LinearMap.range (smulMap (R D) M ((2 : R D)^n))).mkQ

lemma qmk_zero_iff (n : ℕ) (x : M) : qmk M n x = 0 ↔ ∃ y : M, (2 : R D)^n • y = x := by
  rw [qmk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  rfl

lemma qmk_smul_pow_zero (n : ℕ) (x : M) : qmk M n ((2 : R D)^n • x) = 0 :=
  (qmk_zero_iff M n _).mpr ⟨x,rfl⟩

lemma q_pow_smul_zero (n : ℕ) (x : Q M n) : (2 : R D)^n • x = 0 := by
  obtain ⟨y,rfl⟩ := Submodule.mkQ_surjective _ x
  rw [← map_smul]
  exact qmk_smul_pow_zero M n y

lemma same_smul_of_reduce_eq (n : ℕ) {a b : R D} (h : reduce D n a = reduce D n b)
    (x : Q M n) : a • x = b • x := by
  have hmem : a-b ∈ Ideal.span {((2 : R D)^n)} := by
    rw [← reduce_ker, RingHom.mem_ker, map_sub, h, sub_self]
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp hmem
  have hz : (a-b) • x = 0 := by
    rw [hc, mul_comm, mul_smul, q_pow_smul_zero M n x, smul_zero]
  rw [sub_smul, sub_eq_zero] at hz
  exact hz

def cut (l n : ℕ) (h : l ≤ n) : Q M n →ₗ[R D] Q M l :=
  Submodule.mapQ _ _ LinearMap.id (by
    rintro x ⟨y,hy⟩
    refine ⟨(2 : R D)^(n-l) • y, ?_⟩
    change (2 : R D)^l • ((2 : R D)^(n-l) • y) = x
    rw [smul_smul, ← pow_add, Nat.add_sub_of_le h]
    exact hy)

@[simp] lemma cut_mk (l n : ℕ) (h : l ≤ n) (x : M) : cut M l n h (qmk M n x) = qmk M l x := rfl

def bottomLayer (n : ℕ) : Q M 1 →ₗ[R D] Q M (n+1) :=
  Submodule.liftQ _ ((qmk M (n+1)).comp (smulMap (R D) M ((2 : R D)^n))) (by
    rintro x ⟨y,hy⟩
    change (2 : R D)^1 • y = x at hy
    rw [← hy]
    change qmk M (n+1) ((2 : R D)^n • ((2 : R D)^1 • y)) = 0
    rw [smul_smul, ← pow_add]
    exact qmk_smul_pow_zero M _ _)

@[simp] lemma bottomLayer_mk (n : ℕ) (x : M) :
    bottomLayer M n (qmk M 1 x) = qmk M (n+1) ((2 : R D)^n • x) := rfl

lemma smul_inj_pow (hreg : Function.Injective (smulMap (R D) M 2)) (n : ℕ) :
    Function.Injective (smulMap (R D) M ((2 : R D)^n)) := by
  induction n with
  | zero => simpa [smulMap] using (Function.injective_id : Function.Injective (id : M → M))
  | succ n h =>
    intro x y hxy
    apply hreg
    apply h
    change (2 : R D)^n • ((2 : R D) • x) = (2 : R D)^n • ((2 : R D) • y)
    change (2 : R D)^(n+1) • x = (2 : R D)^(n+1) • y at hxy
    simpa only [smul_smul, ← pow_succ] using hxy

lemma bottomLayer_injective (hreg : Function.Injective (smulMap (R D) M 2)) (n : ℕ) :
    Function.Injective (bottomLayer M n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨y,rfl⟩ := Submodule.mkQ_surjective _ x
  rw [bottomLayer_mk, qmk_zero_iff] at hx
  obtain ⟨z,hz⟩ := hx
  rw [pow_succ, mul_smul] at hz
  apply (qmk_zero_iff M 1 y).mpr
  refine ⟨z, ?_⟩
  rw [pow_one]
  exact smul_inj_pow M hreg n hz

lemma lift_nil (l n : ℕ) (h : l ≤ n) (a : R D) (ha : (reduce D l a).fst = 0) :
    ∃ b : R D, (reduce D n b).fst = 0 ∧ reduce D l b = reduce D l a := by
  obtain ⟨b,hb⟩ := reduce_surj D n
    (TrivSqZeroExt.inr (fun i => (((reduce D l a).snd i).val : ZMod (2^n))))
  refine ⟨b, by rw [hb,TrivSqZeroExt.fst_inr], ?_⟩
  rw [← cutR_reduce D l n h b, hb]
  apply TrivSqZeroExt.ext
  · rw [sqMap_fst, TrivSqZeroExt.fst_inr, map_zero, ha]
  · funext i
    rw [sqMap_snd, TrivSqZeroExt.snd_inr, map_natCast, ZMod.natCast_zmod_val]

def nilKilled (n : ℕ) : Submodule (R D) (Q M n) where
  carrier := {x | ∀ a : R D, (reduce D n a).fst = 0 → a • x = 0}
  zero_mem' := by simp
  add_mem' hx hy a ha := by rw [smul_add,hx a ha,hy a ha,add_zero]
  smul_mem' b x hx a ha := by rw [smul_comm a b,hx a ha,smul_zero]

def nilOneToSocle : nilKilled M 1 → socleSub (Q M 1) := fun x =>
  ⟨x.val, fun a ha => x.prop a (by
    rw [maximal_eq] at ha
    exact RingHom.mem_ker.mp ha)⟩

def cutNil (n : ℕ) : nilKilled M (n+1) →ₗ[R D] nilKilled M n :=
  ((cut M n (n+1) (Nat.le_succ n)).comp (nilKilled M (n+1)).subtype).codRestrict _ (by
    intro x a ha
    obtain ⟨b,hb,hab⟩ := lift_nil n (n+1) (Nat.le_succ n) a ha
    change a • cut M n (n+1) (Nat.le_succ n) x.val = 0
    rw [← same_smul_of_reduce_eq M n hab, ← map_smul, x.prop b hb, map_zero])

lemma lift_bottom (n : ℕ) (x : (cutNil M n).ker) :
    ∃ y : Q M 1, bottomLayer M n y = x.val.val := by
  have hx : cut M n (n+1) (Nat.le_succ n) x.val.val = 0 := congrArg Subtype.val x.prop
  obtain ⟨z,hz⟩ := Submodule.mkQ_surjective _ x.val.val
  rw [← hz, cut_mk, qmk_zero_iff] at hx
  obtain ⟨w,hw⟩ := hx
  exact ⟨qmk M 1 w, (bottomLayer_mk _ _ _).trans (congrArg (qmk M (n+1)) hw) |>.trans hz⟩

lemma lift_bottom_nil (n : ℕ) (hreg : Function.Injective (smulMap (R D) M 2))
    (x : (cutNil M n).ker) (y : Q M 1) (hy : bottomLayer M n y = x.val.val) :
    y ∈ nilKilled M 1 := by
  intro a ha
  obtain ⟨b,hb,hab⟩ := lift_nil 1 (n+1) (by omega) a ha
  rw [← same_smul_of_reduce_eq M 1 hab]
  apply bottomLayer_injective M hreg n
  rw [map_smul, hy, x.val.prop b hb, map_zero]

lemma ker_cut_inject (n : ℕ) (hreg : Function.Injective (smulMap (R D) M 2)) :
    ∃ f : (cutNil M n).ker → nilKilled M 1, Function.Injective f := by
  choose y hy using lift_bottom M n
  refine ⟨fun x => ⟨y x,lift_bottom_nil M n hreg x _ (hy x)⟩, ?_⟩
  intro a b hab
  apply Subtype.ext
  apply Subtype.ext
  exact (hy a).symm.trans ((congrArg (bottomLayer M n) (congrArg Subtype.val hab)).trans (hy b))

lemma upper_card (hreg : Function.Injective (smulMap (R D) M 2))
    (hb : ∃ f : nilKilled M 1 → ZMod 2, Function.Injective f) :
    ∀ n : ℕ, Finite (nilKilled M (n+1)) ∧ Nat.card (nilKilled M (n+1)) ≤ 2^(n+1) := by
  obtain ⟨g,hg⟩ := hb
  haveI : Finite (nilKilled M 1) := Finite.of_injective g hg
  have hc : Nat.card (nilKilled M 1) ≤ 2 := by
    simpa only [Nat.card_zmod] using Nat.card_le_card_of_injective g hg
  intro n
  induction n with
  | zero => exact ⟨inferInstance, by simpa using hc⟩
  | succ n ih =>
    let f := cutNil M (n+1)
    obtain ⟨i,hi⟩ := ker_cut_inject M (n+1) hreg
    haveI : Finite f.ker := Finite.of_injective i hi
    haveI : Finite (nilKilled M (n+1)) := ih.1
    classical
    let s (t : nilKilled M (n+1)) := if h : ∃ x, f x = t then h.choose else 0
    have hs (x : nilKilled M (n+1+1)) : f (s (f x)) = f x := by
      dsimp only [s]
      rw [dif_pos (show ∃ y, f y = f x from ⟨x,rfl⟩)]
      exact (show ∃ y, f y = f x from ⟨x,rfl⟩).choose_spec
    let e (x : nilKilled M (n+1+1)) : f.ker × nilKilled M (n+1) :=
      (⟨x-s (f x), by rw [LinearMap.mem_ker, map_sub, hs, sub_self]⟩, f x)
    have he : Function.Injective e := by
      intro x y hxy
      have h₁ := congrArg (fun p : f.ker × nilKilled M (n+1) => p.1.val) hxy
      have h₂ := congrArg Prod.snd hxy
      change f x = f y at h₂
      change x - s (f x) = y - s (f y) at h₁
      rw [h₂] at h₁
      exact sub_left_inj.mp h₁
    refine ⟨Finite.of_injective e he, ?_⟩
    have hcard := Nat.card_le_card_of_injective e he
    rw [Nat.card_prod] at hcard
    calc
      _ ≤ Nat.card f.ker * Nat.card (nilKilled M (n+1)) := hcard
      _ ≤ 2 * 2^(n+1) := Nat.mul_le_mul ((Nat.card_le_card_of_injective i hi).trans hc) ih.2
      _ = 2^(n+1+1) := (pow_succ' 2 (n+1)).symm

end Obstruction

section Noncanonical

open scoped Pointwise
variable {D : Data.{u}} (M : ModuleCat.{u} (R D))

lemma regular_of_socle_zero (hs : Subsingleton (socleSub M)) :
    Function.Injective (smulMap (R D) M 2) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  change (2 : R D) • x = 0 at hx
  have hz (y : M) (hy : y ∈ socleSub M) : y = 0 :=
    congrArg Subtype.val (hs.allEq ⟨y,hy⟩ 0)
  apply hz
  intro a ha
  apply hz
  intro b hb
  have hab : b*a ∈ Ideal.span {(2 : R D)} :=
    max_pow_two_le D (by rw [pow_two]; exact Ideal.mul_mem_mul hb ha)
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp hab
  rw [← mul_smul, hc, mul_smul, smul_comm, hx, smul_zero]

lemma regular_all (hreg : Function.Injective (smulMap (R D) M 2)) {a : R D} (ha : a ≠ 0) :
    Function.Injective (smulMap (R D) M a) := by
  obtain ⟨n,c,hc⟩ := dvd_two_pow D ha
  intro x y hxy
  apply smul_inj_pow M hreg n
  change (2 : R D)^n • x = (2 : R D)^n • y
  rw [hc, mul_comm a, mul_smul, mul_smul]
  exact congrArg (c • ·) hxy

lemma toSpan_injective (hreg : Function.Injective (smulMap (R D) M 2)) {x : M} (hx : x ≠ 0) :
    Function.Injective (LinearMap.toSpanSingleton (R D) M x) := by
  intro a b he
  by_contra hab
  have hz : (a-b) • x = 0 := by
    rw [sub_smul]
    exact sub_eq_zero.mpr he
  exact hx (regular_all M hreg (sub_ne_zero.mpr hab) (hz.trans (smul_zero _).symm))

lemma ar_bound [Module.Finite (R D) M] (hreg : Function.Injective (smulMap (R D) M 2))
    {v : M} (hv : v ≠ 0) : ∃ k : ℕ, ∀ n ≥ k, ∀ a b : R D,
      qmk M n (a • v) = qmk M n (b • v) → reduce D (n-k) a = reduce D (n-k) b := by
  let I : Ideal (R D) := Ideal.span {(2 : R D)}
  let T := LinearMap.toSpanSingleton (R D) M v
  have hinj := toSpan_injective M hreg hv
  obtain ⟨k,hk⟩ := Ideal.exists_pow_inf_eq_pow_smul I (LinearMap.range T)
  refine ⟨k, fun n hn a b hab => ?_⟩
  have hab' : qmk M n (T (a-b)) = 0 := by rw [map_sub, map_sub]; exact sub_eq_zero.mpr hab
  obtain ⟨w,hw⟩ := (qmk_zero_iff M n _).mp hab'
  have ht : T (a-b) ∈ I^n • (⊤ : Submodule (R D) M) ⊓ LinearMap.range T := by
    refine ⟨?_, LinearMap.mem_range_self _ _⟩
    dsimp only [I]
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨w, trivial, hw⟩
  rw [hk n hn] at ht
  dsimp only [I] at ht
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul] at ht
  obtain ⟨z,hz,he⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp ht
  obtain ⟨c,hc⟩ := hz.2
  rw [← hc, ← map_smul] at he
  have hh : (2 : R D)^(n-k) * c = a-b := hinj he
  apply sub_eq_zero.mp
  rw [← map_sub, ← RingHom.mem_ker, reduce_ker, Ideal.mem_span_singleton]
  exact ⟨c,hh.symm⟩

lemma lower_embed [Module.Finite (R D) M] (hreg : Function.Injective (smulMap (R D) M 2))
    {v : M} (hv : v ≠ 0) : ∃ k : ℕ, ∀ n ≥ k, ∃ f : (Fin 2 → ZMod (2^(n-k))) → nilKilled M n,
      Function.Injective f := by
  obtain ⟨k,hk⟩ := ar_bound M hreg hv
  refine ⟨k, fun n hn => ?_⟩
  classical
  let vLift (u : Fin 2 → ZMod (2^(n-k))) : Fin 2 → ZMod (2^n) :=
    fun i => (u i).val
  have hd (u : Fin 2 → ZMod (2^(n-k))) := reduce_surj D n (TrivSqZeroExt.inr (vLift u))
  choose a ha using hd
  have hlower (u : Fin 2 → ZMod (2^(n-k))) :
      reduce D (n-k) (a u) = TrivSqZeroExt.inr u := by
    rw [← cutR_reduce D (n-k) n (Nat.sub_le ..), ha]
    apply TrivSqZeroExt.ext
    · rw [sqMap_fst, TrivSqZeroExt.fst_inr, map_zero, TrivSqZeroExt.fst_inr]
    · funext i
      rw [sqMap_snd, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_inr]
      change ZMod.castHom _ _ ((u i).val : ZMod (2^n)) = _
      rw [map_natCast, ZMod.natCast_zmod_val]
  have hm (u : Fin 2 → ZMod (2^(n-k))) : qmk M n (a u • v) ∈ nilKilled M n := by
    intro r hr
    change r • qmk M n (a u • v) = 0
    rw [← map_smul, smul_smul]
    have hz : reduce D n (r*a u) = 0 := by
      rw [map_mul, ha]
      apply TrivSqZeroExt.ext
      · rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inr, mul_zero, TrivSqZeroExt.fst_zero]
      · funext j
        rw [sq_snd_mul, hr, TrivSqZeroExt.fst_inr, zero_mul, zero_mul, add_zero,
          TrivSqZeroExt.snd_zero, Pi.zero_apply]
    have he : r*a u ∈ Ideal.span {(2 : R D)^n} := by
      rw [← reduce_ker, RingHom.mem_ker]
      exact hz
    obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp he
    rw [hc,mul_smul]
    exact qmk_smul_pow_zero M n _
  refine ⟨fun u => ⟨qmk M n (a u • v), hm u⟩, fun u w huw => ?_⟩
  have he := hk n hn _ _ (congrArg Subtype.val huw)
  rw [hlower, hlower] at he
  exact TrivSqZeroExt.inr_injective he

def residueEquiv : IsLocalRing.ResidueField (R D) ≃+* ZMod 2 := by
  change ((R D) ⧸ IsLocalRing.maximalIdeal (R D)) ≃+* ZMod 2
  rw [maximal_eq]
  exact RingHom.quotientKerEquivOfSurjective (residue_surjective D)

lemma no_canonical [HasExt (ModuleCat.{u} (R D))] :
    ¬ OMA.S_mo_434858.IsCanonicalModule (R D) M := by
  rintro ⟨hfin,d,hd,h0,⟨e⟩⟩
  have hd' : d = 1 := by simpa [krull_dim D] using hd.symm
  subst d
  have hs := h0 0 (by decide)
  have hreg := regular_of_socle_zero M (socle_zero_of_ext0 M hs)
  haveI := hfin
  have hne : ¬ Subsingleton M := by
    intro hm
    haveI := hm
    have hzero (a : Ext (K (R D)) M 1) : a = 0 := by
      have he : (𝟙 M : M ⟶ M) = 0 := (ModuleCat.isZero_of_subsingleton M).eq_of_tgt _ _
      have h := Ext.comp_mk₀_id a
      rw [he, Ext.mk₀_zero, Ext.comp_zero] at h
      exact h.symm
    haveI : Subsingleton (Ext (K (R D)) M 1) := ⟨fun a b => (hzero a).trans (hzero b).symm⟩
    exact zero_ne_one (e.symm.injective.subsingleton.allEq _ _)
  haveI : Nontrivial M := not_subsingleton_iff_nontrivial.mp hne
  obtain ⟨v,hv⟩ := exists_ne (0 : M)
  have hreg₁ : Function.Injective (smulMap (R D) M ((2 : R D)^1)) := smul_inj_pow M hreg 1
  obtain ⟨c,hc⟩ := injective_into_ext1 (R D) M _ hreg₁ hs
  have hinj : Function.Injective (nilOneToSocle M) := fun x y hxy => Subtype.ext (congrArg (fun z : socleSub (Q M 1) => z.val) hxy)
  have hupper := upper_card M hreg ⟨_, (residueEquiv (D := D)).injective.comp (e.injective.comp (hc.comp hinj))⟩
  obtain ⟨k,hk⟩ := lower_embed M hreg hv
  let n := 2*k+1
  have hkn : k ≤ n := by dsimp [n]; omega
  obtain ⟨i,hi⟩ := hk n hkn
  have hU := hupper (2*k)
  haveI : Finite (nilKilled M n) := hU.1
  have hL := Nat.card_le_card_of_injective i hi
  have hL' : 2^(2*(n-k)) ≤ Nat.card (nilKilled M n) := by
    simpa only [Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_mul, mul_comm (n-k) 2] using hL
  exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) (by dsimp [n]; omega)))
    (hL'.trans hU.2)

end Noncanonical

section LocalEnd

open Polynomial
open scoped Polynomial

variable {S : Type*} [CommRing S]

lemma zero_factor_of_indecomposable (M : ModuleCat S) (hM : Indecomposable M)
    (u v : Module.End S M) (hs : u+v=1) (huv : u*v=0) (hvu : v*u=0) :
    u = 0 ∨ v = 0 := by
  have hs' (x : M) : u x + v x = x := congrArg (fun T : Module.End S M => T x) hs
  have huv' (x : M) : u (v x) = 0 := congrArg (fun T : Module.End S M => T x) huv
  have hvu' (x : M) : v (u x) = 0 := congrArg (fun T : Module.End S M => T x) hvu
  let A := LinearMap.ker v
  let B := LinearMap.ker u
  let φ : M →ₗ[S] A × B :=
    (u.codRestrict A hvu').prod (v.codRestrict B huv')
  have hφ : Function.Bijective φ := by
    constructor
    · intro x y h
      have h₁ : u x = u y := congrArg (fun x : A × B => x.1.val) h
      have h₂ : v x = v y := congrArg (fun x : A × B => x.2.val) h
      rw [← hs' x, ← hs' y, h₁, h₂]
    · rintro ⟨x,y⟩
      have hx : v x.val = 0 := x.prop
      have hy : u y.val = 0 := y.prop
      have hx' := hs' x.val
      have hy' := hs' y.val
      rw [hx,add_zero] at hx'
      rw [hy,zero_add] at hy'
      refine ⟨x.val+y.val, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
      · change u (x.val+y.val) = x.val
        rw [map_add,hx',hy,add_zero]
      · change v (x.val+y.val) = y.val
        rw [map_add,hx,hy',zero_add]
  let e := (LinearEquiv.ofBijective φ hφ).toModuleIso ≪≫
    (ModuleCat.biprodIsoProd (ModuleCat.of S A) (ModuleCat.of S B)).symm
  rcases hM.2 _ _ e with hA | hB
  · left
    have ht := ModuleCat.isZero_iff_subsingleton.mp hA
    apply LinearMap.ext
    intro x
    exact congrArg (fun a : A => a.val) (ht.allEq (⟨u x,hvu' x⟩ : A) 0)
  · right
    have ht := ModuleCat.isZero_iff_subsingleton.mp hB
    apply LinearMap.ext
    intro x
    exact congrArg (fun b : B => b.val) (ht.allEq (⟨v x,huv' x⟩ : B) 0)

lemma aeval_one_root_unit {A : Type*} [Ring A] [Algebra S A]
    (a : A) (c : S) (p : S[X]) (h : aeval a p = 0) (hc : IsUnit (p.eval c)) :
    IsUnit (a - algebraMap S A c) := by
  have hp := p.modByMonic_add_div (X - C c)
  rw [modByMonic_X_sub_C_eq_C_eval] at hp
  have he := congrArg (aeval a) hp
  simp only [map_add, map_mul, map_sub, aeval_X, aeval_C, h] at he
  have hu : IsUnit ((a - algebraMap S A c) * aeval a (p /ₘ (X-C c))) := by
    rw [eq_neg_of_add_eq_zero_right he]
    exact (hc.map (algebraMap S A)).neg
  have hcomm := (Commute.all (X - C c) (p /ₘ (X-C c))).map (aeval a)
  have hcomm' : Commute (a - algebraMap S A c) (aeval a (p /ₘ (X-C c))) := by
    simpa only [map_sub, aeval_X, aeval_C] using hcomm
  exact (hcomm'.isUnit_mul_iff.mp hu).1


lemma end_local (M : ModuleCat (R D)) [Module.Finite (R D) M] (hM : Indecomposable M) :
    IsLocalRing (Module.End (R D) M) := by
  haveI : Nontrivial M := not_subsingleton_iff_nontrivial.mp
    (fun h => hM.1 (ModuleCat.isZero_iff_subsingleton.mpr h))
  haveI : Nontrivial (Module.End (R D) M) := inferInstance
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro a
  obtain ⟨p,hp,hpa⟩ := (Algebra.IsIntegral.isIntegral a : IsIntegral (R D) a)
  obtain ⟨f,g,hf,hg,⟨s,t,he⟩,hpfg,hfm,hg0⟩ := split_poly_R D p hp
  let A : (R D)[X] →ₐ[R D] Module.End (R D) M := aeval a
  have hsum : A (s*f) + A (t*g) = 1 := by rw [← map_add, he, map_one]
  have hfa' : A f * A g = 0 := by rw [← map_mul, ← hpfg]; exact hpa
  have huv : A (s*f) * A (t*g) = 0 := by
    rw [← map_mul, show s*f*(t*g) = (s*t)*(f*g) by ring, map_mul, map_mul A f g, hfa', mul_zero]
  have hvu : A (t*g) * A (s*f) = 0 := (by
    rw [← map_mul, mul_comm, map_mul, huv] : A (t*g) * A (s*f) = 0)
  rcases zero_factor_of_indecomposable M hM (A (s*f)) (A (t*g)) hsum huv hvu with hu | hv
  · have ht : A (t*g) = 1 := by simpa only [hu, zero_add] using hsum
    have hfa : A f = 0 := by
      calc
        A f = A f * A (t*g) := by rw [ht,mul_one]
        _ = A (t*(f*g)) := by rw [← map_mul]; congr 1; ring
        _ = 0 := by rw [map_mul, ← hpfg]; rw [show A p = 0 from hpa, mul_zero]
    right
    have hf1 : IsUnit (f.eval 1) := by
      apply (residue_ne_zero_iff D _).mp
      rw [← eval_map_apply, map_one, hfm, eval_pow, eval_X, one_pow]
      exact one_ne_zero
    have hu' := aeval_one_root_unit a 1 f hfa hf1
    rw [map_one] at hu'
    simpa only [neg_sub] using hu'.neg
  · have hs : A (s*f) = 1 := by simpa only [hv, add_zero] using hsum
    have hga : A g = 0 := by
      calc
        A g = A g * A (s*f) := by rw [hs,mul_one]
        _ = A (s*(f*g)) := by rw [← map_mul]; congr 1; ring
        _ = 0 := by rw [map_mul, ← hpfg]; rw [show A p = 0 from hpa, mul_zero]
    left
    have hu' := aeval_one_root_unit a 0 g hga (by rw [← Polynomial.coeff_zero_eq_eval_zero]; exact hg0)
    rwa [map_zero, sub_zero] at hu'

end LocalEnd


section KRS

universe v

variable {S : Type*} [CommRing S]

def piCatIso {ι : Type} [Finite ι] (P : ι → ModuleCat.{v} S) : ModuleCat.of S (∀ i, P i) ≅ ∐ P :=
  (ModuleCat.biproductIsoPi P).symm ≪≫ biproduct.isoCoproduct P

def splitPi {ι : Type*} [DecidableEq ι] (P : ι → ModuleCat.{v} S) (i : ι) :
    (∀ j, P j) ≃ₗ[S] P i × (∀ j : {j // j ≠ i}, P j.val) :=
  LinearEquiv.ofBijective
    ((LinearMap.proj i).prod (LinearMap.pi fun j : {j // j ≠ i} => LinearMap.proj j.val)) (by
      constructor
      · intro x y h
        funext j
        by_cases hj : j = i
        · subst j
          exact congrArg Prod.fst h
        · exact congrFun (congrArg Prod.snd h) ⟨j,hj⟩
      · rintro ⟨x,y⟩
        refine ⟨fun j => if h : j = i then h.symm ▸ x else y ⟨j,h⟩, Prod.ext ?_ ?_⟩
        · change (if h : i = i then h.symm ▸ x else y ⟨i,h⟩) = x
          simp
        · funext j
          change (if h : j.val = i then h.symm ▸ x else y ⟨j.val,h⟩) = y j
          rw [dif_neg j.prop])

@[simp] lemma splitPi_fst {ι : Type*} [DecidableEq ι] (P : ι → ModuleCat.{v} S) (i : ι) (x : ∀ j, P j) :
    (splitPi P i x).1 = x i := rfl

lemma splitPi_inl {ι : Type*} [DecidableEq ι] (P : ι → ModuleCat.{v} S) (i : ι) (x : P i) :
    (splitPi P i).symm (x,0) = Pi.single i x := by
  funext j
  by_cases h : j = i
  · subst j
    rw [Pi.single_eq_same]
    exact congrArg Prod.fst ((splitPi P i).apply_symm_apply (x,0))
  · rw [Pi.single_eq_of_ne h]
    exact congrFun (congrArg Prod.snd ((splitPi P i).apply_symm_apply (x,0))) ⟨j,h⟩

lemma split_mono_bijective (M N : ModuleCat.{v} S) (hM : ¬ IsZero M) (hN : Indecomposable N)
    (f : M →ₗ[S] N) (g : N →ₗ[S] M) (hgf : g.comp f = LinearMap.id) :
    Function.Bijective f := by
  let u : Module.End S N := f.comp g
  let v : Module.End S N := 1-u
  have hgf' (x : M) : g (f x) = x := congrArg (fun f : M →ₗ[S] M => f x) hgf
  have huu : u*u = u := by
    ext x
    change f (g (f (g x))) = f (g x)
    rw [hgf']
  have hsum : u+v=1 := by dsimp [v]; abel
  have huv : u*v=0 := by dsimp only [v]; rw [mul_sub,mul_one,huu,sub_self]
  have hvu : v*u=0 := by dsimp only [v]; rw [sub_mul,one_mul,huu,sub_self]
  have hf : Function.Injective f := fun x y h => by rw [← hgf' x, ← hgf' y, h]
  refine ⟨hf, ?_⟩
  rcases zero_factor_of_indecomposable N hN u v hsum huv hvu with hu | hv
  · exfalso
    apply hM
    apply ModuleCat.isZero_iff_subsingleton.mpr
    refine ⟨fun x y => ?_⟩
    have hh (x : M) : f x = 0 := by
      have h := congrArg (fun a : Module.End S N => a (f x)) hu
      change f (g (f x)) = 0 at h
      rwa [hgf'] at h
    exact hf ((hh x).trans (hh y).symm)
  · have hu : u = 1 := sub_eq_zero.mp hv |>.symm
    exact fun y => ⟨g y, congrArg (fun a : Module.End S N => a y) hu⟩

lemma cancel_prod (A B C E : ModuleCat.{v} S) (F : (A × B) ≃ₗ[S] (C × E))
    (h : Function.Bijective (fun x : A => (F (x,0)).1)) : Nonempty (B ≃ₗ[S] E) := by
  let α : A ≃ₗ[S] C := LinearEquiv.ofBijective
    ((LinearMap.fst S C E).comp (F.toLinearMap.comp (LinearMap.inl S A B))) h
  let β : B →ₗ[S] C := (LinearMap.fst S C E).comp (F.toLinearMap.comp (LinearMap.inr S A B))
  let u := -(α.symm.toLinearMap.comp β)
  let g : B →ₗ[S] E := (LinearMap.snd S C E).comp (F.toLinearMap.comp (u.prod LinearMap.id))
  have hu (x : A) (y : B) : (F (x,y)).1 = α x + β y := by
    have he := F.map_add (x,0) (0,y)
    exact congrArg Prod.fst (by simpa only [Prod.mk_add_mk, zero_add, add_zero] using he)
  have hug (y : B) : (F (u y,y)).1 = 0 := by
    rw [hu]
    change α (-α.symm (β y)) + β y = 0
    rw [map_neg, α.apply_symm_apply, neg_add_cancel]
  refine ⟨LinearEquiv.ofBijective g ⟨?_,?_⟩⟩
  · intro x y hxy
    have he : F (u x,x) = F (u y,y) := Prod.ext ((hug x).trans (hug y).symm) hxy
    exact congrArg Prod.snd (F.injective he)
  · intro z
    obtain ⟨⟨x,y⟩,hxy⟩ := F.surjective (0,z)
    have he : α x + β y = 0 := (hu x y).symm.trans (congrArg Prod.fst hxy)
    have hx : x = u y := by
      apply α.injective
      change α x = α (-α.symm (β y))
      rw [map_neg,α.apply_symm_apply]
      exact eq_neg_of_add_eq_zero_left he
    exact ⟨y, by change (F (u y,y)).2 = z; rw [← hx,hxy]⟩

lemma match_factor {ι κ : Type} [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (P : ι → ModuleCat.{v} S) (T : κ → ModuleCat.{v} S)
    (hP : ∀ i, Indecomposable (P i)) (hT : ∀ j, Indecomposable (T j))
    (i : ι) [IsLocalRing (Module.End S (P i))]
    (F : (∀ i, P i) ≃ₗ[S] (∀ j, T j)) :
    ∃ j : κ, Nonempty (P i ≅ T j) ∧
      Nonempty ((∀ k : {k // k ≠ i}, P k.val) ≃ₗ[S] (∀ k : {k // k ≠ j}, T k.val)) := by
  let a (j : κ) : P i →ₗ[S] T j := (LinearMap.proj j).comp (F.toLinearMap.comp (LinearMap.single S _ i))
  let b (j : κ) : T j →ₗ[S] P i := (LinearMap.proj i).comp (F.symm.toLinearMap.comp (LinearMap.single S _ j))
  have hsum : ∑ j, (b j).comp (a j) = (1 : Module.End S (P i)) := by
    ext x
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, a, b, LinearMap.proj_apply,
      LinearEquiv.coe_coe, LinearMap.single_apply, Module.End.one_apply]
    rw [← Finset.sum_apply, ← map_sum F.symm, LinearMap.sum_single_apply, F.symm_apply_apply, Pi.single_eq_same]
  obtain ⟨j,_,hj⟩ := IsLocalRing.exists_of_isUnit_sum (s := Finset.univ)
    (f := fun j => (b j).comp (a j)) (by rw [hsum]; exact isUnit_one)
  let u := hj.unit
  let r := ((↑u⁻¹ : Module.End S (P i))).comp (b j)
  have hr : r.comp (a j) = LinearMap.id := by
    change ↑u⁻¹ * (b j).comp (a j) = (1 : Module.End S (P i))
    rw [← hj.unit_spec]
    exact u.inv_mul
  have ha := split_mono_bijective (P i) (T j) (hP i).1 (hT j) (a j) r hr
  refine ⟨j, ⟨(LinearEquiv.ofBijective (a j) ha).toModuleIso⟩, ?_⟩
  let F' := ((splitPi P i).symm.trans F).trans (splitPi T j)
  apply cancel_prod (P i) (ModuleCat.of S (∀ k : {k // k ≠ i}, P k.val))
    (T j) (ModuleCat.of S (∀ k : {k // k ≠ j}, T k.val)) F'
  convert ha using 1
  funext x
  change (splitPi T j (F ((splitPi P i).symm (x,0)))).1 = (a j) x
  rw [splitPi_fst, splitPi_inl]
  rfl

end KRS

section Decomposition

universe v

variable {S : Type u} [CommRing S]

def piPair {n m : ℕ} (P : Fin n → ModuleCat.{v} S) (T : Fin m → ModuleCat.{v} S) :
    ((∀ i, P i) × (∀ j, T j)) ≃ₗ[S] (∀ j, ((Sum.elim P T (finSumFinEquiv.symm j) : ModuleCat.{v} S) : Type v)) :=
  (LinearEquiv.sumPiEquivProdPi S (Fin n) (Fin m) (fun j => ((Sum.elim P T j : ModuleCat.{v} S) : Type v))).symm.trans
    (LinearEquiv.piCongrLeft' S (fun j => ((Sum.elim P T j : ModuleCat.{v} S) : Type v)) finSumFinEquiv)

lemma quot_prod_proj {M A B : Type*} [AddCommGroup M] [Module S M] [AddCommGroup A] [Module S A]
    [AddCommGroup B] [Module S B] [Nontrivial B]
    (N : Submodule S M) (e : (M ⧸ N) ≃ₗ[S] (A × B)) :
    ∃ K : Submodule S M, N < K ∧ Nonempty ((M ⧸ K) ≃ₗ[S] A) := by
  let f : M →ₗ[S] A := (LinearMap.fst S A B).comp (e.toLinearMap.comp N.mkQ)
  have hf : Function.Surjective f := by
    intro a
    obtain ⟨x,hx⟩ := N.mkQ_surjective (e.symm (a,0))
    exact ⟨x, congrArg Prod.fst (by change e (N.mkQ x) = (a,0); rw [hx,e.apply_symm_apply])⟩
  refine ⟨LinearMap.ker f, lt_of_le_of_ne (fun x hx => ?_) ?_, ⟨f.quotKerEquivOfSurjective hf⟩⟩
  · have hq : N.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero (p := N) (x := x)).mpr hx
    change (e (N.mkQ x)).1 = 0
    rw [hq, map_zero]
    rfl
  · intro h
    obtain ⟨b,hb⟩ := exists_ne (0 : B)
    obtain ⟨x,hx⟩ := N.mkQ_surjective (e.symm (0,b))
    have he : e (N.mkQ x) = (0,b) := by rw [hx, e.apply_symm_apply]
    have hxk : x ∈ LinearMap.ker f := congrArg Prod.fst he
    have hxN : x ∈ N := h ▸ hxk
    have hq : N.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero (p := N) (x := x)).mpr hxN
    rw [hq, map_zero] at he
    exact hb (congrArg Prod.snd he).symm

lemma decomp_exists [IsNoetherianRing S] (M : ModuleCat.{v} S) [Module.Finite S M] :
    ∃ (n : ℕ) (P : Fin n → ModuleCat.{v} S), (∀ i, Module.Finite S (P i) ∧ Indecomposable (P i)) ∧
      Nonempty (M ≃ₗ[S] (∀ j, P j)) := by
  classical
  have aux (N : Submodule S M) : ∃ (n : ℕ) (P : Fin n → ModuleCat.{v} S),
      (∀ i, Module.Finite S (P i) ∧ Indecomposable (P i)) ∧ Nonempty ((M ⧸ N) ≃ₗ[S] (∀ j, P j)) := by
    induction N using (IsNoetherian.wf (R := S) (M := M) inferInstance).induction with
    | h N ih =>
      let A := ModuleCat.of S (M ⧸ N)
      by_cases hA : IsZero A
      · let P : Fin 0 → ModuleCat S := fun i => i.elim0
        haveI : Subsingleton A := ModuleCat.isZero_iff_subsingleton.mp hA
        refine ⟨0,P,fun i => i.elim0,⟨LinearEquiv.ofBijective (0 : A →ₗ[S] (∀ j, P j)) ?_⟩⟩
        exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun f => ⟨0, Subsingleton.elim _ _⟩⟩
      by_cases hInd : Indecomposable A
      · let P : Fin 1 → ModuleCat S := fun _ => A
        exact ⟨1,P,fun _ => ⟨inferInstance,hInd⟩,⟨(LinearEquiv.piUnique S (fun j => (P j : Type _))).symm⟩⟩
      have hSplit : ¬ ∀ X Y, (A ≅ X ⊞ Y) → IsZero X ∨ IsZero Y :=
        fun hh => hInd ⟨hA,hh⟩
      push_neg at hSplit
      obtain ⟨X,Y,e,hX,hY⟩ := hSplit
      haveI : Nontrivial X := not_subsingleton_iff_nontrivial.mp
        (fun h => hX (ModuleCat.isZero_iff_subsingleton.mpr h))
      haveI : Nontrivial Y := not_subsingleton_iff_nontrivial.mp
        (fun h => hY (ModuleCat.isZero_iff_subsingleton.mpr h))
      let E := (e ≪≫ ModuleCat.biprodIsoProd X Y).toLinearEquiv
      obtain ⟨K,hK,⟨eK⟩⟩ := quot_prod_proj N E
      obtain ⟨L,hL,⟨eL⟩⟩ := quot_prod_proj N (E.trans (LinearEquiv.prodComm S X Y))
      obtain ⟨n,P,hP,⟨eP⟩⟩ := ih K hK
      obtain ⟨m,T,hT,⟨eT⟩⟩ := ih L hL
      refine ⟨n+m, fun i => Sum.elim P T (finSumFinEquiv.symm i), ?_, ?_⟩
      · intro i
        change Module.Finite S (Sum.elim P T (finSumFinEquiv.symm i) : ModuleCat.{v} S) ∧
          Indecomposable (Sum.elim P T (finSumFinEquiv.symm i))
        generalize finSumFinEquiv.symm i = z
        cases z with
        | inl j => exact hP j
        | inr j => exact hT j
      · exact ⟨E.trans (((eK.symm.trans eP).prodCongr (eL.symm.trans eT)).trans (piPair P T))⟩
  obtain ⟨n,P,hP,⟨e⟩⟩ := aux ⊥
  exact ⟨n,P,hP,⟨((⊥ : Submodule S M).quotEquivOfEqBot rfl).symm.trans e⟩⟩

lemma unique_pi (n : ℕ) :
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ], Fintype.card ι = n →
      ∀ (P : ι → ModuleCat.{u} (R D)) (T : κ → ModuleCat.{u} (R D)),
        (∀ i, Module.Finite (R D) (P i) ∧ Indecomposable (P i)) →
        (∀ j, Indecomposable (T j)) →
        ((∀ i, P i) ≃ₗ[R D] (∀ j, T j)) →
          ∃ e : ι ≃ κ, ∀ i, Nonempty (P i ≅ T (e i)) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro ι κ _ _ hn P T hP hT F
    by_cases hι : Nonempty ι
    · obtain ⟨i⟩ := hι
      haveI := (hP i).1
      haveI := end_local D (P i) (hP i).2
      obtain ⟨j,hij,⟨f⟩⟩ := match_factor P T (fun i => (hP i).2) hT i F
      let a := Equiv.optionSubtypeNe i
      let b := Equiv.optionSubtypeNe j
      have hcard : Fintype.card {k // k ≠ i} < n := by
        have h := Fintype.card_congr a
        rw [Fintype.card_option, hn] at h
        omega
      obtain ⟨e,he⟩ := ih _ hcard (ι := {k // k ≠ i}) (κ := {k // k ≠ j}) rfl
        (fun k => P k.val) (fun k => T k.val) (fun k => hP k.val) (fun k => hT k.val) f
      refine ⟨a.symm.trans ((Equiv.optionCongr e).trans b), ?_⟩
      intro k
      obtain ⟨l,rfl⟩ := a.surjective k
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      cases l with
      | none => exact hij
      | some k => exact he k
    · haveI : IsEmpty ι := not_nonempty_iff.mp hι
      haveI : Subsingleton (∀ j, T j) := F.symm.injective.subsingleton
      haveI : IsEmpty κ := ⟨fun j => by
        apply (hT j).1
        apply ModuleCat.isZero_iff_subsingleton.mpr
        exact (Pi.single_injective (M := fun k => (T k : Type _)) j).subsingleton⟩
      exact ⟨Equiv.equivOfIsEmpty _ _,fun i => isEmptyElim i⟩

lemma krs : OMA.S_mo_434858.IsKrullRemakSchmidtForFg (R D) := by
  intro M hM
  haveI := hM
  obtain ⟨n,P,hP,⟨e⟩⟩ := decomp_exists M
  refine ⟨n,P,hP,⟨e.toModuleIso ≪≫ piCatIso P⟩,?_⟩
  intro m T hT hMT
  obtain ⟨i⟩ := hMT
  exact unique_pi D n (Fintype.card_fin n) P T hP (fun j => (hT j).2)
    (e.symm.trans (i ≪≫ (piCatIso T).symm).toLinearEquiv)

end Decomposition

end Lifted
end
end OMA.X_mo_434858

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_434858.main) := by
  intro h
  obtain ⟨D⟩ := OMA.X_mo_434858.exists_twist
  let E := OMA.X_mo_434858.dataOfEquiv D ULift.ringEquiv
  obtain ⟨M,hM⟩ := h (OMA.X_mo_434858.Lifted.R E)
    (OMA.X_mo_434858.Lifted.cm E) (OMA.X_mo_434858.Lifted.krs E)
  exact OMA.X_mo_434858.Lifted.no_canonical M hM
