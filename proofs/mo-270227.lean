import OMAStatements.S_mo_270227
import Mathlib

namespace OMA.X_mo_270227

open Cardinal Set TopologicalSpace Submodule
open scoped Cardinal

abbrev Bits := ℕ → ZMod 2

lemma mk_bits : #Bits = 𝔠 := by
  rw [mk_arrow, mk_nat, continuum, mk_fintype, ZMod.card]
  simp

lemma mk_continuous_bits : #(C(Bits, Bits)) ≤ 𝔠 := by
  have hinj : Function.Injective (fun f : C(Bits, Bits) => (f : Bits → Bits) ∘ denseSeq Bits) := by
    intro f g h
    exact ContinuousMap.coe_injective ((denseRange_denseSeq Bits).equalizer f.continuous g.continuous h)
  apply (mk_le_of_injective hinj).trans
  rw [mk_arrow, mk_bits, mk_nat, lift_id, lift_id, continuum, ← power_mul, aleph0_mul_aleph0]

/- Continuous self-maps of the binary product are determined on a countable dense set.
Choose an independent vector in each range of size continuum, then give every
chosen vector value one under a single linear functional. -/
def rangeIndex := {f : C(Bits, Bits) // 𝔠 ≤ #(Set.range f)}

lemma rangeIndex_card : #rangeIndex ≤ 𝔠 := (mk_subtype_le _).trans mk_continuous_bits

lemma mk_span_small {ι : Type} (v : ι → Bits) (h : #ι < 𝔠) :
    #(span (ZMod 2) (Set.range v)) < 𝔠 := by
  classical
  let j : (ι →₀ ZMod 2) → Option ι →₀ ℕ := fun x =>
    (x.mapRange ZMod.val (by decide)).embDomain ⟨some, Option.some_injective _⟩
  have hj : Function.Injective j :=
    Finsupp.embDomain_injective _ |>.comp (Finsupp.mapRange_injective ZMod.val (by decide) (ZMod.val_injective 2))
  rw [← Finsupp.range_linearCombination]
  apply (mk_le_of_surjective (show Function.Surjective (Finsupp.linearCombination (ZMod 2) v).rangeRestrict from fun ⟨z, x, hx⟩ => ⟨x, Subtype.ext hx⟩)).trans_lt
  apply (mk_le_of_injective hj).trans_lt
  rw [mk_finsupp_nat, mk_option]
  exact max_lt ((add_one_lt_of_lt aleph0_lt_continuum.le h)) aleph0_lt_continuum

noncomputable def stepVec {S : (Cardinal.continuum.{0}).ord.ToType → Set Bits} (hS : ∀ i, 𝔠 ≤ #(S i))
    (i : (Cardinal.continuum.{0}).ord.ToType) (prev : ∀ j, j < i → Bits) :
    {v // v ∈ S i ∧ v ∉ span (ZMod 2) (Set.range fun j : Set.Iio i => prev j.1 j.2)} := by
  classical
  have hsmall := mk_span_small (fun j : Set.Iio i => prev j.1 j.2) (mk_Iio_toType_ord_lt i)
  have hex : ∃ v, v ∈ S i ∧ v ∉ span (ZMod 2) (Set.range fun j : Set.Iio i => prev j.1 j.2) := by
    by_contra! contra
    exact hsmall.not_ge ((hS i).trans (mk_le_mk_of_subset contra))
  exact ⟨hex.choose, hex.choose_spec⟩

noncomputable def sequenceVec {S : (Cardinal.continuum.{0}).ord.ToType → Set Bits} (hS : ∀ i, 𝔠 ≤ #(S i)) :
    (Cardinal.continuum.{0}).ord.ToType → Bits := wellFounded_lt.fix fun i prev => (stepVec hS i prev).1

lemma sequence_spec {S : (Cardinal.continuum.{0}).ord.ToType → Set Bits} (hS : ∀ i, 𝔠 ≤ #(S i)) (i : (Cardinal.continuum.{0}).ord.ToType) :
    sequenceVec hS i ∈ S i ∧ sequenceVec hS i ∉
      span (ZMod 2) (Set.range fun j : Set.Iio i => sequenceVec hS j.1) := by
  have heq : sequenceVec hS i = (stepVec hS i (fun j _ => sequenceVec hS j)).1 :=
    wellFounded_lt.fix_eq _ i
  rw [heq]
  exact (stepVec hS i _).2

lemma sequence_independent {S : (Cardinal.continuum.{0}).ord.ToType → Set Bits} (hS : ∀ i, 𝔠 ≤ #(S i)) :
    LinearIndependent (ZMod 2) (sequenceVec hS) := by
  classical
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  change LinearIndepOn (ZMod 2) (sequenceVec hS) (s : Set (Cardinal.continuum.{0}).ord.ToType)
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    rw [Finset.coe_insert]
    apply ih.insert
    intro h
    apply (sequence_spec hS a).2
    apply span_mono _ h
    intro z hz
    obtain ⟨j, hj, rfl⟩ := hz
    exact Set.mem_range.mpr ⟨⟨j, hlt j hj⟩, rfl⟩

lemma exists_detection : ∃ a : Bits →ₗ[ZMod 2] ZMod 2, ∀ f : C(Bits, Bits),
    𝔠 ≤ #(Set.range f) → ∃ x, a (f x) = 1 := by
  classical
  let I := (Cardinal.continuum.{0}).ord.ToType
  have hcard : #rangeIndex ≤ #I := by simpa [I] using rangeIndex_card
  let e : rangeIndex ↪ I := Classical.choice ((Cardinal.le_def _ _).mp hcard)
  let S : I → Set Bits := fun i => if h : i ∈ Set.range e then Set.range (h.choose.1 : C(Bits, Bits)) else Set.univ
  have hS : ∀ i, 𝔠 ≤ #(S i) := by
    intro i
    by_cases hi : i ∈ Set.range e
    · simpa only [S, dif_pos hi] using hi.choose.2
    · simpa only [S, dif_neg hi, mk_univ, mk_bits] using (le_refl 𝔠)
  let v := sequenceVec hS
  have hv := sequence_independent hS
  have hvi : LinearIndepOn (ZMod 2) id (Set.range v) := hv.linearIndepOn_id
  let b := Module.Basis.extend hvi
  let a : Bits →ₗ[ZMod 2] ZMod 2 := b.constr (ZMod 2) (fun _ => 1)
  have ha (i : I) : a (v i) = 1 := by
    have hi : v i ∈ hvi.extend (Set.subset_univ _) := hvi.subset_extend (Set.subset_univ _) (Set.mem_range_self i)
    let j : hvi.extend (Set.subset_univ _) := ⟨v i, hi⟩
    have hb : b j = v i := Module.Basis.extend_apply_self hvi j
    rw [← hb]
    simp [a]
  refine ⟨a, fun f hf => ?_⟩
  let i := e ⟨f, hf⟩
  have hmem : v i ∈ S i := (sequence_spec hS i).1
  have he : i ∈ Set.range e := ⟨⟨f, hf⟩, rfl⟩
  have hpre : he.choose = ⟨f, hf⟩ := e.injective he.choose_spec
  rw [show S i = Set.range f by simp only [S, dif_pos he, hpre]] at hmem
  obtain ⟨x, hx⟩ := hmem
  exact ⟨x, hx ▸ ha i⟩


abbrev AC := AddCircle (1 : ℝ)

instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

noncomputable def half : AC := ((1 / 2 : ℝ) : AC)

lemma two_half : (2 : ℕ) • half = 0 := by
  apply (AddCircle.nsmul_eq_zero_iff (by decide : 0 < (2 : ℕ))).mpr
  exact ⟨1, by decide, by simp [half]⟩

lemma half_ne_zero : half ≠ 0 := by
  have h := AddCircle.addOrderOf_div_of_gcd_eq_one (p := (1 : ℝ)) (m := 1) (n := 2) (by decide) (by decide)
  have ht : addOrderOf half = 2 := by simpa [half] using h
  intro hzero
  simp [hzero] at ht

lemma two_torsion (x : AC) (hx : (2 : ℕ) • x = 0) : x = 0 ∨ x = half := by
  obtain ⟨m, hm, he⟩ := (AddCircle.nsmul_eq_zero_iff (by decide : 0 < (2 : ℕ))).mp hx
  interval_cases m <;> simp [half, ← he]

noncomputable def bit : ZMod 2 →+ AC where
  toFun x := if x = 0 then 0 else half
  map_zero' := if_pos rfl
  map_add' x y := by
    fin_cases x <;> fin_cases y
    · change (if (0 : ZMod 2) = 0 then 0 else half) = 0 + 0
      simp
    · change (if (1 : ZMod 2) = 0 then 0 else half) = 0 + half
      simp
    · change (if (1 : ZMod 2) = 0 then 0 else half) = half + 0
      simp
    · change (if (0 : ZMod 2) = 0 then 0 else half) = half + half
      simpa [two_nsmul] using two_half.symm

lemma bit_inj : Function.Injective bit := by
  intro x y
  fin_cases x <;> fin_cases y
  · intro _; rfl
  · change 0 = half → _
    exact fun h => (half_ne_zero h.symm).elim
  · change half = 0 → _
    exact fun h => (half_ne_zero h).elim
  · intro _; rfl

lemma bit_killed (x : ZMod 2) : (2 : ℕ) • bit x = 0 := by
  fin_cases x
  · change (2 : ℕ) • (0 : AC) = 0
    simp
  · exact two_half

lemma nsmul_larger {A : Type} [AddCommGroup A] {x : A} {n m : ℕ}
    (hn : (2 ^ n : ℕ) • x = 0) (h : n ≤ m) : (2 ^ m : ℕ) • x = 0 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, mul_nsmul, hn, nsmul_zero]

/- The torsion subgroup of the product of cyclic groups of orders 2^(i+d+1). -/
def Tors (d : ℕ) : AddSubgroup (ℕ → AC) where
  carrier := {x | (∀ i, (2 ^ (i + d + 1) : ℕ) • x i = 0) ∧ ∃ e : ℕ, (2 ^ e : ℕ) • x = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx, j, hj⟩ ⟨hy, k, hk⟩
    refine ⟨fun i => ?_, max j k, ?_⟩
    · simp [Pi.add_apply, hx, hy]
    · simp [nsmul_larger hj (le_max_left ..), nsmul_larger hk (le_max_right ..)]
  neg_mem' := by
    rintro x ⟨hx, e, he⟩
    refine ⟨fun i => ?_, e, ?_⟩
    · simp [Pi.neg_apply, hx i]
    · simp [he]

lemma tors_exponent {d : ℕ} (x : Tors d) : ∃ n : ℕ, 0 < n ∧ n • x = 0 := by
  obtain ⟨e, he⟩ := x.property.2
  exact ⟨2 ^ e, by positivity, Subtype.ext he⟩

noncomputable def bitVec (d : ℕ) : Bits →+ Tors d where
  toFun x := ⟨fun i => bit (x i),
    ⟨fun i => nsmul_larger (n := 1) (bit_killed (x i)) (by omega),
      1, funext fun i => bit_killed (x i)⟩⟩
  map_zero' := Subtype.ext (funext fun _ => bit.map_zero)
  map_add' x y := Subtype.ext (funext fun i => bit.map_add (x i) (y i))

lemma bitVec_inj (d : ℕ) : Function.Injective (bitVec d) := by
  intro x y h
  exact funext fun i => bit_inj (congrArg (fun a : Tors d => a.val i) h)

lemma bits_of_tors {d : ℕ} (x : Tors d) (hx : (2 : ℕ) • x = 0) : ∃ b, bitVec d b = x := by
  classical
  have ht (i : ℕ) := two_torsion (x.val i) (congrArg (fun a : Tors d => a.val i) hx)
  refine ⟨fun i => if x.val i = 0 then 0 else 1, Subtype.ext (funext fun i => ?_)⟩
  rcases ht i with h | h
  · simp [bitVec, h]
  · simp [bitVec, h, bit, half_ne_zero]

lemma bitVec_killed (d : ℕ) (x : Bits) : (2 : ℕ) • bitVec d x = 0 :=
  Subtype.ext (funext fun i => bit_killed (x i))

def doubleT : Tors 1 →+ Tors 0 where
  toFun x := ⟨fun i => (2 : ℕ) • x.val i, by
    have ht := x.property.1
    obtain ⟨n, hn⟩ := x.property.2
    refine ⟨fun i => ?_, n, ?_⟩
    · rw [← mul_nsmul, Nat.mul_comm 2, ← pow_succ]
      simpa only [Nat.add_zero, Nat.add_assoc] using ht i
    · ext i
      change (2 ^ n : ℕ) • (2 : ℕ) • x.val i = 0
      rw [← mul_nsmul, mul_comm, mul_nsmul, show (2 ^ n : ℕ) • x.val i = 0 from congrFun hn i, nsmul_zero]⟩
  map_zero' := Subtype.ext (funext fun i => nsmul_zero _)
  map_add' x y := Subtype.ext (funext fun i => nsmul_add _ _ _)

lemma divideAC (a : AC) (n : ℕ) (hn : 0 < n) : ∃ b : AC, n • b = a := by
  have h := DivisibleBy.surjective_smul AC ℤ (n := (n : ℤ)) (by exact_mod_cast hn.ne') a
  obtain ⟨b, hb⟩ := h
  exact ⟨b, by simpa using hb⟩

lemma doubleT_surj : Function.Surjective doubleT := by
  intro x
  choose root hroot using fun i => divideAC (x.val i) 2 (by decide)
  obtain ⟨n, hn⟩ := x.property.2
  have hr : root ∈ Tors 1 := by
    refine ⟨fun i => ?_, n + 1, funext fun i => ?_⟩
    · rw [pow_succ, Nat.mul_comm _ 2, mul_nsmul, hroot]
      simpa only [Nat.add_zero] using x.property.1 i
    · change (2 ^ (n + 1) : ℕ) • root i = 0
      rw [pow_succ, Nat.mul_comm _ 2, mul_nsmul, hroot]
      exact congrFun hn i
  exact ⟨⟨root, hr⟩, Subtype.ext (funext hroot)⟩

/- A binary vector vanishing on the first k coordinates is divisible by 2^k.
This forces every abstract endomorphism to be continuous on the binary socle. -/
lemma root_in_tors (x : Tors 0) (k : ℕ) (h₂ : (2 : ℕ) • x = 0)
    (hx : ∀ i < k, x.val i = 0) : ∃ y : Tors 0, (2 ^ k : ℕ) • y = x := by
  classical
  choose root hroot using fun i => divideAC (x.val i) (2 ^ k) (by positivity)
  let v : ℕ → AC := fun i => if i < k then 0 else root i
  have hv (i : ℕ) : (2 ^ k : ℕ) • v i = x.val i := by
    by_cases hi : i < k <;> simp [v, hi, hroot, hx]
  have hkill (i : ℕ) : (2 ^ (k + 1) : ℕ) • v i = 0 := by
    rw [pow_succ, mul_nsmul, hv]
    exact congrArg (fun a : Tors 0 => a.val i) h₂
  have hvt : v ∈ Tors 0 := by
    refine ⟨fun i => ?_, k + 1, funext hkill⟩
    by_cases hi : i < k
    · simp [v, hi]
    · apply nsmul_larger (hkill i)
      omega
  exact ⟨⟨v, hvt⟩, Subtype.ext (funext hv)⟩

lemma continuous_from_prefix {F : Bits → Bits}
    (hf : ∀ j x y, (∀ i < j + 1, x i = y i) → F x j = F y j) : Continuous F := by
  apply continuous_pi
  intro j
  let restrict : Bits → (Fin (j + 1) → ZMod 2) := fun x i => x i.val
  let extend : (Fin (j + 1) → ZMod 2) → Bits := fun x i => if hi : i < j + 1 then x ⟨i, hi⟩ else 0
  have he : (fun x => F x j) = (fun x => F (extend x) j) ∘ restrict := by
    funext x
    exact hf j x (extend (restrict x)) fun i hi => by simp only [extend, dif_pos hi, restrict]
  rw [he]
  exact continuous_of_discreteTopology.comp (continuous_pi fun i => continuous_apply i.val)

lemma continuous_on_bits (g : Tors 0 →+ Tors 0) (F : Bits → Bits)
    (hF : ∀ x, bitVec 0 (F x) = g (bitVec 0 x)) : Continuous F := by
  apply continuous_from_prefix
  intro j x y hxy
  have hx : ∀ i < j + 1, (bitVec 0 (x - y)).val i = 0 := by
    intro i hi
    change bit (x i - y i) = 0
    simp [hxy i hi]
  obtain ⟨v, hv⟩ := root_in_tors _ (j + 1) (bitVec_killed 0 _) hx
  have hh : bitVec 0 (F x) - bitVec 0 (F y) = (2 ^ (j + 1) : ℕ) • g v := by
    rw [hF, hF, ← map_sub, ← map_sub, ← hv, map_nsmul]
  have hh' := congrArg (fun a : Tors 0 => a.val j) hh
  change bit (F x j) - bit (F y j) = (2 ^ (j + 1) : ℕ) • (g v).val j at hh'
  rw [show (2 ^ (j + 1) : ℕ) • (g v).val j = 0 from (g v).property.1 j] at hh'
  exact bit_inj (sub_eq_zero.mp hh')

/- Push the kernel of doubling out along the chosen binary functional. -/
noncomputable def pushKernel (a : Bits →ₗ[ZMod 2] ZMod 2) : AddSubgroup (Tors 1) :=
  a.toAddMonoidHom.ker.map (bitVec 1)

lemma bitVec_mem_pushKernel (a : Bits →ₗ[ZMod 2] ZMod 2) (x : Bits) :
    bitVec 1 x ∈ pushKernel a ↔ a x = 0 := by
  change (∃ b ∈ a.toAddMonoidHom.ker, bitVec 1 b = bitVec 1 x) ↔ _
  simp only [(bitVec_inj 1).eq_iff]
  exact ⟨fun ⟨b, hb, he⟩ => he ▸ hb, fun hx => ⟨x, hx, rfl⟩⟩

abbrev Pushed (a : Bits →ₗ[ZMod 2] ZMod 2) := Tors 1 ⧸ pushKernel a

lemma pushKernel_le (a : Bits →ₗ[ZMod 2] ZMod 2) : pushKernel a ≤ doubleT.ker := by
  rintro _ ⟨x, _, rfl⟩
  exact Subtype.ext (funext fun i => bit_killed (x i))

noncomputable def project (a : Bits →ₗ[ZMod 2] ZMod 2) : Pushed a →+ Tors 0 :=
  QuotientAddGroup.lift (pushKernel a) doubleT (pushKernel_le a)

lemma project_surj (a : Bits →ₗ[ZMod 2] ZMod 2) : Function.Surjective (project a) := by
  intro x
  obtain ⟨y, hy⟩ := doubleT_surj x
  exact ⟨QuotientAddGroup.mk' (pushKernel a) y, hy⟩

lemma pushed_tors (a : Bits →ₗ[ZMod 2] ZMod 2) (x : Pushed a) : ∃ n : ℕ, 0 < n ∧ n • x = 0 := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective (pushKernel a) x
  obtain ⟨n, hn, hy⟩ := tors_exponent y
  exact ⟨n, hn, by rw [← map_nsmul, hy, map_zero]⟩

noncomputable def pushBits (a : Bits →ₗ[ZMod 2] ZMod 2) : Bits →+ Pushed a :=
  (QuotientAddGroup.mk' (pushKernel a)).comp (bitVec 1)

lemma pushBits_ker (a : Bits →ₗ[ZMod 2] ZMod 2) : (pushBits a).ker = a.toAddMonoidHom.ker := by
  ext x
  exact (QuotientAddGroup.eq_zero_iff _).trans (bitVec_mem_pushKernel a x)

lemma project_ker (a : Bits →ₗ[ZMod 2] ZMod 2) : (project a).ker = (pushBits a).range := by
  ext x
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective (pushKernel a) x
  constructor
  · intro hy
    have h2 : (2 : ℕ) • y = 0 := Subtype.ext (funext fun i => congrArg (fun z : Tors 0 => z.val i) (show doubleT y = 0 from hy))
    obtain ⟨b, rfl⟩ := bits_of_tors y h2
    exact ⟨b, rfl⟩
  · rintro ⟨b, hb⟩
    rw [← hb]
    exact Subtype.ext (funext fun i => bit_killed (b i))

lemma project_ker_finite (a : Bits →ₗ[ZMod 2] ZMod 2) : Finite (project a).ker := by
  have hFin : Finite (Bits ⧸ a.toAddMonoidHom.ker) :=
    Finite.of_equiv _ (QuotientAddGroup.quotientKerEquivRange a.toAddMonoidHom).symm.toEquiv
  have : Finite (Bits ⧸ (pushBits a).ker) := pushBits_ker a ▸ hFin
  rw [project_ker]
  exact Finite.of_equiv _ (QuotientAddGroup.quotientKerEquivRange (pushBits a)).toEquiv

lemma push_implies_zero (a : Bits →ₗ[ZMod 2] ZMod 2) (x : Pushed a) (y : Bits)
    (hx : (2 : ℕ) • x = 0) (hy : project a x = bitVec 0 y) : a y = 0 := by
  obtain ⟨w, rfl⟩ := QuotientAddGroup.mk'_surjective (pushKernel a) x
  have he : (2 : ℕ) • w = bitVec 1 y :=
    Subtype.ext (funext fun i => congrArg (fun z : Tors 0 => z.val i) hy)
  apply (bitVec_mem_pushKernel a y).mp
  rw [← he, ← QuotientAddGroup.eq_zero_iff]
  change QuotientAddGroup.mk' (pushKernel a) ((2 : ℕ) • w) = 0
  rwa [map_nsmul]

/- Composing a putative embedding with the finite-kernel projection gives
a continuous map of the binary socle with a large range inside the hyperplane. -/
lemma no_embedding (a : Bits →ₗ[ZMod 2] ZMod 2)
    (ha : ∀ f : C(Bits, Bits), 𝔠 ≤ #(Set.range f) → ∃ x, a (f x) = 1)
    (j : Tors 0 →+ Pushed a) (hj : Function.Injective j) : False := by
  classical
  let g := (project a).comp j
  have hkill (x : Bits) : (2 : ℕ) • g (bitVec 0 x) = 0 := by rw [← map_nsmul, bitVec_killed, map_zero]
  choose F hF using fun x => bits_of_tors (g (bitVec 0 x)) (hkill x)
  let f : C(Bits, Bits) := ⟨F, continuous_on_bits g F hF⟩
  let _ : Finite (project a).ker := project_ker_finite a
  let r : Bits → Set.range F := fun x => ⟨F x, x, rfl⟩
  have hr : Function.Surjective r := fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩
  let chooseRep := Function.surjInv hr
  have hRep (x : Bits) : F (chooseRep (r x)) = F x :=
    congrArg Subtype.val (Function.rightInverse_surjInv hr (r x))
  have hDiff (x : Bits) : j (bitVec 0 (x - chooseRep (r x))) ∈ (project a).ker := by
    change g (bitVec 0 (x - chooseRep (r x))) = 0
    rw [map_sub, map_sub, ← hF, ← hF, hRep, sub_self]
  let code : Bits → Set.range F × (project a).ker := fun x =>
    (r x, ⟨j (bitVec 0 (x - chooseRep (r x))), hDiff x⟩)
  have hCode : Function.Injective code := by
    intro x y he
    have he₁ : r x = r y := congrArg Prod.fst he
    have he₂ : j (bitVec 0 (x - chooseRep (r x))) = j (bitVec 0 (y - chooseRep (r y))) :=
      congrArg (fun z => (z.2 : Pushed a)) he
    have hh := bitVec_inj 0 (hj he₂)
    rw [he₁] at hh
    exact sub_left_inj.mp hh
  have hcard : 𝔠 ≤ #(Set.range F) := by
    by_contra! h
    have hc := mk_le_of_injective hCode
    rw [mk_bits, mk_prod, lift_id, lift_id] at hc
    exact (mul_lt_of_lt aleph0_lt_continuum.le h (lt_aleph0_of_finite _ |>.trans aleph0_lt_continuum)).not_ge hc
  obtain ⟨x, hx⟩ := ha f hcard
  have h₂ : (2 : ℕ) • j (bitVec 0 x) = 0 := by rw [← map_nsmul, bitVec_killed, map_zero]
  have hz := push_implies_zero a (j (bitVec 0 x)) (F x) h₂ (hF x).symm
  exact zero_ne_one (hz.symm.trans hx)

/- The character group uses the topology of pointwise convergence. Finite
abelian duality and finite-coordinate neighborhoods suffice for its bidual. -/
section Dual

abbrev Char (A : Type) [AddCommGroup A] := A →+ AC

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

instance charTopology : TopologicalSpace (Char A) :=
  TopologicalSpace.induced ((↑) : Char A → A → AC) inferInstance

lemma char_inducing : Topology.IsInducing ((↑) : Char A → A → AC) := ⟨rfl⟩

lemma eval_cont (x : A) : Continuous (fun f : Char A => f x) :=
  (continuous_apply x).comp char_inducing.continuous

instance : IsTopologicalAddGroup (Char A) where
  continuous_add := char_inducing.continuous_iff.mpr (continuous_pi fun x =>
    ((eval_cont x).comp continuous_fst).add ((eval_cont x).comp continuous_snd))
  continuous_neg := char_inducing.continuous_iff.mpr (continuous_pi fun x => (eval_cont x).neg)

lemma char_embed : Topology.IsEmbedding ((↑) : Char A → A → AC) :=
  ⟨char_inducing, DFunLike.coe_injective⟩

instance : T2Space (Char A) := char_embed.t2Space

instance : CompactSpace (Char A) :=
  (show Topology.IsClosedEmbedding ((↑) : Char A → A → AC) from
    ⟨char_embed, AddMonoidHom.isClosed_range_coe A AC⟩).compactSpace

lemma eval_finite {x : A} {n : ℕ} (_hn : 0 < n) (hx : n • x = 0) :
    Continuous (fun f : Char A => (⟨f x, show n • f x = 0 by rw [← map_nsmul, hx, map_zero]⟩ :
      {v : AC // n • v = 0})) :=
  (eval_cont x).subtype_mk _

lemma char_zero_open {x : A} (hx : ∃ n : ℕ, 0 < n ∧ n • x = 0) :
    IsOpen {f : Char A | f x = 0} := by
  obtain ⟨n, hn, hx⟩ := hx
  have : Finite {v : AC // n • v = 0} := AddCircle.finite_torsion (1 : ℝ) hn
  convert (isOpen_discrete ({⟨0, nsmul_zero n⟩} : Set {v : AC // n • v = 0})).preimage (eval_finite hn hx) using 1
  ext f
  simp

lemma char_tot_disc (hA : ∀ x : A, ∃ n : ℕ, 0 < n ∧ n • x = 0) :
    TotallyDisconnectedSpace (Char A) := by
  apply (totallyDisconnectedSpace_iff _).mpr
  intro S _ hS f hf g hg
  ext x
  obtain ⟨n, hn, hx⟩ := hA x
  have : Finite {v : AC // n • v = 0} := AddCircle.finite_torsion (1 : ℝ) hn
  have hsub := (isTotallyDisconnected_of_totallyDisconnectedSpace (Set.univ : Set {v : AC // n • v = 0}))
    ( _ '' S) (Set.subset_univ _) (hS.image _ (eval_finite hn hx).continuousOn)
  exact congrArg Subtype.val (hsub ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩)

lemma char_extend (f : A →+ B) (hf : Function.Injective f) :
    Function.Surjective (fun g : Char B => g.comp f) := by
  intro g
  obtain ⟨h, hh⟩ := (Module.Baer.of_divisible AC).injective.out
    f.toIntLinearMap hf g.toIntLinearMap
  exact ⟨h.toAddMonoidHom, AddMonoidHom.ext hh⟩

lemma finite_closure (hA : ∀ x : A, ∃ n : ℕ, 0 < n ∧ n • x = 0) (S : Finset A) :
    Finite (AddSubgroup.closure (S : Set A)) := by
  apply AddCommGroup.finite_of_fg_isAddTorsion
  intro x
  obtain ⟨n, hn, hz⟩ := hA x.val
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, Subtype.ext hz⟩

noncomputable def circleUnit : AC →+ Additive ℂˣ where
  toFun a := Additive.ofMul (Circle.toUnits (AddCircle.toCircle a))
  map_zero' := by simp
  map_add' a b := by
    change Additive.ofMul (Circle.toUnits (AddCircle.toCircle (a + b))) = _
    rw [AddCircle.toCircle_add, map_mul]
    rfl

lemma circleUnit_inj : Function.Injective circleUnit := by
  intro a b h
  apply AddCircle.injective_toCircle one_ne_zero
  apply Subtype.ext
  exact congrArg (fun u : Additive ℂˣ => (u.toMul : ℂ)) h

lemma circleUnit_surj_of_torsion (u : ℂˣ) {n : ℕ} (hn : 0 < n) (hu : u ^ n = 1) :
    ∃ x : AC, (circleUnit x).toMul = u := by
  have hnrm : ‖(u : ℂ)‖ = 1 := Complex.norm_eq_one_of_pow_eq_one
    (by exact congrArg (fun x : ℂˣ => (x : ℂ)) hu) hn.ne'
  obtain ⟨x, hx⟩ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).surjective
    ⟨(u : ℂ), by simpa only [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_iff_norm, sub_zero] using hnrm⟩
  use x
  apply Units.ext
  change (AddCircle.toCircle x : ℂ) = (u : ℂ)
  rw [← AddCircle.homeomorphCircle_apply one_ne_zero, hx]

noncomputable def unitsChar (f : Char A) : Multiplicative A →* ℂˣ :=
  (circleUnit.comp f).toMultiplicative

lemma unitsChar_injective : Function.Injective (unitsChar (A := A)) := by
  intro f g h
  ext x
  exact circleUnit_inj (congrArg (fun z : Multiplicative A →* ℂˣ => Additive.ofMul (z (Multiplicative.ofAdd x))) h)

lemma unitsChar_surj (hA : ∀ x : A, ∃ n : ℕ, 0 < n ∧ n • x = 0) :
    Function.Surjective (unitsChar (A := A)) := by
  intro f
  have hx (a : A) : ∃ u : AC, (circleUnit u).toMul = f (Multiplicative.ofAdd a) := by
    obtain ⟨n, hn, hz⟩ := hA a
    apply circleUnit_surj_of_torsion _ hn
    rw [← map_pow]
    exact (congrArg (fun w : A => f (Multiplicative.ofAdd w)) hz).trans (map_one f)
  choose g hg using hx
  refine ⟨⟨⟨g, ?_⟩, ?_⟩, MonoidHom.ext hg⟩
  · apply circleUnit_inj
    change Additive.ofMul ((circleUnit (g 0)).toMul) = circleUnit 0
    rw [hg, circleUnit.map_zero]
    exact congrArg Additive.ofMul (map_one f)
  · intro x y
    apply circleUnit_inj
    change Additive.ofMul ((circleUnit (g (x + y))).toMul) = _
    rw [map_add, hg]
    exact congrArg Additive.ofMul ((map_mul f (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)).trans
      (congrArg₂ (· * ·) (hg x).symm (hg y).symm))

lemma finite_tors (A : Type) [AddCommGroup A] [Finite A] (x : A) :
    ∃ n : ℕ, 0 < n ∧ n • x = 0 :=
  ⟨addOrderOf x, (isOfFinAddOrder_of_finite x).addOrderOf_pos, addOrderOf_nsmul_eq_zero x⟩

noncomputable def unitsCharHom : Multiplicative (Char A) →* (Multiplicative A →* ℂˣ) where
  toFun f := unitsChar f.toAdd
  map_one' := by
    apply MonoidHom.ext
    intro i
    change (circleUnit (0 : AC)).toMul = 1
    rw [map_zero]
    rfl
  map_mul' f g := by
    apply MonoidHom.ext
    intro i
    change (circleUnit (f.toAdd i.toAdd + g.toAdd i.toAdd)).toMul =
      (circleUnit (f.toAdd i.toAdd)).toMul * (circleUnit (g.toAdd i.toAdd)).toMul
    rw [map_add]
    rfl

noncomputable def unitsCharMulEquiv [Finite A] : Multiplicative (Char A) ≃* (Multiplicative A →* ℂˣ) :=
  MulEquiv.ofBijective unitsCharHom ⟨unitsChar_injective, unitsChar_surj (finite_tors A)⟩

lemma finite_eval [Finite A] (f : Char (Char A)) : ∃ a : A, ∀ g : Char A, f g = g a := by
  let eta : (Multiplicative A →* ℂˣ) →* ℂˣ := (unitsChar f).comp (unitsCharMulEquiv (A := A)).symm.toMonoidHom
  let a := CommGroup.monoidHomMonoidHomEquiv (Multiplicative A) ℂ eta
  refine ⟨a.toAdd, fun g => circleUnit_inj ?_⟩
  have h := CommGroup.apply_monoidHomMonoidHomEquiv ℂ (unitsChar g) eta
  change (circleUnit (g a.toAdd)).toMul = eta (unitsChar g) at h
  rw [show eta (unitsChar g) = (circleUnit (f g)).toMul by
    change unitsChar f ((unitsCharMulEquiv (A := A)).symm
      (unitsCharMulEquiv (A := A) (Multiplicative.ofAdd g))) = _
    rw [MulEquiv.symm_apply_apply]; rfl] at h
  exact congrArg Additive.ofMul h.symm

lemma separate_chars (hA : ∀ x : A, ∃ n : ℕ, 0 < n ∧ n • x = 0) {x : A} (hx : x ≠ 0) :
    ∃ f : Char A, f x ≠ 0 := by
  classical
  let S := ({x} : Finset A)
  let B := AddSubgroup.closure (S : Set A)
  have : Finite B := finite_closure hA S
  let b : B := ⟨x, AddSubgroup.subset_closure (by simp [S])⟩
  have hb : Multiplicative.ofAdd b ≠ 1 := fun h => hx (congrArg (fun t : Multiplicative B => t.toAdd.val) h)
  obtain ⟨g, hg⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Multiplicative B) ℂ hb
  obtain ⟨f, rfl⟩ := unitsChar_surj (finite_tors B) g
  obtain ⟨F, hF⟩ := char_extend B.subtype Subtype.val_injective f
  refine ⟨F, fun h => hg ?_⟩
  change (circleUnit (f b)).toMul = 1
  rw [← hF]
  change (circleUnit (F x)).toMul = 1
  simp [h]

lemma eval_all (hA : ∀ x : A, ∃ n : ℕ, 0 < n ∧ n • x = 0) (f : Char (Char A))
    (hf : Continuous f) : ∃ a : A, ∀ g : Char A, f g = g a := by
  classical
  let arc := Circle.centeredArc (Real.pi / 2)
  let W : Set (Char A) := {g | AddCircle.toCircle (f g) ∈ arc}
  have hW : IsOpen W := (Circle.isOpen_centeredArc _).preimage (AddCircle.continuous_toCircle.comp hf)
  obtain ⟨U, hU, hWU⟩ := isOpen_induced_iff.mp hW
  have h0 : ((↑) : Char A → A → AC) 0 ∈ U := by
    change (0 : Char A) ∈ ((↑) : Char A → A → AC) ⁻¹' U
    rw [hWU]
    change AddCircle.toCircle (f 0) ∈ Circle.centeredArc (Real.pi / 2)
    rw [map_zero, AddCircle.toCircle_zero, Circle.mem_centeredArc (by linarith [Real.pi_pos])]
    simpa using (half_pos Real.pi_pos)
  obtain ⟨S, v, hV, hv⟩ := isOpen_pi_iff.mp hU _ h0
  let B := AddSubgroup.closure (S : Set A)
  have : Finite B := finite_closure hA S
  let restrict : Char A →+ Char B := AddMonoidHom.domRestrictHom B.toAddSubmonoid AC
  have hs : Function.Surjective restrict := char_extend B.subtype Subtype.val_injective
  have hK : restrict.ker ≤ f.ker := by
    intro x hx
    change f x = 0
    apply AddCircle.injective_toCircle one_ne_zero
    rw [AddCircle.toCircle_zero]
    apply Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two
    intro n _
    rw [← AddCircle.toCircle_nsmul, ← map_nsmul]
    change n • x ∈ W
    rw [← hWU]
    apply hv
    intro s hs
    have hxs : x s = 0 := DFunLike.congr_fun (show restrict x = 0 from hx) ⟨s, AddSubgroup.subset_closure hs⟩
    simpa [hxs] using (hV s hs).2
  let fB := restrict.liftOfSurjective hs ⟨f, hK⟩
  obtain ⟨b, hb⟩ := finite_eval fB
  refine ⟨b.val, fun g => ?_⟩
  have h := hb (restrict g)
  have he : fB (restrict g) = f g := by simp [fB]
  rw [he] at h
  exact h

end Dual

section Recover

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

lemma char_ext_point (hA : ∀ x : A, ∃ n : ℕ, 0 < n ∧ n • x = 0) (x y : A)
    (h : ∀ f : Char A, f x = f y) : x = y := by
  by_contra hn
  obtain ⟨f, hf⟩ := separate_chars hA (sub_ne_zero.mpr hn)
  exact hf (by rw [map_sub, h, sub_self])

lemma recover_injection
    (hA : ∀ x : A, ∃ n : ℕ, 0 < n ∧ n • x = 0)
    (hB : ∀ x : B, ∃ n : ℕ, 0 < n ∧ n • x = 0)
    (f : Char A →+ Char B) (hf : Continuous f) (hs : Function.Surjective f) :
    ∃ g : B →+ A, Function.Injective g := by
  let eval (b : B) : Char B →+ AC := ⟨⟨fun h => h b, rfl⟩, fun h k => rfl⟩
  choose g hg using fun b => eval_all hA ((eval b).comp f) ((eval_cont b).comp hf)
  have he (b : B) (h : Char A) : h (g b) = f h b := (hg b h).symm
  refine ⟨⟨⟨g, ?_⟩, ?_⟩, ?_⟩
  · exact char_ext_point hA _ _ fun h => by simp [he]
  · exact fun x y => char_ext_point hA _ _ fun h => by simp [he]
  · intro x y hxy
    apply char_ext_point hB
    intro h
    obtain ⟨k, rfl⟩ := hs h
    change g x = g y at hxy
    rw [← he, ← he, hxy]

def dualComp (p : A →+ B) : Char B →+ Char A where
  toFun f := f.comp p
  map_zero' := rfl
  map_add' _ _ := rfl

lemma dualComp_inj (p : A →+ B) (hp : Function.Surjective p) : Function.Injective (dualComp p) := by
  intro f g h
  ext y
  obtain ⟨x, rfl⟩ := hp y
  exact DFunLike.congr_fun h x

lemma dualComp_cont (p : A →+ B) : Continuous (dualComp p) :=
  char_inducing.continuous_iff.mpr (continuous_pi fun x => eval_cont (p x))

lemma dualComp_open (p : A →+ B) (hp : Function.Surjective p) [Finite p.ker]
    (hA : ∀ x : A, ∃ n : ℕ, 0 < n ∧ n • x = 0) : IsOpen ((dualComp p).range : Set (Char A)) := by
  have he : ((dualComp p).range : Set (Char A)) = ⋂ k : p.ker, {f | f k.val = 0} := by
    ext f
    constructor
    · rintro ⟨g, rfl⟩
      exact Set.mem_iInter.mpr fun k => by
        change g (p k.val) = 0
        rw [show p k.val = 0 from k.property, map_zero]
    · intro hf
      have hker : p.ker ≤ f.ker := fun x hx => Set.mem_iInter.mp hf ⟨x, hx⟩
      exact ⟨p.liftOfSurjective hp ⟨f, hker⟩, AddMonoidHom.ext (by simp [dualComp])⟩
  rw [he]
  exact isOpen_iInter_of_finite fun k => char_zero_open (hA k.val)

lemma no_profinite_quotient
    (h : ∀ (G : Type) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
      (H : Subgroup G), IsOpen (H : Set G) →
      ∃ K : Subgroup G, IsClosed (K : Set G) ∧
        ∃ e : H ≃* G ⧸ K, Continuous e ∧ Continuous e.symm) : False := by
  obtain ⟨a, ha⟩ := exists_detection
  let p := project a
  have hA : ∀ x : Pushed a, ∃ n : ℕ, 0 < n ∧ n • x = 0 := pushed_tors a
  have hB : ∀ x : Tors 0, ∃ n : ℕ, 0 < n ∧ n • x = 0 := tors_exponent
  let G := Multiplicative (Char (Pushed a))
  let _ : TotallyDisconnectedSpace G := char_tot_disc hA
  let _ : Finite p.ker := project_ker_finite a
  let H : Subgroup G := (dualComp p).range.toSubgroup
  have hOpen : IsOpen (H : Set G) := dualComp_open p (project_surj a) hA
  obtain ⟨K, _, e, _, he⟩ := h G H hOpen
  let j : Multiplicative (Char (Tors 0)) →* H := (dualComp p).rangeRestrict.toMultiplicative
  have hj : Continuous j := (dualComp_cont p).subtype_mk _
  let u : Multiplicative (Char (Tors 0)) ≃* H := MulEquiv.ofBijective j ⟨fun _ _ hxy => dualComp_inj p (project_surj a) (congrArg Subtype.val hxy),
    fun ⟨_, z, hz⟩ => ⟨z, Subtype.ext hz⟩⟩
  have hu : Continuous u.symm :=
    (u.toEquiv.toHomeomorphOfContinuousClosed hj hj.isClosedMap).symm.continuous
  let s : G →* Multiplicative (Char (Tors 0)) := u.symm.toMonoidHom.comp (e.symm.toMonoidHom.comp (QuotientGroup.mk' K))
  have hs : Continuous s := hu.comp (he.comp QuotientGroup.continuous_mk)
  have hS : Function.Surjective s := u.symm.surjective.comp (e.symm.surjective.comp (QuotientGroup.mk'_surjective K))
  obtain ⟨v, hv⟩ := recover_injection hA hB s.toAdditive hs hS
  exact no_embedding a ha v hv

end Recover

end OMA.X_mo_270227

open OMA.X_mo_270227 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_270227.main) := no_profinite_quotient
