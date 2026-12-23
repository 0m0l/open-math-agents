import OMAStatements.S_mo_424418
import Mathlib

namespace OMA.S_mo_424418

open Function Polynomial IntermediateField
open scoped BigOperators

noncomputable def fro : K ≃ₐ[F] K :=
  FiniteField.frobeniusAlgEquivOfAlgebraic F K

lemma fro_nat (n : ℕ) (x : K) : (fro ^ n) x = x ^ (2 ^ n) := by
  rw [AlgEquiv.coe_pow]
  simpa [fro, ZMod.card] using
    congrFun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate F K n) x

lemma fro_apply (x : K) : fro x = x ^ 2 := by simpa using fro_nat 1 x

lemma fro_add (i j : ℤ) (x : K) :
    (fro ^ (i + j)) x = (fro ^ i) ((fro ^ j) x) := by
  rw [zpow_add, AlgEquiv.mul_apply]

lemma fro_add_nat (i j : ℕ) (x : K) :
    (fro ^ (i + j)) x = (fro ^ i) ((fro ^ j) x) := by
  rw [pow_add, AlgEquiv.mul_apply]

lemma fro_fix_add (n : ℕ) (i : ℤ) {x : K} (hx : (fro ^ n) x = x) :
    (fro ^ (i + (n : ℤ))) x = (fro ^ i) x := by
  rw [fro_add, zpow_natCast, hx]

noncomputable def fixed (n : ℕ) : IntermediateField F K where
  toSubalgebra := AlgHom.equalizer (fro ^ n).toAlgHom (AlgHom.id F K)
  inv_mem' := by
    intro x hx
    change (fro ^ n) x = x at hx
    change (fro ^ n) x⁻¹ = x⁻¹
    rw [map_inv₀, hx]

lemma mem_fixed {n : ℕ} {x : K} : x ∈ fixed n ↔ (fro ^ n) x = x := Iff.rfl

lemma fixed_periodic {n : ℕ} {x : K} : x ∈ fixed n ↔ IsPeriodicPt fro n x := by
  rw [mem_fixed, IsPeriodicPt, IsFixedPt, AlgEquiv.coe_pow]

lemma fixed_le_of_dvd {n m : ℕ} (h : n ∣ m) : fixed n ≤ fixed m := by
  intro x hx
  exact fixed_periodic.mpr ((fixed_periodic.mp hx).trans_dvd h)

lemma fro_mem_fixed {n : ℕ} {x : K} (hx : x ∈ fixed n) (i : ℤ) :
    (fro ^ i) x ∈ fixed n := by
  change (fro ^ n) ((fro ^ i) x) = (fro ^ i) x
  rw [← zpow_natCast, ← fro_add, add_comm, fro_fix_add n i (mem_fixed.mp hx)]

lemma fro_mod {n : ℕ} {x : K} (hx : x ∈ fixed n) (m : ℕ) :
    (fro ^ (m % n)) x = (fro ^ m) x := by
  simpa only [AlgEquiv.coe_pow] using (fixed_periodic.mp hx).iterate_mod_apply m

lemma fixed_eq_rootSet {n : ℕ} (hn : 0 < n) :
    (fixed n : Set K) = (X ^ (2 ^ n) - X : K[X]).rootSet K := by
  ext x
  have hp := FiniteField.X_pow_card_pow_sub_X_ne_zero K (p := 2) hn.ne' (by decide)
  simp [mem_fixed, fro_nat, Polynomial.mem_rootSet_of_ne hp, sub_eq_zero]

lemma finite_fixed {n : ℕ} (hn : 0 < n) : Finite (fixed n) := by
  change Finite ↥(fixed n : Set K)
  rw [fixed_eq_rootSet hn]
  exact (Polynomial.rootSet_finite _ _).to_subtype

lemma card_fixed {n : ℕ} (hn : 0 < n) : Nat.card (fixed n) = 2 ^ n := by
  classical
  let := finite_fixed hn
  refine le_antisymm ?_ ?_
  · change Nat.card ↥(fixed n : Set K) ≤ _
    rw [fixed_eq_rootSet hn, Nat.card_coe_set_eq]
    exact (Polynomial.ncard_rootSet_le (X ^ (2 ^ n) - X : K[X]) K).trans
      (FiniteField.X_pow_card_pow_sub_X_natDegree_eq K (p := 2) hn.ne' (by decide)).le
  · let ι : GaloisField 2 n →ₐ[F] K := IsAlgClosed.lift
    let := Fintype.ofFinite (GaloisField 2 n)
    have hcard : Fintype.card (GaloisField 2 n) = 2 ^ n := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card 2 n hn.ne']
    have hmem (a : GaloisField 2 n) : ι a ∈ fixed n := by
      rw [mem_fixed, fro_nat, ← map_pow, ← hcard, FiniteField.pow_card]
    rw [← hcard, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective (fun a => (⟨ι a, hmem a⟩ : fixed n))
      (fun _ _ h => ι.injective (congrArg Subtype.val h))

lemma local_fro_nat (E : IntermediateField F K) (n : ℕ) (x : E) :
    ((FiniteField.frobeniusAlgEquivOfAlgebraic F E ^ n) x : K) = (fro ^ n) x := by
  rw [fro_nat, AlgEquiv.coe_pow]
  rw [show (⇑(FiniteField.frobeniusAlgEquivOfAlgebraic F E))^[n] x = x ^ (2 ^ n) by
    simpa [ZMod.card] using
      congrFun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate F E n) x]
  exact map_pow E.val x _

lemma fixed_iff_degree_dvd (x : K) (n : ℕ) :
    x ∈ fixed n ↔ (minpoly F x).natDegree ∣ n := by
  let E := F⟮x⟯
  have hx : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  let : FiniteDimensional F E := IntermediateField.adjoin.finiteDimensional hx
  let : Finite E := Module.finite_of_finite F
  rw [← IntermediateField.adjoin.finrank hx, ← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic F E,
    orderOf_dvd_iff_pow_eq_one]
  constructor
  · intro hn
    have hle : E ≤ fixed n := IntermediateField.adjoin_simple_le_iff.mpr hn
    ext y
    change ((FiniteField.frobeniusAlgEquivOfAlgebraic F E ^ n) y : K) = (y : K)
    rw [local_fro_nat]
    exact mem_fixed.mp (hle y.property)
  · intro h
    let y : E := ⟨x, IntermediateField.mem_adjoin_simple_self F x⟩
    have hh := congrArg (fun e : E ≃ₐ[F] E => (e y : K)) h
    rw [local_fro_nat] at hh
    exact mem_fixed.mpr hh

lemma degree_pos (x : K) : 0 < (minpoly F x).natDegree :=
  minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral x)

lemma exists_fixed (x : K) : ∃ n : ℕ, 0 < n ∧ x ∈ fixed n :=
  ⟨_, degree_pos x, (fixed_iff_degree_dvd x _).mpr dvd_rfl⟩

lemma same_poly_fro {x y : K} (h : minpoly F x = minpoly F y) :
    ∃ j : ℕ, (fro ^ j) y = x := by
  let n := (minpoly F x).natDegree
  let := finite_fixed (degree_pos x)
  let a : fixed n := ⟨x, (fixed_iff_degree_dvd x n).mpr dvd_rfl⟩
  let b : fixed n := ⟨y, (fixed_iff_degree_dvd y n).mpr (by rw [← h])⟩
  have hab : minpoly F a = minpoly F b := by
    rwa [← minpoly.algHom_eq (fixed n).val (fixed n).val.injective a,
      ← minpoly.algHom_eq (fixed n).val (fixed n).val.injective b]
  obtain ⟨e, he⟩ := ((Normal.minpoly_eq_iff_mem_orbit (F := F) (E := fixed n)).mp hab)
  obtain ⟨j, rfl⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F (fixed n)).2 e
  refine ⟨j, ?_⟩
  change ((FiniteField.frobeniusAlgEquivOfAlgebraic F (fixed n) ^ j.val) b) = a at he
  rw [← local_fro_nat (fixed n) j.val b]
  exact congrArg Subtype.val he


lemma local_coord {n : ℕ} (hn : 0 < n) :
    ∃ l : fixed n →ₗ[F] F, ∀ x : fixed n, x ≠ 0 →
      ∃ i : Fin n, l ⟨(fro ^ i.val) x, by
        simpa only [zpow_natCast] using fro_mem_fixed x.property (i.val : ℤ)⟩ ≠ 0 := by
  classical
  let E := fixed n
  let : Finite E := finite_fixed hn
  let b := IsGalois.normalBasis F E
  let l : E →ₗ[F] F := (Finsupp.lapply (1 : E ≃ₐ[F] E)).comp b.repr.toLinearMap
  have hcoord (e : E ≃ₐ[F] E) (x : E) : l (e x) = b.repr x e⁻¹ := by
    have he : l.comp e.toLinearMap = (Finsupp.lapply e⁻¹).comp b.repr.toLinearMap := by
      apply b.ext
      intro i
      have hb : e (b i) = b (e * i) := by
        change e (IsGalois.normalBasis F E i) = IsGalois.normalBasis F E (e * i)
        rw [IsGalois.normalBasis_apply i, IsGalois.normalBasis_apply (e * i), AlgEquiv.mul_apply]
      change b.repr (e (b i)) 1 = b.repr (b i) e⁻¹
      rw [hb, b.repr_self, b.repr_self, Finsupp.single_apply, Finsupp.single_apply]
      have hpred : e * i = 1 ↔ i = e⁻¹ := mul_eq_one_iff_eq_inv'
      simp [hpred]
    exact DFunLike.congr_fun he x
  refine ⟨l, fun x hx => ?_⟩
  by_contra! h
  apply hx
  apply b.repr.injective
  ext e
  rw [map_zero, Finsupp.zero_apply, ← inv_inv e, ← hcoord]
  obtain ⟨j, hj⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F E).surjective e⁻¹
  rw [← hj]
  convert h ⟨j.val % n, Nat.mod_lt _ hn⟩ using 2
  apply Subtype.ext
  rw [local_fro_nat]
  exact (fro_mod x.property j.val).symm

def LocalCoord (n : ℕ) (l : K → F) : Prop :=
  (∀ x y : fixed n, l (↑(x + y)) = l x + l y) ∧
  (∀ x : fixed n, x ≠ 0 → ∃ i : Fin n, l ((fro ^ i.val) x) ≠ 0)

def GlobalCoord (l : K → F) : Prop :=
  (∀ x y : K, l (x + y) = l x + l y) ∧
  (∀ x : K, x ≠ 0 → ∃ i : ℕ, l ((fro ^ i) x) ≠ 0)

lemma local_coord_mono {n m : ℕ} (hn : 0 < n) (hd : n ∣ m) {l : K → F}
    (hl : LocalCoord m l) : LocalCoord n l := by
  let ι := IntermediateField.inclusion (fixed_le_of_dvd hd)
  refine ⟨fun x y => hl.1 (ι x) (ι y), fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := hl.2 (ι x) fun h => hx (ι.injective (h.trans (map_zero ι).symm))
  change l ((fro ^ i.val) x) ≠ 0 at hi
  exact ⟨⟨i.val % n, Nat.mod_lt _ hn⟩, by simpa only [fro_mod x.property] using hi⟩

lemma exists_local_coord {n : ℕ} (hn : 0 < n) : ∃ l, LocalCoord n l := by
  classical
  obtain ⟨l, hl⟩ := local_coord hn
  let L : K → F := fun x => if hx : x ∈ fixed n then l ⟨x, hx⟩ else 0
  have hL (x : fixed n) : L x = l x := dif_pos x.property
  refine ⟨L, ⟨fun x y => by rw [hL, hL, hL, map_add], fun x hx => ?_⟩⟩
  obtain ⟨i, hi⟩ := hl x hx
  let u : fixed n := ⟨(fro ^ i.val) x, by
    simpa only [zpow_natCast] using fro_mem_fixed x.property (i.val : ℤ)⟩
  refine ⟨i, ?_⟩
  change L (u : K) ≠ 0
  rw [hL]
  exact hi

section
local instance : TopologicalSpace F := ⊥
local instance : DiscreteTopology F := ⟨rfl⟩

lemma localCoord_closed {n : ℕ} (hn : 0 < n) :
    IsClosed {l : K → F | LocalCoord n l} := by
  let := finite_fixed hn
  let C : Set (fixed n → F) := {l |
    (∀ x y : fixed n, l (x + y) = l x + l y) ∧
    (∀ x : fixed n, x ≠ 0 → ∃ i : Fin n, l ⟨(fro ^ i.val) x, by
      simpa only [zpow_natCast] using fro_mem_fixed x.property (i.val : ℤ)⟩ ≠ 0)}
  let restrict : (K → F) → (fixed n → F) := fun l x => l x
  have hrestrict : Continuous restrict :=
    continuous_pi fun x => continuous_apply (x : K)
  exact (isClosed_discrete C).preimage hrestrict

lemma compact_coord (C : Set (K → F)) (hc : IsClosed C) {r : ℕ} (hr : 0 < r)
    (hfin : ∀ n : ℕ, 0 < n → r ∣ n → ∃ l ∈ C, LocalCoord n l) :
    ∃ l ∈ C, GlobalCoord l := by
  classical
  let T (i : ℕ) : Set (K → F) := {l | LocalCoord (i + 1) l}
  have hclosed (i : ℕ) : IsClosed (T i) := localCoord_closed (Nat.succ_pos i)
  have hnonempty (u : Finset ℕ) : (C ∩ ⋂ i ∈ u, T i).Nonempty := by
    let m := ∏ i ∈ u, (i + 1)
    have hm : 0 < m := Finset.prod_pos fun i _ => Nat.succ_pos i
    obtain ⟨l, hlC, hl⟩ := hfin (r * m) (Nat.mul_pos hr hm) (dvd_mul_right r m)
    refine ⟨l, hlC, Set.mem_iInter₂.mpr fun i hi => ?_⟩
    exact local_coord_mono (Nat.succ_pos i)
      ((Finset.dvd_prod_of_mem (fun i => i + 1) hi).trans (dvd_mul_left m r)) hl
  obtain ⟨l, hlC, hl⟩ := (hc.isCompact.inter_iInter_nonempty T hclosed hnonempty)
  have hall (n : ℕ) (hn : 0 < n) : LocalCoord n l := by
    cases n with
    | zero => omega
    | succ i => exact Set.mem_iInter.mp hl i
  refine ⟨l, hlC, ⟨fun x y => ?_, fun x hx => ?_⟩⟩
  · obtain ⟨n, hn, hxn⟩ := exists_fixed x
    obtain ⟨m, hm, hym⟩ := exists_fixed y
    exact (hall (n * m) (Nat.mul_pos hn hm)).1
      ⟨x, fixed_le_of_dvd (dvd_mul_right n m) hxn⟩
      ⟨y, fixed_le_of_dvd (dvd_mul_left m n) hym⟩
  · obtain ⟨n, hn, hxn⟩ := exists_fixed x
    obtain ⟨i, hi⟩ := (hall n hn).2 ⟨x, hxn⟩ fun h => hx (congrArg Subtype.val h)
    exact ⟨i, hi⟩

lemma exists_global_coord : ∃ l : K → F, GlobalCoord l := by
  obtain ⟨l, _, hl⟩ := compact_coord Set.univ isClosed_univ (r := 1) (by decide) fun n hn _ => by
    obtain ⟨l, hl⟩ := exists_local_coord hn
    exact ⟨l, Set.mem_univ _, hl⟩
  exact ⟨l, hl⟩

end


lemma residue_cast (n : ℕ) (hn : 0 < n) (k : ℤ) :
    ((residue n hn k).val : ℤ) = k % (n : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hn.ne'))

lemma residue_fin {n : ℕ} (hn : 0 < n) (i : Fin n) :
    residue n hn (i.val : ℤ) = i := by
  apply Fin.ext
  have h := residue_cast n hn (i.val : ℤ)
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr i.isLt)] at h
  exact Int.ofNat_inj.mp h

lemma period_residue {s : ℤ → F} {n : ℕ} (hn : 0 < n) (hs : IsPeriod s n) (k : ℤ) :
    s ((residue n hn k).val : ℤ) = s k := by
  rw [residue_cast, ← (hs.int_mul (k / (n : ℤ))) (k % (n : ℤ))]
  exact congrArg s (by simpa using Int.emod_add_ediv_mul k (n : ℤ))

lemma residue_period (n : ℕ) (hn : 0 < n) (k : ℤ) :
    residue n hn (k + n) = residue n hn k := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [residue_cast, residue_cast, Int.add_emod_right]

noncomputable def encoded (l : K → F) (x : K) (k : ℤ) : F := l ((fro ^ (-k)) x)

lemma encoded_shift (l : K → F) (x : K) (j k : ℤ) :
    encoded l ((fro ^ j) x) k = encoded l x (k - j) := by
  rw [encoded, encoded, ← fro_add, neg_sub, sub_eq_neg_add]

lemma encoded_period {n : ℕ} {x : K} (l : K → F) (hx : x ∈ fixed n) :
    IsPeriod (encoded l x) n := by
  intro k
  have h := encoded_shift l x n (k + n)
  rw [zpow_natCast, mem_fixed.mp hx, add_sub_cancel_right] at h
  exact h

lemma coord_zero {l : K → F} (h : ∀ x y : K, l (x + y) = l x + l y) : l 0 = 0 := by
  have h0 : l 0 + 0 = l 0 + l 0 := by simpa using h 0 0
  exact (add_left_cancel h0).symm

lemma encoded_injective {l : K → F} (hl : GlobalCoord l) :
    Injective (encoded l) := by
  intro x y hxy
  by_contra h
  obtain ⟨i, hi⟩ := hl.2 (x - y) (sub_ne_zero.mpr h)
  let L : K →+ F :=
    { toFun := l
      map_zero' := coord_zero hl.1
      map_add' := hl.1 }
  apply hi
  change L ((fro ^ i) (x - y)) = 0
  rw [map_sub, map_sub, sub_eq_zero]
  simpa [L, encoded] using congrFun hxy (-(i : ℤ))

lemma encoded_period_iff {l : K → F} (hl : GlobalCoord l) (x : K) (n : ℕ) :
    IsPeriod (encoded l x) n ↔ x ∈ fixed n := by
  refine ⟨fun h => mem_fixed.mpr ?_, encoded_period l⟩
  apply encoded_injective hl
  funext k
  rw [← zpow_natCast, encoded_shift]
  have hh := h (k - (n : ℤ))
  rw [sub_add_cancel] at hh
  exact hh.symm

lemma encoded_block_bijective {l : K → F} (hl : GlobalCoord l) (n : ℕ) (hn : 0 < n) :
    Bijective (fun (x : fixed n) (i : Fin n) => encoded l x i.val) := by
  classical
  let := finite_fixed hn
  let := Fintype.ofFinite (fixed n)
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨fun x y he => Subtype.ext (encoded_injective hl ?_), ?_⟩
  · funext k
    rw [← period_residue hn (encoded_period l x.property) k,
      ← period_residue hn (encoded_period l y.property) k]
    exact congrFun he (residue n hn k)
  · rw [← Nat.card_eq_fintype_card, card_fixed hn, Fintype.card_fun, Fintype.card_fin, ZMod.card]

noncomputable def encodeStream (l : K → F) (x : K) : Stream :=
  ⟨encoded l x, by
    obtain ⟨n, hn, hx⟩ := exists_fixed x
    exact ⟨n, hn, encoded_period l hx⟩⟩

lemma encodeStream_bijective {l : K → F} (hl : GlobalCoord l) :
    Bijective (encodeStream l) := by
  refine ⟨fun x y h => encoded_injective hl (congrArg Subtype.val h), fun s => ?_⟩
  obtain ⟨n, hn, hp⟩ := s.property
  obtain ⟨x, hx⟩ := (encoded_block_bijective hl n hn).surjective (fun i => s.val i.val)
  use x
  apply Subtype.ext
  funext k
  change encoded l x k = s.val k
  rw [← period_residue hn (encoded_period l x.property) k, ← period_residue hn hp k]
  exact congrFun hx (residue n hn k)

noncomputable def encoding {l : K → F} (hl : GlobalCoord l) : K ≃ Stream :=
  Equiv.ofBijective (encodeStream l) (encodeStream_bijective hl)

lemma encoding_good {l : K → F} (hl : GlobalCoord l) : Good (encoding hl) := by
  refine ⟨fun x y k => ?_, fun x k => ?_, fun x _ => ?_, fun x y h => ?_⟩
  · change l ((fro ^ (-k)) (x + y)) = l ((fro ^ (-k)) x) + l ((fro ^ (-k)) y)
    rw [map_add, hl.1]
  · change encoded l (x ^ 2) (k + 1) = encoded l x k
    rw [← fro_apply, ← zpow_one fro, encoded_shift, add_sub_cancel_right]
  · let n := (minpoly F x).natDegree
    refine ⟨⟨degree_pos x, encoded_period l ((fixed_iff_degree_dvd x n).mpr dvd_rfl)⟩,
      fun m hm => ?_⟩
    obtain ⟨hpos, hper⟩ := hm
    exact Nat.le_of_dvd hpos ((fixed_iff_degree_dvd x m).mp
      ((encoded_period_iff hl x m).mp hper))
  · obtain ⟨j, hj⟩ := same_poly_fro h
    refine ⟨-(j : ℤ), fun k => ?_⟩
    change encoded l x k = encoded l y (k + -(j : ℤ))
    rw [← hj, ← zpow_natCast, encoded_shift, sub_eq_add_neg]


def pulse (n : ℕ) (hn : 0 < n) (i : Fin n) : Stream :=
  ⟨fun k => if residue n hn k = i then 1 else 0,
    ⟨n, hn, fun k => by simp only [residue_period]⟩⟩

lemma residue_eq_iff {n : ℕ} (hn : 0 < n) (k : ℤ) (i : Fin n) :
    residue n hn k = i ↔ k % (n : ℤ) = (i.val : ℤ) := by
  rw [← residue_cast n hn k]
  exact ⟨fun e => congrArg (fun j : Fin n => (j.val : ℤ)) e,
    fun e => Fin.ext (Int.ofNat_inj.mp e)⟩

lemma pulse_eval4 (k : ℤ) : (pulse 4 (by decide) 0).val k = if k % 4 = 0 then 1 else 0 := by
  have h := residue_eq_iff (by decide : 0 < 4) k 0
  change (residue 4 (by decide) k = 0 ↔ k % 4 = 0) at h
  simp only [pulse, h]

noncomputable def twist (r : ℕ) (x : K) : K :=
  x + (fro ^ r) x + (fro ^ (2 * r)) x

lemma twist_add (r : ℕ) (x y : K) : twist r (x + y) = twist r x + twist r y := by
  simp only [twist, map_add]
  abel

lemma twist_comm (r : ℕ) (i : ℤ) (x : K) :
    twist r ((fro ^ i) x) = (fro ^ i) (twist r x) := by
  simp only [twist, map_add, ← zpow_natCast, ← fro_add]
  rw [add_comm (r : ℤ) i, add_comm ((2 * r : ℕ) : ℤ) i]

lemma twist_mem {n : ℕ} (r : ℕ) {x : K} (hx : x ∈ fixed n) : twist r x ∈ fixed n := by
  have h (j : ℕ) : (fro ^ j) x ∈ fixed n := by
    simpa only [zpow_natCast] using fro_mem_fixed hx (j : ℤ)
  exact (fixed n).add_mem ((fixed n).add_mem hx (h r)) (h (2 * r))

lemma twist_ne_zero {n a r : ℕ} (hd : n = 2 ^ a * r) {x : K} (hx : x ∈ fixed n)
    (hx0 : x ≠ 0) : twist r x ≠ 0 := by
  intro h
  have h' := congrArg (fun z => (fro ^ r) z) h
  simp only [twist, map_add, map_zero, ← fro_add_nat] at h'
  rw [show r + r = 2 * r by omega, show r + 2 * r = 3 * r by omega] at h'
  have h3 : (fro ^ (3 * r)) x = x := by
    unfold twist at h
    linear_combination h' - h
  let U := fro ^ r
  have hiter (i : ℕ) : (⇑U)^[i] x = (fro ^ (i * r)) x := by
    rw [← AlgEquiv.coe_pow]
    simp only [U, ← pow_mul, mul_comm r]
  have hp3 : IsPeriodicPt U 3 x := by
    change (⇑U)^[3] x = x
    exact (hiter 3).trans h3
  have hp2 : IsPeriodicPt U (2 ^ a) x := by
    change (⇑U)^[2 ^ a] x = x
    rw [hiter, ← hd]
    exact mem_fixed.mp hx
  have hp := hp3.gcd hp2
  have hc : Nat.Coprime 3 (2 ^ a) := (by decide : Nat.Coprime 3 2).pow_right _
  rw [hc.gcd_eq_one] at hp
  have hU : (fro ^ r) x = x := by simpa [IsPeriodicPt, IsFixedPt, U] using hp
  have ht : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have htwo : x + x = 0 := by rw [← two_mul, ht, zero_mul]
  unfold twist at h
  rw [show 2 * r = r + r by omega, fro_add_nat, hU, hU, htwo, zero_add] at h
  exact hx0 h

lemma twisted_local {l : K → F} (hl : GlobalCoord l) {n a r : ℕ}
    (hn : 0 < n) (hd : n = 2 ^ a * r) : LocalCoord n fun x => l (twist r x) := by
  refine ⟨fun x y => ?_, fun x hx => ?_⟩
  · change l (twist r ((x : K) + (y : K))) = _
    rw [twist_add, hl.1]
  · have hx0 : (x : K) ≠ 0 := fun h => hx (Subtype.ext h)
    obtain ⟨j, hj⟩ := hl.2 (twist r x) (twist_ne_zero hd x.property hx0)
    refine ⟨⟨j % n, Nat.mod_lt _ hn⟩, ?_⟩
    change l (twist r ((fro ^ (j % n)) x)) ≠ 0
    rw [fro_mod x.property, ← zpow_natCast, twist_comm, zpow_natCast]
    exact hj

lemma twist_bits (l : K → F) (hl : GlobalCoord l) (x : K) (r : ℕ) (k : ℤ) :
    encoded (fun y => l (twist r y)) x k =
      encoded l x k + encoded l x (k - (r : ℤ)) + encoded l x (k - (2 * r : ℕ)) := by
  rw [encoded, twist_comm, twist, map_add, map_add, hl.1, hl.1]
  change encoded l x k + encoded l ((fro ^ r) x) k +
    encoded l ((fro ^ (2 * r)) x) k = _
  rw [← zpow_natCast, ← zpow_natCast, encoded_shift, encoded_shift]

section
local instance : TopologicalSpace F := ⊥
local instance : DiscreteTopology F := ⟨rfl⟩

lemma two_encodings :
    ∃ f g : K ≃ Stream, Good f ∧ Good g ∧
      ¬ ∃ σ : K ≃ₐ[F] K, ∀ x, g x = f (σ x) := by
  obtain ⟨l, hl⟩ := exists_global_coord
  let f := encoding hl
  let a := f.symm (pulse 4 (by decide) 0)
  have ha (k : ℤ) : encoded l a k = if k % 4 = 0 then 1 else 0 := by
    exact (congrArg (fun s : Stream => s.val k) (f.apply_symm_apply _)).trans (pulse_eval4 k)
  let C : Set (K → F) := {L | L a = 1 ∧ L ((fro ^ (-2 : ℤ)) a) = 1}
  have hC : IsClosed C :=
    (isClosed_eq (continuous_apply a) continuous_const).inter
      (isClosed_eq (continuous_apply ((fro ^ (-2 : ℤ)) a)) continuous_const)
  obtain ⟨L, hL, hglobal⟩ := compact_coord C hC (r := 4) (by decide) fun n hn _ => by
    obtain ⟨b, r, hodd, heq⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
    let L : K → F := fun z => l (twist r z)
    refine ⟨L, ?_, twisted_local hl hn heq⟩
    have hr : (r : ℤ) % 4 = 1 ∨ (r : ℤ) % 4 = 3 := by
      obtain ⟨m, hm⟩ := hodd
      omega
    have h2r : ((2 * r : ℕ) : ℤ) % 4 = 2 := by omega
    have hbit (k : ℤ) (hk : k = 0 ∨ k = 2) : encoded L a k = 1 := by
      rw [show encoded L a k = _ from twist_bits l hl a r k, ha, ha, ha]
      rcases hk with rfl | rfl
      · have h1 : ¬ ((0 : ℤ) - r) % 4 = 0 := by omega
        have h2 : ¬ ((0 : ℤ) - (2 * r : ℕ)) % 4 = 0 := by omega
        rw [if_pos (by decide : (0 : ℤ) % 4 = 0), if_neg h1, if_neg h2, add_zero, add_zero]
      · have h1 : ¬ ((2 : ℤ) - r) % 4 = 0 := by omega
        have h2 : ((2 : ℤ) - (2 * r : ℕ)) % 4 = 0 := by omega
        rw [if_neg (by decide : ¬ (2 : ℤ) % 4 = 0), if_neg h1, if_pos h2, zero_add, zero_add]
    exact ⟨by simpa [encoded] using hbit 0 (Or.inl rfl), hbit 2 (Or.inr rfl)⟩
  let g := encoding hglobal
  have hf := encoding_good hl
  refine ⟨f, g, hf, encoding_good hglobal, ?_⟩
  rintro ⟨σ, hσ⟩
  obtain ⟨t, ht⟩ := hf.2.2.2 (σ a) a (minpoly.algEquiv_eq σ a)
  have hg (k : ℤ) : encoded L a k = encoded l a (k + t) := by
    change (g a).val k = (f a).val (k + t)
    rw [hσ a, ht]
  have hbits : L a = 1 ∧ L ((fro ^ (-2 : ℤ)) a) = 1 := hL
  have hm0 : t % 4 = 0 := by
    have h := hg 0
    rw [encoded, neg_zero, zpow_zero, AlgEquiv.one_apply, hbits.1, ha, zero_add] at h
    split_ifs at h <;> simp_all
  have hm2 : (2 + t) % 4 = 0 := by
    have h := hg 2
    rw [encoded, hbits.2, ha] at h
    split_ifs at h <;> simp_all
  omega

end


lemma good_shift_nat {f : K ≃ Stream} (hf : Good f) (x : K) (j : ℕ) (k : ℤ) :
    (f ((fro ^ j) x)).val k = (f x).val (k - (j : ℤ)) := by
  induction j generalizing k with
  | zero => simp
  | succ j ih =>
    have h := hf.2.1 ((fro ^ j) x) (k - 1)
    rw [← fro_apply, sub_add_cancel] at h
    rw [pow_succ', AlgEquiv.mul_apply, h, ih]
    rw [show k - 1 - (j : ℤ) = k - (j.succ : ℤ) by push_cast; omega]

lemma good_shift {f : K ≃ Stream} (hf : Good f) (x : K) (j k : ℤ) :
    (f ((fro ^ j) x)).val k = (f x).val (k - j) := by
  by_cases hj : 0 ≤ j
  · lift j to ℕ using hj
    simpa only [zpow_natCast] using good_shift_nat hf x j k
  · let n := (-j).toNat
    have hn : (n : ℤ) = -j := Int.toNat_of_nonneg (by omega)
    have h := good_shift_nat hf ((fro ^ j) x) n (k - j)
    rw [← zpow_natCast, ← fro_add, hn, neg_add_cancel, zpow_zero, AlgEquiv.one_apply,
      show k - j - -j = k by omega] at h
    exact h.symm

lemma good_period_iff {f : K ≃ Stream} (hf : Good f) (x : K) (n : ℕ) :
    IsPeriod (f x).val n ↔ x ∈ fixed n := by
  constructor
  · intro hp
    apply mem_fixed.mpr
    apply f.injective
    apply Subtype.ext
    funext k
    rw [← zpow_natCast, good_shift hf]
    have h := hp (k - (n : ℤ))
    rw [sub_add_cancel] at h
    exact h.symm
  · intro hx k
    have h := good_shift hf x n (k + n)
    rw [zpow_natCast, mem_fixed.mp hx, add_sub_cancel_right] at h
    exact h

noncomputable def bit {f : K ≃ Stream} (hf : Good f) (k : ℤ) : K →ₗ[F] F :=
  (show K →+ F from
    { toFun := fun x => (f x).val k
      map_zero' := coord_zero (l := fun x => (f x).val k) fun x y => hf.1 x y k
      map_add' := fun x y => hf.1 x y k }).toZModLinearMap 2

noncomputable def pulsePreimage (f : K ≃ Stream) (n : ℕ) (hn : 0 < n) (i : Fin n) : K :=
  f.symm (pulse n hn i)

lemma bit_pulse {f : K ≃ Stream} (hf : Good f) {n : ℕ} (hn : 0 < n) (i : Fin n) (k : ℤ) :
    bit hf k (pulsePreimage f n hn i) = if residue n hn k = i then 1 else 0 := by
  change (f (f.symm (pulse n hn i))).val k = _
  rw [Equiv.apply_symm_apply]
  rfl

lemma pulsePreimage_fixed {f : K ≃ Stream} (hf : Good f) {n : ℕ} (hn : 0 < n) (i : Fin n) :
    pulsePreimage f n hn i ∈ fixed n := by
  apply (good_period_iff hf _ n).mp
  intro k
  change bit hf (k + n) (pulsePreimage f n hn i) = bit hf k (pulsePreimage f n hn i)
  rw [bit_pulse, bit_pulse, residue_period]

lemma residue_modEq {n : ℕ} (hn : 0 < n) (k j : ℤ) :
    residue n hn k = residue n hn j ↔ k ≡ j [ZMOD (n : ℤ)] := by
  rw [residue_eq_iff hn, residue_cast]
  rfl

lemma pulsePreimage_shift {f : K ≃ Stream} (hf : Good f) {n : ℕ} (hn : 0 < n) (i j : ℤ) :
    (fro ^ i) (pulsePreimage f n hn (residue n hn j)) =
      pulsePreimage f n hn (residue n hn (j + i)) := by
  apply f.injective
  apply Subtype.ext
  funext k
  rw [good_shift hf]
  change bit hf (k - i) (pulsePreimage f n hn (residue n hn j)) =
    bit hf k (pulsePreimage f n hn (residue n hn (j + i)))
  rw [bit_pulse, bit_pulse]
  have h : (k - i ≡ j [ZMOD (n : ℤ)]) ↔ (k ≡ j + i [ZMOD (n : ℤ)]) := by
    constructor
    · intro h
      simpa only [sub_add_cancel] using h.add_right i
    · intro h
      simpa only [add_sub_cancel_right] using h.sub_right i
  simp only [residue_modEq, h]

lemma block_expansion {f : K ≃ Stream} (hf : Good f) {n : ℕ} (hn : 0 < n) (x : K)
    (hx : IsPeriod (f x).val n) :
    x = ∑ i : Fin n, (f x).val (i.val : ℤ) • pulsePreimage f n hn i := by
  classical
  apply f.injective
  apply Subtype.ext
  funext k
  change (f x).val k = bit hf k _
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, bit_pulse, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, period_residue hn hx]

lemma good_multiplication (f : K ≃ Stream) (hf : Good f) (n : ℕ) (hn : 0 < n) :
    ∃ B : Fin n → Fin n → F,
      ∀ x y : K, IsPeriod (f x).val n → IsPeriod (f y).val n →
        ∀ k : ℤ, (f (x * y)).val k =
          ∑ i : Fin n, ∑ j : Fin n,
            (f x).val (i.val : ℤ) * (f y).val (j.val : ℤ) *
            B (residue n hn (k - i.val)) (residue n hn (j.val - (i.val : ℤ))) := by
  classical
  let b := pulsePreimage f n hn
  let z := residue n hn 0
  refine ⟨fun k j => (f (b z * b j)).val k.val, fun x y hx hy k => ?_⟩
  have hp (i : Fin n) : IsPeriod (f (b z * b i)).val n :=
    (good_period_iff hf _ n).mpr ((fixed n).mul_mem
      (pulsePreimage_fixed hf hn z) (pulsePreimage_fixed hf hn i))
  have hb (i j : Fin n) : b i * b j =
      (fro ^ (i.val : ℤ)) (b z * b (residue n hn ((j.val : ℤ) - i.val))) := by
    have h0 := pulsePreimage_shift hf hn (i.val : ℤ) 0
    have hj := pulsePreimage_shift hf hn (i.val : ℤ) ((j.val : ℤ) - i.val)
    rw [zero_add, residue_fin] at h0
    rw [sub_add_cancel, residue_fin] at hj
    change (fro ^ (i.val : ℤ)) (b z) = b i at h0
    change (fro ^ (i.val : ℤ)) (b (residue n hn ((j.val : ℤ) - i.val))) = b j at hj
    rw [map_mul, h0, hj]
  have hprod : x * y =
      ∑ i : Fin n, ∑ j : Fin n,
        ((f x).val (i.val : ℤ) * (f y).val (j.val : ℤ)) • (b i * b j) := by
    conv_lhs => rw [block_expansion hf hn x hx, block_expansion hf hn y hy]
    simp_rw [Finset.sum_mul, Finset.mul_sum, Algebra.smul_def, map_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp [b]
    ring
  change bit hf k (x * y) = _
  rw [hprod]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  change (f (b i * b j)).val k = _
  rw [hb, good_shift hf]
  exact (period_residue hn (hp _) _).symm

end OMA.S_mo_424418

theorem OMA.solution : type_of% @OMA.S_mo_424418.main :=
  ⟨OMA.S_mo_424418.two_encodings, OMA.S_mo_424418.good_multiplication⟩
