import FormalConjectures.ErdosProblems.«174»
import Mathlib

namespace OMA.E174G
open scoped BigOperators RealInnerProductSpace Differential Classical
open IntermediateField

noncomputable section

abbrev ch (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev cg := Fin 3 × Fin 4

def bx : ℝ := ∑' m : ℕ, 1 / (10 : ℝ) ^ ((m + 1).factorial)
def ck : ℝ := (1 - bx ^ 2) / (1 + bx ^ 2)
def cl : ℝ := (2 * bx) / (1 + bx ^ 2)
def bi (q : Fin 4) : Fin 2 → ℝ := if q = 0 then ![1, 0] else if q = 1 then ![-1, 0] else if q = 2 then ![0, 1] else ![0, -1]
def bs (i : cg) : Fin 2 → ℝ :=
  let q := bi i.2
  if i.1 = 0 then ![ck * q 0 - cl * q 1, cl * q 0 + ck * q 1] else
  if i.1 = 1 then ![ck * q 0 + cl * q 1, -cl * q 0 + ck * q 1] else q
def ce (i : cg) : ch 2 := WithLp.toLp 2 (bs i)
def cc : Set (ch 2) := Set.range ce
def cf (i : cg) : ℤ := if i.1 = 2 then -2 else 1
def bf {n : ℕ} (D : Derivation ℤ ℝ ℝ) (y : ch n) : ℝ := ∑ j : Fin n, (D (y j)) ^ 2
def bt {n : ℕ} (e : ch n → ℝ) (y : ch n) : Fin 50 :=
  ⟨((Int.floor (3 * e y)) % 50).toNat, by have := Int.emod_nonneg (Int.floor (3 * e y)) (by norm_num : (50 : ℤ) ≠ 0); have := Int.emod_lt_of_pos (Int.floor (3 * e y)) (by norm_num : (0 : ℤ) < 50); omega⟩

lemma bh : ck ^ 2 + cl ^ 2 = 1 := by unfold ck cl; field_simp [show (1 + bx ^ 2 : ℝ) ≠ 0 by positivity]; ring

lemma ax (e : cg → ℝ) (hen : ∑ i, (cf i : ℝ) * e i = 8) :
    ∃ i j, (Int.floor (3 * e i)) % 50 ≠ (Int.floor (3 * e j)) % 50 := by
  by_contra! h
  let f (i : cg) : ℤ := Int.floor (3 * e i)
  have heq (i : cg) : f i = 50 * (f i / 50) + f (0, 0) % 50 := by have := Int.emod_add_mul_ediv (f i) 50; rw [h i (0, 0)] at this; linarith
  let S : ℤ := ∑ i : cg, cf i * f i
  have hdiv : S = 50 * ∑ i : cg, cf i * (f i / 50) := by
    have h0 : ∑ i : cg, cf i = 0 := by decide
    calc S = ∑ i : cg, (50 * (cf i * (f i / 50)) + cf i * (f (0, 0) % 50)) := Finset.sum_congr rfl fun i _ => by linear_combination cf i * heq i
      _ = 50 * (∑ i : cg, cf i * (f i / 50)) + (∑ i : cg, cf i) * (f (0, 0) % 50) := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = _ := by rw [h0, zero_mul, add_zero]
  have hdiff : ∀ i : cg, (f i : ℝ) ≤ 3 * e i ∧ 3 * e i < (f i : ℝ) + 1 := fun i => ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  have hlo : (16 : ℝ) < (S : ℝ) := by
    have h1 : ∑ i : cg, (cf i : ℝ) * (3 * e i - f i) < 8 := by
      have : ∑ i : cg, (if i.1 = 2 then (0 : ℝ) else 1) = 8 := by norm_num [Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.ext_iff]
      rw [← this]; refine Finset.sum_lt_sum (fun i _ => ?_) ⟨(0, 0), Finset.mem_univ _, by have := hdiff (0, 0); simp [cf]; linarith⟩
      have := hdiff i; by_cases h2 : i.1 = 2 <;> simp [cf, h2] <;> linarith
    have h2 : ∑ i : cg, (cf i : ℝ) * (3 * e i - f i) = 3 * (∑ i, (cf i : ℝ) * e i) - (S : ℝ) := by
      simp only [S, Int.cast_sum, Int.cast_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
    linarith
  have hhi : (S : ℝ) < 32 := by
    have h1 : ∑ i : cg, (cf i : ℝ) * ((f i : ℝ) - 3 * e i) < 8 := by
      have : ∑ i : cg, (if i.1 = 2 then (2 : ℝ) else 0) = 8 := by norm_num [Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.ext_iff]
      rw [← this]; refine Finset.sum_lt_sum (fun i _ => ?_) ⟨(2, 0), Finset.mem_univ _, by have := hdiff (2, 0); simp [cf]; linarith⟩
      have := hdiff i; by_cases h2 : i.1 = 2 <;> simp [cf, h2] <;> linarith
    have h2 : ∑ i : cg, (cf i : ℝ) * ((f i : ℝ) - 3 * e i) = (S : ℝ) - 3 * ∑ i, (cf i : ℝ) * e i := by
      simp only [S, Int.cast_sum, Int.cast_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
    linarith
  have h1 : (16 : ℤ) < S := by exact_mod_cast hlo
  have h2 : S < 32 := by exact_mod_cast hhi
  omega

lemma energy_id {n : ℕ} (D : Derivation ℤ ℝ ℝ) (hD : D bx = (1 + bx ^ 2) / 2)
    (f : cc → ch n) (hf : Isometry f) : ∑ i : cg, (cf i : ℝ) * bf D (f ⟨ce i, ⟨i, rfl⟩⟩) = 8 := by
  let y : cg → ch n := fun i => f ⟨ce i, ⟨i, rfl⟩⟩
  have hd (i j : cg) : inner ℝ (y i - y j) (y i - y j) = (bs i 0 - bs j 0) ^ 2 + (bs i 1 - bs j 1) ^ 2 := by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, hf.dist_eq ⟨ce i, ⟨i, rfl⟩⟩ ⟨ce j, ⟨j, rfl⟩⟩, Subtype.dist_eq, dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
    simp [ce, Fin.sum_univ_two]
  have bp (u v : ch n) : inner ℝ (u - v) (u - v) = inner ℝ u u - 2 * inner ℝ u v + inner ℝ v v := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm v u]; ring
  let p : cg := (2, 0); let m : cg := (2, 1); let q : cg := (2, 2)
  have hp0 : bs p 0 = 1 := by norm_num [p, bs, bi, Fin.ext_iff]
  have hp1 : bs p 1 = 0 := by norm_num [p, bs, bi, Fin.ext_iff]
  have hm0 : bs m 0 = -1 := by norm_num [m, bs, bi, Fin.ext_iff]
  have hm1 : bs m 1 = 0 := by norm_num [m, bs, bi, Fin.ext_iff]
  have hq0 : bs q 0 = 0 := by norm_num [q, bs, bi, Fin.ext_iff]
  have hq1 : bs q 1 = 1 := by norm_num [q, bs, bi, Fin.ext_iff]
  set d0 := y m - y p; set e0 := y q - y p
  have hdd : inner ℝ d0 d0 = 4 := by rw [hd, hm0, hm1, hp0, hp1]; norm_num
  have hee : inner ℝ e0 e0 = 2 := by rw [hd, hq0, hq1, hp0, hp1]; norm_num
  have hde : inner ℝ d0 e0 = 2 := by
    have h := hd m q; rw [hm0, hm1, hq0, hq1] at h
    have hh := bp d0 e0; rw [show d0 - e0 = y m - y q by dsimp [d0, e0]; abel, h, hdd, hee] at hh; nlinarith
  let A : ch n := (-1 / 2 : ℝ) • d0; let B : ch n := e0 - (1 / 2 : ℝ) • d0; let z : ch n := y p + (1 / 2 : ℝ) • d0
  have hed : inner ℝ e0 d0 = 2 := (real_inner_comm ..).trans hde
  have hAA : inner ℝ A A = 1 := by dsimp [A]; simp only [real_inner_smul_left, real_inner_smul_right, hdd]; norm_num
  have hBB : inner ℝ B B = 1 := by dsimp [B]; simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hdd, hee, hde, hed]; norm_num
  have hAB : inner ℝ A B = 0 := by dsimp [A, B]; simp only [inner_sub_right, real_inner_smul_left, real_inner_smul_right, hdd, hde]; norm_num
  have hform (i : cg) : y i = z + bs i 0 • A + bs i 1 • B := by
    set v0 := y i - y p
    have hzz : inner ℝ v0 v0 = (bs i 0 - 1) ^ 2 + bs i 1 ^ 2 := by simpa only [hp0, hp1, sub_zero] using hd i p
    have hzd : inner ℝ v0 d0 = 2 * (1 - bs i 0) := by
      have h := hd i m; rw [hm0, hm1, sub_zero] at h
      have hh := bp v0 d0; rw [show v0 - d0 = y i - y m by dsimp [v0, d0]; abel, h, hzz, hdd] at hh; nlinarith
    have hze : inner ℝ v0 e0 = 1 - bs i 0 + bs i 1 := by
      have h := hd i q; rw [hq0, hq1, sub_zero] at h
      have hh := bp v0 e0; rw [show v0 - e0 = y i - y q by dsimp [v0, e0]; abel, h, hzz, hee] at hh; nlinarith
    have hzA : inner ℝ v0 A = bs i 0 - 1 := by dsimp [A]; rw [real_inner_smul_right, hzd]; ring
    have hzB : inner ℝ v0 B = bs i 1 := by dsimp [B]; rw [inner_sub_right, real_inner_smul_right, hze, hzd]; ring
    have hv : v0 = (bs i 0 - 1) • A + bs i 1 • B := sub_eq_zero.1 <| (inner_self_eq_zero (𝕜 := ℝ)).1 <| by
      simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hAA, hBB, hAB, (real_inner_comm A B).trans hAB, hzA, hzB, (real_inner_comm _ A).trans hzA, (real_inner_comm _ B).trans hzB, hzz]; ring
    calc y i = y p + v0 := by dsimp [v0]; abel
      _ = y p + ((bs i 0 - 1) • A + bs i 1 • B) := by rw [hv]
      _ = z + bs i 0 • A + bs i 1 • B := by dsimp [z, A]; module
  have hDck : D ck = -cl ∧ D cl = ck := by
    have hden : (1 + bx ^ 2 : ℝ) ≠ 0 := by positivity
    have hpow : D (bx ^ 2) = 2 * bx * D bx := by simp [Derivation.leibniz_pow, smul_eq_mul, two_smul]; ring
    have hD2 : D (2 : ℝ) = 0 := by simpa using D.map_natCast 2
    exact ⟨by unfold ck cl; rw [D.leibniz_div, map_sub, map_add, D.map_one_eq_zero, hpow, hD]; simp only [smul_eq_mul]; field_simp [hden]; ring,
      by unfold ck cl; rw [D.leibniz_div, D.leibniz, map_add, D.map_one_eq_zero, hD2, hpow, hD]; simp only [smul_eq_mul]; field_simp [hden]; ring⟩
  have hak (p a b c d : ℝ) : ∑ i : cg, (cf i : ℝ) * (p + a * bs i 0 + b * bs i 1 + c * D (bs i 0) + d * D (bs i 1)) ^ 2 = 4 * (c ^ 2 + d ^ 2) := calc
    _ = 4 * (ck ^ 2 + cl ^ 2) * (c ^ 2 + d ^ 2) + 4 * (ck ^ 2 + cl ^ 2 - 1) * (a ^ 2 + b ^ 2) := by
      simp [Fintype.sum_prod_type, Fin.sum_univ_succ, bs, bi, cf, map_neg, hDck.1, hDck.2]; ring
    _ = _ := by rw [bh]; ring
  have hen (i : cg) : bf D (y i) = ∑ j : Fin n, (D (z j + bs i 0 * A j + bs i 1 * B j)) ^ 2 := by
    unfold bf; refine Finset.sum_congr rfl fun j _ => ?_; rw [show y i j = z j + bs i 0 * A j + bs i 1 * B j by simpa using congrArg (fun x : ch n => x j) (hform i)]
  change (∑ i : cg, (cf i : ℝ) * bf D (y i)) = 8
  simp_rw [hen, Finset.mul_sum]; rw [Finset.sum_comm]
  have he (i : cg) (j : Fin n) : D (z j + bs i 0 * A j + bs i 1 * B j) = D (z j) + D (A j) * bs i 0 + D (B j) * bs i 1 + A j * D (bs i 0) + B j * D (bs i 1) := by
    simp only [map_add, Derivation.leibniz, smul_eq_mul]; ring
  simp_rw [he, hak]; rw [← Finset.mul_sum, Finset.sum_add_distrib, ← EuclideanSpace.real_norm_sq_eq, ← real_inner_self_eq_norm_sq, hAA,
    ← EuclideanSpace.real_norm_sq_eq, ← real_inner_self_eq_norm_sq, hBB]; norm_num

noncomputable abbrev cd (ι : Type*) := FractionRing (MvPolynomial ι ℚ)

lemma deriv_adjoin {ι : Type*} (b : ι → ℝ) (hb : AlgebraicIndependent ℚ b) (i : ι) :
    ∃ D : Derivation ℤ (IntermediateField.adjoin ℚ (Set.range b)) (IntermediateField.adjoin ℚ (Set.range b)),
      D ⟨b i, IntermediateField.subset_adjoin ℚ (Set.range b) ⟨i, rfl⟩⟩ = 1 := by
  let bc : ℚ →+* TrivSqZeroExt (cd ι) (cd ι) := (TrivSqZeroExt.inlHom _ _).comp (algebraMap ℚ _)
  let bm (j : ι) : TrivSqZeroExt (cd ι) (cd ι) := (algebraMap (MvPolynomial ι ℚ) _ (MvPolynomial.X j), if j = i then 1 else 0)
  let be : MvPolynomial ι ℚ →+* TrivSqZeroExt (cd ι) (cd ι) := MvPolynomial.eval₂Hom bc bm
  have bau (p : MvPolynomial ι ℚ) : (be p).fst = algebraMap (MvPolynomial ι ℚ) (cd ι) p :=
    RingHom.congr_fun (by
      ext j
      · simp [be, bc, IsScalarTower.algebraMap_eq ℚ (MvPolynomial ι ℚ) (cd ι)]
      · exact congrArg TrivSqZeroExt.fst (MvPolynomial.eval₂Hom_X' bc bm j) :
      (TrivSqZeroExt.fstHom (cd ι) (cd ι) (cd ι)).toRingHom.comp be = algebraMap (MvPolynomial ι ℚ) (cd ι)) p
  let bk : cd ι →+* TrivSqZeroExt (cd ι) (cd ι) :=
    IsLocalization.lift fun y : nonZeroDivisors (MvPolynomial ι ℚ) => by
      rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, bau]
      exact IsFractionRing.isUnit_map_of_injective (IsFractionRing.injective (MvPolynomial ι ℚ) (cd ι)) y
  have bay (x : cd ι) : (bk x).fst = x :=
    RingHom.congr_fun (IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial ι ℚ)) (RingHom.ext fun p => by
      change (bk (algebraMap (MvPolynomial ι ℚ) _ p)).fst = _; dsimp [bk]; rw [IsLocalization.lift_eq, bau]) :
      (TrivSqZeroExt.fstHom (cd ι) (cd ι) (cd ι)).toRingHom.comp bk = RingHom.id _) x
  let bb : Derivation ℤ (cd ι) (cd ι) :=
    { toFun := fun x => (bk x).snd
      map_add' := fun x y => congrArg TrivSqZeroExt.snd (map_add bk x y)
      map_smul' := fun n x => by simp only [RingHom.id_apply, OreLocalization.zsmul_eq_zsmul]; exact congrArg TrivSqZeroExt.snd (map_zsmul bk n x)
      map_one_eq_zero' := congrArg TrivSqZeroExt.snd (map_one bk)
      leibniz' := fun x y => by
        change (bk (x * y)).snd = x * (bk y).snd + y * (bk x).snd
        rw [map_mul, TrivSqZeroExt.snd_mul, bay, bay]
        change x * (bk y).snd + (bk x).snd * y = _; rw [mul_comm (bk x).snd y] }
  letI : Algebra ℚ (cd ι) := OreLocalization.instAlgebra
  let e := hb.aevalEquivField
  refine ⟨{
    toFun := fun x => e (bb (e.symm x))
    map_add' := fun _ _ => by simp
    map_smul' := fun _ _ => by simp
    map_one_eq_zero' := by simp
    leibniz' := fun _ _ => by simp [Derivation.leibniz, smul_eq_mul] }, ?_⟩
  have hx : e (algebraMap (MvPolynomial ι ℚ) _ (MvPolynomial.X i)) =
      ⟨b i, IntermediateField.subset_adjoin ℚ (Set.range b) ⟨i, rfl⟩⟩ := Subtype.ext (by simp [e, hb.aevalEquivField_algebraMap_apply_coe])
  rw [← hx]; change e (bb (e.symm (e _))) = 1; rw [e.symm_apply_apply]
  rw [show bb (algebraMap (MvPolynomial ι ℚ) _ (MvPolynomial.X i)) = 1 by
    change (bk _).snd = 1; dsimp [bk]; rw [IsLocalization.lift_eq]; simpa [bm] using congrArg TrivSqZeroExt.snd (MvPolynomial.eval₂Hom_X' bc bm i), map_one]

section
variable {F K : Type*} [Field F] [Field K] [CharZero F] [Algebra F K] [Algebra.IsAlgebraic F K] [Differential F]

local instance (x : K) : FiniteDimensional F F⟮x⟯ :=
  IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := F) x)

noncomputable def ci (x : K) : K := ((Differential.deriv (⟨x, mem_adjoin_simple_self F x⟩ : F⟮x⟯) : F⟮x⟯) : K)

lemma hcb (L : IntermediateField F K) [FiniteDimensional F L] (x : K) (hx : x ∈ L) :
    ci (F := F) x = ((Differential.deriv (⟨x, hx⟩ : L) : L) : K) :=
  congrArg (fun z : L => (z : K)) (Differential.algHom_deriv' (inclusion (adjoin_le_iff.2 (Set.singleton_subset_iff.2 hx)))
    (inclusion_injective _) ⟨x, mem_adjoin_simple_self F x⟩)

lemma hci_add (x y : K) : ci (F := F) (x + y) = ci (F := F) x + ci (F := F) y := by
  let L : IntermediateField F K := F⟮x⟯ ⊔ F⟮y⟯
  have hx : x ∈ L := (le_sup_left : F⟮x⟯ ≤ L) (mem_adjoin_simple_self F x); have hy : y ∈ L := (le_sup_right : F⟮y⟯ ≤ L) (mem_adjoin_simple_self F y)
  rw [hcb L (x + y) (L.add_mem hx hy), hcb L x hx, hcb L y hy]; exact congrArg (fun z : L => (z : K)) (map_add Differential.deriv (⟨x, hx⟩ : L) (⟨y, hy⟩ : L))

lemma hci_mul (x y : K) : ci (F := F) (x * y) = x * ci (F := F) y + y * ci (F := F) x := by
  let L : IntermediateField F K := F⟮x⟯ ⊔ F⟮y⟯
  have hx : x ∈ L := (le_sup_left : F⟮x⟯ ≤ L) (mem_adjoin_simple_self F x); have hy : y ∈ L := (le_sup_right : F⟮y⟯ ≤ L) (mem_adjoin_simple_self F y)
  rw [hcb L (x * y) (L.mul_mem hx hy), hcb L x hx, hcb L y hy]
  have hd := Derivation.leibniz Differential.deriv (⟨x, hx⟩ : L) (⟨y, hy⟩ : L)
  rw [show (⟨x, hx⟩ : L) * ⟨y, hy⟩ = ⟨x * y, L.mul_mem hx hy⟩ from Subtype.ext (L.coe_mul ..)] at hd
  simpa only [smul_eq_mul, IntermediateField.coe_add, IntermediateField.coe_mul, Subtype.coe_mk] using congrArg (fun z : L => (z : K)) hd

lemma extend_deriv : ∃ E : Derivation ℤ K K, ∀ x : F, E (algebraMap F K x) = algebraMap F K (Differential.deriv x) := by
  refine ⟨Derivation.mk' (AddMonoidHom.toIntLinearMap
    { toFun := ci (F := F)
      map_zero' := by rw [hcb F⟮(0 : K)⟯ 0 (zero_mem _)]; change ((Differential.deriv (0 : F⟮(0 : K)⟯) : F⟮(0 : K)⟯) : K) = 0; simp
      map_add' := hci_add }) hci_mul,
    fun x => by
      change ci (F := F) (algebraMap F K x) = _; rw [hcb F⟮algebraMap F K x⟯ _ (F⟮algebraMap F K x⟯.algebraMap_mem x)]
      change ((Differential.deriv (algebraMap F F⟮algebraMap F K x⟯ x) : F⟮algebraMap F K x⟯) : K) = _; rw [deriv_algebraMap]; rfl⟩
end

lemma exists_deriv : ∃ D : Derivation ℤ ℝ ℝ, D bx = (1 + bx ^ 2) / 2 := by
  have htr : Transcendental ℚ bx := fun hp => by
    have haz : (1 : ℝ) / 10 + bx = liouvilleNumber 10 := by simpa [LiouvilleNumber.partialSum, LiouvilleNumber.remainder, bx] using LiouvilleNumber.partialSum_add_remainder (m := (10 : ℝ)) (by norm_num) 0
    have hsum : IsAlgebraic ℚ (liouvilleNumber 10) := haz ▸ (show IsAlgebraic ℚ ((1 : ℝ) / 10) by simpa using (isAlgebraic_ratCast ℚ (1 / 10 : ℚ) : IsAlgebraic ℚ ((1 / 10 : ℚ) : ℝ))).add hp
    exact transcendental_liouvilleNumber (m := 10) (by norm_num) ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).2 hsum)
  obtain ⟨B, hsub, hB⟩ := exists_isTranscendenceBasis_superset
    ((algebraicIndependent_singleton_iff (R := ℚ) (x := fun b : ({bx} : Set ℝ) => (b : ℝ)) ⟨bx, by simp⟩).2 htr)
  let : Algebra.IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (Subtype.val : B → ℝ))) ℝ := hB.isAlgebraic_field
  obtain ⟨δ, hδ⟩ := deriv_adjoin (Subtype.val : B → ℝ) hB.1 ⟨bx, hsub (by simp)⟩
  let : Differential (IntermediateField.adjoin ℚ (Set.range (Subtype.val : B → ℝ))) := ⟨δ⟩
  obtain ⟨E, hE⟩ := extend_deriv (F := IntermediateField.adjoin ℚ (Set.range (Subtype.val : B → ℝ))) (K := ℝ)
  have hDa : E bx = 1 := by
    have h1 := hE ⟨bx, IntermediateField.subset_adjoin ℚ (Set.range (Subtype.val : B → ℝ)) ⟨⟨bx, hsub (by simp)⟩, rfl⟩⟩
    change E bx = (δ ⟨bx, _⟩ : ℝ) at h1; rw [h1, hδ]; rfl
  exact ⟨((1 + bx ^ 2) / 2) • E, by simp [Derivation.smul_apply, hDa]⟩

end
end OMA.E174G

open OMA.E174G

theorem OMA.disproof : ¬ (type_of% @Erdos174.erdos_174.variants.graham) := fun h => by
  have hs : EuclideanGeometry.Cospherical cc := ⟨0, 1, fun _ ⟨i, hi⟩ => by
    subst hi; rw [dist_zero_right]
    have h1 : ‖ce i‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]; rcases i with ⟨a, b⟩
      fin_cases a <;> fin_cases b <;> simp [ce, bs, bi, Fin.ext_iff, Fin.sum_univ_two, bh, add_comm (cl ^ 2) (ck ^ 2)]
    nlinarith [norm_nonneg (ce i)]⟩
  obtain ⟨d, hd⟩ := (h cc (Set.finite_range ce) hs).2 50 (by decide)
  obtain ⟨D, hD⟩ := exists_deriv
  obtain ⟨p, hp, c, hc⟩ := hd (bt (bf (n := d) D))
  obtain ⟨i, j, hij⟩ := ax (fun i => bf D (p ⟨ce i, ⟨i, rfl⟩⟩)) (energy_id D hD p (isometry_iff_dist_eq.2 fun a b => (hp.dist_eq a b).symm))
  have heq := congrArg Fin.val ((hc ⟨ce i, ⟨i, rfl⟩⟩).trans (hc ⟨ce j, ⟨j, rfl⟩⟩).symm)
  change ((Int.floor (3 * bf D (p ⟨ce i, ⟨i, rfl⟩⟩))) % 50).toNat = ((Int.floor (3 * bf D (p ⟨ce j, ⟨j, rfl⟩⟩))) % 50).toNat at heq
  have := Int.emod_nonneg (Int.floor (3 * bf D (p ⟨ce i, ⟨i, rfl⟩⟩))) (by norm_num : (50 : ℤ) ≠ 0)
  have := Int.emod_nonneg (Int.floor (3 * bf D (p ⟨ce j, ⟨j, rfl⟩⟩))) (by norm_num : (50 : ℤ) ≠ 0)
  omega
