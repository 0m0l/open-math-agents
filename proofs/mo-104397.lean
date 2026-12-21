import OMAStatements.S_mo_104397
import Mathlib

-- Problem: mo-104397
-- Upstream: https://mathoverflow.net/questions/104397
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_104397
open OMA.S_mo_104397 Finset
variable {R : Type} [CommRing R]

lemma fs (n : ℕ) (u : ℕ → R) : finSum n u = ∑ i ∈ range n, u i := by
  induction n <;> simp [finSum, sum_range_succ, *]

lemma fp (n : ℕ) (u : ℕ → R) : finProd n u = ∏ i ∈ range n, u i := by
  induction n <;> simp [finProd, prod_range_succ, *]

open Polynomial in
lemma factor [IsDomain R] {n : ℕ} {z : R} (hn : 0 < n) (hz : IsPrimitiveRoot z n)
    (x : R) : (∏ i ∈ range n, (1 - z^i * x)) = 1 - x^n := by
  classical
  by_cases hx : x = 0
  · simp [hx, hn.ne']
  have hi : Set.InjOn (fun i : ℕ => z^i) ↑(range n) :=
    fun _ ha _ hb => hz.pow_inj (mem_range.mp ha) (mem_range.mp hb)
  have he : (range n).image (fun i : ℕ => z^i) = nthRootsFinset n (1 : R) := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨i, _, rfl⟩ := mem_image.mp ha
      rw [mem_nthRootsFinset hn, ← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
    · rw [hz.card_nthRootsFinset, card_image_of_injOn hi, card_range]
  let m := algebraMap R (FractionRing R)
  have hm : Function.Injective m := IsFractionRing.injective R _
  have hx' : m x ≠ 0 := (map_ne_zero_iff m hm).2 hx
  have h := X_pow_sub_one_eq_prod hn hz
  rw [← he, prod_image hi] at h
  have e := congrArg (eval₂RingHom m (m x)⁻¹) h
  simp only [map_sub, map_pow, map_one, map_prod ] at e
  simp only [coe_eval₂RingHom, eval₂_X, eval₂_C] at e
  apply hm
  simp only [map_prod, map_sub, map_one, map_pow, map_mul]
  calc
    _ = ∏ i ∈ range n, (((m x)⁻¹ - m z ^ i) * m x) := by
      apply prod_congr rfl
      intro i _
      rw [sub_mul, inv_mul_cancel₀ hx']
    _ = _ := by
      rw [prod_mul_distrib, ← e, prod_const, card_range, sub_mul, ← mul_pow,
        inv_mul_cancel₀ hx', one_pow, one_mul]

open PowerSeries
lemma fm (p q : FPS R) : mk (fpsMul p q) = mk p * mk q := by
  ext n
  rw [coeff_mk, coeff_mul]
  simp only [coeff_mk, fpsMul, fs]
  exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p i * q j) n).symm

lemma ep (a : R) {n : ℕ} (hn : 0 < n) :
    mk (eulerPoly a n) = 1 - C a * X ^ n := by
  ext k
  rw [coeff_mk, map_sub, coeff_one, coeff_C_mul, coeff_X_pow]
  unfold eulerPoly
  split_ifs <;> first | omega | ring

lemma fprod (n : ℕ) (u : ℕ → FPS R) :
    mk (fpsFinProd n u) = ∏ i ∈ range n, mk (u i) := by
  induction n with
  | zero =>
    rw [fpsFinProd, range_zero, prod_empty]
    ext k
    rw [coeff_mk, coeff_one]
    cases k <;> simp [fpsOne]
  | succ n ih => rw [fpsFinProd, fm, ih, prod_range_succ]

lemma base [NoZeroDivisors R] (n : ℕ) (z a : R) (h : IsPrimitiveRootOfUnity n z) :
    fpsFinProd n (fun j => eulerPoly (a * z ^ j) 1) = eulerPoly (a ^ n) n := by
  nontriviality R
  have : IsDomain R := NoZeroDivisors.to_isDomain _
  have hz := IsPrimitiveRoot.mk_of_lt z h.1 h.2.1 h.2.2
  have hc : IsPrimitiveRoot (C z) n := hz.map_of_injective C_injective
  suffices hh : mk (fpsFinProd n (fun j => eulerPoly (a * z ^ j) 1)) = mk (eulerPoly (a ^ n) n) by
    funext k
    simpa only [coeff_mk] using congrArg (coeff k) hh
  rw [fprod, ep _ h.1, map_pow, ← mul_pow, ← factor h.1 hc]
  apply prod_congr rfl
  intro i _
  rw [ep _ (by decide), pow_one, map_mul, map_pow]
  ring

abbrev groupOf {G : Type} (g : AbGroupData G) : CommGroup G where
  mul := g.mul
  one := g.one
  inv := g.inv
  mul_assoc := g.mul_assoc
  mul_comm := g.mul_comm
  one_mul := g.one_mul
  mul_one a := (g.mul_comm _ _).trans (g.one_mul a)
  inv_mul_cancel := g.mul_left_inv

lemma ap {G : Type} (g : AbGroupData G) (x : G) (k : ℕ) :
    let _ := groupOf g
    abPow g x k = x ^ k := by
  let _ := groupOf g
  dsimp only
  induction k with
  | zero => rfl
  | succ k ih => rw [abPow, ih, pow_succ]; rfl

def homOf {G H : Type} {g : AbGroupData G} {h : AbGroupData H} (p : AbHom g h) :
    let _ := groupOf g
    let _ := groupOf h
    G →* H := by
  let _ := groupOf g
  let _ := groupOf h
  exact MonoidHom.mk' p.toFun p.map_mul

lemma descend {A B U : Type} (D : CyclicNormData A B) (g : AbGroupData U)
    (hd : IsDivisibleAt g D.n) (p : AbHom D.gA g)
    (hp : ∀ x, p.toFun (D.sigma x) = p.toFun x) :
    ∃ c : AbHom D.gB g, ∀ x, c.toFun (D.norm.toFun x) = p.toFun x := by
  let _ := groupOf D.gA
  let _ := groupOf D.gB
  let _ := groupOf g
  let N := homOf D.norm
  let P := homOf p
  obtain ⟨a, ha⟩ := D.hb0_pow
  rw [ap] at ha
  change N a = D.b0 ^ D.n at ha
  obtain ⟨v, hv⟩ := hd (P a)
  rw [ap] at hv
  have ker (x : A) (hx : N x = 1) : P x = 1 := by
    obtain ⟨y, rfl⟩ := D.hTate x hx
    change P (y * (D.sigma y)⁻¹) = 1
    rw [map_mul, map_inv, show P (D.sigma y) = P y from hp y, mul_inv_cancel]
  have liftN (r : ℕ) (x : A) (he : D.b0 ^ r = N x) : v ^ r = P x := by
    have hr := D.hcoset_inj (r % D.n) (Nat.mod_lt _ D.hn)
    have hmod : r % D.n = 0 := by
      apply hr
      refine ⟨x / a ^ (r / D.n), ?_⟩
      rw [ap]
      change _ = N _
      rw [map_div, map_pow, ha, eq_div_iff_mul_eq', ← pow_mul, ← pow_add,
        Nat.mod_add_div, he]
    obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hmod
    rw [pow_mul, hv, ← map_pow]
    apply div_eq_one.mp
    rw [← map_div]
    apply ker
    rw [map_div, map_pow, ha, ← pow_mul, he, div_self']
  have unique (r s : ℕ) (x y : A) (he : D.b0 ^ r * N x = D.b0 ^ s * N y) :
      v ^ r * P x = v ^ s * P y := by
    wlog h : s ≤ r generalizing r s x y
    · exact (this s r y x he.symm (by omega)).symm
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, mul_assoc, mul_left_cancel_iff] at he ⊢
    rw [liftN t (y / x) (by rw [map_div, eq_div_iff_mul_eq', he]), map_div, div_mul_cancel]
  have rep (b : B) : ∃ r : ℕ, ∃ x : A, b = D.b0 ^ r * N x := by
    obtain ⟨r, _, x, hx⟩ := D.hcoset b
    rw [ap] at hx
    exact ⟨r, x, hx⟩
  choose r x hr using rep
  let c := fun b => v ^ r b * P (x b)
  have hc (b : B) (s : ℕ) (y : A) (e : b = D.b0 ^ s * N y) :
      c b = v ^ s * P y := unique _ _ _ _ ((hr b).symm.trans e)
  have cm (b d : B) : c (b * d) = c b * c d := by
    rw [hc _ (r b + r d) (x b * x d) (by
      rw [pow_add, map_mul, mul_mul_mul_comm, ← hr, ← hr]), pow_add, map_mul,
      mul_mul_mul_comm]
  refine ⟨⟨c, cm⟩, fun y => ?_⟩
  change c (N y) = P y
  rw [hc _ 0 y (by simp), pow_zero, one_mul]

variable {f : ℕ} [NeZero f]

omit [NeZero f] in
lemma sumFin (u : Fin f → R) :
    finSum f (fun k => if h : k < f then u ⟨k,h⟩ else 0) = ∑ i, u i := by
  rw [fs, ← Fin.sum_univ_eq_sum_range]
  simp

open Fin.CommRing
def wt (w : Fin f → R) (j : Fin f) (k : ℕ) :=
  ∏ t ∈ range k, w (j + (t : Fin f))

lemma step (w : Fin f → R) (k : ℕ) (i j : Fin f) :
    matPow (cycleMat w) k i j = if i = j + (k : Fin f) then wt w j k else 0 := by
  induction k generalizing j with
  | zero => simp [matPow, matOne, wt]
  | succ k ih =>
    rw [matPow, matMul, sumFin (fun l => matPow (cycleMat w) k i l * cycleMat w l j)]
    have hc (l : Fin f) : cycleMat w l j = if l = j + 1 then w j else 0 := by
      have hh : (j + 1).val = (j.val + 1) % f := by
        rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
      simp only [cycleMat, ← hh, Fin.val_inj]
    simp only [hc, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true, ih, ite_mul, zero_mul]
    rw [Nat.cast_succ, add_assoc, add_comm (1 : Fin f)]
    have hw : wt w j (k+1) = wt w (j+1) k * w j := by
      unfold wt
      rw [prod_range_succ']
      simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one, add_assoc, add_comm (1 : Fin f)]
    rw [hw]

lemma full (w : Fin f → R) (j : Fin f) : wt w j f = cycleProd w := by
  unfold wt cycleProd
  rw [fp, ← Fin.prod_univ_eq_prod_range, ← Fin.prod_univ_eq_prod_range]
  simp only [Fin.cast_val_eq_self, dif_pos (Fin.isLt _)]
  exact Equiv.prod_comp (Equiv.addLeft j) w

lemma rounds (w : Fin f → R) (j : Fin f) (n : ℕ) :
    wt w j (f*n) = cycleProd w ^ n := by
  induction n with
  | zero => simp [wt]
  | succ n ih =>
    rw [Nat.mul_succ, pow_succ, ← ih, ← full w j]
    unfold wt
    rw [prod_range_add]
    simp [Nat.cast_add, Fin.natCast_eq_zero.mpr (dvd_mul_right f n)]

lemma tr (w : Fin f → R) (k : ℕ) :
    matTrace (matPow (cycleMat w) k) =
    if f ∣ k then (f : R) * cycleProd w ^ (k/f) else 0 := by
  rw [matTrace, sumFin (fun i => matPow (cycleMat w) k i i)]
  have he (i : Fin f) : i = i + (k : Fin f) ↔ f ∣ k := by
    rw [← Fin.natCast_eq_zero (n := f)]
    simp
  simp only [step, he]
  split_ifs with h
  · obtain ⟨n, rfl⟩ := h
    simp [rounds, Nat.mul_div_cancel_left _ (NeZero.pos f)]
  · simp

omit [NeZero f] in
lemma conv (a : R) (hf : 0 < f) (p : FPS R) (k : ℕ) :
    fpsMul (eulerPoly a f) p k = p k - if f ≤ k then a * p (k-f) else 0 := by
  rw [fpsMul, fs]
  have e (i : ℕ) : eulerPoly a f i * p (k-i) =
      (if i = 0 then p k else 0) - (if i = f then a * p (k-f) else 0) := by
    by_cases h : i = 0
    · subst i; simp [eulerPoly, hf.ne]
    by_cases hi : i = f
    · subst i; simp [eulerPoly, h]
    simp [eulerPoly, h, hi]
  simp only [e, sum_sub_distrib, sum_ite_eq', mem_range, Nat.lt_succ_iff]
  simp

lemma deriv (w : Fin f → R) :
    fpsMul (eulerPoly (cycleProd w) f) (traceSeries (cycleMat w)) =
        negTDeriv (eulerPoly (cycleProd w) f) := by
  funext k
  have hf := NeZero.pos f
  rw [conv _ hf]
  simp only [traceSeries, tr, negTDeriv, eulerPoly]
  rcases lt_trichotomy k f with h|h|h
  · by_cases hk : k = 0
    · simp [hk, hf.ne']
    have hn : ¬ f ∣ k := fun d => h.not_ge (Nat.le_of_dvd (by omega) d)
    simp [hk, hn, h.ne, h.not_ge]
  · subst k
    simp [hf.ne', Nat.div_self hf]
  · have hk : k ≠ 0 := by omega
    have hs : k-f ≠ 0 := by omega
    rw [if_neg hk, if_pos h.le, if_neg hs, if_neg hk, if_neg h.ne']
    simp only [Nat.dvd_sub_iff_left h.le (dvd_refl f)]
    split_ifs with d
    · have e : k / f = (k-f) / f + 1 := by
        simpa only [Nat.sub_add_cancel h.le] using Nat.add_div_right (k-f) hf
      rw [e, pow_succ]
      ring
    · ring

lemma periodic {m : ℕ} (M : Fin m → Fin m → ℤ) (d : ℕ) (hd : 0 < d)
    (h : ∀ i j, matPow M d i j = matOne i j) (k : ℕ) :
    matPow M k = matPow M (k%d) := by
  have shift (n : ℕ) : matPow M (d+n) = matPow M n := by
    induction n with
    | zero => exact funext fun i => funext (h i)
    | succ n ih => rw [← Nat.add_assoc, matPow, ih, matPow]
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < d
    · rw [Nat.mod_eq_of_lt hk]
    rw [Nat.mod_eq_sub_mod (by omega), ← ih (k-d) (by omega), ← shift (k-d),
      Nat.add_sub_of_le (by omega)]

lemma small (g : S3Class) (k : ℕ) :
    matTrace (matPow (s3IndMat g) k) = 1 + matTrace (matPow (s3StdMat g) k) := by
  cases g
  · rw [periodic _ 1 (by decide) (by decide), periodic (s3StdMat _) 1 (by decide) (by decide),
      Nat.mod_one]
    decide
  · rw [periodic _ 2 (by decide) (by decide), periodic (s3StdMat _) 2 (by decide) (by decide)]
    have hk := Nat.mod_lt k (by decide : 0 < 2)
    interval_cases k % 2 <;> decide
  · rw [periodic _ 3 (by decide) (by decide), periodic (s3StdMat _) 3 (by decide) (by decide)]
    have hk := Nat.mod_lt k (by decide : 0 < 3)
    interval_cases k % 3 <;> decide

lemma cubic (g : S3Class) :
    s3IndEuler g = fpsMul (eulerPoly (1 : Int) 1) (s3StdEuler g) := by
  cases g with
  | id =>
    funext k
    have e : mk (s3IndEuler .id) = mk (fpsMul (eulerPoly (1 : Int) 1) (s3StdEuler .id)) := by
      rw [s3IndEuler, fpsPow, s3StdEuler, fm, fm, mul_comm]
    simpa only [coeff_mk] using congrArg (coeff k) e
  | trans => rfl
  | cycle3 =>
    funext k
    rw [conv _ (by decide), s3IndEuler, s3StdEuler, eulerPoly]
    dsimp only
    split_ifs <;> omega

end OMA.Aux_mo_104397

open OMA.S_mo_104397 OMA.Aux_mo_104397 Fin.CommRing

theorem OMA.solution : type_of% @OMA.S_mo_104397.main := by
  refine ⟨?_, ?_, ?_, fun g => ⟨small g, cubic g⟩⟩
  · intro R _ _ f g z a h
    rw [base f z a h]
  · intro A B U D g hd
    refine ⟨descend D g hd, ?_⟩
    intro p q
    let _ := groupOf g
    apply forall_congr'
    intro x
    exact (mul_inv_eq_one : p.toFun (D.norm.toFun x) *
      (q.toFun (D.norm.toFun x))⁻¹ = 1 ↔ _).symm
  · intro R _ f hf w
    have : NeZero f := ⟨hf.ne'⟩
    refine ⟨?_, fun k _ => tr w k, deriv w⟩
    intro i j
    rw [step, full, Fin.natCast_eq_zero.mpr (dvd_refl f), add_zero]
