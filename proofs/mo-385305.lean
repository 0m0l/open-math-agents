import OMAStatements.S_mo_385305
import Mathlib

namespace OMA_H_S
open OMA.S_mo_385305 Matrix
universe u
variable {k : Type u} [Field k] {n : ℕ}

theorem exz [Infinite k] (d : ℤ) (hd : d ≠ 0) : ∃ t : kˣ, t ^ d ≠ 1 := by
  classical
  have hm : 0 < d.natAbs := Int.natAbs_pos.2 hd
  have hp : (Polynomial.X ^ d.natAbs - 1 : Polynomial k) ≠ 0 :=
    (Polynomial.monic_X_pow_sub_C (1:k) hm.ne').ne_zero
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (insert 0 (Polynomial.X ^ d.natAbs - 1 : Polynomial k).roots.toFinset)
  rw [Finset.mem_insert, not_or, Multiset.mem_toFinset, Polynomial.mem_roots hp] at hx
  refine ⟨Units.mk0 x hx.1, fun h => hx.2 ?_⟩
  have key : ∀ u : kˣ, u ^ d = 1 → u ^ d.natAbs = 1 := by
    intro u hu
    rcases Int.natAbs_eq d with e | e
    · rw [← zpow_natCast, ← e, hu]
    · have e' : (d.natAbs : ℤ) = -d := by omega
      rw [← zpow_natCast, e', _root_.zpow_neg, hu, inv_one]
  have h2 := key _ h
  have h3 := congrArg Units.val h2
  simp at h3
  simp [h3]

theorem dmul (w : Fin n → ℤ) (t : kˣ) (v : Fin n → k) (i : Fin n) :
    ((diagOnePS w t).val *ᵥ v) i = (t:k) ^ (w i) * v i := by
  change (Matrix.diagonal (fun i => (t ^ w i : kˣ).val) *ᵥ v) i = _
  rw [mulVec_diagonal, Units.val_zpow_eq_zpow_val]

theorem levi_iff [Infinite k] (w : Fin n → ℤ) (g : GL (Fin n) k) :
    g ∈ leviSubgroup (diagOnePS (k := k) w) ↔ ∀ i j : Fin n, w i ≠ w j → g.val i j = 0 := by
  have key : ∀ t : kˣ, diagOnePS w t * g = g * diagOnePS w t ↔
      ∀ i j, (t:k) ^ (w i) * g.val i j = g.val i j * (t:k) ^ (w j) := by
    intro t
    rw [Units.ext_iff, ← Matrix.ext_iff]
    refine forall_congr' fun i => forall_congr' fun j => ?_
    change (Matrix.diagonal (fun i => (t ^ w i : kˣ).val) * g.val) i j =
      (g.val * Matrix.diagonal (fun i => (t ^ w i : kˣ).val)) i j ↔ _
    rw [diagonal_mul, mul_diagonal, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val]
  change (∀ t : kˣ, diagOnePS w t * g = g * diagOnePS w t) ↔ _
  simp only [key]
  constructor
  · intro h i j hij
    by_contra hg
    obtain ⟨t, ht⟩ := exz (k := k) (w i - w j) (sub_ne_zero.2 hij)
    apply ht
    have := h t i j
    rw [mul_comm (g.val i j)] at this
    have e := mul_right_cancel₀ hg this
    have e' : t ^ w i = t ^ w j := Units.ext (by simpa using e)
    rw [_root_.zpow_sub, e', mul_inv_cancel]
  · intro h t i j
    by_cases e : w i = w j
    · rw [e, mul_comm]
    · simp [h i j e]

theorem upd (v u φ : Fin n → k) (h1 : φ ⬝ᵥ v = 1) (h2 : φ ⬝ᵥ u ≠ 0) :
    ∃ g : GL (Fin n) k, g.val = 1 + vecMulVec (u - v) φ ∧ g.val *ᵥ v = u := by
  have app : ∀ x, (1 + vecMulVec (u - v) φ) *ᵥ x = x + (φ ⬝ᵥ x) • (u - v) := by
    intro x
    rw [add_mulVec, one_mulVec]
    congr 1
    funext i
    simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have inj : Function.Injective (1 + vecMulVec (u - v) φ).mulVec := by
    intro x y hxy
    have h0 : (1 + vecMulVec (u - v) φ) *ᵥ (x - y) = 0 := by
      rw [mulVec_sub, hxy, sub_self]
    rw [app] at h0
    have h3 := congrArg (fun z => φ ⬝ᵥ z) h0
    simp only [dotProduct_add, dotProduct_smul, dotProduct_sub, h1, dotProduct_zero, smul_eq_mul] at h3
    have h4 : φ ⬝ᵥ (x - y) * φ ⬝ᵥ u = 0 := by
      simp only [dotProduct_sub]
      linear_combination h3
    have h5 := (mul_eq_zero.1 h4).resolve_right h2
    rw [h5, zero_smul, add_zero] at h0
    exact sub_eq_zero.1 h0
  have hu := mulVec_injective_iff_isUnit.1 inj
  refine ⟨hu.unit, hu.unit_spec, ?_⟩
  rw [hu.unit_spec, app, h1, one_smul]
  abel

end OMA_H_S

open OMA.S_mo_385305 Matrix OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_385305.main := by
  refine ⟨?_, ?_⟩
  · intro k _ G _ lam X _ g hg x hx t
    rw [← mul_smul, hg t, mul_smul, hx t]
  intro k _ _ n hn w hw lam
  letI := projAction k n
  intro wMin S U limMap
  have hle : ∀ i, wMin ≤ w i := fun i => Finset.inf'_le _ (Finset.mem_univ i)
  let iMax : Fin n := ⟨n - 1, by omega⟩
  have hmax : w iMax = wMin := by
    refine le_antisymm ?_ (hle _)
    refine Finset.le_inf' _ _ fun i _ => hw ?_
    show i.val ≤ n - 1
    omega
  let lv : (Fin n → k) → (Fin n → k) := fun v i => if w i = wMin then v i else 0
  have hlim : ∀ v : Fin n → k, (fun i => (limitCurve w wMin v i).eval 0) = lv v := by
    intro v; funext i
    simp only [limitCurve, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, lv]
    split_ifs with h
    · simp [h]
    · have := hle i
      rw [zero_pow (by omega), mul_zero]
  have hrep : ∀ (v : Fin n → k) (hv : v ≠ 0), ∃ a : kˣ, (Projectivization.mk k v hv).rep = (a:k) • v := by
    intro v hv
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep k v hv
    exact ⟨a, ha.symm⟩
  have hsupp : ∀ (v : Fin n → k) (hv : v ≠ 0) i, (Projectivization.mk k v hv).rep i = 0 ↔ v i = 0 := by
    intro v hv i
    obtain ⟨a, ha⟩ := hrep v hv
    simp [ha]
  have hsmul : ∀ (a : k) (v : Fin n → k), lv (a • v) = a • lv v := by
    intro a v; funext i
    simp only [lv, Pi.smul_apply]
    split_ifs <;> simp
  have hS : ∀ (v : Fin n → k) (hv : v ≠ 0), Projectivization.mk k v hv ∈ S ↔ ∀ i, w i ≠ wMin → v i = 0 := by
    intro v hv
    exact forall_congr' fun i => imp_congr_right fun _ => hsupp v hv i
  have hU : ∀ (v : Fin n → k) (hv : v ≠ 0), Projectivization.mk k v hv ∈ U ↔ ∃ i, w i = wMin ∧ v i ≠ 0 := by
    intro v hv
    exact exists_congr fun i => and_congr_right fun _ => not_congr (hsupp v hv i)
  have hne : ∀ (g : GL (Fin n) k) (v : Fin n → k), v ≠ 0 → g.val *ᵥ v ≠ 0 := by
    intro g v hv h
    apply hv
    have := congrArg (fun z => (g⁻¹).val *ᵥ z) h
    simpa [mulVec_mulVec] using this
  have hact : ∀ (g : GL (Fin n) k) (v : Fin n → k) (hv : v ≠ 0),
      g • Projectivization.mk k v hv = Projectivization.mk k (g.val *ᵥ v) (hne g v hv) := fun g v hv => rfl
  have hlv : ∀ g ∈ leviSubgroup lam, ∀ v, lv (g.val *ᵥ v) = g.val *ᵥ lv v := by
    intro g hg v; funext i
    have hb := (levi_iff w g).1 hg
    simp only [lv, mulVec, dotProduct]
    split_ifs with h
    · refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with h'
      · rfl
      · rw [hb i j (by rw [h]; exact Ne.symm h'), zero_mul, zero_mul]
    · symm
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with h'
      · rw [hb i j (by rw [h']; exact h), zero_mul]
      · rw [mul_zero]
  have hSlv : ∀ v : Fin n → k, (∀ i, w i ≠ wMin → v i = 0) ↔ lv v = v := by
    intro v
    constructor
    · intro h; funext i
      simp only [lv]
      split_ifs with h'
      · rfl
      · exact (h i h').symm
    · intro h i hi
      rw [← h]; exact if_neg hi
  have hUlv : ∀ v : Fin n → k, (∃ i, w i = wMin ∧ v i ≠ 0) ↔ lv v ≠ 0 := by
    intro v
    rw [Ne, funext_iff, not_forall]
    refine exists_congr fun i => ?_
    simp [lv]
  have hmkeq : ∀ (a : kˣ) (v z : Fin n → k) (hv : v ≠ 0) (hz : z ≠ 0), (a:k) • z = v →
      Projectivization.mk k v hv = Projectivization.mk k z hz := by
    intro a v z hv hz h
    exact (Projectivization.mk_eq_mk_iff k v z hv hz).2 ⟨a, h⟩
  have hfix : ∀ x : Projectivization k (Fin n → k), x ∈ fixedLocus lam (Projectivization k (Fin n → k)) ↔ ∃ c : ℤ, ∀ i : Fin n, w i ≠ c → x.rep i = 0 := by
    intro x
    induction x using Projectivization.ind with
    | h v hv =>
      simp only [hsupp v hv]
      constructor
      · intro h
        obtain ⟨i0, hi0⟩ := Function.ne_iff.1 hv
        refine ⟨w i0, fun i hi => ?_⟩
        by_contra hvi
        obtain ⟨t, ht⟩ := exz (k := k) (w i - w i0) (sub_ne_zero.2 hi)
        have h' := h t
        rw [hact] at h'
        obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff k _ _ _ _).1 h'
        have e : ∀ j, v j ≠ 0 → (a:k) = (t:k) ^ (w j) := by
          intro j hj
          have := congrFun ha j
          change (a:k) * v j = ((diagOnePS w t).val *ᵥ v) j at this
          rw [dmul] at this
          exact mul_right_cancel₀ hj this
        have e' : t ^ w i = t ^ w i0 := Units.ext (by
          rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, ← e i hvi, ← e i0 hi0])
        apply ht
        rw [_root_.zpow_sub, e', mul_inv_cancel]
      · rintro ⟨c, hc⟩ t
        rw [hact]
        refine hmkeq (t ^ c) _ _ _ _ ?_
        funext j
        change _ = ((diagOnePS w t).val *ᵥ v) j
        rw [dmul, Pi.smul_apply, smul_eq_mul, Units.val_zpow_eq_zpow_val]
        by_cases h : w j = c
        · rw [h]
        · simp [hc j h]
  have he : (Pi.single iMax 1 : Fin n → k) ≠ 0 := by
    intro h
    have := congrFun h iMax
    simp at this
  have heS : Projectivization.mk k _ he ∈ S := by
    rw [hS]
    intro i hi
    rw [Pi.single_eq_of_ne]
    rintro rfl
    exact hi hmax
  have heU : Projectivization.mk k _ he ∈ U := by
    rw [hU]
    exact ⟨iMax, hmax, by simp⟩
  have hmove : ∀ (v u φ : Fin n → k), (∀ i, w i ≠ wMin → v i = 0) → (∀ i, w i ≠ wMin → u i = 0) →
      (∀ i, w i ≠ wMin → φ i = 0) → φ ⬝ᵥ v = 1 → φ ⬝ᵥ u ≠ 0 →
      ∃ g : GL (Fin n) k, g ∈ leviSubgroup lam ∧ g.val = 1 + vecMulVec (u - v) φ ∧ g.val *ᵥ v = u := by
    intro v u φ hv hu hφ h1 h2
    obtain ⟨g, hg, hgv⟩ := upd v u φ h1 h2
    refine ⟨g, (levi_iff w g).2 fun i j hij => ?_, hg, hgv⟩
    have hij' : i ≠ j := fun h => hij (by rw [h])
    rw [hg, Matrix.add_apply, one_apply_ne hij', zero_add, vecMulVec_apply, Pi.sub_apply]
    by_cases hi : w i = wMin
    · rw [hφ j (fun hj => hij (by rw [hi, hj])), mul_zero]
    · rw [hu i hi, hv i hi, sub_self, zero_mul]
  refine ⟨levi_iff w, hfix, ?_, ⟨_, heU⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (hfix x).2 ⟨wMin, hx⟩
  · intro x hx v hv hvx
    subst hvx
    refine ⟨fun t => ?_, fun h => ?_⟩
    · have ev : (fun i => (limitCurve w wMin v i).eval t.val) = (t:k) ^ (-wMin) • ((diagOnePS w t).val *ᵥ v) := by
        funext i
        rw [Pi.smul_apply, dmul, smul_eq_mul]
        simp only [limitCurve, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        have := hle i
        rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), sub_eq_neg_add, zpow_add₀ t.ne_zero]
        ring
      have h0 : (fun i => (limitCurve w wMin v i).eval t.val) ≠ 0 := by
        rw [ev]
        exact smul_ne_zero (zpow_ne_zero _ t.ne_zero) (hne _ v hv)
      refine ⟨h0, ?_⟩
      change _ = diagOnePS w t • Projectivization.mk k v hv
      rw [hact]
      refine hmkeq (t ^ (-wMin)) _ _ _ _ ?_
      rw [ev, Units.val_zpow_eq_zpow_val]
    · obtain ⟨a, ha⟩ := hrep v hv
      symm
      refine hmkeq a _ _ _ _ ?_
      rw [hlim, hlim, ha, hsmul]
  · intro x hx
    refine (hS _ _).2 fun i hi => ?_
    exact (congrFun (hlim _) i).trans (if_neg hi)
  · intro g hg x hx
    induction x using Projectivization.ind with
    | h v hv =>
      rw [hS, hSlv] at hx
      rw [hact, hS, hSlv, hlv g hg, hx]
  · intro g hg x hx
    induction x using Projectivization.ind with
    | h v hv =>
      rw [hU, hUlv] at hx
      rw [hact, hU, hUlv, hlv g hg]
      exact hne g _ hx
  · intro g hg x hx hgx
    induction x using Projectivization.ind with
    | h v hv =>
      have hx' := (hUlv v).1 ((hU v hv).1 hx)
      have hL : ∀ (z : Fin n → k) (hz : z ≠ 0) (hzU : Projectivization.mk k z hz ∈ U) (h : lv z ≠ 0),
          limMap _ hzU = Projectivization.mk k (lv z) h := by
        intro z hz hzU h
        obtain ⟨a, ha⟩ := hrep z hz
        refine hmkeq a _ _ _ _ ?_
        rw [hlim, ha, hsmul]
      have h2 : lv (g.val *ᵥ v) ≠ 0 := by
        rw [hlv g hg]; exact hne g _ hx'
      refine (hL _ (hne g v hv) hgx h2).trans ?_
      rw [hL v hv hx hx', hact]
      exact hmkeq 1 _ _ _ _ (by rw [Units.val_one, one_smul, hlv g hg])
  · intro x hx y hy
    induction x using Projectivization.ind with
    | h v hv =>
    induction y using Projectivization.ind with
    | h u hu =>
      rw [hS] at hx hy
      have hφ : ∃ φ : Fin n → k, (∀ i, w i ≠ wMin → φ i = 0) ∧ φ ⬝ᵥ v ≠ 0 ∧ φ ⬝ᵥ u ≠ 0 := by
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
        obtain ⟨j, hj⟩ := Function.ne_iff.1 hu
        have hiw : w i = wMin := by_contra fun h => hi (hx i h)
        have hjw : w j = wMin := by_contra fun h => hj (hy j h)
        have hsg : ∀ m : Fin n, w m = wMin → ∀ l, w l ≠ wMin → (Pi.single m 1 : Fin n → k) l = 0 := by
          intro m hm l hl
          rw [Pi.single_eq_of_ne]
          rintro rfl
          exact hl hm
        by_cases h1 : u i = 0
        · by_cases h2 : v j = 0
          · refine ⟨Pi.single i 1 + Pi.single j 1, fun l hl => ?_, ?_, ?_⟩
            · rw [Pi.add_apply, hsg i hiw l hl, hsg j hjw l hl, add_zero]
            · simpa [add_dotProduct, h2] using hi
            · simpa [add_dotProduct, h1] using hj
          · exact ⟨_, hsg j hjw, by simpa using h2, by simpa using hj⟩
        · exact ⟨_, hsg i hiw, by simpa using hi, by simpa using h1⟩
      obtain ⟨φ, hφ0, hφv, hφu⟩ := hφ
      obtain ⟨g, hg, _, hgv⟩ := hmove v u ((φ ⬝ᵥ v)⁻¹ • φ) hx hy
        (fun i hi => by simp [hφ0 i hi])
        (by rw [smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ hφv])
        (by rw [smul_dotProduct, smul_eq_mul]; exact mul_ne_zero (inv_ne_zero hφv) hφu)
      refine ⟨g, hg, ?_⟩
      rw [hact]
      exact hmkeq 1 _ _ _ _ (by rw [Units.val_one, one_smul, hgv])
  · intro iM
    refine ⟨_, heS, fun y hy hym => ?_⟩
    induction y using Projectivization.ind with
    | h u hu =>
      rw [hS] at hy
      have hum : u iMax ≠ 0 := fun h => hym ((hsupp u hu _).2 h)
      obtain ⟨g, hg, hgval, hgv⟩ := hmove (Pi.single iMax 1) u (Pi.single iMax 1) ((hS _ he).1 heS) hy
        ((hS _ he).1 heS) (by simp) (by simpa using hum)
      refine ⟨g, ⟨?_, hg⟩, ?_⟩
      · intro i j hij
        have hj : j ≠ iMax := by
          intro h
          have h1 : j.val < i.val := hij
          have h2 : j.val = n - 1 := congrArg Fin.val h
          omega
        rw [hgval, Matrix.add_apply, one_apply_ne (ne_of_gt hij), vecMulVec_apply, Pi.single_eq_of_ne hj, mul_zero, add_zero]
      · rw [hact]
        exact hmkeq 1 _ _ _ _ (by rw [Units.val_one, one_smul, hgv])
