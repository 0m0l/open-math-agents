import OMAStatements.S_mo_385305
import Mathlib

open OMA.S_mo_385305

namespace OMA385305

universe u

/-- Over any infinite field `k` (in particular algebraically closed), `t ^ a = t ^ b` for all `t : kˣ` implies `a = b`. -/
lemma int_eq_of_forall_zpow_eq {k : Type u} [Field k] [Infinite k] {a b : ℤ}
    (h : ∀ t : kˣ, t ^ a = t ^ b) : a = b := by
  by_contra hne
  let d : ℕ := (a - b).natAbs
  have hd : 0 < d := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
  have hroot : ∀ t : kˣ, t ^ d = 1 := by
    intro t
    have h1 : t ^ (a - b) = 1 := by rw [zpow_sub, h t, mul_inv_cancel]
    rcases Int.natAbs_eq (a - b) with heq | heq
    · have : t ^ (d : ℤ) = 1 := by rwa [← heq]
      exact_mod_cast this
    · have : (t ^ (d : ℤ))⁻¹ = 1 := by
        rw [← zpow_neg, ← heq]; exact h1
      have : t ^ (d : ℤ) = 1 := inv_eq_one.mp this
      exact_mod_cast this
  let p : Polynomial k := Polynomial.X ^ d - 1
  have hp_ne : p ≠ 0 := by
    intro hp
    have := congrArg (Polynomial.coeff · d) hp
    simp [p, Polynomial.coeff_one, hd.ne'] at this
  classical
  have hsub : (Set.univ.diff {0} : Set k) ⊆ (p.roots.toFinset : Set k) := by
    intro x hx
    have hx0 : x ≠ 0 := hx.2
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot]
    have := congrArg Units.val (hroot (Units.mk0 x hx0))
    simp [p, sub_eq_zero] at this ⊢
    exact this
  have hinf : (Set.univ.diff {0} : Set k).Infinite := Set.infinite_univ.sdiff (Set.finite_singleton 0)
  exact hinf ((p.roots.toFinset.finite_toSet).subset hsub)

lemma part1 (k : Type u) [Field k] (G : Type u) [Group G] (lam : kˣ →* G)
    (X : Type u) [MulAction G X] :
    ∀ g ∈ leviSubgroup lam, ∀ x ∈ fixedLocus lam X, g • x ∈ fixedLocus lam X := by
  intro g hg x hx t
  rw [← mul_smul, hg t, mul_smul, hx t]

lemma eval_limitCurve_zero {k : Type u} [Field k] {n : ℕ} (w : Fin n → ℤ) (wMin : ℤ)
    (hwMin : ∀ i, wMin ≤ w i) (v : Fin n → k) (i : Fin n) :
    (limitCurve w wMin v i).eval 0 = if w i = wMin then v i else 0 := by
  unfold limitCurve
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  by_cases h : w i = wMin
  · simp [h]
  · have hpos : 0 < (w i - wMin).toNat := by
      have := hwMin i; omega
    simp [h, zero_pow hpos.ne']

lemma eval_limitCurve_unit {k : Type u} [Field k] {n : ℕ} (w : Fin n → ℤ) (wMin : ℤ)
    (hwMin : ∀ i, wMin ≤ w i) (v : Fin n → k) (t : kˣ) (i : Fin n) :
    (limitCurve w wMin v i).eval t.val = (t ^ (-wMin) : kˣ).val * ((t ^ w i : kˣ).val * v i) := by
  unfold limitCurve
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  have heq : ((w i - wMin).toNat : ℤ) = w i - wMin := Int.toNat_of_nonneg (sub_nonneg.mpr (hwMin i))
  have ht : t.val ^ (w i - wMin).toNat = (t ^ (w i - wMin) : kˣ).val := by
    rw [← zpow_natCast, heq, Units.val_zpow_eq_zpow_val]
  rw [ht, sub_eq_add_neg, zpow_add, Units.val_mul]
  ring

lemma diagOnePS_smul_rep {k : Type u} [Field k] {n : ℕ} (w : Fin n → ℤ) (t : kˣ)
    (v : Fin n → k) (hv : v ≠ 0) :
    let := projAction k n
    diagOnePS (k := k) w t • Projectivization.mk k v hv =
      Projectivization.mk k (fun i => (t ^ w i : kˣ).val * v i)
        (by intro h; apply hv; ext i; have := congrFun h i; exact (mul_eq_zero.mp this).resolve_left (Units.ne_zero _)) := by
  let := projAction k n
  change Projectivization.mk k (Matrix.mulVec (Matrix.diagonal fun i => (t ^ w i : kˣ).val) v) _ = _
  congr 1; ext i; simp [Matrix.mulVec_diagonal]

lemma part2 (k : Type u) [Field k] [IsAlgClosed k] (n : ℕ) (hn : 0 < n) (w : Fin n → ℤ)
    (hw : Antitone w) :
    let lam := diagOnePS (k := k) w
    letI := projAction k n
    let wMin := Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ w
    let S : Set (Projectivization k (Fin n → k)) := { x | ∀ i : Fin n, w i ≠ wMin → x.rep i = 0 }
    let U : Set (Projectivization k (Fin n → k)) := { x | ∃ i : Fin n, w i = wMin ∧ x.rep i ≠ 0 }
    let limMap : ∀ x ∈ U, Projectivization k (Fin n → k) := fun x hx =>
      Projectivization.mk k (fun i => (limitCurve w wMin x.rep i).eval 0)
        (by obtain ⟨i, hi, hne⟩ := hx; intro hz; have := congrFun hz i; simp [limitCurve, hi] at this; exact hne this)
    (∀ g : Matrix.GeneralLinearGroup (Fin n) k, g ∈ leviSubgroup lam ↔ ∀ i j : Fin n, w i ≠ w j → g.val i j = 0) ∧
    (∀ x : Projectivization k (Fin n → k), x ∈ fixedLocus lam (Projectivization k (Fin n → k)) ↔
      ∃ c : ℤ, ∀ i : Fin n, w i ≠ c → x.rep i = 0) ∧
    S ⊆ fixedLocus lam (Projectivization k (Fin n → k)) ∧
    U.Nonempty ∧
    (∀ x (hx : x ∈ U), ∀ (v : Fin n → k) (hv : v ≠ 0), Projectivization.mk k v hv = x →
      (∀ t : kˣ, ∃ ht : (fun i => (limitCurve w wMin v i).eval t.val) ≠ 0,
        Projectivization.mk k (fun i => (limitCurve w wMin v i).eval t.val) ht = lam t • x) ∧
      (∀ hne : (fun i => (limitCurve w wMin v i).eval 0) ≠ 0,
        Projectivization.mk k (fun i => (limitCurve w wMin v i).eval 0) hne = limMap x hx)) ∧
    (∀ x (hx : x ∈ U), limMap x hx ∈ S) ∧
    (∀ g ∈ leviSubgroup lam, ∀ x ∈ S, g • x ∈ S) ∧
    (∀ g ∈ leviSubgroup lam, ∀ x ∈ U, g • x ∈ U) ∧
    (∀ g ∈ leviSubgroup lam, ∀ x (hx : x ∈ U) (hgx : g • x ∈ U), limMap (g • x) hgx = g • limMap x hx) ∧
    (∀ x ∈ S, ∀ y ∈ S, ∃ g ∈ leviSubgroup lam, g • x = y) ∧
    (let iMax : Fin n := ⟨n - 1, by omega⟩
     ∃ x₀ ∈ S, ∀ y ∈ S, y.rep iMax ≠ 0 → ∃ b ∈ borelGL k n ⊓ leviSubgroup lam, b • x₀ = y) := by
  intro lam wMin S U limMap
  have hwMin_le : ∀ i : Fin n, wMin ≤ w i := fun i => Finset.inf'_le w (Finset.mem_univ i)
  have ⟨iMin, hiMin⟩ : ∃ i : Fin n, w i = wMin := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ w
    exact ⟨i, hi.symm⟩
  -- 1. Levi centralizer characterization.
  have hlevi : ∀ g : Matrix.GeneralLinearGroup (Fin n) k,
      g ∈ leviSubgroup lam ↔ ∀ i j : Fin n, w i ≠ w j → g.val i j = 0 := by
    intro g
    constructor
    · intro hg i j hij
      by_contra hne
      apply hij
      apply int_eq_of_forall_zpow_eq (k := k)
      intro t
      have h := congrArg (fun M : Matrix.GeneralLinearGroup (Fin n) k => M.val i j) (hg t)
      change (Matrix.diagonal (fun r => (t ^ w r : kˣ).val) * g.val) i j =
        (g.val * Matrix.diagonal (fun r => (t ^ w r : kˣ).val)) i j at h
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at h
      rw [mul_comm (g.val i j)] at h
      exact Units.ext (mul_right_cancel₀ hne h)
    · intro hg t
      apply Units.ext; ext i j
      change (Matrix.diagonal (fun r => (t ^ w r : kˣ).val) * g.val) i j =
        (g.val * Matrix.diagonal (fun r => (t ^ w r : kˣ).val)) i j
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases h : w i = w j
      · rw [h, mul_comm]
      · simp [hg i j h]
  -- Helper: scale invariance of `mk_eq_mk_iff` and action of `lam t`.
  have hmk_rep : ∀ (x : Projectivization k (Fin n → k)), Projectivization.mk k x.rep x.rep_nonzero = x :=
    Projectivization.mk_rep
  have hdiag_smul : ∀ (t : kˣ) (v : Fin n → k) (hv : v ≠ 0),
      lam t • Projectivization.mk k v hv =
        Projectivization.mk k (fun i => (t ^ w i : kˣ).val * v i)
          (by intro h; apply hv; ext i; have := congrFun h i; exact (mul_eq_zero.mp this).resolve_left (Units.ne_zero _)) := by
    intro t v hv
    change Projectivization.mk k (Matrix.mulVec (Matrix.diagonal fun i => (t ^ w i : kˣ).val) v) _ = _
    congr 1; ext i; simp [Matrix.mulVec_diagonal]
  -- 2. Fixed-point locus characterization.
  have hfix : ∀ x : Projectivization k (Fin n → k),
      x ∈ fixedLocus lam (Projectivization k (Fin n → k)) ↔ ∃ c : ℤ, ∀ i : Fin n, w i ≠ c → x.rep i = 0 := by
    intro x
    constructor
    · intro hx
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, x.rep i₀ ≠ 0 := by
        by_contra h; push Not at h; exact x.rep_nonzero (funext h)
      refine ⟨w i₀, fun i hwi => ?_⟩
      by_contra hi
      apply hwi
      apply int_eq_of_forall_zpow_eq (k := k)
      intro t
      have ht := hx t
      rw [← hmk_rep x, hdiag_smul t x.rep x.rep_nonzero, Projectivization.mk_eq_mk_iff] at ht
      obtain ⟨a, ha⟩ := ht
      have h0 : a.val * x.rep i₀ = (t ^ w i₀ : kˣ).val * x.rep i₀ := by
        simpa [Units.smul_def] using congrFun ha i₀
      have h1 : a.val * x.rep i = (t ^ w i : kˣ).val * x.rep i := by
        simpa [Units.smul_def] using congrFun ha i
      have ha0 : a.val = (t ^ w i₀ : kˣ).val := mul_right_cancel₀ hi₀ h0
      have ha1 : a.val = (t ^ w i : kˣ).val := mul_right_cancel₀ hi h1
      exact Units.ext (ha1.symm.trans ha0)
    · rintro ⟨c, hc⟩ t
      rw [← hmk_rep x, hdiag_smul t x.rep x.rep_nonzero, Projectivization.mk_eq_mk_iff]
      refine ⟨t ^ c, funext fun i => ?_⟩
      simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul]
      by_cases h : w i = c
      · rw [h]
      · simp [hc i h]
  -- 3. `S ⊆ fixedLocus`.
  have hS_sub : S ⊆ fixedLocus lam (Projectivization k (Fin n → k)) :=
    fun x hx => (hfix x).mpr ⟨wMin, hx⟩
  -- 4. `U.Nonempty`.
  have hU_ne : U.Nonempty := by
    let e : Fin n → k := Pi.single iMin 1
    have he : e ≠ 0 := by
      intro h
      have h0 : (1 : k) = 0 := by simpa [e] using congrFun h iMin
      exact one_ne_zero h0
    refine ⟨Projectivization.mk k e he, iMin, hiMin, ?_⟩
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff _ _ _ _ _).mp (hmk_rep (Projectivization.mk k e he))
    have := congrFun ha iMin
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, e, Pi.single_eq_same, mul_one] at this
    rw [← this]; exact Units.ne_zero a
  -- 5. Limit curve agrees with `λ_w(t) • x` and evaluates to `limMap x`.
  have hcurve : ∀ x (hx : x ∈ U), ∀ (v : Fin n → k) (hv : v ≠ 0), Projectivization.mk k v hv = x →
      (∀ t : kˣ, ∃ ht : (fun i => (limitCurve w wMin v i).eval t.val) ≠ 0,
        Projectivization.mk k (fun i => (limitCurve w wMin v i).eval t.val) ht = lam t • x) ∧
      (∀ hne : (fun i => (limitCurve w wMin v i).eval 0) ≠ 0,
        Projectivization.mk k (fun i => (limitCurve w wMin v i).eval 0) hne = limMap x hx) := by
    intro x hx v hv hvx
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff _ _ _ _ _).mp (hvx.trans (hmk_rep x).symm)
    have hvi : ∀ i, a.val * x.rep i = v i := fun i => by simpa [Units.smul_def] using congrFun ha i
    constructor
    · intro t
      have ht : (fun i => (limitCurve w wMin v i).eval t.val) ≠ 0 := by
        obtain ⟨i, _, hi⟩ := hx
        intro hz
        have := congrFun hz i
        rw [eval_limitCurve_unit w wMin hwMin_le v t i, ← hvi i] at this
        have hnz : (t ^ (-wMin) : kˣ).val * ((t ^ w i : kˣ).val * (a.val * x.rep i)) ≠ 0 :=
          mul_ne_zero (Units.ne_zero _) (mul_ne_zero (Units.ne_zero _) (mul_ne_zero (Units.ne_zero _) hi))
        exact hnz this
      refine ⟨ht, ?_⟩
      rw [← hvx, hdiag_smul t v hv, Projectivization.mk_eq_mk_iff]
      refine ⟨t ^ (-wMin), funext fun i => ?_⟩
      simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, eval_limitCurve_unit w wMin hwMin_le v t i]
    · intro hne
      rw [Projectivization.mk_eq_mk_iff]
      refine ⟨a, funext fun i => ?_⟩
      simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul,
        eval_limitCurve_zero w wMin hwMin_le x.rep i, eval_limitCurve_zero w wMin hwMin_le v i]
      split_ifs
      · exact hvi i
      · simp
  -- 6. `limMap x ∈ S`.
  have hlim_S : ∀ x (hx : x ∈ U), limMap x hx ∈ S := by
    intro x hx i hwi
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff _ _ _ _ _).mp (hmk_rep (limMap x hx))
    have h0 := congrFun ha i
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul,
      eval_limitCurve_zero w wMin hwMin_le x.rep i, if_neg hwi, mul_zero] at h0
    exact h0.symm
  -- Helper: matrix-vector action of `g ∈ leviSubgroup lam` preserves weight blocks.
  have hmulVec_block : ∀ g ∈ leviSubgroup lam, ∀ (v : Fin n → k) (i : Fin n),
      w i = wMin → g.val.mulVec v i = g.val.mulVec (fun j => if w j = wMin then v j else 0) i := by
    intro g hg v i hwi
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
    apply Finset.sum_congr rfl; intro j _
    by_cases hj : w j = wMin
    · simp [hj]
    · simp [hj, (hlevi g).mp hg i j (by omega)]
  have hmulVec_off : ∀ g ∈ leviSubgroup lam, ∀ (v : Fin n → k) (i : Fin n),
      (∀ j, w j ≠ wMin → v j = 0) → w i ≠ wMin → g.val.mulVec v i = 0 := by
    intro g hg v i hv hwi
    rw [Matrix.mulVec, dotProduct]
    apply Finset.sum_eq_zero; intro j _
    by_cases hj : w j = wMin
    · rw [(hlevi g).mp hg i j (by omega), zero_mul]
    · rw [hv j hj, mul_zero]
  -- 7. `leviSubgroup` preserves `S`.
  have hS_inv : ∀ g ∈ leviSubgroup lam, ∀ x ∈ S, g • x ∈ S := by
    intro g hg x hx i hwi
    have hrep_eq : Projectivization.mk k (g.val.mulVec x.rep) (by
        intro hz; have := congrArg g.inv.mulVec hz
        rw [Matrix.mulVec_mulVec, g.inv_val, Matrix.one_mulVec, Matrix.mulVec_zero] at this
        exact x.rep_nonzero this) = g • x := by
      conv_rhs => rw [← hmk_rep x]
      rfl
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff _ _ _ _ _).mp ((hmk_rep (g • x)).trans hrep_eq.symm)
    have hi := congrFun ha i
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul] at hi
    rw [hmulVec_off g hg x.rep i hx hwi, mul_zero] at hi
    exact hi.symm
  -- 8. `leviSubgroup` preserves `U`.
  have hU_inv : ∀ g ∈ leviSubgroup lam, ∀ x ∈ U, g • x ∈ U := by
    intro g hg x hx
    by_contra hnot
    simp only [U, Set.mem_ofPred_eq, not_exists, not_and, not_not] at hnot
    let v₀ : Fin n → k := fun j => if w j = wMin then x.rep j else 0
    have hv₀_ne : v₀ ≠ 0 := by
      obtain ⟨i, hi, hne⟩ := hx
      intro hz; have := congrFun hz i; simp [v₀, hi] at this; exact hne this
    have hrep_eq : Projectivization.mk k (g.val.mulVec x.rep) (by
        intro hz; have := congrArg g.inv.mulVec hz
        rw [Matrix.mulVec_mulVec, g.inv_val, Matrix.one_mulVec, Matrix.mulVec_zero] at this
        exact x.rep_nonzero this) = g • x := by
      conv_rhs => rw [← hmk_rep x]
      rfl
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff _ _ _ _ _).mp ((hmk_rep (g • x)).trans hrep_eq.symm)
    have hgv₀ : g.val.mulVec v₀ = 0 := by
      ext i
      by_cases hi : w i = wMin
      · rw [← hmulVec_block g hg x.rep i hi]
        have := congrFun ha i
        simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, hnot i hi] at this
        exact (mul_eq_zero.mp this).resolve_left (Units.ne_zero a)
      · exact hmulVec_off g hg v₀ i (fun j hj => by simp [v₀, hj]) hi
    have := congrArg g.inv.mulVec hgv₀
    rw [Matrix.mulVec_mulVec, g.inv_val, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact hv₀_ne this
  -- 9. Equivariance of `limMap`.
  have hlim_eq : ∀ g ∈ leviSubgroup lam, ∀ x (hx : x ∈ U) (hgx : g • x ∈ U),
      limMap (g • x) hgx = g • limMap x hx := by
    intro g hg x hx hgx
    have hrep_eq : Projectivization.mk k (g.val.mulVec x.rep) (by
        intro hz; have := congrArg g.inv.mulVec hz
        rw [Matrix.mulVec_mulVec, g.inv_val, Matrix.one_mulVec, Matrix.mulVec_zero] at this
        exact x.rep_nonzero this) = g • x := by
      conv_rhs => rw [← hmk_rep x]
      rfl
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff _ _ _ _ _).mp ((hmk_rep (g • x)).trans hrep_eq.symm)
    have hL : limMap (g • x) hgx = Projectivization.mk k (fun i => (limitCurve w wMin (g • x).rep i).eval 0)
        (by obtain ⟨i, hi, hne⟩ := hgx; intro hz; have := congrFun hz i; rw [eval_limitCurve_zero w wMin hwMin_le _ i, if_pos hi] at this; exact hne this) := rfl
    have hR : g • limMap x hx = Projectivization.mk k (g.val.mulVec fun i => (limitCurve w wMin x.rep i).eval 0)
        (by
          intro hz; have := congrArg g.inv.mulVec hz
          rw [Matrix.mulVec_mulVec, g.inv_val, Matrix.one_mulVec, Matrix.mulVec_zero] at this
          obtain ⟨i, hi, hne⟩ := hx
          have h0 := congrFun this i
          rw [eval_limitCurve_zero w wMin hwMin_le _ i, if_pos hi] at h0
          exact hne h0) := rfl
    rw [hL, hR]
    refine (Projectivization.mk_eq_mk_iff k _ _ _ _).mpr ⟨a, funext fun i => ?_⟩
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, eval_limitCurve_zero w wMin hwMin_le]
    by_cases hi : w i = wMin
    · rw [if_pos hi, ← hmulVec_block g hg x.rep i hi]
      have hia : a.val * g.val.mulVec x.rep i = (g • x).rep i := by
        simpa [Units.smul_def] using congrFun ha i
      exact hia
    · rw [if_neg hi, hmulVec_off g hg _ i (fun j hj => by simp [hj]) hi, mul_zero]
  -- 10. Transitivity of `leviSubgroup` on `S`.
  have htrans : ∀ x ∈ S, ∀ y ∈ S, ∃ g ∈ leviSubgroup lam, g • x = y := by
    intro x hx y hy
    -- Work inside the single block `W := { i : Fin n | w i = wMin }`.
    let W : Finset (Fin n) := Finset.univ.filter fun i => w i = wMin
    obtain ⟨ix, hix⟩ : ∃ i : Fin n, x.rep i ≠ 0 := by
      by_contra h; push Not at h; exact x.rep_nonzero (funext h)
    obtain ⟨iy, hiy⟩ : ∃ i : Fin n, y.rep i ≠ 0 := by
      by_contra h; push Not at h; exact y.rep_nonzero (funext h)
    have hixW : w ix = wMin := by by_contra h; exact hix (hx ix h)
    have hiyW : w iy = wMin := by by_contra h; exact hiy (hy iy h)
    -- Use `LinearEquiv` on `W → k` sending `x.rep|_W` to `y.rep|_W` via `LinearMap.exists_extend`?
    -- Simpler: swap `ix` and `iy` using a permutation matrix in `M_λ`, then scale + shear!
    let swapM (p q : Fin n) (hp : w p = wMin) (hq : w q = wMin) : Matrix.GeneralLinearGroup (Fin n) k :=
      Matrix.GeneralLinearGroup.mkOfDetNeZero
        (Matrix.of fun i j => if i = Equiv.swap p q j then (1 : k) else 0)
        (by
          have hsq : (Matrix.of fun i j : Fin n => if i = Equiv.swap p q j then (1 : k) else 0) *
              (Matrix.of fun i j : Fin n => if i = Equiv.swap p q j then (1 : k) else 0) = 1 := by
            ext i j; simp [Matrix.mul_apply, Matrix.one_apply]
          have := congrArg Matrix.det hsq
          rw [Matrix.det_mul, Matrix.det_one] at this
          exact left_ne_zero_of_mul_eq_one this)
    have hswap_mem : ∀ p q hp hq, swapM p q hp hq ∈ leviSubgroup lam := by
      intro p q hp hq; rw [hlevi]; intro i j hij
      change (if i = Equiv.swap p q j then (1 : k) else 0) = 0
      rw [if_neg]; intro heq; subst heq
      by_cases hj1 : j = p
      · subst hj1; simp [hp, hq] at hij
      · by_cases hj2 : j = q
        · subst hj2; simp [hp, hq] at hij
        · rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2] at hij; exact hij rfl
    -- Map any vector `u` supported on `W` with `u iMin ≠ 0` from `e_{iMin}` via shear matrix `E_u`.
    have hfrom_e : ∀ (u : Fin n → k), (∀ i, w i ≠ wMin → u i = 0) → u iMin ≠ 0 →
        ∃ g ∈ leviSubgroup lam, g.val.mulVec (Pi.single iMin 1) = u := by
      intro u hu hu0
      let M : Matrix (Fin n) (Fin n) k := Matrix.of fun i j =>
        if j = iMin then u i else if i = j then 1 else 0
      have hdet : M.det = u iMin := by
        -- Compute det directly via Leibniz formula `Matrix.det_apply`.
        rw [Matrix.det_apply]
        rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
        · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
          rw [Finset.prod_eq_single iMin]
          · simp [M]
          · intro j _ hj; simp [M, hj]
          · intro h; exact absurd (Finset.mem_univ iMin) h
        · intro σ _ hσ
          have ⟨j, hjne, hσj⟩ : ∃ j : Fin n, j ≠ iMin ∧ σ j ≠ j := by
            by_contra hall; push Not at hall
            apply hσ; apply Equiv.ext; intro j
            by_cases hj : j = iMin
            · by_contra hne
              have hne' : σ j ≠ iMin := fun h => hne (by rw [h, hj]; rfl)
              have : σ (σ j) = σ j := hall (σ j) hne'
              exact hne (σ.injective this)
            · exact hall j hj
          have hz : M (σ j) j = 0 := by simp [M, hjne, hσj]
          have hprod0 : (∏ i : Fin n, M (σ i) i) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j) hz
          simp [hprod0]
        · intro h; exact absurd (Finset.mem_univ 1) h
      let g := Matrix.GeneralLinearGroup.mkOfDetNeZero M (by rw [hdet]; exact hu0)
      refine ⟨g, (hlevi g).mpr fun i j hij => ?_, ?_⟩
      · change M i j = 0
        by_cases hj : j = iMin
        · subst hj; simp [M, hu i (by rwa [hiMin] at hij)]
        · have hij' : i ≠ j := fun h => hij (h ▸ rfl)
          simp [M, hj, hij']
      · ext i; simp [g, M, Matrix.mulVec, dotProduct, Pi.single_apply]
    -- Build `g₁` sending `[e_{iMin}] ↦ x` and `g₂` sending `[e_{iMin}] ↦ y`, then take `g₂ * g₁⁻¹`.
    have hreach : ∀ z ∈ S, ∃ g ∈ leviSubgroup lam,
        g • Projectivization.mk k (Pi.single iMin (1 : k))
          (by intro h; simpa using congrFun h iMin) = z := by
      intro z hz
      obtain ⟨iz, hiz⟩ : ∃ i : Fin n, z.rep i ≠ 0 := by
        by_contra h; push Not at h; exact z.rep_nonzero (funext h)
      have hizW : w iz = wMin := by by_contra h; exact hiz (hz iz h)
      let sw := swapM iz iMin hizW hiMin
      let u := sw.val.mulVec z.rep
      have hu_supp : ∀ i, w i ≠ wMin → u i = 0 :=
        fun i hi => hmulVec_off sw (hswap_mem iz iMin hizW hiMin) z.rep i hz hi
      have hu_iMin : u iMin ≠ 0 := by
        change (Finset.univ.sum fun j => (if iMin = Equiv.swap iz iMin j then (1 : k) else 0) * z.rep j) ≠ 0
        rw [Finset.sum_eq_single iz]
        · simpa using hiz
        · intro j _ hj; rw [if_neg]; · simp
          intro heq; apply hj; have := congrArg (Equiv.swap iz iMin) heq; simpa using this.symm
        · intro h; exact absurd (Finset.mem_univ iz) h
      obtain ⟨g₀, hg₀, hmv⟩ := hfrom_e u hu_supp hu_iMin
      refine ⟨sw⁻¹ * g₀, (leviSubgroup lam).mul_mem ((leviSubgroup lam).inv_mem (hswap_mem iz iMin hizW hiMin)) hg₀, ?_⟩
      change Projectivization.mk k ((sw.inv * g₀.val).mulVec (Pi.single iMin 1)) _ = z
      rw [← hmk_rep z]
      refine (Projectivization.mk_eq_mk_iff k _ _ _ _).mpr ⟨1, ?_⟩
      rw [one_smul, ← Matrix.mulVec_mulVec, hmv]
      have hsw_inv : sw.inv * sw.val = 1 := sw.inv_val
      dsimp only [u]; rw [Matrix.mulVec_mulVec, hsw_inv, Matrix.one_mulVec]
    obtain ⟨gx, hgx, hx_eq⟩ := hreach x hx
    obtain ⟨gy, hgy, hy_eq⟩ := hreach y hy
    refine ⟨gy * gx⁻¹, (leviSubgroup lam).mul_mem hgy ((leviSubgroup lam).inv_mem hgx), ?_⟩
    rw [mul_smul, ← hx_eq, inv_smul_smul, hy_eq]
  -- 11. Open `B_M`-orbit on `S`: `x₀ = [e_{iMax}]` and upper-triangular matrix `u_i` in column `iMax`!
  have hb_orbit : let iMax : Fin n := ⟨n - 1, by omega⟩
      ∃ x₀ ∈ S, ∀ y ∈ S, y.rep iMax ≠ 0 → ∃ b ∈ borelGL k n ⊓ leviSubgroup lam, b • x₀ = y := by
    intro iMax
    have hiMax_w : w iMax = wMin := by
      apply le_antisymm _ (hwMin_le iMax)
      have := hw (show iMin ≤ iMax from by change iMin.val ≤ n - 1; omega)
      rwa [hiMin] at this
    let eMax : Fin n → k := Pi.single iMax 1
    have heMax : eMax ≠ 0 := by
      intro h
      have h0 : (1 : k) = 0 := by simpa [eMax] using congrFun h iMax
      exact one_ne_zero h0
    let x₀ := Projectivization.mk k eMax heMax
    have hx₀_S : x₀ ∈ S := by
      intro i hwi
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff _ _ _ _ _).mp (hmk_rep x₀)
      have hi := congrFun ha i
      have hne : i ≠ iMax := fun h => hwi (h ▸ hiMax_w)
      simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, eMax, Pi.single_eq_of_ne hne, mul_zero] at hi
      exact hi.symm
    refine ⟨x₀, hx₀_S, fun y hy hy_ne => ?_⟩
    let M : Matrix (Fin n) (Fin n) k := Matrix.of fun i j =>
      if j = iMax then y.rep i else if i = j then 1 else 0
    have hupper : ∀ i j : Fin n, j < i → M i j = 0 := by
      intro i j hji
      have hj_ne : j ≠ iMax := ne_of_lt (lt_of_lt_of_le hji (by change i.val ≤ n - 1; omega))
      simp [M, hj_ne, ne_of_gt hji]
    have hdet : M.det = y.rep iMax := by
      rw [Matrix.det_of_isUpperTriangular fun i j hji => hupper i j hji]
      rw [Finset.prod_eq_single iMax]
      · simp [M]
      · intro j _ hj; simp [M, hj]
      · intro h; exact absurd (Finset.mem_univ iMax) h
    let b := Matrix.GeneralLinearGroup.mkOfDetNeZero M (by rw [hdet]; exact hy_ne)
    refine ⟨b, ⟨hupper, (hlevi b).mpr fun i j hij => ?_⟩, ?_⟩
    · change M i j = 0
      by_cases hj : j = iMax
      · subst hj; simp [M, hy i (by rwa [hiMax_w] at hij)]
      · have hij' : i ≠ j := fun h => hij (h ▸ rfl)
        simp [M, hj, hij']
    · change Projectivization.mk k (M.mulVec eMax) _ = y
      rw [← hmk_rep y]
      congr 1; ext i; simp [M, eMax, Matrix.mulVec, dotProduct, Pi.single_apply]
  exact ⟨hlevi, hfix, hS_sub, hU_ne, hcurve, hlim_S, hS_inv, hU_inv, hlim_eq, htrans, hb_orbit⟩

end OMA385305

theorem OMA.solution : type_of% @OMA.S_mo_385305.main :=
  ⟨OMA385305.part1, OMA385305.part2⟩
