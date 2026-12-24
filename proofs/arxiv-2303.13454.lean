import OMAStatements.S_arxiv_2303_13454
import Mathlib

namespace OMA_H_O
open OMA.S_arxiv_2303_13454 Polynomial

variable {m : ℕ} {K : Type} [Field K]

noncomputable abbrev phi : Matrix (Fin m) (Fin m) K ≃ₐ[K] Module.End K (Fin m → K) :=
  Matrix.toLinAlgEquiv'

noncomputable def dgH : (Fin m → Kˣ) →* Matrix.GeneralLinearGroup (Fin m) K :=
  (Units.map (Matrix.diagonalRingHom (Fin m) K).toMonoidHom).comp
    (MulEquiv.piUnits (M := fun _ : Fin m => K)).symm.toMonoidHom

lemma dgH_val (d : Fin m → Kˣ) : (dgH d).val = Matrix.diagonal (fun i => (d i : K)) := rfl

lemma ss_iff (g : Matrix.GeneralLinearGroup (Fin m) K) :
    IsSSMat g ↔ ∃ P d, P * g * P⁻¹ = dgH d := by
  constructor
  · rintro ⟨P, d, h⟩; exact ⟨P, d, Units.ext h⟩
  · rintro ⟨P, d, h⟩; exact ⟨P, d, by rw [h]; rfl⟩

lemma ss_zpow {g : Matrix.GeneralLinearGroup (Fin m) K} (h : IsSSMat g) (z : ℤ) :
    IsSSMat (g ^ z) := by
  rw [ss_iff] at *
  obtain ⟨P, d, h⟩ := h
  exact ⟨P, d ^ z, by rw [map_zpow, ← h, conj_zpow]⟩

lemma ss_conj {g : Matrix.GeneralLinearGroup (Fin m) K} (h : IsSSMat g)
    (s : Matrix.GeneralLinearGroup (Fin m) K) : IsSSMat (s * g * s⁻¹) := by
  rw [ss_iff] at *
  obtain ⟨P, d, h⟩ := h
  exact ⟨P * s⁻¹, d, by rw [← h]; group⟩

lemma semi (P A D : Matrix (Fin m) (Fin m) K) (h : SemiconjBy P A D) (F : K[X]) :
    P * aeval A F = aeval D F * P := by
  induction F using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, map_add, mul_add, add_mul, ha, hb]
  | monomial n a =>
    have := (h.pow_right n).eq
    rw [aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def,
      mul_smul_comm, smul_mul_assoc, this]

lemma aeval_diag (d : Fin m → K) (F : K[X]) :
    aeval (Matrix.diagonal d) F = Matrix.diagonal (fun i => F.eval (d i)) := by
  induction F using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, ha, hb, Matrix.diagonal_add]; simp
  | monomial n a =>
    rw [aeval_monomial, ← Algebra.smul_def, Matrix.diagonal_pow, ← Matrix.diagonal_smul]
    congr 1; funext i; simp

lemma annih {g : Matrix.GeneralLinearGroup (Fin m) K} (h : IsSSMat g) :
    ∃ s : Finset K, (∀ c ∈ s, c ≠ 0) ∧ aeval g.val (∏ c ∈ s, (X - C c)) = 0 := by
  classical
  rw [ss_iff] at h
  obtain ⟨P, d, h⟩ := h
  refine ⟨Finset.univ.image (fun i => (d i : K)), ?_, ?_⟩
  · intro c hc
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc
    exact (d i).ne_zero
  · have h1 : P * g = dgH d * P := by rw [← h]; group
    have h2 := semi P.val g.val (dgH d).val (congrArg Units.val h1)
      (∏ c ∈ Finset.univ.image (fun i => (d i : K)), (X - C c))
    rw [dgH_val, aeval_diag] at h2
    have h3 : (fun i => (∏ c ∈ Finset.univ.image (fun i => (d i : K)), (X - C c)).eval (d i : K))
        = fun _ => 0 := by
      funext i
      rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_image_of_mem _ (Finset.mem_univ i)) (by simp)
    rw [h3, Matrix.diagonal_zero, zero_mul] at h2
    exact (Units.mul_right_eq_zero P).1 h2

lemma diag_of_ss [IsAlgClosed K] (g : Matrix.GeneralLinearGroup (Fin m) K)
    (h : (phi g.val).IsSemisimple) : IsSSMat g := by
  classical
  set f : Module.End K (Fin m → K) := phi g.val with hf
  have ht : ⨆ μ, f.eigenspace μ = ⊤ :=
    h.iSup_maxGenEigenspace_eq_top_iff.1 (Module.End.iSup_maxGenEigenspace_eq_top f)
  have hi := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top f.eigenspaces_iSupIndep ht
  let b0 := hi.collectedBasis (fun μ => Module.finBasis K (f.eigenspace μ))
  let e := b0.indexEquiv (Pi.basisFun K (Fin m))
  let B := b0.reindex e
  have hB : ∀ i, g.val.mulVec (B i) = (e.symm i).1 • B i := by
    intro i
    have h1 : b0 (e.symm i) ∈ f.eigenspace (e.symm i).1 := hi.collectedBasis_mem _ _
    have h2 := Module.End.mem_eigenspace_iff.1 h1
    have h3 : B i = b0 (e.symm i) := by simp [B]
    rw [h3, ← h2]; rfl
  have hc : ∀ i, (e.symm i).1 ≠ 0 := by
    intro i h0
    have h1 := hB i
    rw [h0, zero_smul] at h1
    have h2 := congrArg (g⁻¹.val.mulVec) h1
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h2
    exact B.ne_zero i h2
  let Q : Matrix.GeneralLinearGroup (Fin m) K :=
    ⟨(Pi.basisFun K (Fin m)).toMatrix B, B.toMatrix (Pi.basisFun K (Fin m)),
      Module.Basis.toMatrix_mul_toMatrix_flip _ _, Module.Basis.toMatrix_mul_toMatrix_flip _ _⟩
  rw [ss_iff]
  refine ⟨Q⁻¹, fun i => Units.mk0 _ (hc i), ?_⟩
  have : g * Q = Q * dgH (fun i => Units.mk0 _ (hc i)) := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, dgH_val]
    ext i j
    rw [Matrix.mul_diagonal]
    have h1 := congrFun (hB j) i
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    rw [mul_comm]
    exact h1
  rw [mul_assoc, inv_inv, this]; group

lemma ss_end [CharZero K] {g : Matrix.GeneralLinearGroup (Fin m) K} (h : IsSSMat g) :
    (phi g.val).IsSemisimple := by
  obtain ⟨s, -, h⟩ := annih h
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero (p := ∏ c ∈ s, (X - C c)) ?_ ?_
  · refine (separable_prod' ?_ fun x _ => separable_X_sub_C).squarefree
    intro x _ y _ hxy
    exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero_of_ne hxy).isUnit
  · have := aeval_algHom_apply (phi (m := m) (K := K)).toAlgHom g.val
      (∏ c ∈ s, (X - C c))
    rw [h, map_zero] at this
    exact this

lemma ss_of_pow [IsAlgClosed K] [CharZero K] {g : Matrix.GeneralLinearGroup (Fin m) K} {M : ℕ}
    (hM : M ≠ 0) (h : IsSSMat (g ^ M)) : IsSSMat g := by
  obtain ⟨s, hs, h⟩ := annih h
  apply diag_of_ss
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (p := expand K M (∏ c ∈ s, (X - C c))) ?_ ?_
  · rw [map_prod]
    refine (separable_prod' ?_ fun x hx => ?_).squarefree
    · intro x _ y _ hxy
      exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero_of_ne hxy).isUnit).map
        (expand K M).toRingHom
    · rw [map_sub, expand_X, expand_C]
      exact separable_X_pow_sub_C x (by exact_mod_cast hM) (hs x hx)
  · have := aeval_algHom_apply (phi (m := m) (K := K)).toAlgHom g.val
      (expand K M (∏ c ∈ s, (X - C c)))
    have h' : aeval g.val (expand K M (∏ c ∈ s, (X - C c))) = 0 := by
      rw [expand_aeval, ← Units.val_pow_eq_pow_val, h]
    rw [h', map_zero] at this
    exact this

lemma root_aux [CharZero K] (u : Matrix.GeneralLinearGroup (Fin m) K) (N k : ℕ) :
    ∀ x : Matrix (Fin m) (Fin m) K, ((LinearMap.mulLeft K (u.val - 1) - LinearMap.mulRight K (u.val - 1)) ^ k) x = 0 →
      u.val ^ (N+1) * x = x * u.val ^ (N+1) → u.val * x = x * u.val := by
  induction k with
  | zero => intro x hx _; have : x = 0 := by simpa using hx
            simp [this]
  | succ k ih =>
    intro x hx hc
    have hD : (LinearMap.mulLeft K (u.val - 1) - LinearMap.mulRight K (u.val - 1)) x = u.val * x - x * u.val := by
      rw [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]; noncomm_ring
    rw [pow_succ, Module.End.mul_apply, hD] at hx
    have hcu : u.val ^ (N+1) * u.val = u.val * u.val ^ (N+1) := by rw [← pow_succ, ← pow_succ']
    have hy := ih _ hx (by
      have e1 : u.val ^ (N+1) * (u.val * x) = (u.val * x) * u.val ^ (N+1) := by
        rw [← mul_assoc, hcu, mul_assoc, hc, mul_assoc]
      have e2 : u.val ^ (N+1) * (x * u.val) = (x * u.val) * u.val ^ (N+1) := by
        rw [← mul_assoc, hc, mul_assoc, hcu, mul_assoc]
      rw [mul_sub, sub_mul, e1, e2])
    have key : ∀ j : ℕ, u.val ^ j * x - x * u.val ^ j
        = (j : K) • (u.val ^ (j-1) * (u.val * x - x * u.val)) := by
      intro j
      induction j with
      | zero => simp
      | succ j ihj =>
        have e1 : u.val ^ (j+1) * x - x * u.val ^ (j+1)
          = u.val ^ j * (u.val * x - x * u.val) + (u.val ^ j * x - x * u.val ^ j) * u.val := by
          rw [pow_succ]; noncomm_ring
        rw [e1, ihj, smul_mul_assoc, mul_assoc _ _ u.val, ← hy, ← mul_assoc _ u.val]
        rcases j with _ | j
        · simp
        · rw [Nat.add_sub_cancel, Nat.add_sub_cancel, ← pow_succ]
          push_cast
          module
    have h1 := key (N+1)
    rw [hc, sub_self] at h1
    have h2 := (smul_eq_zero.1 h1.symm).resolve_left (by exact_mod_cast Nat.succ_ne_zero N)
    rw [← Units.val_pow_eq_pow_val] at h2
    exact sub_eq_zero.1 ((Units.mul_right_eq_zero _).1 h2)

lemma root_comm [CharZero K] {u s : Matrix.GeneralLinearGroup (Fin m) K} (hu : IsUnipMat u) {N : ℕ}
    (hN : 0 < N) (h : Commute (u ^ N) s) : Commute u s := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  obtain ⟨k, hk⟩ := (LinearMap.commute_mulLeft_right (R := K) (u.val - 1) (u.val - 1)).isNilpotent_sub
    ((LinearMap.isNilpotent_mulLeft_iff K _).2 hu) ((LinearMap.isNilpotent_mulRight_iff K _).2 hu)
  exact Units.ext (root_aux u N k s.val (by rw [hk]; rfl) (congrArg Units.val h.eq))

lemma nil_aux {a b : Matrix.GeneralLinearGroup (Fin m) K} (h : Commute a b) (hb : IsUnipMat b)
    (N : ℕ) : IsNilpotent ((a ^ N).val * ((b ^ N).val - 1)) := by
  obtain ⟨k, hk⟩ := hb
  have hab : Commute a.val b.val := congrArg Units.val h.eq
  have hc : Commute (a.val ^ N * ∑ i ∈ Finset.range N, b.val ^ i) (b.val - 1) := by
    refine Commute.sub_right (Commute.mul_left (hab.pow_left N) ?_) (Commute.one_right _)
    exact Commute.sum_left _ _ _ fun i _ => (Commute.refl b.val).pow_left i
  refine ⟨k, ?_⟩
  rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ← geom_sum_mul, ← mul_assoc, hc.mul_pow,
    hk, mul_zero]

lemma unip_conj {b : Matrix.GeneralLinearGroup (Fin m) K} (hb : IsUnipMat b)
    (s : Matrix.GeneralLinearGroup (Fin m) K) : IsUnipMat (s * b * s⁻¹) := by
  obtain ⟨k, hk⟩ := hb
  refine ⟨k, ?_⟩
  have : (s * b * s⁻¹).val - 1 = s.val * (b.val - 1) * s⁻¹.val := by
    rw [mul_sub, sub_mul, mul_one, Units.mul_inv]; rfl
  rw [this, Units.conj_pow, hk]; simp

lemma comm_u [IsAlgClosed K] [CharZero K] {a b s : Matrix.GeneralLinearGroup (Fin m) K}
    (ha : IsSSMat a) (hb : IsUnipMat b) (hab : Commute a b) {N : ℕ} (hN : 0 < N)
    (h : Commute ((a * b) ^ N) s) : Commute b s := by
  have hab' : Commute (s * a * s⁻¹) (s * b * s⁻¹) := by
    change _ * _ = _ * _
    have := hab.eq
    calc _ = s * (a * b) * s⁻¹ := by group
      _ = s * (b * a) * s⁻¹ := by rw [this]
      _ = _ := by group
  have hs : ∀ {c : Matrix.GeneralLinearGroup (Fin m) K}, IsSSMat c →
      (phi (c ^ N).val).IsSemisimple := fun hc => by
    have := ss_zpow hc N
    rw [zpow_natCast] at this
    exact ss_end this
  have hE : (a ^ N) * (b ^ N) = (s * a * s⁻¹) ^ N * (s * b * s⁻¹) ^ N := by
    rw [← hab.mul_pow, ← hab'.mul_pow]
    have : s * a * s⁻¹ * (s * b * s⁻¹) = s * (a * b) * s⁻¹ := by group
    rw [this, conj_pow, ← h.eq, mul_inv_cancel_right]
  have hcm : ∀ {c d : Matrix.GeneralLinearGroup (Fin m) K}, Commute c d →
      Commute ((c ^ N).val * ((d ^ N).val - 1)) (c ^ N).val := fun {c d} hcd => by
    have h1 : Commute (d ^ N).val (c ^ N).val := congrArg Units.val (hcd.symm.pow_pow N N).eq
    exact (Commute.refl _).mul_left (h1.sub_left (Commute.one_left _))
  have hu := Module.End.isNilpotent_isSemisimple_unique
    ((nil_aux hab hb N).map (phi (m := m) (K := K))) (hs ha)
    ((nil_aux hab' (unip_conj hb s) N).map (phi (m := m) (K := K)))
    (hs (ss_conj ha s))
    ((hcm hab).map (phi (m := m) (K := K)))
    ((hcm hab').map (phi (m := m) (K := K)))
    (by
      rw [← map_add, ← map_add]
      congr 1
      have := congrArg Units.val hE
      rw [Units.val_mul, Units.val_mul] at this
      rw [mul_sub, mul_sub, mul_one, mul_one, sub_add_cancel, sub_add_cancel, this])
  have h1 : a ^ N = (s * a * s⁻¹) ^ N := Units.ext ((phi (m := m) (K := K)).injective hu.2)
  rw [← h1] at hE
  have h2 := mul_left_cancel hE
  rw [conj_pow] at h2
  refine root_comm hb hN ?_
  change _ * _ = _ * _
  nth_rewrite 1 [h2]
  group

lemma conj_iter {G : Type*} [Group G] {g s : G} {q : ℕ} (h : g * s * g⁻¹ = s ^ q) (k : ℕ) :
    g ^ k * s * (g ^ k)⁻¹ = s ^ (q ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc _ = g * (g ^ k * s * (g ^ k)⁻¹) * g⁻¹ := by rw [pow_succ']; group
      _ = _ := by rw [ih, ← conj_pow, h, ← pow_mul, ← pow_succ']

lemma fin_order {s g : Matrix.GeneralLinearGroup (Fin m) K} {q : ℕ} (hs : IsSSMat s)
    (h : g * s * g⁻¹ = s ^ q) : ∃ N, 0 < N ∧ s ^ (q ^ N) = s := by
  classical
  rw [ss_iff] at hs
  obtain ⟨P, d, hd⟩ := hs
  let R := P * g * P⁻¹
  have hR : R * dgH d = dgH (d ^ q) * R := by
    rw [map_pow, ← hd, conj_pow, ← h]; simp only [R]; group
  clear_value R
  have hent : ∀ i j, R.val i j ≠ 0 → d i ^ q = d j := by
    intro i j hij
    have h0 : (R * dgH d).val = (dgH (d ^ q) * R).val := congrArg Units.val hR
    have h1 := congrFun (congrFun h0 i) j
    rw [Units.val_mul, Units.val_mul, dgH_val, dgH_val, Matrix.mul_diagonal,
      Matrix.diagonal_mul, mul_comm] at h1
    exact Units.ext (mul_right_cancel₀ hij h1).symm
  have hrow : ∀ i, ∃ j, d i ^ q = d j := by
    intro i
    by_contra hc
    push Not at hc
    have h0 : ∀ j, R.val i j = 0 := fun j => by_contra fun hh => hc j (hent i j hh)
    have h2 : R.val * R⁻¹.val = 1 := Units.mul_inv R
    have h1 := congrFun (congrFun h2 i) i
    rw [Matrix.mul_apply] at h1
    simp [h0] at h1
  have hcol : ∀ j, ∃ i, d i ^ q = d j := by
    intro j
    by_contra hc
    push Not at hc
    have h0 : ∀ i, R.val i j = 0 := fun i => by_contra fun hh => hc i (hent i j hh)
    have h2 : R⁻¹.val * R.val = 1 := Units.inv_mul R
    have h1 := congrFun (congrFun h2 j) j
    rw [Matrix.mul_apply] at h1
    simp [h0] at h1
  let T : Set.range d → Set.range d := fun x => ⟨x.1 ^ q, by
    obtain ⟨_, i, rfl⟩ := x
    obtain ⟨j, hj⟩ := hrow i
    exact ⟨j, hj.symm⟩⟩
  have hT : Function.Surjective T := by
    rintro ⟨_, j, rfl⟩
    obtain ⟨i, hi⟩ := hcol j
    exact ⟨⟨d i, i, rfl⟩, Subtype.ext hi⟩
  let e : Equiv.Perm (Set.range d) := Equiv.ofBijective T (Finite.surjective_iff_bijective.1 hT)
  have he : ∀ (k : ℕ) x, ((e ^ k) x).1 = x.1 ^ (q ^ k) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ, Equiv.Perm.mul_apply, ih, pow_succ', pow_mul]; rfl
  refine ⟨orderOf e, orderOf_pos e, ?_⟩
  have h1 : d ^ (q ^ orderOf e) = d := by
    funext i
    have := he (orderOf e) ⟨d i, i, rfl⟩
    rw [pow_orderOf_eq_one] at this
    exact this.symm
  have h2 : P * s ^ (q ^ orderOf e) * P⁻¹ = P * s * P⁻¹ := by
    rw [← conj_pow, hd, ← map_pow, h1]
  exact mul_left_cancel (mul_right_cancel h2)

lemma act {A G : Type*} [Group A] [Group G] (fn : A →* G) (b : MulAut A) (c : G)
    (h : ∀ x, fn (b x) = c * fn x * c⁻¹) (k : ℤ) :
    ∀ x, fn ((b ^ k) x) = c ^ k * fn x * (c ^ k)⁻¹ := by
  have h' : ∀ x, fn (b⁻¹ x) = c⁻¹ * fn x * c := by
    intro x
    have := h (b⁻¹ x)
    rw [MulAut.apply_inv_self] at this
    rw [this]; group
  induction k using Int.induction_on with
  | zero => intro x; simp
  | succ k ih => intro x; rw [zpow_add_one, MulAut.mul_apply, ih, h, zpow_add_one]; group
  | pred k ih => intro x; rw [zpow_sub_one, MulAut.mul_apply, ih, h', zpow_sub_one]; group

noncomputable def fnH {p : ℕ} {G : Type*} [Group G] (n : PPrime p) (s : G) (hs : s ^ n.val = 1) :
    Multiplicative (TameInertia p) →* G where
  toFun x := s ^ ((Multiplicative.toAdd x).val n).val
  map_one' := by
    change s ^ (0 : ZMod n.val).val = 1
    simp
  map_mul' x y := by
    haveI : NeZero n.val := ⟨n.2.1.ne'⟩
    change s ^ ((Multiplicative.toAdd x).val n + (Multiplicative.toAdd y).val n).val = _
    rw [ZMod.val_add, ← pow_add]
    exact (pow_eq_pow_mod _ hs).symm

lemma surj {p q : ℕ} (hp : p.Prime) (hpq : p ∣ q) (hq2 : 2 ≤ q)
    (hq : ∀ n : PPrime p, Nat.Coprime q n.val) [IsAlgClosed K] [CharZero K]
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin m) K)) (hG : JordanClosed G)
    (s : G) (hs : IsSSMat s.val) (g : G) (hg : g * s * g⁻¹ = s ^ q) :
    ∃ r : TameWeil p q hq →* G, IsTameParam hq G r ∧
      r (SemidirectProduct.inl (Multiplicative.ofAdd (sigma p))) = s := by
  obtain ⟨N, hN, hsN⟩ := fin_order hs (congrArg Subtype.val hg)
  replace hsN : s ^ (q ^ N) = s := Subtype.ext hsN
  have hqN : 2 ≤ q ^ N := hq2.trans (Nat.le_self_pow hN.ne' q)
  have hsn : s ^ (q ^ N - 1) = 1 := by
    have : s ^ (q ^ N - 1) * s = 1 * s := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), hsN, one_mul]
    exact mul_right_cancel this
  let n : PPrime p := ⟨q ^ N - 1, by omega, fun hd => by
    have h1 : p ∣ q ^ N := hpq.trans (dvd_pow_self q hN.ne')
    have h2 := (Nat.dvd_sub h1 hd)
    rw [Nat.sub_sub_self (by omega)] at h2
    exact hp.one_lt.ne' (Nat.dvd_one.1 h2)⟩
  haveI : NeZero n.val := ⟨n.2.1.ne'⟩
  obtain ⟨a, b, haG, hbG, ha, hb, hab, hgab⟩ := hG g.val g.2
  have hcs : Commute b s.val := by
    refine comm_u ha hb hab hN ?_
    rw [← hgab]
    have := conj_iter hg N
    rw [hsN] at this
    have h3 := mul_inv_eq_iff_eq_mul.1 this
    exact congrArg Subtype.val h3
  let h : G := ⟨a, haG⟩
  have hh : h * s * h⁻¹ = s ^ q := by
    rw [← hg]
    apply Subtype.ext
    change a * s.val * a⁻¹ = g.val * s.val * g.val⁻¹
    rw [hgab]
    calc _ = a * (s.val * b) * b⁻¹ * a⁻¹ := by group
      _ = a * (b * s.val) * b⁻¹ * a⁻¹ := by rw [hcs.eq]
      _ = _ := by group
  let fn := fnH n s hsn
  let A : MulAut (Multiplicative (TameInertia p)) := AddEquiv.toMultiplicative (mulQEquiv hq)
  have hA : ∀ x, fn (A x) = h * fn x * h⁻¹ := by
    intro x
    change s ^ ((q : ZMod n.val) * (Multiplicative.toAdd x).val n).val
      = h * s ^ ((Multiplicative.toAdd x).val n).val * h⁻¹
    rw [← conj_pow, hh, ← pow_mul, ZMod.val_mul, ← pow_eq_pow_mod _ hsn, ZMod.val_natCast,
      pow_mul, ← pow_eq_pow_mod _ hsn, ← pow_mul]
  have hA' : ∀ x, fn (A⁻¹ x) = h⁻¹ * fn x * h⁻¹⁻¹ := by
    intro x
    have := hA (A⁻¹ x)
    rw [MulAut.apply_inv_self] at this
    rw [this]; group
  let r : TameWeil p q hq →* G := SemidirectProduct.lift fn (zpowersHom G h⁻¹) (by
    intro k
    refine MonoidHom.ext fun x => ?_
    exact act fn A⁻¹ h⁻¹ hA' (Multiplicative.toAdd k) x)
  have hinl : ∀ x, r (SemidirectProduct.inl x) = fn x := fun x => SemidirectProduct.lift_inl _ _ _ _
  have hinr : ∀ k, r (SemidirectProduct.inr k) = h⁻¹ ^ (Multiplicative.toAdd k) :=
    fun k => SemidirectProduct.lift_inr _ _ _ _
  refine ⟨r, ⟨⟨n, fun x hx => ?_⟩, fun w => ?_⟩, ?_⟩
  · rw [hinl]
    change s ^ (x.val n).val = 1
    rw [hx]; simp
  · have hcN : Commute s (h⁻¹ ^ N) := by
      have := conj_iter hh N
      rw [hsN] at this
      rw [inv_pow]
      have h3 : Commute (h ^ N) s := mul_inv_eq_iff_eq_mul.1 this
      exact h3.symm.inv_right
    set k := Multiplicative.toAdd w.right with hk
    have h1 : r w ^ N = s ^ ((Multiplicative.toAdd (w ^ N).left).val n).val * (h⁻¹ ^ N) ^ k := by
      rw [← map_pow]
      conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right (w ^ N)]
      rw [map_mul, hinl, hinr]
      have h2 : (w ^ N).right = w.right ^ N := map_pow SemidirectProduct.rightHom w N
      rw [h2, toAdd_pow, ← hk, nsmul_eq_mul, zpow_mul, zpow_natCast]
      rfl
    have h3 : r w ^ (N * n.val) = h ^ (-(N * k * n.val) : ℤ) := by
      rw [pow_mul, h1, ((hcN.zpow_right k).pow_left _).mul_pow, ← pow_mul, mul_comm _ n.val,
        pow_mul, hsn, one_pow, one_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
        inv_zpow', mul_assoc]
    refine ss_of_pow (M := N * n.val) (Nat.mul_ne_zero hN.ne' n.2.1.ne') ?_
    have h4 := congrArg Subtype.val h3
    have h5 := ss_zpow ha (-(N * k * n.val) : ℤ)
    rw [show ((r w).val ^ (N * n.val)) = a ^ (-(N * k * n.val) : ℤ) from h4]
    exact h5
  · rw [hinl]
    change s ^ (1 : ZMod n.val).val = s
    rw [ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ hsn, pow_one]

lemma param_pow {p q : ℕ} (hq : ∀ n : PPrime p, Nat.Coprime q n.val)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin m) K)) (r : TameWeil p q hq →* G)
    (n n' : PPrime p) (hd : n.val ∣ n'.val)
    (hn : ∀ x : TameInertia p, x.val n = 0 → r (SemidirectProduct.inl (Multiplicative.ofAdd x)) = 1)
    (t : TameInertia p) : r (SemidirectProduct.inl (Multiplicative.ofAdd t)) =
      r (SemidirectProduct.inl (Multiplicative.ofAdd (sigma p))) ^ (t.val n').val := by
  haveI : NeZero n'.val := ⟨n'.2.1.ne'⟩
  have h1 : (t + -((t.val n').val • sigma p)).val n = 0 := by
    change t.val n + -((t.val n').val • (1 : ZMod n.val)) = 0
    rw [← t.compat n n' hd, nsmul_eq_mul, mul_one]
    conv_lhs => enter [1]; rw [← ZMod.natCast_zmod_val (t.val n')]
    rw [map_natCast, add_neg_cancel]
  have h2 := hn _ h1
  rw [ofAdd_add, ofAdd_neg, ofAdd_nsmul, map_mul, map_mul, map_inv, map_inv, map_pow, map_pow] at h2
  exact mul_inv_eq_one.1 h2

lemma part1 {p q : ℕ} (hp : p.Prime) (hpq : p ∣ q) (hq2 : 2 ≤ q)
    (hq : ∀ n : PPrime p, Nat.Coprime q n.val) [IsAlgClosed K] [CharZero K]
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin m) K)) (hG : JordanClosed G) :
    ∃ e : TameParamI hq G ≃ ConjQ q G,
        ∀ r : {r : TameWeil p q hq →* G // IsTameParam hq G r},
          e (Quotient.mk _ r) = Quotient.mk _ (evalAtSigma hq G r) := by
  let F : TameParamI hq G → ConjQ q G := Quotient.lift
    (fun r => Quotient.mk _ (evalAtSigma hq G r))
    (fun _ _ ⟨x, hx⟩ => Quotient.sound ⟨x, hx (sigma p)⟩)
  refine ⟨Equiv.ofBijective F ⟨?_, ?_⟩, fun r => rfl⟩
  · intro a b
    induction a using Quotient.inductionOn with | _ r₁ =>
    induction b using Quotient.inductionOn with | _ r₂ =>
    intro h
    obtain ⟨x, hx⟩ := Quotient.exact h
    apply Quotient.sound
    refine ⟨x, fun t => ?_⟩
    obtain ⟨n₁, h₁⟩ := r₁.2.1
    obtain ⟨n₂, h₂⟩ := r₂.2.1
    let n' : PPrime p := ⟨n₁.val * n₂.val, Nat.mul_pos n₁.2.1 n₂.2.1, fun hd =>
      ((Nat.Prime.dvd_mul hp).1 hd).elim n₁.2.2 n₂.2.2⟩
    rw [param_pow hq G r₁.1 n₁ n' (Dvd.intro _ rfl) h₁ t,
      param_pow hq G r₂.1 n₂ n' (Dvd.intro_left _ rfl) h₂ t, ← conj_pow]
    exact congrArg (· ^ (t.val n').val) hx
  · intro c
    induction c using Quotient.inductionOn with | _ s =>
    obtain ⟨g, hg⟩ := s.2.2
    obtain ⟨r, hr, hrs⟩ := surj hp hpq hq2 hq G hG s.1 s.2.1 g hg
    refine ⟨Quotient.mk _ ⟨r, hr⟩, ?_⟩
    change Quotient.mk _ (evalAtSigma hq G ⟨r, hr⟩) = _
    congr 1
    exact Subtype.ext hrs

lemma lo {α β : Type*} {S : Setoid α} (f : α → β) (hf : ∀ a b, S a b → f a = f b)
    (z : Quotient S) (w : α) (h : z = Quotient.mk S w) : Quotient.liftOn z f hf = f w := by
  subst h; rfl

lemma part2 {p q : ℕ} (hq : ∀ n : PPrime p, Nat.Coprime q n.val) :
    ∀ (m₁ m₂ : ℕ)
      (H : Subgroup (Matrix.GeneralLinearGroup (Fin m₁) K))
      (G : Subgroup (Matrix.GeneralLinearGroup (Fin m₂) K))
      (eH : TameParamI hq H ≃ ConjQ q H)
      (eG : TameParamI hq G ≃ ConjQ q G),
      (∀ r : {r : TameWeil p q hq →* H // IsTameParam hq H r},
        eH (Quotient.mk _ r) = Quotient.mk _ (evalAtSigma hq H r)) →
      (∀ r : {r : TameWeil p q hq →* G // IsTameParam hq G r},
        eG (Quotient.mk _ r) = Quotient.mk _ (evalAtSigma hq G r)) →
      ∀ (ρ : H →* G) (hρ : ∀ x : H, IsSSMat x.val → IsSSMat (ρ x).val)
        (r : {r : TameWeil p q hq →* H // IsTameParam hq H r}),
        eG (Quotient.mk _ ⟨ρ.comp r.val,
            ⟨by obtain ⟨n, hn⟩ := r.property.1
                exact ⟨n, fun x hx => by simp [hn x hx]⟩,
             fun w => hρ _ (r.property.2 w)⟩⟩) =
          Quotient.liftOn (eH (Quotient.mk _ r))
            (fun s => Quotient.mk (conjQSetoid (q := q) G) ⟨ρ s.val, hρ _ s.property.1,
              by obtain ⟨g, hg⟩ := s.property.2
                 exact ⟨ρ g, by rw [← map_inv, ← map_mul, ← map_mul, hg, map_pow]⟩⟩)
            (fun _ _ ⟨x, hx⟩ => Quotient.sound ⟨ρ x, by rw [← map_inv, ← map_mul, ← map_mul, hx]⟩) := by
  intro m₁ m₂ H G eH eG h1 h2 ρ hρ r
  refine (h2 _).trans (Eq.trans ?_ (lo _ _ _ _ (h1 r)).symm)
  rfl

end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_13454.main := by
  intro p f hp hf K _ _ _ q hq
  refine ⟨fun m G hG => ?_, ?_⟩
  · exact OMA_H_O.part1 hp (dvd_pow_self p (by omega))
      (hp.two_le.trans (Nat.le_self_pow (by omega) p)) hq G hG
  · exact OMA_H_O.part2 hq
