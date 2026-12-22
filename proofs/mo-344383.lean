import OMAStatements.S_mo_344383
import Mathlib

-- Problem: mo-344383
-- Upstream: https://mathoverflow.net/questions/344383
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_344383

namespace OMA.P344383

theorem mz (F : CharZeroField) (a : F.carrier) : F.mul a F.zero = F.zero := by
  have h1 : F.mul a F.zero = F.add (F.mul a F.zero) (F.mul a F.zero) := by
    rw [← F.left_distrib, F.zero_add]
  have h2 := congrArg (fun z => F.add z (F.neg (F.mul a F.zero))) h1
  rw [F.add_neg, F.add_assoc, F.add_neg, F.add_comm _ F.zero, F.zero_add] at h2
  exact h2.symm

instance zI (F : CharZeroField) : Zero F.carrier := ⟨F.zero⟩
instance aI (F : CharZeroField) : Add F.carrier := ⟨F.add⟩
instance nI (F : CharZeroField) : Neg F.carrier := ⟨F.neg⟩
instance zV {F : CharZeroField} (V : VecSpace F) : Zero V.carrier := ⟨V.zero⟩
instance aV {F : CharZeroField} (V : VecSpace F) : Add V.carrier := ⟨V.add⟩
instance nV {F : CharZeroField} (V : VecSpace F) : Neg V.carrier := ⟨V.neg⟩

open Classical in
noncomputable instance fld (F : CharZeroField) : Field F.carrier where
  add := F.add
  zero := F.zero
  one := F.one
  neg := F.neg
  mul := F.mul
  inv := fun a => if a = F.zero then F.zero else F.inv a
  add_assoc := F.add_assoc
  add_comm := F.add_comm
  zero_add := F.zero_add
  add_zero := fun a => (F.add_comm a F.zero).trans (F.zero_add a)
  neg_add_cancel := fun a => (F.add_comm _ a).trans (F.add_neg a)
  mul_assoc := F.mul_assoc
  mul_comm := F.mul_comm
  one_mul := F.one_mul
  mul_one := fun a => (F.mul_comm a F.one).trans (F.one_mul a)
  left_distrib := F.left_distrib
  right_distrib := fun a b c => by
    show F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c)
    rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]
  zero_mul := fun a => (F.mul_comm F.zero a).trans (mz F a)
  mul_zero := mz F
  nsmul := nsmulRec
  zsmul := zsmulRec
  natCast := ofNatF F
  natCast_zero := rfl
  natCast_succ := fun _ => rfl
  npow := fun n a => powF F a n
  npow_zero := fun _ => rfl
  npow_succ := fun _ _ => rfl
  exists_pair_ne := ⟨F.one, F.zero, F.one_ne_zero⟩
  mul_inv_cancel := fun a ha => by
    have h : a ≠ F.zero := ha
    show F.mul a (if a = F.zero then F.zero else F.inv a) = F.one
    rw [if_neg h]; exact F.mul_inv a h
  inv_zero := by
    show (if F.zero = F.zero then F.zero else F.inv F.zero) = F.zero
    rw [if_pos rfl]
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

instance cz (F : CharZeroField) : CharZero F.carrier := by
  apply charZero_of_inj_zero
  intro n hn
  by_contra h
  apply F.ofNat_ne_zero n h
  have : ∀ m : ℕ, (Nat.rec F.zero (fun _ acc => F.add acc F.one) m : F.carrier) = ofNatF F m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => exact congrArg (fun z => F.add z F.one) ih
  exact (this n).trans hn

theorem inv_eq (F : CharZeroField) (a : F.carrier) (h : a ≠ 0) : F.inv a = a⁻¹ := by
  have h1 : a * F.inv a = 1 := F.mul_inv a h
  exact eq_inv_of_mul_eq_one_right h1

instance acg {F : CharZeroField} (V : VecSpace F) : AddCommGroup V.carrier where
  add := V.add
  zero := V.zero
  neg := V.neg
  add_assoc := V.add_assoc
  add_comm := V.add_comm
  zero_add := V.zero_add
  add_zero := fun a => (V.add_comm a V.zero).trans (V.zero_add a)
  neg_add_cancel := fun a => (V.add_comm _ a).trans (V.add_neg a)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance smulI {F : CharZeroField} (V : VecSpace F) : SMul F.carrier V.carrier := ⟨V.smul⟩

noncomputable instance mdl {F : CharZeroField} (V : VecSpace F) : Module F.carrier V.carrier :=
  Module.ofMinimalAxioms V.smul_add V.add_smul V.mul_smul V.one_smul

noncomputable def lin {F : CharZeroField} {V : VecSpace F} (T : LinEnd F V) : Module.End F.carrier V.carrier where
  toFun := T.toFun
  map_add' := T.map_add
  map_smul' := T.map_smul

theorem iter_eq {F : CharZeroField} {V : VecSpace F} (T : LinEnd F V) (n : ℕ) (v : V.carrier) :
    iterLin T n v = (lin T ^ n) v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ← ih]; rfl

theorem sum_eq {F : CharZeroField} (V : VecSpace F) (g : ℕ → V.carrier) (m : ℕ) :
    finSumV V m (fun i => g i.val) = ∑ i ∈ Finset.range m, g i := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]; rfl

theorem fact_eq (n : ℕ) : natFact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ← ih]; rfl

section gen
variable {K M : Type} [Field K] [CharZero K] [AddCommGroup M] [Module K M]

noncomputable def ex (T : Module.End K M) (N : ℕ) (t : K) (v : M) : M :=
  ∑ k ∈ Finset.range N, (t ^ k * ((k.factorial : ℕ) : K)⁻¹) • (T ^ k) v

omit [CharZero K] in
theorem van (T : Module.End K M) {N k : ℕ} {v : M} (h : (T ^ N) v = 0) (hk : N ≤ k) :
    (T ^ k) v = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [pow_add, Module.End.mul_apply, h, map_zero]

omit [CharZero K] in
theorem ex_le (T : Module.End K M) {N L : ℕ} {v : M} (t : K) (h : (T ^ N) v = 0) (hk : N ≤ L) :
    ex T N t v = ex T L t v := by
  unfold ex
  apply Finset.sum_subset (Finset.range_mono hk)
  intro k _ h2
  rw [van T h (by simpa using h2), smul_zero]

omit [CharZero K] in
theorem ex_indep (T : Module.End K M) {N L : ℕ} {v : M} (t : K) (h : (T ^ N) v = 0)
    (h' : (T ^ L) v = 0) : ex T N t v = ex T L t v := by
  rcases le_total N L with hl | hl
  · exact ex_le T t h hl
  · exact (ex_le T t h' hl).symm

omit [CharZero K] in
theorem ex_zero (T : Module.End K M) {N : ℕ} (hN : 1 ≤ N) (v : M) : ex T N 0 v = v := by
  unfold ex
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [Finset.sum_range_succ']
  simp

theorem ex_add (T : Module.End K M) {N : ℕ} {v : M} (s t : K) (h : (T ^ N) v = 0) :
    ex T N s (ex T N t v) = ex T N (s + t) v := by
  have key : ∀ n : ℕ, ((s + t) ^ n * ((n.factorial : ℕ) : K)⁻¹) • (T ^ n) v =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, ((s ^ p.1 * ((p.1.factorial : ℕ) : K)⁻¹) *
        (t ^ p.2 * ((p.2.factorial : ℕ) : K)⁻¹)) • (T ^ (p.1 + p.2)) v := by
    intro n
    rw [(Commute.all s t).add_pow', Finset.sum_mul, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro p hp
    have hp' : p.1 + p.2 = n := by simpa using hp
    subst hp'
    congr 1
    have e := Nat.add_choose_mul_factorial_mul_factorial p.1 p.2
    rw [← Nat.choose_symm_add] at e
    have e' : (((p.1 + p.2).choose p.1 : ℕ) : K) * (p.1.factorial : ℕ) * (p.2.factorial : ℕ)
      = ((p.1 + p.2).factorial : ℕ) := by exact_mod_cast e
    have h1 : ((p.1.factorial : ℕ) : K) ≠ 0 := by exact_mod_cast p.1.factorial_ne_zero
    have h2 : ((p.2.factorial : ℕ) : K) ≠ 0 := by exact_mod_cast p.2.factorial_ne_zero
    have h3 : (((p.1 + p.2).factorial : ℕ) : K) ≠ 0 := by
      exact_mod_cast (p.1 + p.2).factorial_ne_zero
    rw [nsmul_eq_mul]
    field_simp
    rw [← e']
    ring
  unfold ex
  simp_rw [key, map_sum, map_smul, Finset.smul_sum, smul_smul, ← Module.End.mul_apply, ← pow_add]
  rw [← Finset.sum_product', Finset.sum_sigma']
  symm
  apply Finset.sum_of_injOn (fun x : (_ : ℕ) × (ℕ × ℕ) => x.2)
  · rintro ⟨a, p⟩ hx ⟨b, q⟩ hy hxy
    simp at hx hy hxy
    subst hxy
    obtain ⟨_, rfl⟩ := hx
    obtain ⟨_, rfl⟩ := hy
    rfl
  · rintro ⟨a, p⟩ hx
    simp at hx ⊢
    omega
  · rintro ⟨i, j⟩ _ hn
    have : N ≤ i + j := by
      by_contra hc
      apply hn
      refine ⟨⟨i + j, (i, j)⟩, ?_, rfl⟩
      simp
      omega
    simp only
    rw [van T h this, smul_zero]
  · rintro ⟨a, p⟩ _
    rfl

omit [CharZero K] in
theorem ex_rem (T : Module.End K M) {N : ℕ} (hN : 2 ≤ N) (v : M) (t : K) :
    ex T N t v = v + t • T v + (t * t) • ∑ k ∈ Finset.range (N - 2),
      (t ^ k * (((k + 2).factorial : ℕ) : K)⁻¹) • (T ^ (k + 2)) v := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  unfold ex
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.smul_sum, Nat.add_sub_cancel]
  have : ∀ k ∈ Finset.range n, (t ^ (k + 1 + 1) * (((k + 1 + 1).factorial : ℕ) : K)⁻¹) •
      (T ^ (k + 1 + 1)) v = (t * t) • (t ^ k * (((k + 2).factorial : ℕ) : K)⁻¹) • (T ^ (k + 2)) v := by
    intro k _
    rw [smul_smul]
    congr 1
    ring
  rw [Finset.sum_congr rfl this]
  simp
  abel

theorem wt (e f h : Module.End K M) (hf : ∀ v, h (f v) - f (h v) = (-2 : K) • f v)
    (ef : ∀ v, e (f v) - f (e v) = h v) (v : M) (l : K) (hv : v ≠ 0) (ev : e v = 0)
    (hl : h v = l • v) (hN : ∃ N, (f ^ N) v = 0) : ∃ n : ℕ, l = n := by
  classical
  have H : ∀ n : ℕ, h ((f ^ n) v) = (l - 2 * n) • (f ^ n) v := by
    intro n
    induction n with
    | zero => simp [hl]
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, eq_add_of_sub_eq (hf _), ih, map_smul, ← add_smul]
      congr 1
      push_cast
      ring
  have E : ∀ n : ℕ, e ((f ^ (n + 1)) v) = ((n + 1) * (l - n)) • (f ^ n) v := by
    intro n
    induction n with
    | zero => simp [eq_add_of_sub_eq (ef _), ev, hl]
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, eq_add_of_sub_eq (ef _), ih, H, map_smul,
        ← Module.End.mul_apply, ← pow_succ', ← add_smul]
      congr 1
      push_cast
      ring
  have h0 := Nat.find_spec hN
  obtain ⟨n, hn⟩ : ∃ n, Nat.find hN = n + 1 := by
    apply Nat.exists_eq_succ_of_ne_zero
    intro hz
    rw [hz] at h0
    exact hv (by simpa using h0)
  have hm : (f ^ n) v ≠ 0 := Nat.find_min hN (by omega)
  rw [hn] at h0
  have := E n
  rw [h0, map_zero] at this
  rcases smul_eq_zero.mp this.symm with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 (by exact_mod_cast Nat.succ_ne_zero n)
    · exact ⟨n, sub_eq_zero.mp h2⟩
  · exact absurd h1 hm

end gen

theorem ex_eq {F : CharZeroField} {V : VecSpace F} (T : LinEnd F V) (N : ℕ) (t : F.carrier)
    (v : V.carrier) : expTrunc T N t v = ex (lin T) N t v := by
  unfold expTrunc ex
  rw [sum_eq V (fun k => V.smul (F.mul (powF F t k) (F.inv (ofNatF F (natFact k)))) (iterLin T k v))]
  apply Finset.sum_congr rfl
  intro k _
  have h : ((k.factorial : ℕ) : F.carrier) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rw [iter_eq, fact_eq, ← inv_eq F _ h]
  rfl

theorem wtR {F : CharZeroField} {V : VecSpace F} (R : Sl2Rep F V) (v : V.carrier) (lam : F.carrier)
    (hv : v ≠ V.zero) (he : R.e.toFun v = V.zero) (hh : R.h.toFun v = V.smul lam v)
    (hN : ∃ N, iterLin R.f N v = V.zero) : ∃ n : ℕ, lam = ofNatF F n := by
  have two : ofNatF F 2 = (2 : F.carrier) := by
    have : ((2 : ℕ) : F.carrier) = 2 := by norm_num
    exact this
  refine wt (lin R.e) (lin R.f) (lin R.h) ?_ ?_ v lam hv he hh ?_
  · intro w
    have := R.bracket_hf w
    rw [two] at this
    rw [sub_eq_add_neg]
    exact this
  · intro w
    rw [sub_eq_add_neg]
    exact R.bracket_ef w
  · obtain ⟨N, h⟩ := hN
    exact ⟨N, (iter_eq _ _ _).symm.trans h⟩

theorem fext {F : CharZeroField} {u v : FinSuppSeq F} (h : ∀ k, u.coeff k = v.coeff k) : u = v := by
  cases u; cases v; congr 1; funext k; exact h k

theorem weyl (F : CharZeroField) (u : F.carrier × F.carrier) :
    fundWeylS F u = ((u.2, -u.1) : F.carrier × F.carrier) := by
  have i1 : F.inv (ofNatF F (natFact 0)) = (1 : F.carrier) := by
    have h : ((1 : ℕ) : F.carrier) ≠ 0 := by simp
    have h2 := inv_eq F _ h
    have h3 : (((1 : ℕ) : F.carrier))⁻¹ = 1 := by simp
    exact h2.trans h3
  have i2 : F.inv (ofNatF F (natFact 1)) = (1 : F.carrier) := i1
  have E : ∀ (T : LinEnd F (fundVec F)) (t : F.carrier) (w : F.carrier × F.carrier),
      expTrunc T 2 t w = ((w.1 + t * (T.toFun w).1, w.2 + t * (T.toFun w).2) :
        F.carrier × F.carrier) := by
    intro T t w
    have a : expTrunc T 2 t w = (((0 + (1 * F.inv (ofNatF F (natFact 0))) * w.1) +
        ((1 * t) * F.inv (ofNatF F (natFact 1))) * (T.toFun w).1,
        (0 + (1 * F.inv (ofNatF F (natFact 0))) * w.2) +
        ((1 * t) * F.inv (ofNatF F (natFact 1))) * (T.toFun w).2) : F.carrier × F.carrier) := rfl
    rw [a, i1, i2]
    apply Prod.ext
    · show (0 + (1 * 1) * w.1) + ((1 * t) * 1) * (T.toFun w).1 = w.1 + t * (T.toFun w).1
      ring
    · show (0 + (1 * 1) * w.2) + ((1 * t) * 1) * (T.toFun w).2 = w.2 + t * (T.toFun w).2
      ring
  unfold fundWeylS
  rw [E, E, E]
  show (((u.1 + 1 * u.2 + (-1) * 0) + 1 * ((u.2 + 1 * 0) + (-1) * (u.1 + 1 * u.2)),
    ((u.2 + 1 * 0) + (-1) * (u.1 + 1 * u.2)) + 1 * 0) : F.carrier × F.carrier) = (u.2, -u.1)
  apply Prod.ext
  · show (u.1 + 1 * u.2 + (-1) * 0) + 1 * ((u.2 + 1 * 0) + (-1) * (u.1 + 1 * u.2)) = u.2
    ring
  · show ((u.2 + 1 * 0) + (-1) * (u.1 + 1 * u.2)) + 1 * 0 = -u.1
    ring

end OMA.P344383

open OMA.P344383

theorem OMA.solution : type_of% @OMA.S_mo_344383.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F V T v
    refine ⟨?_, ?_, ?_⟩
    · intro N M t h1 h2
      rw [iter_eq] at h1 h2
      rw [ex_eq, ex_eq]
      exact ex_indep _ t h1 h2
    · intro N hN h
      rw [iter_eq] at h
      have A : ∀ s t, expTrunc T N s (expTrunc T N t v) = expTrunc T N (F.add s t) v := by
        intro s t
        rw [ex_eq, ex_eq, ex_eq]
        exact ex_add _ s t h
      have Z : expTrunc T N F.zero v = v := by
        rw [ex_eq]; exact ex_zero _ hN v
      refine ⟨Z, A, ?_⟩
      intro t
      rw [A, F.add_comm, F.add_neg, Z]
    · intro N hN h
      refine ⟨fun t => ∑ k ∈ Finset.range (N - 2),
        (t ^ k * (((k + 2).factorial : ℕ) : F.carrier)⁻¹) • (lin T ^ (k + 2)) v, ?_⟩
      intro t
      rw [ex_eq]
      exact ex_rem _ hN v t
  · intro F V R v lam h1 h2 h3 h4
    exact wtR R v lam h1 h2 h3 h4
  · intro F V A v lam k hv e0 e1 h0 hc n0 n1
    obtain ⟨m, hm⟩ := wtR A.horiz v lam hv e0 h0 n0
    have h1 : A.affine.h.toFun v = V.smul (F.add k (F.neg lam)) v := by
      have h := A.cartan_sum v
      rw [h0, hc] at h
      have h' : lam • v + A.affine.h.toFun v = k • v := h
      have : A.affine.h.toFun v = (k + -lam) • v := by
        rw [add_smul, neg_smul, ← h']; abel
      exact this
    obtain ⟨n, hn⟩ := wtR A.affine v _ hv e1 h1 n1
    refine ⟨m, n, hm, ?_⟩
    have hm' : lam = (m : F.carrier) := hm
    have hn' : k + -lam = (n : F.carrier) := hn
    have : k = ((m + n : ℕ) : F.carrier) := by
      rw [Nat.cast_add, ← hm', ← hn']; ring
    exact this
  · intro F
    have cf : ∀ N k, (iterLin (vermaM1Sl2 F).f N (vermaBase F 0)).coeff k =
        (vermaBase F N).coeff k := by
      intro N
      induction N with
      | zero => intro k; rfl
      | succ N ih =>
        intro k
        cases k with
        | zero => simp [vermaBase, iterLin, vermaM1Sl2]
        | succ k =>
          refine (ih k).trans ?_
          simp [vermaBase]
    have nz : ∀ N : ℕ, iterLin (vermaM1Sl2 F).f N (vermaBase F 0) ≠ (finSuppVec F).zero := by
      intro N h
      have h1 := cf N N
      rw [h] at h1
      have h2 : (vermaBase F N).coeff N = F.one := by simp [vermaBase]
      rw [h2] at h1
      exact F.one_ne_zero h1.symm
    refine ⟨?_, nz, nz 0, ?_, ?_, ?_⟩
    · intro u
      obtain ⟨B, hB⟩ := u.hasBound
      have : ∀ N k, B ≤ k + N → (iterLin (vermaM1Sl2 F).e N u).coeff k = F.zero := by
        intro N
        induction N with
        | zero => intro k hk; exact hB k hk
        | succ N ih =>
          intro k hk
          have h := ih (k + 1) (by omega)
          show F.mul _ ((iterLin (vermaM1Sl2 F).e N u).coeff (k + 1)) = F.zero
          rw [h, mz]
      exact ⟨B, fext fun k => this B k (by omega)⟩
    · apply fext
      intro k
      show F.mul _ ((vermaBase F 0).coeff (k + 1)) = F.zero
      have : (vermaBase F 0).coeff (k + 1) = F.zero := by simp [vermaBase]
      rw [this, mz]
    · apply fext
      intro k
      show F.mul (F.neg (ofNatF F (2 * k + 1))) ((vermaBase F 0).coeff k) =
        F.mul (F.neg F.one) ((vermaBase F 0).coeff k)
      cases k with
      | zero =>
        have : ofNatF F (2 * 0 + 1) = F.one := F.zero_add F.one
        rw [this]
      | succ k =>
        have : (vermaBase F 0).coeff (k + 1) = F.zero := by simp [vermaBase]
        rw [this, mz, mz]
    · intro n h
      have h' : (-1 : F.carrier) = (n : F.carrier) := h
      have : ((n + 1 : ℕ) : F.carrier) = 0 := by
        rw [Nat.cast_add, ← h', Nat.cast_one]; ring
      exact absurd this (by exact_mod_cast Nat.succ_ne_zero n)
  · intro F
    refine ⟨fun u => ⟨2, rfl⟩, fun u => ⟨2, rfl⟩, ?_, ?_, ?_, ?_⟩
    · intro u
      exact (congrArg (fundWeylS F) (weyl F u)).trans (weyl F _)
    · intro u
      rw [weyl F u]
      refine (weyl F _).trans ?_
      show ((0, -u.2) : F.carrier × F.carrier) = (-0, -u.2)
      rw [neg_zero]
    · intro u
      rw [weyl F u]
      refine (weyl F _).trans ?_
      show ((u.1, -0) : F.carrier × F.carrier) = (- -u.1, -0)
      rw [neg_neg]
    · intro u
      rw [weyl F u]
      refine (weyl F _).trans ?_
      show ((-u.2, -u.1) : F.carrier × F.carrier) = (-u.2, - - -u.1)
      rw [neg_neg]
  · exact ratField.one_ne_zero
