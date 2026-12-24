import OMAStatements.S_mo_487417
import Mathlib

-- Credit: @bigdegenenergy.
open OMA.S_mo_487417
open scoped BigOperators

namespace OMA.R_mo_487417.R1

lemma sum_eq {k : Type} [Field k] {n : Nat} (d : Fin n → k) :
    finSum d = ∑ i, d i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, Fin.sum_univ_succ, ih]

lemma sumR_eq {R : Type} [CommRing R] {n : Nat} (d : Fin n → R) :
    finSumR d = ∑ i, d i := by
  induction n with
  | zero => simp [finSumR]
  | succ n ih => rw [finSumR, Fin.sum_univ_succ, ih]

lemma mul_one_val {k : Type} [Field k] {n : Nat} (D : Mat k n) :
    matMul D (matOne n) = D := by
  classical
  funext i j
  simp [matMul, sum_eq, matOne, mul_ite]

lemma one_mul_val {k : Type} [Field k] {n : Nat} (D : Mat k n) :
    matMul (matOne n) D = D := by
  classical
  funext i j
  simp [matMul, sum_eq, matOne, ite_mul]

lemma pow_one_val {k : Type} [Field k] {n : Nat} (m : Nat) :
    matPow (matOne (k := k) n) m = matOne n := by
  induction m with
  | zero => rfl
  | succ m ih => rw [matPow, ih, mul_one_val]

lemma trace_one_val {k : Type} [Field k] (n : Nat) :
    matTrace (matOne (k := k) n) = (n : k) := by
  simp [matTrace, sum_eq, matOne]

lemma scalar_nonzero {k : Type} [Field k] (S : GLMat k 1) : S.val 0 0 ≠ 0 := by
  have h := congrFun (congrFun S.mul_inv 0) 0
  change S.val 0 0 * S.inv 0 0 + 0 = (if (0 : Fin 1) = 0 then 1 else 0) at h
  simp at h
  exact (mul_ne_zero_iff.mp (h.symm ▸ one_ne_zero)).1

lemma single_diag {k : Type} (x : k) :
    diagClass (fun _ : Fin 1 => x) = GroupRingZ.single x := rfl

lemma diag_ofFn {k : Type} {n : Nat} (d : Fin n → k) :
    diagClass d = (List.ofFn d).map (fun x => (x, (1 : Int))) := by
  induction n with
  | zero => simp [diagClass, GroupRingZ.zero]
  | succ n ih => rw [diagClass, List.ofFn_succ, List.map_cons, ← ih]; rfl

lemma fold_coeff {k : Type} [DecidableEq k] (L : GroupRingZ k) (x : k) (a : Int) :
    L.foldl (fun b t => if t.1 = x then b + t.2 else b) a =
      a + (L.map (fun t => if t.1 = x then t.2 else 0)).sum := by
  induction L generalizing a with
  | nil => simp
  | cons t L ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    split <;> simp_all [add_assoc]

lemma diag_perm_eq {k : Type} [Field k] [DecidableEq k] {n l : Nat}
    {d : Fin n → k} {e : Fin l → k} (h : (List.ofFn d).Perm (List.ofFn e)) :
    GroupRingZ.Eq (diagClass d) (diagClass e) := by
  intro x
  simp only [GroupRingZ.coeff, diag_ofFn, fold_coeff, zero_add]
  exact congrArg (fun a : Int => if x = 0 then 0 else a)
    (((h.map (fun y => (y, (1 : Int)))).map (fun t => if t.1 = x then t.2 else 0)).sum_eq)

lemma specialize {k R : Type} [Field k] [DecidableEq k] [CommRing R]
    (c : ∀ {n}, GLMat k n → GroupRingZ k) (φ : GroupRingZ k → R)
    (hc : IsGRTraceInvariant @c) (hφ : IsGRHom φ) :
    IsTraceInvariant (fun {_} M => φ (c M)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n B A M h
    exact hφ.1 _ _ (hc.1 B A M h)
  · intro m n A C B M h
    exact (hφ.1 _ _ (hc.2.1 A C B M h)).trans (hφ.2.2.2.1 _ _)
  · intro m n A B M h
    exact (hφ.1 _ _ (hc.2.2.1 A B M h)).trans (hφ.2.2.2.2.2 _ _)
  · intro I h
    exact (hφ.1 _ _ (hc.2.2.2 I h)).trans hφ.2.2.1

lemma lift_laws {k A : Type} [Field k] [CommRing A] {p : Nat}
    (hp : IsPrimeNat p) (σ : A →+* k) (g : k → A)
    (hg : ∀ x, x ≠ 0 → IsPrimeToPRootOfUnity p (g x) ∧ σ (g x) = x)
    (hu : ∀ x, x ≠ 0 → ∀ a, IsPrimeToPRootOfUnity p a → σ a = x → a = g x) :
    g 1 = 1 ∧ ∀ x y, x ≠ 0 → y ≠ 0 → g (x * y) = g x * g y := by
  constructor
  · symm
    apply hu 1 one_ne_zero 1
    · exact ⟨1, Nat.one_ne_zero, Nat.not_dvd_of_pos_of_lt Nat.zero_lt_one hp.1, one_pow _⟩
    · exact map_one σ
  · intro x y hx hy
    symm
    apply hu (x * y) (mul_ne_zero hx hy) (g x * g y)
    · obtain ⟨m, hm, hpm, hmx⟩ := (hg x hx).1
      obtain ⟨n, hn, hpn, hny⟩ := (hg y hy).1
      refine ⟨m * n, Nat.mul_ne_zero hm hn, ?_, ?_⟩
      · exact fun h => (hp.2 m n h).elim hpm hpn
      · rw [mul_pow, pow_mul (g x), hmx, one_pow, one_mul, Nat.mul_comm m n, pow_mul, hny, one_pow]
    · rw [map_mul, (hg x hx).2, (hg y hy).2]

end OMA.R_mo_487417.R1

-- The checker assigns this underscore spelling to the reduction entry point.
namespace OMA.R_mo_487417_R1
open OMA.R_mo_487417.R1

/-- The diagonal calculation: weighted sums of multiplicatively lifted eigenvalues
are ring evaluations, determined by their values on single nonzero eigenvalues. -/
def H1 : Prop :=
  ∀ (k : Type) [Field k] [DecidableEq k] (R : Type) [CommRing R] (g : k → R),
    g 1 = 1 → (∀ x y, x ≠ 0 → y ≠ 0 → g (x * y) = g x * g y) →
    ∃ φ : GroupRingZ k → R, IsGRHom φ ∧
      (∀ {n : Nat} (d : Fin n → k), (∀ i, d i ≠ 0) →
        φ (diagClass d) = finSumR (fun i => g (d i))) ∧
      (∀ z, φ z = (z.map (fun t => (t.2 : R) * (if t.1 = 0 then 0 else g t.1))).sum) ∧
      (∀ ψ : GroupRingZ k → R, IsGRHom ψ →
        (∀ x, x ≠ 0 → ψ (GroupRingZ.single x) = g x) → ∀ z, ψ z = φ z)

/-- Spectral calculus on the matrix side: existence of upper-triangular models and
compatibility of the spectral class with the trace operations and with powers. -/
def H2 : Prop :=
  ∀ (k : Type) [Field k] [DecidableEq k], IsAlgClosedField k →
    ∃ c : ∀ {n : Nat}, GLMat k n → GroupRingZ k, IsGRTraceInvariant @c ∧
      (∀ S : GLMat k 1, GroupRingZ.Eq (c S) (GroupRingZ.single (S.val 0 0))) ∧
      (∀ {n : Nat} (M : GLMat k n), ∃ T P : GLMat k n,
        IsUpperTri T.val ∧ matMul P.val T.val = matMul M.val P.val) ∧
      (∀ {n : Nat} (M T P : GLMat k n), IsUpperTri T.val →
        matMul P.val T.val = matMul M.val P.val →
        (∀ i, T.val i i ≠ 0) ∧ matTrace M.val = finSum (fun i => T.val i i) ∧
        ∀ m : Nat, (∃ Q : GLMat k n, Q.val = matPow M.val m) ∧
          ∀ Q : GLMat k n, Q.val = matPow M.val m →
            GroupRingZ.Eq (c Q) (diagClass (fun i => (T.val i i) ^ m)))

/-- Devissage for a scalar-valued trace: the flag of an upper-triangular model
reduces its value to the sum of the one-dimensional values. -/
def H3 : Prop :=
  ∀ (k : Type) [Field k] (R : Type) [CommRing R]
    (f : ∀ {n : Nat}, GLMat k n → R), IsTraceInvariant @f →
    ∀ (g : k → R), (∀ S : GLMat k 1, f S = g (S.val 0 0)) →
    ∀ {n : Nat} (M T P : GLMat k n), IsUpperTri T.val →
      matMul P.val T.val = matMul M.val P.val → f M = finSumR (fun i => g (T.val i i))

/-- Characteristic-zero power-sum rigidity, including the zeroth moment so that
lists of differing lengths and lists containing zero are allowed. -/
def H4 : Prop :=
  ∀ (A : Type) [CommRing A], IsCharZeroDomain A →
    ∀ {n l : Nat} (d : Fin n → A) (e : Fin l → A),
      (∀ m : Nat, finSumR (fun i => (d i) ^ m) = finSumR (fun i => (e i) ^ m)) →
      (List.ofFn d).Perm (List.ofFn e)

lemma scalar_data {k R : Type} [Field k] [CommRing R]
    (f : ∀ {n : Nat}, GLMat k n → R) (hf : IsTraceInvariant @f) :
    ∃ g : k → R, g 1 = 1 ∧ (∀ x y, x ≠ 0 → y ≠ 0 → g (x * y) = g x * g y) ∧
      ∀ S : GLMat k 1, f S = g (S.val 0 0) := by
  classical
  let D (x : k) (hx : x ≠ 0) : GLMat k 1 :=
    ⟨fun _ _ => x, fun _ _ => x⁻¹,
      by funext i j; simp [matMul, finSum, matOne, Subsingleton.elim i j, hx],
      by funext i j; simp [matMul, finSum, matOne, Subsingleton.elim i j, hx]⟩
  let g : k → R := fun x => if hx : x ≠ 0 then f (D x hx) else 0
  have hg (x : k) (hx : x ≠ 0) : g x = f (D x hx) := dif_pos hx
  refine ⟨g, ?_, ?_, ?_⟩
  · rw [hg 1 one_ne_zero]
    apply hf.2.2.2
    funext i j
    simp [D, matOne, Subsingleton.elim i j]
  · intro x y hx hy
    rw [hg x hx, hg y hy, hg (x * y) (mul_ne_zero hx hy)]
    apply hf.2.2.1 (D x hx) (D y hy) (D (x * y) (mul_ne_zero hx hy))
    funext i j
    simp [D, matKron]
  · intro S
    have hs := scalar_nonzero S
    rw [hg _ hs]
    apply hf.1 (D 1 one_ne_zero) (D (S.val 0 0) hs) S
    funext i j
    rw [Subsingleton.elim i (0 : Fin 1), Subsingleton.elim j (0 : Fin 1)]
    simp [D, matMul, finSum]

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_487417.main := by
  intro h1 h2 h3 h4 k _ _ hk A _ hA p hp hpk star hstar hlift
  let σ : A →+* k :=
    { toFun := star, map_zero' := hstar.1, map_one' := hstar.2.1,
      map_add' := hstar.2.2.1, map_mul' := hstar.2.2.2 }
  have hσ (a : A) : σ a = star a := rfl
  classical
  let g : k → A := fun x => if hx : x ≠ 0 then (hlift x hx).choose else 0
  have hg (x : k) (hx : x ≠ 0) : IsPrimeToPRootOfUnity p (g x) ∧ σ (g x) = x := by
    rw [show g x = (hlift x hx).choose from dif_pos hx]
    exact (hlift x hx).choose_spec.1
  have hu (x : k) (hx : x ≠ 0) (a : A) (ha : IsPrimeToPRootOfUnity p a) (hs : σ a = x) :
      a = g x := by
    rw [show g x = (hlift x hx).choose from dif_pos hx]
    exact (hlift x hx).choose_spec.2 a ha hs
  obtain ⟨hg1, hgm⟩ := lift_laws hp σ g hg hu
  have hgpow (x : k) (hx : x ≠ 0) (m : Nat) : g (x ^ m) = (g x) ^ m := by
    induction m with
    | zero => simpa using hg1
    | succ m ih => rw [pow_succ, hgm _ _ (pow_ne_zero _ hx) hx, ih, pow_succ]
  obtain ⟨φB, hφB, hBd, hBraw, _⟩ := h1 k A g hg1 hgm
  obtain ⟨φT, hφT, hTd, hTraw, _⟩ := h1 k k id rfl (fun _ _ _ _ => rfl)
  obtain ⟨c, hc, hcS, htri, hspectral⟩ := h2 k hk
  let b : ∀ {n : Nat}, GLMat k n → A := fun {_} M => φB (c M)
  have hbridge (z : GroupRingZ k) : σ (φB z) = φT z := by
    rw [hBraw, hTraw, map_list_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro t _
    simp only [Function.comp_apply, map_mul, map_intCast, id_eq]
    split_ifs with ht
    · rw [map_zero]
    · rw [(hg _ ht).2]
  have h_class {n : Nat} (M T P : GLMat k n) (ht : IsUpperTri T.val)
      (hP : matMul P.val T.val = matMul M.val P.val) :
      GroupRingZ.Eq (c M) (diagClass (fun i => T.val i i)) := by
    have hQ : M.val = matPow M.val 1 := by simp [matPow, mul_one_val]
    simpa only [pow_one] using ((hspectral M T P ht hP).2.2 1).2 M hQ
  have htval {n : Nat} (M : GLMat k n) : φT (c M) = matTrace M.val := by
    obtain ⟨T, P, ht, hP⟩ := htri M
    have h := hspectral M T P ht hP
    refine (hφT.1 _ _ (h_class M T P ht hP)).trans ((hTd _ h.1).trans ?_)
    rw [h.2.1, sum_eq, sumR_eq]
    rfl
  have hbpow {n : Nat} (M T P : GLMat k n) (ht : IsUpperTri T.val)
      (hP : matMul P.val T.val = matMul M.val P.val) (m : Nat)
      (Q : GLMat k n) (hQ : Q.val = matPow M.val m) :
      b Q = finSumR (fun i => (g (T.val i i)) ^ m) := by
    have hs := hspectral M T P ht hP
    change φB (c Q) = _
    rw [hφB.1 _ _ ((hs.2.2 m).2 Q hQ), hBd _ (fun i => pow_ne_zero _ (hs.1 i))]
    exact congrArg (fun d : Fin n → A => finSumR d) (funext (fun i => hgpow _ (hs.1 i) m))
  let I (n : Nat) : GLMat k n :=
    ⟨matOne n, matOne n, mul_one_val _, mul_one_val _⟩
  have hbI {n : Nat} (J : GLMat k n) (hJ : J.val = matOne n) : b J = (n : A) := by
    have ht : IsUpperTri (I n).val := by
      intro i j hij
      have hne : i ≠ j := fun e => (Nat.lt_irrefl _) (e ▸ hij)
      simp [I, matOne, hne]
    have hP : matMul (I n).val (I n).val = matMul J.val (I n).val := by rw [hJ]
    have hQ : J.val = matPow J.val 1 := by rw [hJ, pow_one_val]
    rw [hbpow J (I n) (I n) ht hP 1 J hQ, sumR_eq]
    simp [I, matOne, hg1]
  refine ⟨@c, @b, φB, φT, hc, hcS, ?_, ?_, hφB, ?_, specialize @c φB hc hφB,
    ?_, @hbI, ?_, hφT, @htval, ?_, ?_, ?_⟩
  · intro n M
    obtain ⟨T, P, ht, hP⟩ := htri M
    exact ⟨T, P, ht, hP, h_class M T P ht hP⟩
  · intro R _ f hf
    obtain ⟨v, hv1, hvm, hvS⟩ := scalar_data @f hf
    obtain ⟨φ, hφ, hd, _, huniq⟩ := h1 k R v hv1 hvm
    have hfac : ∀ {n : Nat} (M : GLMat k n), φ (c M) = f M := by
      intro n M
      obtain ⟨T, P, ht, hP⟩ := htri M
      exact (hφ.1 _ _ (h_class M T P ht hP)).trans
        ((hd _ (hspectral M T P ht hP).1).trans ((h3 k R @f hf v hvS M T P ht hP).symm))
    refine ⟨φ, ⟨hφ, @hfac⟩, ?_⟩
    intro ψ hψ hψf
    apply huniq ψ hψ
    intro x hx
    let S : GLMat k 1 := ⟨fun _ _ => x, fun _ _ => x⁻¹,
      by funext i j; simp [matMul, finSum, matOne, Subsingleton.elim i j, hx],
      by funext i j; simp [matMul, finSum, matOne, Subsingleton.elim i j, hx]⟩
    exact (hψ.1 _ _ (fun y => (hcS S y).symm)).trans ((hψf S).trans (hvS S))
  · intro n M
    rfl
  · intro n M
    exact (hbridge (c M)).trans (htval M)
  · intro n M T P ht hP
    refine ⟨fun i => g (T.val i i), ?_, hbpow M T P ht hP⟩
    intro i
    exact hg _ ((hspectral M T P ht hP).1 i)
  · exact hbridge
  · intro n l M N
    obtain ⟨T, P, ht, hP⟩ := htri M
    obtain ⟨U, V, hu', hV⟩ := htri N
    have hM := hspectral M T P ht hP
    have hN := hspectral N U V hu' hV
    constructor
    · intro he m Q₁ Q₂ hQ₁ hQ₂
      obtain ⟨φm, hφm, hmd, _, _⟩ := h1 k A (fun x => (g x) ^ m)
        (by rw [hg1, one_pow]) (by intro x y hx hy; rw [hgm x y hx hy, mul_pow])
      have hbase : GroupRingZ.Eq (diagClass (fun i => T.val i i))
          (diagClass (fun i => U.val i i)) := fun x =>
        (h_class M T P ht hP x).symm.trans ((he x).trans (h_class N U V hu' hV x))
      rw [hbpow M T P ht hP m Q₁ hQ₁, hbpow N U V hu' hV m Q₂ hQ₂]
      exact (hmd _ hM.1).symm.trans ((hφm.1 _ _ hbase).trans (hmd _ hN.1))
    · intro he
      have hps (m : Nat) : finSumR (fun i => (g (T.val i i)) ^ m) =
          finSumR (fun i => (g (U.val i i)) ^ m) := by
        obtain ⟨Q₁, hQ₁⟩ := (hM.2.2 m).1
        obtain ⟨Q₂, hQ₂⟩ := (hN.2.2 m).1
        exact (hbpow M T P ht hP m Q₁ hQ₁).symm.trans
          ((he m Q₁ Q₂ hQ₁ hQ₂).trans (hbpow N U V hu' hV m Q₂ hQ₂))
      have hperm := (h4 A hA _ _ hps).map σ
      rw [List.map_ofFn, List.map_ofFn,
        show σ ∘ (fun i => g (T.val i i)) = (fun i => T.val i i) from funext (fun i => (hg _ (hM.1 i)).2),
        show σ ∘ (fun i => g (U.val i i)) = (fun i => U.val i i) from funext (fun i => (hg _ (hN.1 i)).2)] at hperm
      intro x
      exact (h_class M T P ht hP x).trans ((diag_perm_eq hperm x).trans (h_class N U V hu' hV x).symm)
  · have hne : b (I 1) ≠ b (I (p + 1)) := by
      rw [hbI (I 1) rfl, hbI (I (p + 1)) rfl, Nat.cast_add, Nat.cast_one]
      intro h
      exact hA.2 p (by have := hp.1; omega) (add_right_cancel (show (p : A) + 1 = 0 + 1 by simpa using h.symm))
    refine ⟨I 1, I (p + 1), rfl, rfl, ?_, ?_, hne⟩
    · intro m
      change matTrace (matPow (matOne (k := k) 1) m) = matTrace (matPow (matOne (p + 1)) m)
      simp [pow_one_val, trace_one_val, Nat.cast_add, hpk]
    · intro he
      exact hne (hφB.1 _ _ he)

end OMA.R_mo_487417_R1
