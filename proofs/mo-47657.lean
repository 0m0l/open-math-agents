import OMAStatements.S_mo_47657
import Mathlib

open OMA.S_mo_47657 MvPolynomial
namespace Aux47657
noncomputable section
variable {K : Type} [Field K]
abbrev P (K : Type) [Field K] := MvPolynomial ℕ K

abbrev Dv (K : Type) [Field K] := Derivation K (P K) (P K)

lemma dc (d : Dv K) (x : K) : d (C x) = 0 := d.map_algebraMap x

lemma dx (i : ℕ) : diffOp K (X i) = X (i+1) := by simp [diffOp, mkDerivation_X]

lemma dz (p : P K) : constantCoeff (diffOp K p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [Derivation.leibniz, smul_eq_mul, dx, hp]

lemma comm (d e : Dv K)
    (h : ∀ i : ℕ, d (X (i+1)) = diffOp K (d (X i)) + e (X i)) (p : P K) :
    d (diffOp K p) = diffOp K (d p) + e p := by
  induction p using MvPolynomial.induction_on with
  | C => simp
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p i hp =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, dx, hp, h i]
    ring

def dir (a : K) : Dv K := mkDerivation K (fun i : ℕ => C (a^i))

lemma dirX (a : K) (i : ℕ) : dir a (X i) = C (a^i) := by simp [dir, mkDerivation_X]

lemma dirD (a : K) (p : P K) :
    dir a (diffOp K p) = diffOp K (dir a p) + C a * dir a p := by
  have h := comm (dir a) (a • dir a) (by
    intro i
    simp [dirX, pow_succ, smul_eq_C_mul, mul_comm]) p
  simpa [smul_eq_C_mul] using h

def flat (p : P K) : Prop :=
  constantCoeff p = 0 ∧ ∀ d : Dv K, constantCoeff (d p) = 0

lemma flatD {p : P K} (hp : flat p) : flat (diffOp K p) := by
  refine ⟨dz _, fun d => ?_⟩
  let e : Dv K := mkDerivation K (fun i : ℕ => d (X (i+1)) - diffOp K (d (X i)))
  rw [comm d e (by intro i; simp [e, mkDerivation_X]), map_add, dz, hp.2, zero_add]

lemma step (r : ℕ) (p : P K) : diffPow (r+1) p = diffOp K (diffPow r p) :=
  Function.iterate_succ_apply' _ _ _

def H (p : P K) (a : K) := constantCoeff (dir a (dir (1-a) p))

lemma HD (p : P K) (a : K) : H (diffOp K p) a = H p a := by
  simp only [H, dirD, map_add, Derivation.leibniz, dc, smul_eq_mul, mul_zero,
    add_zero, dz, map_mul, constantCoeff_C]
  ring

lemma HM (b p : P K) (hp : flat p) (a : K) :
    H (b*p) a = constantCoeff b * H p a := by
  simp [H, Derivation.leibniz, smul_eq_mul, hp.1, hp.2]

lemma base (k r : ℕ) : flat (diffPow r (X k ^ 2 : P K)) ∧
    ∀ a : K, H (diffPow r (X k ^ 2)) a = 2 * (a*(1-a))^k := by
  induction r with
  | zero =>
    change flat (X k ^ 2 : P K) ∧ ∀ a : K, H (X k ^ 2) a = _
    constructor
    · simp [flat, pow_two, Derivation.leibniz, smul_eq_mul]
    · intro a
      simp [H, pow_two, Derivation.leibniz, smul_eq_mul, dirX, mul_pow]
      ring
  | succ r ih =>
    rw [step]
    exact ⟨flatD ih.1, fun a => (HD _ a).trans (ih.2 a)⟩

variable [CharZero K]

def Q (K : Type) [Field K] (k : ℕ) : Polynomial K :=
  Polynomial.C 2 * (Polynomial.X * -(Polynomial.X - Polynomial.C 1))^k

lemma degQ (k : ℕ) : (Q K k).natDegree = k*2 := by
  unfold Q
  rw [Polynomial.natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr (by norm_num)),
    Polynomial.natDegree_pow, Polynomial.natDegree_mul Polynomial.X_ne_zero
      (neg_ne_zero.mpr (Polynomial.X_sub_C_ne_zero _)),
    Polynomial.natDegree_X, Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]

omit [CharZero K] in
lemma evQ (k : ℕ) (a : K) : (Q K k).eval a = 2 * (a*(1-a))^k := by
  simp [Q, neg_sub]

def S (K : Type) [Field K] (m : ℕ) : Set (P K) := {p | ∃ k ≤ m, p = X k ^ 2}

lemma bound {m : ℕ} {p : P K} (hp : p ∈ diffIdealGen (S K m)) :
    flat p ∧ ∃ q : Polynomial K, q.natDegree ≤ m*2 ∧ ∀ a, H p a = q.eval a := by
  unfold diffIdealGen Ideal.span at hp
  induction hp using Submodule.span_induction with
  | mem p h =>
    obtain ⟨_, ⟨k, hk, rfl⟩, r, rfl⟩ := h
    exact ⟨(base k r).1, Q K k, by rw [degQ]; omega,
      fun a => ((base k r).2 a).trans (evQ k a).symm⟩
  | zero => exact ⟨by simp [flat], 0, by simp, by simp [H]⟩
  | add p t _ _ hp ht =>
    obtain ⟨fp,q,hq,eq⟩ := hp
    obtain ⟨ft,u,hu,eu⟩ := ht
    refine ⟨by simp [flat, fp.1, fp.2, ft.1, ft.2], q+u,
      Polynomial.natDegree_add_le _ _ |>.trans (max_le hq hu), fun a => ?_⟩
    rw [Polynomial.eval_add, ← eq, ← eu]
    simp [H]
  | smul b p _ hp =>
    obtain ⟨fp,q,hq,eq⟩ := hp
    rw [smul_eq_mul]
    exact ⟨by simp [flat, Derivation.leibniz, smul_eq_mul, fp.1, fp.2],
      Polynomial.C (constantCoeff b) * q, (Polynomial.natDegree_C_mul_le _ _).trans hq,
      fun a => by rw [HM b p fp, eq, Polynomial.eval_mul, Polynomial.eval_C]⟩

omit [CharZero K] in
lemma mono {s t : Set (P K)} (h : s ⊆ t) : diffIdealGen s ≤ diffIdealGen t := by
  apply Ideal.span_mono
  rintro p ⟨f,hf,r,e⟩
  exact ⟨f,h hf,r,e⟩

lemma chain (m : ℕ) : diffIdealGen (S K m) < diffIdealGen (S K (m+1)) := by
  refine lt_of_le_not_ge (mono ?_) ?_
  · rintro p ⟨k,hk,e⟩
    exact ⟨k, by omega, e⟩
  intro h
  have hm : (X (m+1)^2 : P K) ∈ diffIdealGen (S K (m+1)) :=
    Ideal.subset_span ⟨_, ⟨m+1, le_rfl, rfl⟩, 0, rfl⟩
  obtain ⟨_,q,hq,eq⟩ := bound (h hm)
  have he : q = Q K (m+1) := Polynomial.funext fun a =>
    (eq a).symm.trans (((base (m+1) 0).2 a).trans (evQ _ a).symm)
  rw [he, degQ] at hq
  omega

omit [CharZero K] in
lemma stable {s : Set (P K)} {p : P K} (h : p ∈ diffIdealGen s) :
    diffOp K p ∈ diffIdealGen s := by
  unfold diffIdealGen Ideal.span at h
  induction h using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨f,hf,r,rfl⟩ := hp
    exact Ideal.subset_span ⟨f,hf,r+1,(step r f).symm⟩
  | zero => simp
  | add p q _ _ hp hq => rw [map_add]; exact add_mem hp hq
  | smul b p hp ih =>
    rw [smul_eq_mul, Derivation.leibniz]
    exact add_mem (Submodule.smul_mem _ _ ih) (by
      rw [smul_eq_mul, mul_comm]
      exact Ideal.mul_mem_left _ _ hp)

lemma dropPow {s : Set (P K)} (x : P K) (m k : ℕ)
    (h : x^(m+1) * diffOp K x ^ k ∈ diffIdealGen s) :
    x^m * diffOp K x ^ (k+2) ∈ diffIdealGen s := by
  let I := diffIdealGen s
  let y := diffOp K x
  have ht := stable h
  rw [Derivation.leibniz, Derivation.leibniz_pow _ x, Nat.add_sub_cancel,
    nsmul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at ht
  change x^m * y^(k+2) ∈ I
  have hu : IsUnit (↑(m+1) : P K) := by
    simpa using (isUnit_iff_ne_zero.mpr (show (↑(m+1) : K) ≠ 0 by exact_mod_cast Nat.succ_ne_zero m)).map
      (C : K →+* P K)
  apply (I.unit_mul_mem_iff_mem hu).mp
  have hh := I.mul_mem_left y ht
  by_cases hk : k = 0
  · subst k
    simp at hh
    convert hh using 1
    dsimp [y]
    push_cast
    ring
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hb := I.mul_mem_left ((↑(l+1) : P K) * diffOp K y) h
  convert I.sub_mem hh hb using 1
  dsimp [y]
  rw [Derivation.leibniz_pow, Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]
  ring

lemma powers (n : ℕ) :
    ∃ k : ℕ, (X n ^ k : P K) ∈ diffIdealGen {X 0 ^ 2} := by
  induction n with
  | zero => exact ⟨2, Ideal.subset_span ⟨_, Set.mem_singleton _, 0, rfl⟩⟩
  | succ n ih =>
    obtain ⟨m,hm⟩ := ih
    have aux (l k : ℕ) (h : (X n ^ l * diffOp K (X n) ^ k : P K) ∈ diffIdealGen {X 0 ^ 2}) :
        ∃ j : ℕ, (X (n+1)^j : P K) ∈ diffIdealGen {X 0 ^ 2} := by
      induction l generalizing k with
      | zero => exact ⟨k, by simpa [dx] using h⟩
      | succ l hl => exact hl _ (dropPow _ _ _ h)
    exact aux m 0 (by simpa using hm)

omit [CharZero K] in
lemma pd (p : P K) (j : ℕ) :
    pderiv (j+1) (diffOp K p) = diffOp K (pderiv (j+1) p) + pderiv j p := by
  apply comm
  intro i
  by_cases h : i = j
  · subst i
    simp [pderiv_X_of_ne (by omega : j ≠ j+1)]
  · rw [pderiv_X_of_ne (by omega : i+1 ≠ j+1), pderiv_X_of_ne h]
    by_cases e : i = j+1
    · subst i
      simp
    rw [pderiv_X_of_ne e, map_zero, zero_add]

omit [CharZero K] in
lemma prev {p : P K} {n : ℕ} (h : ∀ j > n, pderiv j (diffOp K p) = 0)
    (j : ℕ) (hj : n ≤ j) : pderiv j p = 0 := by
  let N := p.vars.sup id
  suffices ∀ t : ℕ, N < j+t → pderiv j p = 0 from this (N+1) (by omega)
  intro t
  induction t generalizing j with
  | zero =>
    intro ht
    apply pderiv_eq_zero_of_notMem_vars
    intro hm
    have : j ≤ N := Finset.le_sup (f := id) hm
    omega
  | succ t ih =>
    intro ht
    have he := h (j+1) (by omega)
    rw [pd, ih (j+1) (by omega) (by omega), map_zero, zero_add] at he
    exact he

lemma term {p : P K} {u : ℕ →₀ ℕ} (hu : u ∈ p.support) {i : ℕ} (hi : u i ≠ 0) :
    u - Finsupp.single i 1 ∈ (pderiv i p).support := by
  have hl : Finsupp.single i 1 ≤ u := Finsupp.single_le_iff.mpr (by omega)
  rw [mem_support_iff, coeff_pderiv, tsub_add_cancel_of_le hl]
  exact mul_ne_zero (mem_support_iff.mp hu) (by exact_mod_cast Nat.succ_ne_zero ((u - Finsupp.single i 1 : ℕ →₀ ℕ) i))

omit [CharZero K] in
lemma topZero {p : P K} {u : ℕ →₀ ℕ} {n k : ℕ} (hu : IsLeadingMonomial p u)
    (hle : u ≤ Finsupp.single n k) (j : ℕ) (hj : n < j) : pderiv j p = 0 := by
  have hz (i : ℕ) (hi : n < i) : u i = 0 := by
    have := hle i
    simpa [Finsupp.single_eq_of_ne hi.ne'] using this
  apply pderiv_eq_zero_of_notMem_vars
  rw [mem_vars_iff_mem_support]
  rintro ⟨v,hv,hjv⟩
  have hn := Finsupp.mem_support_iff.mp hjv
  by_cases he : v = u
  · exact hn (he ▸ hz j hj)
  obtain ⟨i,hi,hh⟩ := hu.2 v hv he
  by_cases h : n < i
  · rw [hz i h] at hi
    omega
  exact hn ((hh j (by omega)).trans (hz j hj))

omit [CharZero K] in
lemma positive {p : P K} {u : ℕ →₀ ℕ} {n k : ℕ} (h : constantCoeff p = 0)
    (hu : u ∈ p.support) (hle : u ≤ Finsupp.single n k) : u n ≠ 0 := by
  intro hn
  have he : u = 0 := by
    ext j
    by_cases hj : j = n
    · simpa [hj] using hn
    · simpa [Finsupp.single_eq_of_ne hj] using hle j
  rw [he, mem_support_iff] at hu
  exact hu h

lemma impossible {p : P K} {u : ℕ →₀ ℕ} {i k : ℕ}
    (fp : flat (diffOp K p)) (hu : IsLeadingMonomial (diffOp K p) u)
    (hle : u ≤ Finsupp.single (i+1) k) : False := by
  have hz := prev (topZero hu hle) (i+1) le_rfl
  have hv := term hu.1 (positive fp.1 hu.1 hle)
  have hn := positive (fp.2 (pderiv (i+1))) hv (le_trans tsub_le_self hle)
  rw [pd, hz, map_zero, zero_add, mem_support_iff, coeff_pderiv] at hv
  have hw := mem_support_iff.mpr (left_ne_zero_of_mul hv)
  have ht := term hw (i := i+1) (by simpa using hn)
  rw [hz] at ht
  simp at ht

lemma noBasis (G : Finset (P K)) :
    ¬ IsDiffGroebnerBasis (diffIdealGen ({X 0 ^ 2} : Set (P K))) (G : Set (P K)) := by
  intro h
  let i := G.sup fun g => g.vars.sup id
  obtain ⟨k,hk⟩ := powers (K := K) (i+1)
  have hl : IsLeadingMonomial (X (i+1)^k : P K) (Finsupp.single (i+1) k) := by
    simp [IsLeadingMonomial, support_X_pow]
  obtain ⟨g,hg,r,u,hu,hle⟩ := h.2 _ hk (pow_ne_zero _ (X_ne_zero _)) _ hl
  have hm : g ∈ diffIdealGen (S K 0) := mono (by
    rintro p (rfl : p = X 0 ^ 2)
    exact ⟨0, le_rfl, rfl⟩) (h.1 hg)
  have hf : flat (diffPow r g) := by
    clear hu
    induction r with
    | zero => exact (bound hm).1
    | succ r ih => rw [step]; exact flatD ih
  cases r with
  | zero =>
    have ht := term hu.1 (positive hf.1 hu.1 hle)
    have hz : pderiv (i+1) g = 0 := by
      apply pderiv_eq_zero_of_notMem_vars
      intro hx
      have hh : i+1 ≤ i := le_trans (Finset.le_sup (f := id) hx)
        (Finset.le_sup (f := fun g : P K => g.vars.sup id) hg)
      omega
    change _ ∈ (pderiv (i+1) g).support at ht
    rw [hz] at ht
    simp at ht
  | succ r =>
    rw [step] at hf hu
    exact impossible hf hu hle
end
end Aux47657

theorem OMA.solution : type_of% @OMA.S_mo_47657.main := by
  intro K _ _
  exact ⟨Aux47657.chain, Aux47657.noBasis⟩
