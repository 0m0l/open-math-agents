import OMAStatements.S_mo_455340

/-!
# Proof of MathOverflow 455340: Explicit Torsion Annihilator for H*(gl_n(ℤ), ℤ)

We prove that the explicit positive integer `M_n = 2^(n(n-1)^2) * (n(n-1)^2)!` annihilates every
torsion class in the integral Chevalley-Eilenberg Lie algebra cohomology `H^k(gl_n(ℤ), ℤ)` for all
`n, k : ℕ`, and that `ceDiffRaw` defines a cochain complex (`d` lands in `CECochain`, `d ∘ d = 0`).

Proof outline:
1. Establish the Lie derivative `L_X`, contraction `ι_X`, Koszul's identity
   `2 * d ω (v) = ∑ i, (-1)^i (L_{v i} ω)(v ∘ i.succAbove)`, Cartan's magic formula
   `L_X = d ∘ ι_X + ι_X ∘ d`, commutativity `L_X ∘ d = d ∘ L_X`, and `d ∘ d = 0`.
2. Define the integral Casimir operator `Ω = ∑_{i, j} L_{E_{ij}} ∘ L_{E_{ji}}` and explicit
   integral homotopy `H = ∑_{i, j} L_{E_{ij}} ∘ ι_{E_{ji}}`, proving `Ω ∘ d = d ∘ Ω`,
   `Ω = d ∘ H + H ∘ d` on `C^{r+1}`, `[Ω, L_{E_{ab}}] = 0`, and the highest-weight decomposition
   `Ω = ∑_i L_{H_i}^2 + ∑_{i < j} (L_{H_i} - L_{H_j}) + 2 ∑_{i < j} L_{E_{ji}} ∘ L_{E_{ij}}`.
3. Represent `C^k(gl_n(ℤ), ℤ)` in the standard alternating basis indexed by `k`-element subsets of
   `Fin (n * n)`, showing `(LMat a b)ᵀ = LMat b a` and `LMat a a = diagonal (weight · a)` with
   `∑_a weight S a = 0` and `|weight S a| ≤ n - 1`.
4. Cast to `ℝ`: `OmegaMatR = ∑_{i, j} (LMatR j i)ᵀ * LMatR j i` is real symmetric and positive
   semidefinite. By the real spectral theorem (`Matrix.IsHermitian.eigenvectorBasis`), every
   eigenvector with eigenvalue `0` is annihilated by all `LMatR a b`, and every positive eigenvalue
   `c` is realized on a weight space maximizing `2ρ · μ`, forcing `c = 2m` for an integer
   `m ∈ [1, n(n - 1)^2]`.
5. Consequently `P(X) = ∏_{m=1}^{n(n-1)^2} (2m - X)` satisfies `L_X ∘ P(Ω) = 0` for all `X` and
   `P(0) = M_n`. Writing `C M_n = P + X * Q`, any cocycle `ω` with `m • ω = d η` (`m > 0`) satisfies
   `m • P(Ω) ω = d (P(Ω) η) = 0`, hence `P(Ω) ω = 0`, hence `M_n • ω = Ω(Q(Ω) ω) = d(H(Q(Ω) ω))`.
-/

namespace Proof455340

open OMA.S_mo_455340
open scoped Matrix

/-- The matrix commutator `[X, Y] = X * Y - Y * X`. -/
def lieBr {n : ℕ} (X Y : GlZ n) : GlZ n := X * Y - Y * X

lemma lieBr_antisymm {n : ℕ} (X Y : GlZ n) : lieBr X Y = - lieBr Y X := by
  simp [lieBr]

lemma lieBr_self {n : ℕ} (X : GlZ n) : lieBr X X = 0 := by
  simp [lieBr]

lemma lieBr_add_left {n : ℕ} (X₁ X₂ Y : GlZ n) :
    lieBr (X₁ + X₂) Y = lieBr X₁ Y + lieBr X₂ Y := by
  simp [lieBr, add_mul, mul_add]; abel

lemma lieBr_add_right {n : ℕ} (X Y₁ Y₂ : GlZ n) :
    lieBr X (Y₁ + Y₂) = lieBr X Y₁ + lieBr X Y₂ := by
  simp [lieBr, add_mul, mul_add]; abel

lemma lieBr_smul_left {n : ℕ} (c : ℤ) (X Y : GlZ n) :
    lieBr (c • X) Y = c • lieBr X Y := by
  simp only [lieBr, smul_sub, Matrix.smul_mul, Matrix.mul_smul]

lemma lieBr_smul_right {n : ℕ} (c : ℤ) (X Y : GlZ n) :
    lieBr X (c • Y) = c • lieBr X Y := by
  simp only [lieBr, smul_sub, Matrix.smul_mul, Matrix.mul_smul]

lemma lieBr_jacobi {n : ℕ} (X Y Z : GlZ n) :
    lieBr X (lieBr Y Z) - lieBr Y (lieBr X Z) = lieBr (lieBr X Y) Z := by
  simp only [lieBr, mul_sub, sub_mul, Matrix.mul_assoc]
  abel

/-- Moving index `j` to position `0` in an alternating map introduces sign `(-1)^j`. -/
lemma alt_update_eq_cons {M : Type*} [AddCommGroup M] [Module ℤ M] {m : ℕ}
    (ω : AlternatingMap ℤ M ℤ (Fin (m + 1))) (w : Fin (m + 1) → M)
    (j : Fin (m + 1)) (z : M) :
    ω (Function.update w j z) = (-1 : ℤ) ^ j.val * ω (Fin.cons z (w ∘ j.succAbove)) := by
  suffices ∀ (k : ℕ) (hk : k < m + 1) (w : Fin (m + 1) → M),
      ω (Function.update w ⟨k, hk⟩ z) =
        (-1 : ℤ) ^ k * ω (Fin.cons z (w ∘ Fin.succAbove ⟨k, hk⟩)) by
    exact this j.val j.isLt w
  intro k
  induction k with
  | zero =>
      intro hk w
      simp only [pow_zero, one_mul]
      congr 1
      ext t
      refine Fin.cases ?_ ?_ t <;> simp
  | succ k ih =>
      intro hk w
      let jk : Fin (m + 1) := ⟨k, Nat.lt_of_succ_lt hk⟩
      let j1 : Fin (m + 1) := ⟨k + 1, hk⟩
      have hne : jk ≠ j1 := by
        intro h
        have hval : jk.val = j1.val := congrArg Fin.val h
        change k = k + 1 at hval
        omega
      have hswap := ω.map_swap (Function.update w j1 z) hne
      have hcomp :
          Function.update w j1 z ∘ ⇑(Equiv.swap jk j1) =
            Function.update (w ∘ ⇑(Equiv.swap jk j1)) jk z := by
        ext t
        by_cases h1 : t = jk
        · subst h1; simp [Equiv.swap_apply_left]
        · by_cases h2 : t = j1
          · subst h2
            simp only [Function.comp_apply, Equiv.swap_apply_right,
              Function.update_of_ne hne, Function.update_of_ne hne.symm]
          · simp [Equiv.swap_apply_of_ne_of_ne h1 h2, h1, h2]
      rw [hcomp] at hswap
      have hih := ih (Nat.lt_of_succ_lt hk) (w ∘ ⇑(Equiv.swap jk j1))
      have hsucc : (w ∘ ⇑(Equiv.swap jk j1)) ∘ jk.succAbove = w ∘ j1.succAbove := by
        ext t
        simp only [Function.comp_apply]
        by_cases ht : t.val < k
        · have hlt1 : t.castSucc < jk := ht
          have hlt2 : t.castSucc < j1 := Nat.lt_trans ht (Nat.lt_succ_self k)
          rw [Fin.succAbove_of_castSucc_lt _ _ hlt1, Fin.succAbove_of_castSucc_lt _ _ hlt2]
          rw [Equiv.swap_apply_of_ne_of_ne (ne_of_lt hlt1) (ne_of_lt hlt2)]
        · by_cases heq : t.val = k
          · have hge1 : jk ≤ t.castSucc := by change k ≤ t.val; omega
            have hlt2 : t.castSucc < j1 := by change t.val < k + 1; omega
            rw [Fin.succAbove_of_le_castSucc _ _ hge1, Fin.succAbove_of_castSucc_lt _ _ hlt2]
            have hts : t.succ = j1 := Fin.ext (by simp [j1, heq])
            have htc : t.castSucc = jk := Fin.ext (by simp [jk, heq])
            rw [hts, Equiv.swap_apply_right, htc]
          · have hge1 : jk ≤ t.castSucc := by change k ≤ t.val; omega
            have hge2 : j1 ≤ t.castSucc := by change k + 1 ≤ t.val; omega
            rw [Fin.succAbove_of_le_castSucc _ _ hge1, Fin.succAbove_of_le_castSucc _ _ hge2]
            have hn1 : t.succ ≠ jk := by
              intro h; have hv := congrArg Fin.val h; change t.val + 1 = k at hv; omega
            have hn2 : t.succ ≠ j1 := by
              intro h; have hv := congrArg Fin.val h; change t.val + 1 = k + 1 at hv; omega
            rw [Equiv.swap_apply_of_ne_of_ne hn1 hn2]
      rw [hsucc] at hih
      rw [pow_succ']
      linarith

/-- Swapping the order of two `succAbove` deletions when `j < i`. -/
lemma succAbove_comp_succAbove_of_lt {m : ℕ} (i : Fin (m + 2)) (j : Fin (m + 1))
    (hji : j.val < i.val) :
    i.succAbove ∘ j.succAbove =
      (i.succAbove j).succAbove ∘ (⟨i.val - 1, by omega⟩ : Fin (m + 1)).succAbove := by
  let i' : Fin (m + 2) := i.succAbove j
  let j' : Fin (m + 1) := ⟨i.val - 1, by omega⟩
  have hi' : i'.val = j.val := by
    have hlt : j.castSucc < i := hji
    simp [i', Fin.succAbove_of_castSucc_lt _ _ hlt]
  ext t
  simp only [Function.comp_apply]
  by_cases h1 : t.val < j.val
  · have ha : t.castSucc < j := h1
    have hb : (j.succAbove t).castSucc < i := by
      rw [Fin.succAbove_of_castSucc_lt _ _ ha]; change t.val < i.val; omega
    have hc : t.castSucc < j' := by change t.val < i.val - 1; omega
    have hd : (j'.succAbove t).castSucc < i' := by
      rw [Fin.succAbove_of_castSucc_lt _ _ hc]; change t.val < i'.val; omega
    rw [Fin.succAbove_of_castSucc_lt _ _ hb, Fin.succAbove_of_castSucc_lt _ _ ha,
        Fin.succAbove_of_castSucc_lt _ _ hd, Fin.succAbove_of_castSucc_lt _ _ hc]
  · by_cases h2 : t.val + 1 < i.val
    · have ha : j ≤ t.castSucc := by change j.val ≤ t.val; omega
      have hb : (j.succAbove t).castSucc < i := by
        rw [Fin.succAbove_of_le_castSucc _ _ ha]; change t.val + 1 < i.val; omega
      have hc : t.castSucc < j' := by change t.val < i.val - 1; omega
      have hd : i' ≤ (j'.succAbove t).castSucc := by
        rw [Fin.succAbove_of_castSucc_lt _ _ hc]; change i'.val ≤ t.val; omega
      rw [Fin.succAbove_of_castSucc_lt _ _ hb, Fin.succAbove_of_le_castSucc _ _ ha,
          Fin.succAbove_of_le_castSucc _ _ hd, Fin.succAbove_of_castSucc_lt _ _ hc]
      simp
    · have ha : j ≤ t.castSucc := by change j.val ≤ t.val; omega
      have hb : i ≤ (j.succAbove t).castSucc := by
        rw [Fin.succAbove_of_le_castSucc _ _ ha]; change i.val ≤ t.val + 1; omega
      have hc : j' ≤ t.castSucc := by change i.val - 1 ≤ t.val; omega
      have hd : i' ≤ (j'.succAbove t).castSucc := by
        rw [Fin.succAbove_of_le_castSucc _ _ hc]; change i'.val ≤ t.val + 1; omega
      rw [Fin.succAbove_of_le_castSucc _ _ hb, Fin.succAbove_of_le_castSucc _ _ ha,
          Fin.succAbove_of_le_castSucc _ _ hd, Fin.succAbove_of_le_castSucc _ _ hc]

/-- Contraction `ι_X : C^{k+1} → C^k`. -/
def iota {n k : ℕ} (X : GlZ n) : CECochain n (k + 1) →ₗ[ℤ] CECochain n k where
  toFun ω := ω.curryLeft X
  map_add' ω₁ ω₂ := by ext v; simp [AlternatingMap.curryLeft_apply_apply]
  map_smul' c ω := by ext v; simp [AlternatingMap.curryLeft_apply_apply]

lemma iota_apply {n k : ℕ} (X : GlZ n) (ω : CECochain n (k + 1)) (v : Fin k → GlZ n) :
    iota X ω v = ω (Fin.cons X v) :=
  AlternatingMap.curryLeft_apply_apply ω X v

/-- Lie derivative `L_X : C^k → C^k` defined by `(L_X ω)(v) = - ∑ r, ω(v[r := [X, v r]])`. -/
def lieDeriv {n k : ℕ} (X : GlZ n) : CECochain n k →ₗ[ℤ] CECochain n k where
  toFun ω :=
    { toFun := fun v => - ∑ r : Fin k, ω (Function.update v r (lieBr X (v r)))
      map_update_add' := fun [inst : DecidableEq (Fin k)] v s x y => by
        obtain rfl : inst = instDecidableEqFin k := Subsingleton.elim _ _
        simp only [← neg_add, neg_inj]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hrs : r = s
        · subst hrs
          have h1 : Function.update (Function.update v r (x + y)) r
              (lieBr X (Function.update v r (x + y) r)) =
              Function.update v r (lieBr X x + lieBr X y) := by
            simp [Function.update_self, lieBr_add_right]
          have h2 : Function.update (Function.update v r x) r
              (lieBr X (Function.update v r x r)) = Function.update v r (lieBr X x) := by
            simp [Function.update_self]
          have h3 : Function.update (Function.update v r y) r
              (lieBr X (Function.update v r y r)) = Function.update v r (lieBr X y) := by
            simp [Function.update_self]
          rw [h1, h2, h3]
          exact ω.map_update_add v r (lieBr X x) (lieBr X y)
        · have h1 : Function.update (Function.update v s (x + y)) r
              (lieBr X (Function.update v s (x + y) r)) =
              Function.update (Function.update v r (lieBr X (v r))) s (x + y) := by
            rw [Function.update_of_ne hrs, Function.update_comm hrs]
          have h2 : Function.update (Function.update v s x) r
              (lieBr X (Function.update v s x r)) =
              Function.update (Function.update v r (lieBr X (v r))) s x := by
            rw [Function.update_of_ne hrs, Function.update_comm hrs]
          have h3 : Function.update (Function.update v s y) r
              (lieBr X (Function.update v s y r)) =
              Function.update (Function.update v r (lieBr X (v r))) s y := by
            rw [Function.update_of_ne hrs, Function.update_comm hrs]
          rw [h1, h2, h3]
          exact ω.map_update_add _ s x y
      map_update_smul' := fun [inst : DecidableEq (Fin k)] v s c x => by
        obtain rfl : inst = instDecidableEqFin k := Subsingleton.elim _ _
        simp only [smul_eq_mul, mul_neg, neg_inj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hrs : r = s
        · subst hrs
          have h1 : Function.update (Function.update v r (c • x)) r
              (lieBr X (Function.update v r (c • x) r)) =
              Function.update v r (c • lieBr X x) := by
            simp only [Function.update_self, Function.update_idem, lieBr_smul_right]
          have h2 : Function.update (Function.update v r x) r
              (lieBr X (Function.update v r x r)) = Function.update v r (lieBr X x) := by
            simp [Function.update_self]
          rw [h1, h2]
          exact ω.map_update_smul v r c (lieBr X x)
        · have h1 : Function.update (Function.update v s (c • x)) r
              (lieBr X (Function.update v s (c • x) r)) =
              Function.update (Function.update v r (lieBr X (v r))) s (c • x) := by
            rw [Function.update_of_ne hrs, Function.update_comm hrs]
          have h2 : Function.update (Function.update v s x) r
              (lieBr X (Function.update v s x r)) =
              Function.update (Function.update v r (lieBr X (v r))) s x := by
            rw [Function.update_of_ne hrs, Function.update_comm hrs]
          rw [h1, h2]
          exact ω.map_update_smul _ s c x
      map_eq_zero_of_eq' := fun v a b hv hab => by
        rw [neg_eq_zero]
        have hsplit :
            ∑ r : Fin k, ω (Function.update v r (lieBr X (v r))) =
              ω (Function.update v a (lieBr X (v a))) +
              ω (Function.update v b (lieBr X (v b))) +
              ∑ r ∈ (Finset.univ.erase a).erase b, ω (Function.update v r (lieBr X (v r))) := by
          have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
              ← Finset.add_sum_erase _ _ hb]
          ring
        rw [hsplit]
        have hzero :
            ∑ r ∈ (Finset.univ.erase a).erase b, ω (Function.update v r (lieBr X (v r))) = 0 := by
          refine Finset.sum_eq_zero fun r hr => ?_
          have hrb : r ≠ b := (Finset.mem_erase.mp hr).1
          have hra : r ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          refine ω.map_eq_zero_of_eq _ ?_ hab
          simp [Function.update_of_ne hra.symm, Function.update_of_ne hrb.symm, hv]
        rw [hzero, add_zero]
        have hswap := ω.map_swap (Function.update v a (lieBr X (v a))) hab
        have hcomp :
            Function.update v a (lieBr X (v a)) ∘ ⇑(Equiv.swap a b) =
              Function.update v b (lieBr X (v b)) := by
          funext t
          by_cases hta : t = a
          · subst hta
            simp only [Function.comp_apply, Equiv.swap_apply_left,
              Function.update_of_ne hab.symm, Function.update_of_ne hab, hv]
          · by_cases htb : t = b
            · subst htb
              simp only [Function.comp_apply, Equiv.swap_apply_right, Function.update_self, hv]
            · simp [Equiv.swap_apply_of_ne_of_ne hta htb, hta, htb]
        rw [hcomp] at hswap
        linarith }
  map_add' ω₁ ω₂ := by
    ext v
    simp only [AlternatingMap.add_apply, AlternatingMap.coe_mk, MultilinearMap.coe_mk]
    rw [Finset.sum_add_distrib, neg_add]
  map_smul' c ω := by
    ext v
    simp only [AlternatingMap.smul_apply, AlternatingMap.coe_mk, MultilinearMap.coe_mk,
      RingHom.id_apply, smul_eq_mul, mul_neg, Finset.mul_sum]

lemma lieDeriv_apply {n k : ℕ} (X : GlZ n) (ω : CECochain n k) (v : Fin k → GlZ n) :
    lieDeriv X ω v = - ∑ r : Fin k, ω (Function.update v r (lieBr X (v r))) := rfl

lemma lieDeriv_add_left {n k : ℕ} (X₁ X₂ : GlZ n) (ω : CECochain n k) :
    lieDeriv (X₁ + X₂) ω = lieDeriv X₁ ω + lieDeriv X₂ ω := by
  ext v
  simp only [lieDeriv_apply, AlternatingMap.add_apply, lieBr_add_left]
  rw [← neg_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  exact ω.map_update_add v r _ _

lemma lieDeriv_smul_left {n k : ℕ} (c : ℤ) (X : GlZ n) (ω : CECochain n k) :
    lieDeriv (c • X) ω = c • lieDeriv X ω := by
  ext v
  simp only [lieDeriv_apply, AlternatingMap.smul_apply, lieBr_smul_left, smul_eq_mul,
    mul_neg, neg_inj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact ω.map_update_smul v r c _

lemma lieDeriv_zero_left {n k : ℕ} (ω : CECochain n k) :
    lieDeriv (0 : GlZ n) ω = 0 := by
  have := lieDeriv_smul_left (0 : ℤ) (0 : GlZ n) ω
  simpa using this

lemma lieDeriv_bracket {n k : ℕ} (X Y : GlZ n) (ω : CECochain n k) :
    lieDeriv X (lieDeriv Y ω) - lieDeriv Y (lieDeriv X ω) = lieDeriv (lieBr X Y) ω := by
  ext v
  simp only [AlternatingMap.sub_apply, lieDeriv_apply, Finset.sum_neg_distrib, neg_neg]
  have expand : ∀ A B : GlZ n,
      ∑ r : Fin k, ∑ s : Fin k,
        ω (Function.update (Function.update v r (lieBr A (v r))) s
          (lieBr B (Function.update v r (lieBr A (v r)) s))) =
      ∑ r : Fin k, ω (Function.update v r (lieBr B (lieBr A (v r)))) +
      ∑ r : Fin k, ∑ s ∈ Finset.univ.erase r,
        ω (Function.update (Function.update v r (lieBr A (v r))) s (lieBr B (v s))) := by
    intro A B
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    congr 1
    · simp [Function.update_self]
    · refine Finset.sum_congr rfl fun s hs => ?_
      have hsr : s ≠ r := (Finset.mem_erase.mp hs).1
      rw [Function.update_of_ne hsr]
  rw [expand X Y, expand Y X]
  have hoff :
      ∑ r : Fin k, ∑ s ∈ Finset.univ.erase r,
        ω (Function.update (Function.update v r (lieBr X (v r))) s (lieBr Y (v s))) =
      ∑ r : Fin k, ∑ s ∈ Finset.univ.erase r,
        ω (Function.update (Function.update v r (lieBr Y (v r))) s (lieBr X (v s))) := by
    have h1 : ∀ A B : GlZ n,
        ∑ r : Fin k, ∑ s ∈ Finset.univ.erase r,
          ω (Function.update (Function.update v r (lieBr A (v r))) s (lieBr B (v s))) =
        ∑ r : Fin k, ∑ s : Fin k,
          if s ≠ r then
            ω (Function.update (Function.update v r (lieBr A (v r))) s (lieBr B (v s)))
          else 0 := by
      intro A B
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_filter, Finset.filter_ne']
    rw [h1 X Y, h1 Y X, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    by_cases h : r ≠ s
    · rw [if_pos h, if_pos h.symm, Function.update_comm h.symm]
    · rw [if_neg h, if_neg (fun h' => h h'.symm)]
  rw [hoff]
  have hsub :
      (∑ r : Fin k, ω (Function.update v r (lieBr Y (lieBr X (v r)))) +
          ∑ r : Fin k, ∑ s ∈ Finset.univ.erase r,
            ω (Function.update (Function.update v r (lieBr Y (v r))) s (lieBr X (v s)))) -
        (∑ r : Fin k, ω (Function.update v r (lieBr X (lieBr Y (v r)))) +
          ∑ r : Fin k, ∑ s ∈ Finset.univ.erase r,
            ω (Function.update (Function.update v r (lieBr Y (v r))) s (lieBr X (v s)))) =
      - ∑ r : Fin k,
        (ω (Function.update v r (lieBr X (lieBr Y (v r)))) -
          ω (Function.update v r (lieBr Y (lieBr X (v r))))) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hsub]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← lieBr_jacobi X Y (v r)]
  exact (ω.map_update_sub v r (lieBr X (lieBr Y (v r))) (lieBr Y (lieBr X (v r)))).symm

/-- Koszul's identity: `2 * d ω (v) = ∑ i, (-1)^i * (L_{v i} ω)(v ∘ i.succAbove)`. -/
lemma two_mul_ceDiffRaw {n : ℕ} : ∀ (k : ℕ) (ω : CECochain n k) (v : Fin (k + 1) → GlZ n),
    2 * ceDiffRaw n k ω v =
      ∑ i : Fin (k + 1), (-1 : ℤ) ^ i.val * lieDeriv (v i) ω (v ∘ i.succAbove)
  | 0, ω, v => by
      simp [ceDiffRaw, lieDeriv_apply]
  | m + 1, ω, v => by
      have hexp :
          ∑ i : Fin (m + 2), (-1 : ℤ) ^ i.val * lieDeriv (v i) ω (v ∘ i.succAbove) =
            ∑ i : Fin (m + 2), ∑ j : Fin (m + 1),
              (-1 : ℤ) ^ (i.val + j.val + 1) *
                ω (Fin.cons (lieBr (v i) (v (i.succAbove j)))
                  (v ∘ i.succAbove ∘ j.succAbove)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [lieDeriv_apply, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Function.comp_apply]
        rw [alt_update_eq_cons ω (v ∘ i.succAbove) j (lieBr (v i) (v (i.succAbove j)))]
        have hpow : (-1 : ℤ) ^ (i.val + j.val + 1) = -((-1 : ℤ) ^ i.val * (-1 : ℤ) ^ j.val) := by
          rw [pow_add, pow_add, pow_one]; ring
        rw [hpow]
        simp only [Function.comp_assoc]
        ring
      rw [hexp]
      have hsplit :
          ∑ i : Fin (m + 2), ∑ j : Fin (m + 1),
            (-1 : ℤ) ^ (i.val + j.val + 1) *
              ω (Fin.cons (lieBr (v i) (v (i.succAbove j)))
                (v ∘ i.succAbove ∘ j.succAbove)) =
          (∑ i : Fin (m + 2), ∑ j : Fin (m + 1),
            if i.val ≤ j.val then
              (-1 : ℤ) ^ (i.val + j.val + 1) *
                ω (Fin.cons (lieBr (v i) (v (i.succAbove j)))
                  (v ∘ i.succAbove ∘ j.succAbove))
            else 0) +
          (∑ i : Fin (m + 2), ∑ j : Fin (m + 1),
            if j.val < i.val then
              (-1 : ℤ) ^ (i.val + j.val + 1) *
                ω (Fin.cons (lieBr (v i) (v (i.succAbove j)))
                  (v ∘ i.succAbove ∘ j.succAbove))
            else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : i.val ≤ j.val
        · have hn : ¬ j.val < i.val := by omega
          simp [h, hn]
        · have hy : j.val < i.val := by omega
          simp [h, hy]
      rw [hsplit]
      have hle :
          (∑ i : Fin (m + 2), ∑ j : Fin (m + 1),
            if i.val ≤ j.val then
              (-1 : ℤ) ^ (i.val + j.val + 1) *
                ω (Fin.cons (lieBr (v i) (v (i.succAbove j)))
                  (v ∘ i.succAbove ∘ j.succAbove))
            else 0) = ceDiffRaw n (m + 1) ω v := by
        simp only [ceDiffRaw, lieBr]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs with h
        · have hge : i ≤ j.castSucc := h
          rw [Fin.succAbove_of_le_castSucc _ _ hge]
          simp [add_assoc]
        · rfl
      have hlt :
          (∑ i : Fin (m + 2), ∑ j : Fin (m + 1),
            if j.val < i.val then
              (-1 : ℤ) ^ (i.val + j.val + 1) *
                ω (Fin.cons (lieBr (v i) (v (i.succAbove j)))
                  (v ∘ i.succAbove ∘ j.succAbove))
            else 0) = ceDiffRaw n (m + 1) ω v := by
        rw [← Finset.sum_product', ← Finset.sum_filter]
        simp only [ceDiffRaw, lieBr]
        rw [← Finset.sum_product', ← Finset.sum_filter]
        refine Finset.sum_bij
          (fun p hp =>
            let hji : p.2.val < p.1.val := (Finset.mem_filter.mp hp).2
            (p.1.succAbove p.2, ⟨p.1.val - 1, by omega⟩))
          ?_ ?_ ?_ ?_
        · intro p hp
          have hji : p.2.val < p.1.val := (Finset.mem_filter.mp hp).2
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hlt' : p.2.castSucc < p.1 := hji
          rw [Fin.succAbove_of_castSucc_lt _ _ hlt']
          change p.2.val ≤ p.1.val - 1
          omega
        · intro p₁ hp₁ p₂ hp₂ heq
          have h1 : p₁.2.val < p₁.1.val := (Finset.mem_filter.mp hp₁).2
          have h2 : p₂.2.val < p₂.1.val := (Finset.mem_filter.mp hp₂).2
          have hfst := congrArg Prod.fst heq
          have hsnd := congrArg Prod.snd heq
          have hfst_val := congrArg Fin.val hfst
          have hsnd_val := congrArg Fin.val hsnd
          have hl1 : p₁.2.castSucc < p₁.1 := h1
          have hl2 : p₂.2.castSucc < p₂.1 := h2
          rw [Fin.succAbove_of_castSucc_lt _ _ hl1,
              Fin.succAbove_of_castSucc_lt _ _ hl2] at hfst_val
          change p₁.2.val = p₂.2.val at hfst_val
          change p₁.1.val - 1 = p₂.1.val - 1 at hsnd_val
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext hfst_val)
        · intro q hq
          have hle' : q.1.val ≤ q.2.val := (Finset.mem_filter.mp hq).2
          let i : Fin (m + 2) := q.1.succAbove q.2
          let j : Fin (m + 1) := ⟨q.1.val, by omega⟩
          have hi : i.val = q.2.val + 1 := by
            have hge : q.1 ≤ q.2.castSucc := hle'
            simp [i, Fin.succAbove_of_le_castSucc _ _ hge]
          have hji : j.val < i.val := by change q.1.val < i.val; omega
          refine ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩, ?_⟩
          refine Prod.ext ?_ ?_
          · apply Fin.ext
            have hlt' : j.castSucc < i := hji
            rw [Fin.succAbove_of_castSucc_lt _ _ hlt']
            rfl
          · apply Fin.ext
            change i.val - 1 = q.2.val
            omega
        · intro p hp
          have hji : p.2.val < p.1.val := (Finset.mem_filter.mp hp).2
          let i' : Fin (m + 2) := p.1.succAbove p.2
          let j' : Fin (m + 1) := ⟨p.1.val - 1, by omega⟩
          have hi' : i'.val = p.2.val := by
            have hlt' : p.2.castSucc < p.1 := hji
            simp [i', Fin.succAbove_of_castSucc_lt _ _ hlt']
          have hsuc : i'.succAbove j' = p.1 := by
            apply Fin.ext
            have hge : i' ≤ j'.castSucc := by change i'.val ≤ p.1.val - 1; omega
            rw [Fin.succAbove_of_le_castSucc _ _ hge]
            change (p.1.val - 1) + 1 = p.1.val
            omega
          have hcomp := succAbove_comp_succAbove_of_lt p.1 p.2 hji
          rw [hcomp, hsuc]
          have hanti : lieBr (v p.1) (v i') = - lieBr (v i') (v p.1) := lieBr_antisymm _ _
          let c0 : Fin (m + 1) → GlZ n :=
            Fin.cons (lieBr (v i') (v p.1)) (v ∘ i'.succAbove ∘ j'.succAbove)
          have hcons :
              Fin.cons (lieBr (v p.1) (v i')) (v ∘ i'.succAbove ∘ j'.succAbove) =
                Function.update c0 0 (- lieBr (v i') (v p.1)) := by
            funext t
            refine Fin.cases ?_ ?_ t
            · simp [c0, hanti]
            · intro t'; simp [c0]
          have hneg :
              ω (Function.update c0 0 (- lieBr (v i') (v p.1))) = - ω c0 := by
            simpa [c0, Function.update_self] using
              ω.map_update_neg c0 0 (lieBr (v i') (v p.1))
          have hpow : (-1 : ℤ) ^ (p.1.val + p.2.val + 1) = - (-1 : ℤ) ^ (i'.val + p.1.val) := by
            rw [hi', add_comm p.1.val p.2.val, pow_succ]; ring
          change (-1 : ℤ) ^ (p.1.val + p.2.val + 1) *
              ω (Fin.cons (lieBr (v p.1) (v i')) (v ∘ i'.succAbove ∘ j'.succAbove)) =
            (-1 : ℤ) ^ (i'.val + p.1.val) * ω c0
          rw [hcons, hneg, hpow]
          ring
      rw [hle, hlt]
      ring

/-- Shifting an entry across `succAbove` in an alternating map when `v a = v b` (`a < b`). -/
lemma alt_succAbove_eq_of_eq {M : Type*} [AddCommGroup M] [Module ℤ M] {k : ℕ}
    (ω : AlternatingMap ℤ M ℤ (Fin k)) (v : Fin (k + 1) → M)
    {a b : Fin (k + 1)} (hab : a < b) (hv : v a = v b) :
    (-1 : ℤ) ^ a.val * ω (v ∘ a.succAbove) + (-1 : ℤ) ^ b.val * ω (v ∘ b.succAbove) = 0 := by
  cases k with
  | zero =>
      exact absurd hab (by omega)
  | succ m =>
      -- `v ∘ a.succAbove` has `v b` at index `b' = ⟨b.val - 1, ...⟩`, and replacing `b'` with `v b`
      -- moves `v b` to position `0` with sign `(-1)^(b - 1)`; similarly `v ∘ b.succAbove` has `v a`
      -- at index `a' = ⟨a.val, ...⟩`, moving `v a` to position `0` with sign `(-1)^a`!
      let a' : Fin (m + 1) := ⟨a.val, by omega⟩
      let b' : Fin (m + 1) := ⟨b.val - 1, by omega⟩
      have ha_eq : Function.update (v ∘ b.succAbove) a' (v a) = v ∘ b.succAbove := by
        apply Function.update_eq_self_iff.mpr
        simp only [Function.comp_apply]
        have hlt : a'.castSucc < b := hab
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
        rfl
      have hb_eq : Function.update (v ∘ a.succAbove) b' (v b) = v ∘ a.succAbove := by
        apply Function.update_eq_self_iff.mpr
        simp only [Function.comp_apply]
        have hge : a ≤ b'.castSucc := by change a.val ≤ b.val - 1; omega
        rw [Fin.succAbove_of_le_castSucc _ _ hge]
        congr 1
        apply Fin.ext
        change b.val = (b.val - 1) + 1
        omega
      have h1 := alt_update_eq_cons ω (v ∘ b.succAbove) a' (v a)
      have h2 := alt_update_eq_cons ω (v ∘ a.succAbove) b' (v b)
      rw [ha_eq] at h1
      rw [hb_eq] at h2
      have hcomp : b.succAbove ∘ a'.succAbove = a.succAbove ∘ b'.succAbove := by
        have hlt : a'.val < b.val := hab
        have h := succAbove_comp_succAbove_of_lt b a' hlt
        have hba : b.succAbove a' = a := by
          apply Fin.ext
          have hlt' : a'.castSucc < b := hab
          rw [Fin.succAbove_of_castSucc_lt _ _ hlt']
          rfl
        rw [hba] at h
        exact h
      have hcomp' : (v ∘ b.succAbove) ∘ a'.succAbove = (v ∘ a.succAbove) ∘ b'.succAbove := by
        rw [Function.comp_assoc, Function.comp_assoc, hcomp]
      rw [h1, h2, hcomp', hv]
      have hpow1 :
          (-1 : ℤ) ^ a.val * (-1 : ℤ) ^ b'.val = - ((-1 : ℤ) ^ b.val * (-1 : ℤ) ^ a'.val) := by
        have hb1 : b.val = b'.val + 1 := by change b.val = (b.val - 1) + 1; omega
        have ha1 : a'.val = a.val := rfl
        rw [hb1, ha1, pow_succ]
        ring
      rw [← mul_assoc, ← mul_assoc, hpow1]
      ring

/-- The Chevalley-Eilenberg differential as a linear map `C^k →ₗ[ℤ] C^{k+1}`. -/
def ceDiff (n k : ℕ) : CECochain n k →ₗ[ℤ] CECochain n (k + 1) where
  toFun ω :=
    { toFun := ceDiffRaw n k ω
      map_update_add' := fun [inst : DecidableEq (Fin (k + 1))] v s x y => by
        obtain rfl : inst = instDecidableEqFin (k + 1) := Subsingleton.elim _ _
        apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
        rw [mul_add, two_mul_ceDiffRaw, two_mul_ceDiffRaw, two_mul_ceDiffRaw]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_add]
        congr 1
        by_cases his : i = s
        · subst his
          have hs1 : Function.update v i (x + y) ∘ i.succAbove = v ∘ i.succAbove := by
            ext t; simp
          have hs2 : Function.update v i x ∘ i.succAbove = v ∘ i.succAbove := by
            ext t; simp
          have hs3 : Function.update v i y ∘ i.succAbove = v ∘ i.succAbove := by
            ext t; simp
          rw [hs1, hs2, hs3, Function.update_self, Function.update_self, Function.update_self,
            lieDeriv_add_left, AlternatingMap.add_apply]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm his)
          have hs : ∀ z : GlZ n, Function.update v (i.succAbove j) z i = v i := fun z =>
            Function.update_of_ne his z v
          have hc : ∀ z : GlZ n,
              Function.update v (i.succAbove j) z ∘ i.succAbove =
                Function.update (v ∘ i.succAbove) j z := by
            intro z; ext t
            by_cases htj : t = j
            · subst htj; simp
            · simp [Function.update_of_ne htj,
                Function.update_of_ne ((Fin.succAbove_right_injective).ne htj)]
          rw [hs, hs, hs, hc, hc, hc]
          exact (lieDeriv (v i) ω).map_update_add (v ∘ i.succAbove) j x y
      map_update_smul' := fun [inst : DecidableEq (Fin (k + 1))] v s c x => by
        obtain rfl : inst = instDecidableEqFin (k + 1) := Subsingleton.elim _ _
        apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
        simp only [smul_eq_mul]
        rw [← mul_assoc, mul_comm (2 : ℤ) c, mul_assoc, two_mul_ceDiffRaw, two_mul_ceDiffRaw,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_assoc, mul_comm c, mul_assoc]
        congr 1
        by_cases his : i = s
        · subst his
          have hs1 : Function.update v i (c • x) ∘ i.succAbove = v ∘ i.succAbove := by
            ext t; simp
          have hs2 : Function.update v i x ∘ i.succAbove = v ∘ i.succAbove := by
            ext t; simp
          rw [hs1, hs2, Function.update_self, Function.update_self, lieDeriv_smul_left,
            AlternatingMap.smul_apply, smul_eq_mul]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm his)
          have hs : ∀ z : GlZ n, Function.update v (i.succAbove j) z i = v i := fun z =>
            Function.update_of_ne his z v
          have hc : ∀ z : GlZ n,
              Function.update v (i.succAbove j) z ∘ i.succAbove =
                Function.update (v ∘ i.succAbove) j z := by
            intro z; ext t
            by_cases htj : t = j
            · subst htj; simp
            · simp [Function.update_of_ne htj,
                Function.update_of_ne ((Fin.succAbove_right_injective).ne htj)]
          rw [hs, hs, hc, hc]
          exact (lieDeriv (v i) ω).map_update_smul (v ∘ i.succAbove) j c x
      map_eq_zero_of_eq' := fun v a b hv hab => by
        apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
        rw [mul_zero, two_mul_ceDiffRaw]
        wlog hlt : a < b generalizing a b
        · exact this b a hv.symm hab.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
        have hsplit :
            ∑ i : Fin (k + 1), (-1 : ℤ) ^ i.val * lieDeriv (v i) ω (v ∘ i.succAbove) =
              ((-1 : ℤ) ^ a.val * lieDeriv (v a) ω (v ∘ a.succAbove) +
               (-1 : ℤ) ^ b.val * lieDeriv (v b) ω (v ∘ b.succAbove)) +
              ∑ i ∈ (Finset.univ.erase a).erase b,
                (-1 : ℤ) ^ i.val * lieDeriv (v i) ω (v ∘ i.succAbove) := by
          have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
              ← Finset.add_sum_erase _ _ hb]
          ring
        rw [hsplit]
        have hpair :
            (-1 : ℤ) ^ a.val * lieDeriv (v a) ω (v ∘ a.succAbove) +
            (-1 : ℤ) ^ b.val * lieDeriv (v b) ω (v ∘ b.succAbove) = 0 := by
          rw [← hv]
          exact alt_succAbove_eq_of_eq (lieDeriv (v a) ω) v hlt hv
        have hrest :
            ∑ i ∈ (Finset.univ.erase a).erase b,
              (-1 : ℤ) ^ i.val * lieDeriv (v i) ω (v ∘ i.succAbove) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hib : i ≠ b := (Finset.mem_erase.mp hi).1
          have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          obtain ⟨a', ha'⟩ := Fin.exists_succAbove_eq hia.symm
          obtain ⟨b', hb'⟩ := Fin.exists_succAbove_eq hib.symm
          have hne' : a' ≠ b' := by
            intro h; subst h; exact hab (ha'.symm.trans hb')
          have hval : (v ∘ i.succAbove) a' = (v ∘ i.succAbove) b' := by
            simp [ha', hb', hv]
          rw [(lieDeriv (v i) ω).map_eq_zero_of_eq _ hval hne', mul_zero]
        rw [hpair, hrest, add_zero] }
  map_add' ω₁ ω₂ := by
    ext v
    apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
    simp only [AlternatingMap.add_apply, AlternatingMap.coe_mk, MultilinearMap.coe_mk,
      mul_add, two_mul_ceDiffRaw, map_add, ← Finset.sum_add_distrib]
  map_smul' c ω := by
    ext v
    apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
    simp only [AlternatingMap.smul_apply, AlternatingMap.coe_mk, MultilinearMap.coe_mk,
      RingHom.id_apply, smul_eq_mul]
    rw [← mul_assoc, mul_comm (2 : ℤ) c, mul_assoc, two_mul_ceDiffRaw, two_mul_ceDiffRaw,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_smul, AlternatingMap.smul_apply, smul_eq_mul]
    ring

lemma ceDiff_apply {n k : ℕ} (ω : CECochain n k) (v : Fin (k + 1) → GlZ n) :
    ceDiff n k ω v = ceDiffRaw n k ω v := rfl

/-- If `L_X ω = 0` for all `X`, then `d ω = 0`. -/
lemma ceDiff_eq_zero_of_invariant {n k : ℕ} (ω : CECochain n k)
    (hinv : ∀ X : GlZ n, lieDeriv X ω = 0) : ceDiff n k ω = 0 := by
  ext v
  apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
  rw [AlternatingMap.zero_apply, mul_zero, ceDiff_apply, two_mul_ceDiffRaw]
  simp [hinv]

/-- Cartan's magic formula: `L_X = d ∘ ι_X + ι_X ∘ d` on `C^{m+1}`. -/
lemma cartan_magic {n m : ℕ} (X : GlZ n) (ω : CECochain n (m + 1)) :
    lieDeriv X ω = ceDiff n m (iota X ω) + iota X (ceDiff n (m + 1) ω) := by
  ext v
  simp only [AlternatingMap.add_apply, ceDiff_apply, iota_apply]
  change lieDeriv X ω v = ceDiffRaw n m (iota X ω) v + ceDiffRaw n (m + 1) ω (Fin.cons X v)
  simp only [ceDiffRaw]
  rw [Fin.sum_univ_succ]
  -- `i = 0` term of `ceDiffRaw n (m + 1) ω (Fin.cons X v)` is `lieDeriv X ω v`!
  let wv : Fin (m + 2) → GlZ n := Fin.cons X v
  change lieDeriv X ω v =
    ceDiffRaw n m (iota X ω) v +
      ((∑ j : Fin (m + 1),
        if (0 : Fin (m + 2)).val ≤ j.val then
          (-1 : ℤ) ^ ((0 : Fin (m + 2)).val + ((0 : Fin (m + 2)).succAbove j).val) *
            ω (Fin.cons (wv 0 * wv ((0 : Fin (m + 2)).succAbove j) -
                wv ((0 : Fin (m + 2)).succAbove j) * wv 0)
              (wv ∘ (0 : Fin (m + 2)).succAbove ∘ j.succAbove))
        else 0) +
       ∑ i' : Fin (m + 1), ∑ j : Fin (m + 1),
        if i'.succ.val ≤ j.val then
          (-1 : ℤ) ^ (i'.succ.val + (i'.succ.succAbove j).val) *
            ω (Fin.cons (wv i'.succ * wv (i'.succ.succAbove j) -
                wv (i'.succ.succAbove j) * wv i'.succ)
              (wv ∘ i'.succ.succAbove ∘ j.succAbove))
        else 0)
  have hi0 :
      (∑ j : Fin (m + 1),
        if (0 : Fin (m + 2)).val ≤ j.val then
          (-1 : ℤ) ^ ((0 : Fin (m + 2)).val + ((0 : Fin (m + 2)).succAbove j).val) *
            ω (Fin.cons (wv 0 * wv ((0 : Fin (m + 2)).succAbove j) -
                wv ((0 : Fin (m + 2)).succAbove j) * wv 0)
              (wv ∘ (0 : Fin (m + 2)).succAbove ∘ j.succAbove))
        else 0) = lieDeriv X ω v := by
    rw [lieDeriv_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [wv, Fin.val_zero, zero_le, ↓reduceIte, zero_add, Fin.succAbove_zero,
      Fin.val_succ, Fin.cons_zero, Fin.cons_succ]
    have hcomp : Fin.cons X v ∘ Fin.succ ∘ j.succAbove = v ∘ j.succAbove := by
      funext t; simp
    rw [hcomp, alt_update_eq_cons ω v j (lieBr X (v j))]
    rw [pow_succ']
    simp only [lieBr]
    ring
  -- `i = i'.succ` terms cancel `ceDiffRaw n m (iota X ω) v`!
  have hisucc :
      (∑ i' : Fin (m + 1), ∑ j : Fin (m + 1),
        if i'.succ.val ≤ j.val then
          (-1 : ℤ) ^ (i'.succ.val + (i'.succ.succAbove j).val) *
            ω (Fin.cons (wv i'.succ * wv (i'.succ.succAbove j) -
                wv (i'.succ.succAbove j) * wv i'.succ)
              (wv ∘ i'.succ.succAbove ∘ j.succAbove))
        else 0) = - ceDiffRaw n m (iota X ω) v := by
    cases m with
    | zero =>
        simp [ceDiffRaw]
    | succ m' =>
        simp only [ceDiffRaw, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i' _ => ?_
        rw [Fin.sum_univ_succ]
        have hj0 :
            (if i'.succ.val ≤ (0 : Fin (m' + 2)).val then
              (-1 : ℤ) ^ (i'.succ.val + (i'.succ.succAbove 0).val) *
                ω (Fin.cons (wv i'.succ * wv (i'.succ.succAbove 0) -
                    wv (i'.succ.succAbove 0) * wv i'.succ)
                  (wv ∘ i'.succ.succAbove ∘ (0 : Fin (m' + 2)).succAbove))
            else 0) = 0 := by
          simp
        rw [hj0, zero_add]
        refine Finset.sum_congr rfl fun j' _ => ?_
        by_cases h : i'.val ≤ j'.val
        · have hs : i'.succ.val ≤ j'.succ.val := by simp [h]
          rw [if_pos hs, if_pos h]
          have hss : ∀ {r : ℕ} (a : Fin (r + 1)) (b : Fin r),
              a.succ.succAbove b.succ = (a.succAbove b).succ := by
            intro r a b
            by_cases hab : b.castSucc < a
            · have hab' : b.succ.castSucc < a.succ := by
                change b.val + 1 < a.val + 1; exact Nat.succ_lt_succ hab
              rw [Fin.succAbove_of_castSucc_lt _ _ hab, Fin.succAbove_of_castSucc_lt _ _ hab']
              rfl
            · have hge : a ≤ b.castSucc := le_of_not_gt hab
              have hge' : a.succ ≤ b.succ.castSucc := by
                change a.val + 1 ≤ b.val + 1; exact Nat.succ_le_succ hge
              rw [Fin.succAbove_of_le_castSucc _ _ hge, Fin.succAbove_of_le_castSucc _ _ hge']
          rw [hss]
          simp only [wv, Fin.cons_succ, Fin.val_succ, iota_apply]
          have hcomp :
              Fin.cons X v ∘ i'.succ.succAbove ∘ j'.succ.succAbove =
                Fin.cons X (v ∘ i'.succAbove ∘ j'.succAbove) := by
            funext t
            refine Fin.cases ?_ ?_ t
            · have h0 : (0 : Fin (m' + 1)).castSucc < j'.succ := Fin.succ_pos j'
              have h0' : (0 : Fin (m' + 2)).castSucc < i'.succ := Fin.succ_pos i'
              simp [Fin.succAbove_of_castSucc_lt _ _ h0, Fin.succAbove_of_castSucc_lt _ _ h0']
            · intro t'; simp [hss]
          rw [hcomp]
          let B := v i' * v (i'.succAbove j') - v (i'.succAbove j') * v i'
          let w := v ∘ i'.succAbove ∘ j'.succAbove
          have h01 : (0 : Fin (m' + 2)) ≠ 1 := by
            intro h'; have := congrArg Fin.val h'; simp at this
          have hsw := ω.map_swap (Fin.cons B (Fin.cons X w)) h01
          have hsw_eq :
              Fin.cons B (Fin.cons X w) ∘ ⇑(Equiv.swap (0 : Fin (m' + 2)) 1) =
                Fin.cons X (Fin.cons B w) := by
            funext t
            refine Fin.cases ?_ (fun t' => Fin.cases ?_ ?_ t') t
            · simp [Equiv.swap_apply_left]
            · simp [Equiv.swap_apply_right]
            · intro t''
              have hn0 : t''.succ.succ ≠ (0 : Fin (m' + 2)) := Fin.succ_ne_zero _
              have hn1 : t''.succ.succ ≠ (1 : Fin (m' + 2)) := by
                intro h'; have := congrArg Fin.val h'; simp at this
              simp [Equiv.swap_apply_of_ne_of_ne hn0 hn1]
          rw [hsw_eq] at hsw
          have hpow :
              (-1 : ℤ) ^ (i'.val + 1 + ((i'.succAbove j').val + 1)) =
                (-1 : ℤ) ^ (i'.val + (i'.succAbove j').val) := by
            have he : i'.val + 1 + ((i'.succAbove j').val + 1) =
                (i'.val + (i'.succAbove j').val) + 2 := by omega
            rw [he, pow_add]; norm_num
          rw [hpow]
          change (-1 : ℤ) ^ (i'.val + (i'.succAbove j').val) *
              ω (Fin.cons B (Fin.cons X w)) =
            -((-1 : ℤ) ^ (i'.val + (i'.succAbove j').val) *
              ω (Fin.cons X (Fin.cons B w)))
          rw [hsw]
          ring
        · have hs : ¬ i'.succ.val ≤ j'.succ.val := by simp [h]
          rw [if_neg hs, if_neg h, neg_zero]
  rw [hi0, hisucc]
  ring

/-- `L_X` commutes with `d`. -/
lemma lieDeriv_ceDiff_comm {n : ℕ} (X : GlZ n) (k : ℕ) (ω : CECochain n k) :
    lieDeriv X (ceDiff n k ω) = ceDiff n k (lieDeriv X ω) := by
  ext v
  apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
  rw [ceDiff_apply, two_mul_ceDiffRaw, lieDeriv_apply, mul_neg, Finset.mul_sum]
  have hL :
      - ∑ r : Fin (k + 1), (2 : ℤ) * ceDiff n k ω (Function.update v r (lieBr X (v r))) =
      - ∑ r : Fin (k + 1), ∑ i : Fin (k + 1),
          (-1 : ℤ) ^ i.val *
            lieDeriv (Function.update v r (lieBr X (v r)) i) ω
              (Function.update v r (lieBr X (v r)) ∘ i.succAbove) := by
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [ceDiff_apply, two_mul_ceDiffRaw]
  -- Actually rewrite LHS using `hL`!
  change - ∑ r : Fin (k + 1), (2 : ℤ) * ceDiff n k ω (Function.update v r (lieBr X (v r))) = _
  rw [hL, Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), neg_add]
  have hdiag :
      - ((-1 : ℤ) ^ i.val *
          lieDeriv (Function.update v i (lieBr X (v i)) i) ω
            (Function.update v i (lieBr X (v i)) ∘ i.succAbove)) =
      (-1 : ℤ) ^ i.val *
        (lieDeriv (v i) (lieDeriv X ω) (v ∘ i.succAbove) -
         lieDeriv X (lieDeriv (v i) ω) (v ∘ i.succAbove)) := by
    have hcomp : Function.update v i (lieBr X (v i)) ∘ i.succAbove = v ∘ i.succAbove := by
      ext t; simp
    rw [Function.update_self, hcomp]
    have hbr := congrArg (fun f : CECochain n k => f (v ∘ i.succAbove))
      (lieDeriv_bracket X (v i) ω)
    simp only [AlternatingMap.sub_apply] at hbr
    rw [← hbr]; ring
  have hoff :
      - ∑ r ∈ Finset.univ.erase i,
          (-1 : ℤ) ^ i.val *
            lieDeriv (Function.update v r (lieBr X (v r)) i) ω
              (Function.update v r (lieBr X (v r)) ∘ i.succAbove) =
      (-1 : ℤ) ^ i.val * lieDeriv X (lieDeriv (v i) ω) (v ∘ i.succAbove) := by
    rw [← Finset.mul_sum, ← mul_neg]
    congr 1
    rw [lieDeriv_apply]
    congr 1
    refine Finset.sum_bij (fun r hr =>
      let hri : r ≠ i := (Finset.mem_erase.mp hr).1
      (Fin.exists_succAbove_eq hri).choose) ?_ ?_ ?_ ?_
    · intro r hr; exact Finset.mem_univ _
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1 := (Fin.exists_succAbove_eq (Finset.mem_erase.mp hr₁).1).choose_spec
      have h2 := (Fin.exists_succAbove_eq (Finset.mem_erase.mp hr₂).1).choose_spec
      rw [← h1, ← h2, heq]
    · intro j _
      refine ⟨i.succAbove j, Finset.mem_erase.mpr ⟨Fin.succAbove_ne i j, Finset.mem_univ _⟩, ?_⟩
      exact Fin.succAbove_right_injective
        ((Fin.exists_succAbove_eq (Fin.succAbove_ne i j)).choose_spec)
    · intro r hr
      have hri : r ≠ i := (Finset.mem_erase.mp hr).1
      set j := (Fin.exists_succAbove_eq hri).choose
      have hj : i.succAbove j = r := (Fin.exists_succAbove_eq hri).choose_spec
      rw [Function.update_of_ne hri.symm]
      congr 1
      funext t
      by_cases htj : t = j
      · subst htj; simp [hj]
      · have hne : i.succAbove t ≠ r := by
          rw [← hj]; exact Fin.succAbove_right_injective.ne htj
        simp [Function.update_of_ne htj, Function.update_of_ne hne]
  rw [hdiag, hoff]
  ring

/-- `d ∘ d = 0`, proved by induction on `k` via Cartan's magic formula. -/
lemma ceDiff_ceDiff (n : ℕ) : ∀ (k : ℕ) (ω : CECochain n k),
    ceDiff n (k + 1) (ceDiff n k ω) = 0
  | 0, ω => by
      have h0 : ceDiff n 0 ω = 0 := by ext v; simp [ceDiff_apply, ceDiffRaw]
      rw [h0, map_zero]
  | k + 1, ω => by
      ext v
      have hcons : v = Fin.cons (v 0) (v ∘ Fin.succ) := by
        ext t; refine Fin.cases ?_ ?_ t <;> simp
      rw [hcons, ← iota_apply (v 0) (ceDiff n (k + 2) (ceDiff n (k + 1) ω))]
      have hc1 := cartan_magic (v 0) (ceDiff n (k + 1) ω)
      have hc2 := cartan_magic (v 0) ω
      have hcomm := lieDeriv_ceDiff_comm (v 0) (k + 1) ω
      have hih : ceDiff n (k + 1) (ceDiff n k (iota (v 0) ω)) = 0 :=
        ceDiff_ceDiff n k (iota (v 0) ω)
      have hstep : ceDiff n (k + 1) (iota (v 0) (ceDiff n (k + 1) ω)) =
          ceDiff n (k + 1) (lieDeriv (v 0) ω) := by
        have : iota (v 0) (ceDiff n (k + 1) ω) = lieDeriv (v 0) ω - ceDiff n k (iota (v 0) ω) := by
          ext w; have := congrArg (fun f : CECochain n (k + 1) => f w) hc2
          simp only [AlternatingMap.add_apply, AlternatingMap.sub_apply] at this ⊢; linarith
        rw [this, map_sub, hih, sub_zero]
      have hzero : iota (v 0) (ceDiff n (k + 2) (ceDiff n (k + 1) ω)) = 0 := by
        ext w
        have h1 := congrArg (fun f : CECochain n (k + 2) => f w) hc1
        have h2 := congrArg (fun f : CECochain n (k + 2) => f w) hcomm
        have h3 := congrArg (fun f : CECochain n (k + 2) => f w) hstep
        simp only [AlternatingMap.add_apply, AlternatingMap.zero_apply] at h1 h2 h3 ⊢
        linarith
      rw [hzero, AlternatingMap.zero_apply, AlternatingMap.zero_apply]

/-- Standard matrix unit `E_{i, j}` in `gl_n(ℤ)`. -/
def matE {n : ℕ} (i j : Fin n) : GlZ n := Matrix.single i j (1 : ℤ)

lemma lieBr_matE {n : ℕ} (a b c d : Fin n) :
    lieBr (matE a b) (matE c d) =
      (if b = c then matE a d else 0) - (if d = a then matE c b else 0) := by
  simp only [lieBr, matE]
  congr 1
  · by_cases h : b = c
    · subst h; simp [Matrix.single_mul_single_same]
    · simp [h, Matrix.single_mul_single_of_ne _ _ _ _ h]
  · by_cases h : d = a
    · subst h; simp [Matrix.single_mul_single_same]
    · simp [h, Matrix.single_mul_single_of_ne _ _ _ _ h]

/-- The integral Casimir operator `Ω = ∑_{i, j} L_{E_{ij}} ∘ L_{E_{ji}}` on `C^k(gl_n(ℤ), ℤ)`. -/
def casimir (n k : ℕ) : CECochain n k →ₗ[ℤ] CECochain n k :=
  ∑ i : Fin n, ∑ j : Fin n, (lieDeriv (matE i j)).comp (lieDeriv (matE j i))

/-- The explicit integral homotopy `H = ∑_{i, j} L_{E_{ij}} ∘ ι_{E_{ji}} : C^{k+1} → C^k`. -/
def casimirHomotopy (n k : ℕ) : CECochain n (k + 1) →ₗ[ℤ] CECochain n k :=
  ∑ i : Fin n, ∑ j : Fin n, (lieDeriv (matE i j)).comp (iota (matE j i))

lemma casimir_comm_ceDiff (n k : ℕ) :
    (ceDiff n k).comp (casimir n k) = (casimir n (k + 1)).comp (ceDiff n k) := by
  apply LinearMap.ext
  intro ω
  simp only [casimir, LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← lieDeriv_ceDiff_comm, ← lieDeriv_ceDiff_comm]

lemma casimir_eq_homotopy (n m : ℕ) (ω : CECochain n (m + 1)) :
    casimir n (m + 1) ω =
      ceDiff n m (casimirHomotopy n m ω) + casimirHomotopy n (m + 1) (ceDiff n (m + 1) ω) := by
  simp only [casimir, casimirHomotopy, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← lieDeriv_ceDiff_comm (matE i j) m (iota (matE j i) ω), ← map_add, ← cartan_magic]

lemma casimir_comm_lieDeriv_matE (n k : ℕ) (a b : Fin n) :
    (casimir n k).comp (lieDeriv (matE a b)) = (lieDeriv (matE a b)).comp (casimir n k) := by
  ext ω v
  have hsub :
      casimir n k (lieDeriv (matE a b) ω) - lieDeriv (matE a b) (casimir n k ω) = 0 := by
    simp only [casimir, LinearMap.sum_apply, LinearMap.comp_apply, map_sum,
      ← Finset.sum_sub_distrib]
    have hstep :
        ∑ i : Fin n, ∑ j : Fin n,
          (lieDeriv (matE i j) (lieDeriv (matE j i) (lieDeriv (matE a b) ω)) -
           lieDeriv (matE a b) (lieDeriv (matE i j) (lieDeriv (matE j i) ω))) =
        (∑ i : Fin n, ∑ j : Fin n,
          lieDeriv (matE i j) (lieDeriv (lieBr (matE j i) (matE a b)) ω)) +
        (∑ i : Fin n, ∑ j : Fin n,
          lieDeriv (lieBr (matE i j) (matE a b)) (lieDeriv (matE j i) ω)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 := lieDeriv_bracket (matE j i) (matE a b) ω
      have h2 := lieDeriv_bracket (matE i j) (matE a b) (lieDeriv (matE j i) ω)
      rw [← h1, ← h2, map_sub]
      abel
    rw [hstep]
    have hT1 :
        ∑ i : Fin n, ∑ j : Fin n,
          lieDeriv (matE i j) (lieDeriv (lieBr (matE j i) (matE a b)) ω) =
        (∑ j : Fin n, lieDeriv (matE a j) (lieDeriv (matE j b) ω)) -
        (∑ i : Fin n, lieDeriv (matE i b) (lieDeriv (matE a i) ω)) := by
      simp_rw [lieBr_matE]
      have hsplit : ∀ i j : Fin n,
          lieDeriv (matE i j)
            (lieDeriv ((if i = a then matE j b else 0) - (if b = j then matE a i else 0)) ω) =
          (if i = a then lieDeriv (matE i j) (lieDeriv (matE j b) ω) else 0) -
          (if b = j then lieDeriv (matE i j) (lieDeriv (matE a i) ω) else 0) := by
        intro i j
        have hsub' : ∀ A B : GlZ n, lieDeriv (A - B) ω = lieDeriv A ω - lieDeriv B ω := by
          intro A B
          have := lieDeriv_add_left A (-B) ω
          have hn := lieDeriv_smul_left (-1 : ℤ) B ω
          simp only [neg_one_smul] at hn
          rw [sub_eq_add_neg, this, hn, sub_eq_add_neg]
        rw [hsub', map_sub]
        congr 1
        · split_ifs <;> simp [lieDeriv_zero_left]
        · split_ifs <;> simp [lieDeriv_zero_left]
      simp_rw [hsplit, Finset.sum_sub_distrib]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp
    have hT2 :
        ∑ i : Fin n, ∑ j : Fin n,
          lieDeriv (lieBr (matE i j) (matE a b)) (lieDeriv (matE j i) ω) =
        (∑ i : Fin n, lieDeriv (matE i b) (lieDeriv (matE a i) ω)) -
        (∑ j : Fin n, lieDeriv (matE a j) (lieDeriv (matE j b) ω)) := by
      simp_rw [lieBr_matE]
      have hsplit : ∀ i j : Fin n,
          lieDeriv ((if j = a then matE i b else 0) - (if b = i then matE a j else 0))
            (lieDeriv (matE j i) ω) =
          (if j = a then lieDeriv (matE i b) (lieDeriv (matE j i) ω) else 0) -
          (if b = i then lieDeriv (matE a j) (lieDeriv (matE j i) ω) else 0) := by
        intro i j
        have hsub' : ∀ A B : GlZ n, ∀ η : CECochain n k,
            lieDeriv (A - B) η = lieDeriv A η - lieDeriv B η := by
          intro A B η
          have := lieDeriv_add_left A (-B) η
          have hn := lieDeriv_smul_left (-1 : ℤ) B η
          simp only [neg_one_smul] at hn
          rw [sub_eq_add_neg, this, hn, sub_eq_add_neg]
        rw [hsub']
        congr 1
        · split_ifs <;> simp [lieDeriv_zero_left]
        · split_ifs <;> simp [lieDeriv_zero_left]
      simp_rw [hsplit, Finset.sum_sub_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_; simp
      · simp
    rw [hT1, hT2]
    abel
  have := congrArg (fun f : CECochain n k => f v) hsub
  simp only [AlternatingMap.sub_apply, AlternatingMap.zero_apply] at this
  simp only [LinearMap.comp_apply]
  linarith

/-- Highest-weight decomposition of the Casimir operator:
`Ω = ∑ i, L_{H_i}^2 + ∑_{i < j} (L_{H_i} - L_{H_j}) + 2 ∑_{i < j} L_{E_{ji}} ∘ L_{E_{ij}}`. -/
lemma casimir_hw_decomp (n k : ℕ) (ω : CECochain n k) :
    casimir n k ω =
      (∑ i : Fin n, lieDeriv (matE i i) (lieDeriv (matE i i) ω)) +
      (∑ i : Fin n, ∑ j : Fin n,
        if i < j then lieDeriv (matE i i) ω - lieDeriv (matE j j) ω else 0) +
      (2 : ℤ) • (∑ i : Fin n, ∑ j : Fin n,
        if i < j then lieDeriv (matE j i) (lieDeriv (matE i j) ω) else 0) := by
  simp only [casimir, LinearMap.sum_apply, LinearMap.comp_apply]
  have hsplit : ∀ i : Fin n,
      ∑ j : Fin n, lieDeriv (matE i j) (lieDeriv (matE j i) ω) =
        lieDeriv (matE i i) (lieDeriv (matE i i) ω) +
        (∑ j : Fin n, if i < j then lieDeriv (matE i j) (lieDeriv (matE j i) ω) else 0) +
        (∑ j : Fin n, if j < i then lieDeriv (matE i j) (lieDeriv (matE j i) ω) else 0) := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_assoc]
    congr 1
    have herase :
        ∑ j ∈ Finset.univ.erase i, lieDeriv (matE i j) (lieDeriv (matE j i) ω) =
          ∑ j : Fin n, if j ≠ i then lieDeriv (matE i j) (lieDeriv (matE j i) ω) else 0 := by
      rw [← Finset.sum_filter, Finset.filter_ne']
    rw [herase, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | rfl | h
    · have hne : j ≠ i := ne_of_gt h
      simp [h, not_lt.mpr (le_of_lt h), hne]
    · simp
    · have hne : j ≠ i := ne_of_lt h
      simp [h, not_lt.mpr (le_of_lt h), hne]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap :
      (∑ i : Fin n, ∑ j : Fin n,
        if j < i then lieDeriv (matE i j) (lieDeriv (matE j i) ω) else 0) =
      (∑ i : Fin n, ∑ j : Fin n,
        if i < j then lieDeriv (matE j i) (lieDeriv (matE i j) ω) else 0) := by
    rw [Finset.sum_comm]
  rw [hswap]
  have hcomm :
      (∑ i : Fin n, ∑ j : Fin n,
        if i < j then lieDeriv (matE i j) (lieDeriv (matE j i) ω) else 0) =
      (∑ i : Fin n, ∑ j : Fin n,
        if i < j then lieDeriv (matE i i) ω - lieDeriv (matE j j) ω else 0) +
      (∑ i : Fin n, ∑ j : Fin n,
        if i < j then lieDeriv (matE j i) (lieDeriv (matE i j) ω) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · have hbr := lieDeriv_bracket (matE i j) (matE j i) ω
      have hme : lieBr (matE i j) (matE j i) = matE i i - matE j j := by
        simp [lieBr_matE]
      rw [hme] at hbr
      have hsub' : lieDeriv (matE i i - matE j j) ω =
          lieDeriv (matE i i) ω - lieDeriv (matE j j) ω := by
        have h1 := lieDeriv_add_left (matE i i) (-matE j j) ω
        have h2 := lieDeriv_smul_left (-1 : ℤ) (matE j j) ω
        simp only [neg_one_smul] at h2
        rw [sub_eq_add_neg, h1, h2, sub_eq_add_neg]
      rw [hsub'] at hbr
      ext v
      have := congrArg (fun f : CECochain n k => f v) hbr
      simp only [AlternatingMap.sub_apply, AlternatingMap.add_apply] at this ⊢
      linarith
    · simp
  rw [hcomm, two_smul]
  abel

/-! ### Section 4: Standard Alternating Basis, Coordinate Equivalence, and Integer Matrices -/

/-- Basis index for `C^k(gl_n(ℤ), ℤ)`: `k`-element subsets of `Fin (n * n)`. -/
abbrev BIdx (n k : ℕ) : Type := { S : Finset (Fin (n * n)) // S.card = k }

/-- Flattened matrix unit `E_p` corresponding to `finProdFinEquiv.symm p : Fin n × Fin n`. -/
def matEFlat {n : ℕ} (p : Fin (n * n)) : GlZ n :=
  matE (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

lemma matEFlat_finProd {n : ℕ} (a b : Fin n) :
    matEFlat (finProdFinEquiv (a, b)) = matE a b := by
  simp [matEFlat]

lemma glZ_eq_sum_matEFlat {n : ℕ} (X : GlZ n) :
    X = ∑ p : Fin (n * n),
      X (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 • matEFlat p := by
  ext r c
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, matEFlat, matE]
  rw [Finset.sum_eq_single (finProdFinEquiv (r, c))]
  · simp
  · intro p _ hne
    simp only [Matrix.single_apply, mul_ite, mul_one, mul_zero]
    split_ifs with h
    · exfalso
      apply hne
      rw [← finProdFinEquiv.apply_symm_apply p]
      congr 1
      exact Prod.ext h.1 h.2
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

lemma alt_map_update_sum {M : Type*} [AddCommGroup M] [Module ℤ M] {k : ℕ}
    {α : Type*} (ω : AlternatingMap ℤ M ℤ (Fin k)) (v : Fin k → M) (i : Fin k)
    (s : Finset α) (g : α → M) :
    ω (Function.update v i (∑ a ∈ s, g a)) = ∑ a ∈ s, ω (Function.update v i (g a)) := by
  induction s using Finset.cons_induction with
  | empty =>
      simp [ω.map_update_zero]
  | cons a s has ih =>
      rw [Finset.sum_cons, Finset.sum_cons, ω.map_update_add, ih]

/-- Multilinear expansion of a cochain in the flattened matrix-unit basis. -/
lemma alt_expand {n : ℕ} : ∀ {k : ℕ} (ω : CECochain n k) (v : Fin k → GlZ n),
    ω v = ∑ f : Fin k → Fin (n * n),
      (∏ t : Fin k, v t (finProdFinEquiv.symm (f t)).1 (finProdFinEquiv.symm (f t)).2) *
        ω (fun t => matEFlat (f t))
  | 0, ω, v => by
      have huniq : (Finset.univ : Finset (Fin 0 → Fin (n * n))) = {Fin.elim0} := by
        ext f
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subsingleton.elim f Fin.elim0
      rw [huniq, Finset.sum_singleton]
      simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
      congr 1
      funext t; exact Fin.elim0 t
  | k + 1, ω, v => by
      have hv0 : v = Function.update v 0 (v 0) := (Function.update_eq_self 0 v).symm
      conv_lhs => rw [hv0, glZ_eq_sum_matEFlat (v 0)]
      rw [alt_map_update_sum]
      have hterm : ∀ p : Fin (n * n),
          ω (Function.update v 0
              (v 0 (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 • matEFlat p)) =
            v 0 (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 *
              (iota (matEFlat p) ω) (v ∘ Fin.succ) := by
        intro p
        rw [ω.map_update_smul, smul_eq_mul, iota_apply]
        congr 2
        funext t
        refine Fin.cases ?_ ?_ t <;> simp
      simp_rw [hterm]
      have hih : ∀ p : Fin (n * n),
          (iota (matEFlat p) ω) (v ∘ Fin.succ) =
            ∑ g : Fin k → Fin (n * n),
              (∏ t : Fin k,
                v t.succ (finProdFinEquiv.symm (g t)).1 (finProdFinEquiv.symm (g t)).2) *
              ω (fun t => matEFlat ((Fin.cons p g : Fin (k + 1) → Fin (n * n)) t)) := by
        intro p
        rw [alt_expand (iota (matEFlat p) ω) (v ∘ Fin.succ)]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [iota_apply]
        congr 2
        funext t
        refine Fin.cases ?_ ?_ t <;> simp
      simp_rw [hih, Finset.mul_sum]
      let e : Fin (n * n) × (Fin k → Fin (n * n)) ≃ (Fin (k + 1) → Fin (n * n)) :=
        { toFun := fun pg => Fin.cons pg.1 pg.2
          invFun := fun f => (f 0, f ∘ Fin.succ)
          left_inv := fun ⟨p, g⟩ => by
            refine Prod.ext (by simp) ?_
            funext t; simp
          right_inv := fun f => by
            funext t; refine Fin.cases ?_ ?_ t <;> simp }
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv e _ _ fun ⟨p, g⟩ => ?_
      simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      ring

/-- Canonical strictly increasing enumeration of a basis subset `S : BIdx n k`. -/
def basisEmb {n k : ℕ} (S : BIdx n k) : Fin k ↪o Fin (n * n) :=
  S.1.orderEmbOfFin S.2

/-- Canonical `k`-tuple of matrix units attached to `S : BIdx n k`. -/
def basisTuple {n k : ℕ} (S : BIdx n k) : Fin k → GlZ n :=
  fun t => matEFlat (basisEmb S t)

/-- Coordinate map `CECochain n k →ₗ[ℤ] (BIdx n k → ℤ)`. -/
def coord {n k : ℕ} : CECochain n k →ₗ[ℤ] (BIdx n k → ℤ) where
  toFun ω S := ω (basisTuple S)
  map_add' ω₁ ω₂ := by funext S; simp
  map_smul' c ω := by funext S; simp

/-- Image of an injective tuple `f : Fin k → Fin (n * n)` as a basis index. -/
def sortIdx {n k : ℕ} (f : Fin k → Fin (n * n)) (hf : Function.Injective f) : BIdx n k :=
  ⟨Finset.univ.image f, by rw [Finset.card_image_of_injective _ hf, Finset.card_fin]⟩

/-- Unique sorting permutation `σ` satisfying `basisEmb T (σ t) = f t`. -/
noncomputable def sortPermOfEq {n k : ℕ} (f : Fin k → Fin (n * n)) (hf : Function.Injective f)
    (T : BIdx n k) (hT : Finset.univ.image f = T.1) : Equiv.Perm (Fin k) :=
  let e₁ : Fin k ≃ { x : Fin (n * n) // x ∈ T.1 } :=
    Equiv.ofBijective
      (fun t => ⟨f t, hT ▸ Finset.mem_image_of_mem f (Finset.mem_univ t)⟩)
      ⟨fun _ _ h => hf (congrArg Subtype.val h),
       fun ⟨x, hx⟩ => by
         rw [← hT] at hx
         obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
         exact ⟨t, rfl⟩⟩
  let e₂ : Fin k ≃ { x : Fin (n * n) // x ∈ T.1 } :=
    Equiv.ofBijective
      (fun t => ⟨basisEmb T t, Finset.orderEmbOfFin_mem T.1 T.2 t⟩)
      ⟨fun _ _ h => (basisEmb T).injective (congrArg Subtype.val h),
       fun ⟨x, hx⟩ => by
         have hx' : x ∈ Set.range (basisEmb T) := by
           rw [basisEmb, Finset.range_orderEmbOfFin]; exact hx
         obtain ⟨t, ht⟩ := hx'
         exact ⟨t, Subtype.ext ht⟩⟩
  e₁.trans e₂.symm

lemma basisEmb_sortPermOfEq {n k : ℕ} (f : Fin k → Fin (n * n)) (hf : Function.Injective f)
    (T : BIdx n k) (hT : Finset.univ.image f = T.1) (t : Fin k) :
    basisEmb T (sortPermOfEq f hf T hT t) = f t := by
  dsimp only [sortPermOfEq, Equiv.trans_apply]
  let e₂ : Fin k ≃ { x : Fin (n * n) // x ∈ T.1 } :=
    Equiv.ofBijective
      (fun t => ⟨basisEmb T t, Finset.orderEmbOfFin_mem T.1 T.2 t⟩)
      ⟨fun _ _ h => (basisEmb T).injective (congrArg Subtype.val h),
       fun ⟨x, hx⟩ => by
         have hx' : x ∈ Set.range (basisEmb T) := by
           rw [basisEmb, Finset.range_orderEmbOfFin]; exact hx
         obtain ⟨t, ht⟩ := hx'
         exact ⟨t, Subtype.ext ht⟩⟩
  have h := congrArg Subtype.val
    (e₂.apply_symm_apply ⟨f t, hT ▸ Finset.mem_image_of_mem f (Finset.mem_univ t)⟩)
  exact h

lemma sortPermOfEq_unique {n k : ℕ} (f : Fin k → Fin (n * n)) (hf : Function.Injective f)
    (T : BIdx n k) (hT : Finset.univ.image f = T.1) (τ : Equiv.Perm (Fin k))
    (hτ : ∀ t, basisEmb T (τ t) = f t) :
    τ = sortPermOfEq f hf T hT :=
  Equiv.ext fun t => (basisEmb T).injective ((hτ t).trans (basisEmb_sortPermOfEq f hf T hT t).symm)

lemma sortPermOfEq_sign_congr {n k : ℕ} (f : Fin k → Fin (n * n)) (hf : Function.Injective f)
    {T₁ T₂ : BIdx n k} (h₁ : Finset.univ.image f = T₁.1) (h₂ : Finset.univ.image f = T₂.1)
    (hT : T₁ = T₂) :
    Equiv.Perm.sign (sortPermOfEq f hf T₁ h₁) = Equiv.Perm.sign (sortPermOfEq f hf T₂ h₂) := by
  subst hT; rfl

lemma image_basisEmb {n k : ℕ} (S : BIdx n k) :
    Finset.univ.image (basisEmb S) = S.1 := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  have hr : Set.range (basisEmb S) = (S.1 : Set (Fin (n * n))) :=
    Finset.range_orderEmbOfFin S.1 S.2
  exact Set.ext_iff.mp hr x

lemma sortPermOfEq_basisEmb {n k : ℕ} (S : BIdx n k) :
    sortPermOfEq (basisEmb S) (basisEmb S).injective S (image_basisEmb S) = 1 :=
  (sortPermOfEq_unique (basisEmb S) (basisEmb S).injective S (image_basisEmb S) 1
    (fun _ => rfl)).symm

lemma alt_apply_matEFlat_eq {n k : ℕ} (ω : CECochain n k) (f : Fin k → Fin (n * n))
    (hf : Function.Injective f) (T : BIdx n k) (hT : Finset.univ.image f = T.1) :
    ω (fun t => matEFlat (f t)) =
      (Equiv.Perm.sign (sortPermOfEq f hf T hT) : ℤ) * coord ω T := by
  have hcomp : (fun t => matEFlat (f t)) = basisTuple T ∘ (sortPermOfEq f hf T hT) := by
    funext t
    simp only [Function.comp_apply, basisTuple, basisEmb_sortPermOfEq]
  rw [hcomp, ω.map_perm (basisTuple T) (sortPermOfEq f hf T hT)]
  rfl

/-- Inverse of `coord`: reconstructs an alternating cochain from its basis coordinates. -/
noncomputable def fromCoord {n k : ℕ} (g : BIdx n k → ℤ) : CECochain n k :=
  open Classical in
  { toFun := fun v =>
      ∑ f : Fin k → Fin (n * n),
        (∏ t : Fin k, v t (finProdFinEquiv.symm (f t)).1 (finProdFinEquiv.symm (f t)).2) *
          (if hf : Function.Injective f then
            (Equiv.Perm.sign (sortPermOfEq f hf (sortIdx f hf) rfl) : ℤ) * g (sortIdx f hf)
          else 0)
    map_update_add' := fun [inst : DecidableEq (Fin k)] v s x y => by
      obtain rfl : inst = instDecidableEqFin k := Subsingleton.elim _ _
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← add_mul]
      congr 1
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ s),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ s)]
      have hrest : ∀ z : GlZ n,
          ∏ t ∈ Finset.univ.erase s,
            Function.update v s z t
              (finProdFinEquiv.symm (f t)).1 (finProdFinEquiv.symm (f t)).2 =
          ∏ t ∈ Finset.univ.erase s,
            v t (finProdFinEquiv.symm (f t)).1 (finProdFinEquiv.symm (f t)).2 := by
        intro z
        refine Finset.prod_congr rfl fun t ht => ?_
        rw [Function.update_of_ne (Finset.mem_erase.mp ht).1]
      rw [hrest, hrest, hrest, Function.update_self, Function.update_self, Function.update_self,
        Matrix.add_apply, add_mul]
    map_update_smul' := fun [inst : DecidableEq (Fin k)] v s c x => by
      obtain rfl : inst = instDecidableEqFin k := Subsingleton.elim _ _
      simp only [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← mul_assoc]
      congr 1
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ s)]
      have hrest : ∀ z : GlZ n,
          ∏ t ∈ Finset.univ.erase s,
            Function.update v s z t
              (finProdFinEquiv.symm (f t)).1 (finProdFinEquiv.symm (f t)).2 =
          ∏ t ∈ Finset.univ.erase s,
            v t (finProdFinEquiv.symm (f t)).1 (finProdFinEquiv.symm (f t)).2 := by
        intro z
        refine Finset.prod_congr rfl fun t ht => ?_
        rw [Function.update_of_ne (Finset.mem_erase.mp ht).1]
      rw [hrest, hrest, Function.update_self, Function.update_self, Matrix.smul_apply,
        smul_eq_mul, mul_assoc]
    map_eq_zero_of_eq' := fun v a b hv hab => by
      let τ : Equiv.Perm (Fin k) := Equiv.swap a b
      let term : (Fin k → Fin (n * n)) → ℤ := fun f =>
        (∏ t : Fin k, v t (finProdFinEquiv.symm (f t)).1 (finProdFinEquiv.symm (f t)).2) *
          (if hf : Function.Injective f then
            (Equiv.Perm.sign (sortPermOfEq f hf (sortIdx f hf) rfl) : ℤ) * g (sortIdx f hf)
          else 0)
      have hneg : ∀ f : Fin k → Fin (n * n), term (f ∘ τ) = - term f := by
        intro f
        dsimp only [term]
        have hprod :
            ∏ t : Fin k, v t (finProdFinEquiv.symm (f (τ t))).1 (finProdFinEquiv.symm (f (τ t))).2 =
            ∏ t : Fin k, v t (finProdFinEquiv.symm (f t)).1 (finProdFinEquiv.symm (f t)).2 := by
          have hvτ : ∀ t : Fin k, v t = v (τ t) := by
            intro t
            by_cases hta : t = a
            · subst hta; simp [τ, Equiv.swap_apply_left, hv]
            · by_cases htb : t = b
              · subst htb; simp [τ, Equiv.swap_apply_right, hv]
              · simp [τ, Equiv.swap_apply_of_ne_of_ne hta htb]
          calc
            ∏ t : Fin k, v t (finProdFinEquiv.symm (f (τ t))).1 (finProdFinEquiv.symm (f (τ t))).2
              = ∏ t : Fin k,
                  v (τ t) (finProdFinEquiv.symm (f (τ t))).1
                    (finProdFinEquiv.symm (f (τ t))).2 := by
                  refine Finset.prod_congr rfl fun t _ => ?_; rw [hvτ t]
            _ = ∏ t : Fin k,
                  v t (finProdFinEquiv.symm (f t)).1 (finProdFinEquiv.symm (f t)).2 :=
                  Equiv.prod_comp τ
                    (fun t => v t (finProdFinEquiv.symm (f t)).1 (finProdFinEquiv.symm (f t)).2)
        simp only [Function.comp_apply]
        rw [hprod]
        by_cases hf : Function.Injective f
        · have hf' : Function.Injective (f ∘ τ) := hf.comp τ.injective
          rw [dif_pos hf', dif_pos hf]
          have hidx : sortIdx (f ∘ τ) hf' = sortIdx f hf := by
            apply Subtype.ext
            ext x
            simp only [sortIdx, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
            exact ⟨fun ⟨t, ht⟩ => ⟨τ t, ht⟩, fun ⟨t, ht⟩ => ⟨τ.symm t, by simpa using ht⟩⟩
          have hperm :
              sortPermOfEq (f ∘ τ) hf' (sortIdx f hf) (congrArg Subtype.val hidx) =
                sortPermOfEq f hf (sortIdx f hf) rfl * τ := by
            symm
            refine sortPermOfEq_unique (f ∘ τ) hf' (sortIdx f hf) (congrArg Subtype.val hidx)
              (sortPermOfEq f hf (sortIdx f hf) rfl * τ) fun t => ?_
            simp only [Equiv.Perm.mul_apply, Function.comp_apply]
            exact basisEmb_sortPermOfEq f hf (sortIdx f hf) rfl (τ t)
          rw [sortPermOfEq_sign_congr (f ∘ τ) hf' rfl (congrArg Subtype.val hidx) hidx,
            hperm, hidx, map_mul, Equiv.Perm.sign_swap hab]
          simp only [Units.val_mul, Units.val_neg, Units.val_one]
          ring
        · have hf' : ¬ Function.Injective (f ∘ τ) := fun h =>
            hf (by simpa [Function.comp_assoc] using h.comp τ.symm.injective)
          rw [dif_neg hf', dif_neg hf, mul_zero, neg_zero]
      change ∑ f : Fin k → Fin (n * n), term f = 0
      let eτ : (Fin k → Fin (n * n)) ≃ (Fin k → Fin (n * n)) :=
        { toFun := fun f => f ∘ τ
          invFun := fun f => f ∘ τ.symm
          left_inv := fun f => by funext t; simp
          right_inv := fun f => by funext t; simp }
      have hsum : ∑ f : Fin k → Fin (n * n), term f = - ∑ f : Fin k → Fin (n * n), term f := by
        calc
          ∑ f : Fin k → Fin (n * n), term f
            = ∑ f : Fin k → Fin (n * n), term (eτ f) := (Equiv.sum_comp eτ term).symm
          _ = ∑ f : Fin k → Fin (n * n), - term f :=
              Finset.sum_congr rfl fun f _ => hneg f
          _ = - ∑ f : Fin k → Fin (n * n), term f := by rw [Finset.sum_neg_distrib]
      linarith }

lemma fromCoord_coord {n k : ℕ} (ω : CECochain n k) : fromCoord (coord ω) = ω := by
  ext v
  change ∑ f : Fin k → Fin (n * n), _ = ω v
  rw [alt_expand ω v]
  refine Finset.sum_congr rfl fun f _ => ?_
  congr 1
  by_cases hf : Function.Injective f
  · rw [dif_pos hf, ← alt_apply_matEFlat_eq ω f hf (sortIdx f hf) rfl]
  · rw [dif_neg hf]
    have hnot : ∃ a b : Fin k, f a = f b ∧ a ≠ b := by
      by_contra h
      push Not at h
      exact hf h
    obtain ⟨a, b, hab, hne⟩ := hnot
    exact (ω.map_eq_zero_of_eq (fun t => matEFlat (f t)) (by simp [hab]) hne).symm

lemma coord_fromCoord {n k : ℕ} (g : BIdx n k → ℤ) : coord (fromCoord g) = g := by
  funext S
  change ∑ f : Fin k → Fin (n * n), _ = g S
  rw [Finset.sum_eq_single (basisEmb S : Fin k → Fin (n * n))]
  · have hprod :
        ∏ t : Fin k,
          basisTuple S t (finProdFinEquiv.symm (basisEmb S t)).1
            (finProdFinEquiv.symm (basisEmb S t)).2 = 1 := by
      refine Finset.prod_eq_one fun t _ => ?_
      simp [basisTuple, matEFlat, matE]
    have hidx : sortIdx (basisEmb S) (basisEmb S).injective = S :=
      Subtype.ext (image_basisEmb S)
    have hperm_sign :
        Equiv.Perm.sign (sortPermOfEq (basisEmb S) (basisEmb S).injective
          (sortIdx (basisEmb S) (basisEmb S).injective) rfl) = 1 := by
      rw [sortPermOfEq_sign_congr (basisEmb S) (basisEmb S).injective rfl (image_basisEmb S) hidx,
        sortPermOfEq_basisEmb, map_one]
    rw [hprod, one_mul, dif_pos (basisEmb S).injective, hperm_sign, hidx]
    simp
  · intro f _ hne
    have hdiff : ∃ t : Fin k, f t ≠ basisEmb S t := by
      by_contra h; push Not at h; exact hne (funext h)
    obtain ⟨t₀, ht₀⟩ := hdiff
    have hzero :
        ∏ t : Fin k,
          basisTuple S t (finProdFinEquiv.symm (f t)).1 (finProdFinEquiv.symm (f t)).2 = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ t₀) ?_
      simp only [basisTuple, matEFlat, matE, Matrix.single_apply]
      split_ifs with h
      · exfalso
        apply ht₀
        rw [← finProdFinEquiv.apply_symm_apply (f t₀),
            ← finProdFinEquiv.apply_symm_apply (basisEmb S t₀)]
        congr 1
        exact Prod.ext h.1.symm h.2.symm
      · rfl
    rw [hzero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma coord_injective {n k : ℕ} : Function.Injective (coord (n := n) (k := k)) := by
  intro ω₁ ω₂ h
  rw [← fromCoord_coord ω₁, ← fromCoord_coord ω₂, h]

lemma update_basisEmb_injective {n k : ℕ} {S : BIdx n k} {r : Fin k} {q : Fin (n * n)}
    (hq : q ∉ S.1.erase (basisEmb S r)) :
    Function.Injective (Function.update (basisEmb S : Fin k → Fin (n * n)) r q) := by
  intro a b hab
  by_cases ha : a = r
  · by_cases hb : b = r
    · exact ha.trans hb.symm
    · subst ha
      simp only [Function.update_self, Function.update_of_ne hb] at hab
      exfalso
      apply hq
      rw [hab]
      exact Finset.mem_erase.mpr ⟨(basisEmb S).injective.ne hb, Finset.orderEmbOfFin_mem S.1 S.2 b⟩
  · by_cases hb : b = r
    · subst hb
      simp only [Function.update_self, Function.update_of_ne ha] at hab
      exfalso
      apply hq
      rw [← hab]
      exact Finset.mem_erase.mpr ⟨(basisEmb S).injective.ne ha, Finset.orderEmbOfFin_mem S.1 S.2 a⟩
    · simp only [Function.update_of_ne ha, Function.update_of_ne hb] at hab
      exact (basisEmb S).injective hab

lemma image_update_basisEmb {n k : ℕ} {S : BIdx n k} {r : Fin k} {q : Fin (n * n)} :
    Finset.univ.image (Function.update (basisEmb S : Fin k → Fin (n * n)) r q) =
      insert q (S.1.erase (basisEmb S r)) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨t, rfl⟩
    by_cases ht : t = r
    · left; simp [ht]
    · right
      rw [Function.update_of_ne ht]
      exact ⟨(basisEmb S).injective.ne ht, Finset.orderEmbOfFin_mem S.1 S.2 t⟩
  · rintro (rfl | ⟨hne, hx⟩)
    · exact ⟨r, by simp⟩
    · have hx' : x ∈ Set.range (basisEmb S) := by
        rw [basisEmb, Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨t, rfl⟩ := hx'
      have ht : t ≠ r := fun h => hne (by rw [h])
      exact ⟨t, Function.update_of_ne ht _ _⟩

/-- Elementary replacement matrix sending element `p` to `q` in a `k`-subset basis index. -/
noncomputable def stepMat (n k : ℕ) (p q : Fin (n * n)) : Matrix (BIdx n k) (BIdx n k) ℤ :=
  fun S T =>
    open Classical in
    if h : p ∈ S.1 ∧ q ∉ S.1.erase p ∧ insert q (S.1.erase p) = T.1 then
      let hr : ∃ r : Fin k, basisEmb S r = p := by
        have : p ∈ Set.range (basisEmb S) := by
          rw [basisEmb, Finset.range_orderEmbOfFin]; exact h.1
        exact this
      let r : Fin k := hr.choose
      have hr_eq : basisEmb S r = p := hr.choose_spec
      (Equiv.Perm.sign (sortPermOfEq (Function.update (basisEmb S : Fin k → Fin (n * n)) r q)
        (update_basisEmb_injective (hr_eq.symm ▸ h.2.1)) T
        (by rw [image_update_basisEmb, hr_eq, h.2.2])) : ℤ)
    else 0

lemma stepMat_eq_sign {n k : ℕ} {p q : Fin (n * n)} {S T : BIdx n k} {r : Fin k}
    (hr : basisEmb S r = p) (hq : q ∉ S.1.erase p) (hST : insert q (S.1.erase p) = T.1) :
    stepMat n k p q S T =
      (Equiv.Perm.sign (sortPermOfEq (Function.update (basisEmb S : Fin k → Fin (n * n)) r q)
        (update_basisEmb_injective (hr.symm ▸ hq)) T
        (by rw [image_update_basisEmb, hr, hST])) : ℤ) := by
  have hp : p ∈ S.1 := hr ▸ Finset.orderEmbOfFin_mem S.1 S.2 r
  have h : p ∈ S.1 ∧ q ∉ S.1.erase p ∧ insert q (S.1.erase p) = T.1 := ⟨hp, hq, hST⟩
  dsimp only [stepMat]
  rw [dif_pos h]
  have hr_unique :
      (show ∃ r' : Fin k, basisEmb S r' = p from ⟨r, hr⟩).choose = r :=
    (basisEmb S).injective
      ((show ∃ r' : Fin k, basisEmb S r' = p from ⟨r, hr⟩).choose_spec.trans hr.symm)
  congr 2
  refine sortPermOfEq_unique _ _ T _ _ fun t => ?_
  rw [basisEmb_sortPermOfEq, hr_unique]

lemma stepMat_transpose (n k : ℕ) (p q : Fin (n * n)) :
    (stepMat n k p q)ᵀ = stepMat n k q p := by
  ext T S
  simp only [Matrix.transpose_apply]
  have hiff :
      (p ∈ S.1 ∧ q ∉ S.1.erase p ∧ insert q (S.1.erase p) = T.1) ↔
      (q ∈ T.1 ∧ p ∉ T.1.erase q ∧ insert p (T.1.erase q) = S.1) := by
    have hdir : ∀ (a b : Fin (n * n)) (A B : BIdx n k),
        (a ∈ A.1 ∧ b ∉ A.1.erase a ∧ insert b (A.1.erase a) = B.1) →
        (b ∈ B.1 ∧ a ∉ B.1.erase b ∧ insert a (B.1.erase b) = A.1) := by
      rintro a b A B ⟨ha, hb, hAB⟩
      have hbB : b ∈ B.1 := hAB ▸ Finset.mem_insert_self b _
      have her : B.1.erase b = A.1.erase a := by
        rw [← hAB, Finset.erase_insert hb]
      refine ⟨hbB, ?_, ?_⟩
      · rw [her]; exact Finset.notMem_erase a A.1
      · rw [her, Finset.insert_erase ha]
    exact ⟨hdir p q S T, hdir q p T S⟩
  by_cases h : p ∈ S.1 ∧ q ∉ S.1.erase p ∧ insert q (S.1.erase p) = T.1
  · have h' := hiff.mp h
    have hr_ex : ∃ r : Fin k, basisEmb S r = p := by
      have : p ∈ Set.range (basisEmb S) := by rw [basisEmb, Finset.range_orderEmbOfFin]; exact h.1
      exact this
    obtain ⟨r, hr⟩ := hr_ex
    let u : Fin k → Fin (n * n) := Function.update (basisEmb S : Fin k → Fin (n * n)) r q
    have hu_inj : Function.Injective u := update_basisEmb_injective (hr.symm ▸ h.2.1)
    have hu_img : Finset.univ.image u = T.1 := by rw [image_update_basisEmb, hr, h.2.2]
    let σ : Equiv.Perm (Fin k) := sortPermOfEq u hu_inj T hu_img
    have hr' : basisEmb T (σ r) = q := by
      rw [basisEmb_sortPermOfEq]; simp [u]
    rw [stepMat_eq_sign hr h.2.1 h.2.2, stepMat_eq_sign hr' h'.2.1 h'.2.2]
    have hinv :
        sortPermOfEq (Function.update (basisEmb T : Fin k → Fin (n * n)) (σ r) p)
          (update_basisEmb_injective (hr'.symm ▸ h'.2.1)) S
          (by rw [image_update_basisEmb, hr', h'.2.2]) = σ⁻¹ := by
      symm
      refine sortPermOfEq_unique _ _ S _ σ⁻¹ fun x => ?_
      by_cases hx : x = σ r
      · subst hx; simp [hr]
      · have hne : σ⁻¹ x ≠ r := fun h0 => hx (by rw [← h0]; simp)
        rw [Function.update_of_ne hx]
        have h1 : basisEmb T (σ (σ⁻¹ x)) = u (σ⁻¹ x) := basisEmb_sortPermOfEq u hu_inj T hu_img _
        have h2 : σ (σ⁻¹ x) = x := Equiv.apply_symm_apply σ x
        rw [h2] at h1
        rw [h1]
        exact (Function.update_of_ne hne q (basisEmb S : Fin k → Fin (n * n))).symm
    rw [hinv, Equiv.Perm.sign_inv]
  · have h' : ¬ (q ∈ T.1 ∧ p ∉ T.1.erase q ∧ insert p (T.1.erase q) = S.1) :=
      fun hh => h (hiff.mpr hh)
    dsimp only [stepMat]
    rw [dif_neg h, dif_neg h']

lemma stepMat_diag_entry (n k : ℕ) (p : Fin (n * n)) (S T : BIdx n k) :
    stepMat n k p p S T = if S = T then (if p ∈ S.1 then 1 else 0) else 0 := by
  by_cases hp : p ∈ S.1
  · have hnp : p ∉ S.1.erase p := Finset.notMem_erase p S.1
    have hins : insert p (S.1.erase p) = S.1 := Finset.insert_erase hp
    by_cases hST : S = T
    · subst hST
      have hr_ex : ∃ r : Fin k, basisEmb S r = p := by
        have : p ∈ Set.range (basisEmb S) := by rw [basisEmb, Finset.range_orderEmbOfFin]; exact hp
        exact this
      obtain ⟨r, hr⟩ := hr_ex
      rw [stepMat_eq_sign hr hnp hins]
      have hupd : Function.update (basisEmb S : Fin k → Fin (n * n)) r p = basisEmb S := by
        rw [← hr, Function.update_eq_self]
      have hone :
          sortPermOfEq (Function.update (basisEmb S : Fin k → Fin (n * n)) r p)
            (update_basisEmb_injective (hr.symm ▸ hnp)) S
            (by rw [image_update_basisEmb, hr, hins]) = 1 := by
        symm
        refine sortPermOfEq_unique _ _ S _ 1 fun t => ?_
        simp [hupd]
      rw [hone, map_one]
      simp [hp]
    · have hne : insert p (S.1.erase p) ≠ T.1 := by
        rw [hins]; exact fun h => hST (Subtype.ext h)
      simp [stepMat, hne, hST]
  · simp [stepMat, hp]

lemma stepMat_mulVec_coord {n k : ℕ} (p q : Fin (n * n)) (ω : CECochain n k) (S : BIdx n k) :
    (stepMat n k p q).mulVec (coord ω) S =
      ∑ r : Fin k, if basisEmb S r = p then
        ω (Function.update (basisTuple S) r (matEFlat q))
      else 0 := by
  simp only [Matrix.mulVec, dotProduct]
  by_cases hp : p ∈ S.1
  · have hr_ex : ∃ r : Fin k, basisEmb S r = p := by
      have : p ∈ Set.range (basisEmb S) := by rw [basisEmb, Finset.range_orderEmbOfFin]; exact hp
      exact this
    obtain ⟨r₀, hr₀⟩ := hr_ex
    have hrhs :
        (∑ r : Fin k, if basisEmb S r = p then
            ω (Function.update (basisTuple S) r (matEFlat q))
          else 0) = ω (Function.update (basisTuple S) r₀ (matEFlat q)) := by
      rw [Finset.sum_eq_single r₀]
      · simp [hr₀]
      · intro r _ hne
        have : basisEmb S r ≠ p := by rw [← hr₀]; exact (basisEmb S).injective.ne hne
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hrhs]
    by_cases hq : q ∉ S.1.erase p
    · have hcard : (insert q (S.1.erase p)).card = k := by
        rw [Finset.card_insert_of_notMem hq, Finset.card_erase_of_mem hp, S.2]
        have hk : 0 < k := by rw [← S.2]; exact Finset.card_pos.mpr ⟨p, hp⟩
        omega
      let T₀ : BIdx n k := ⟨insert q (S.1.erase p), hcard⟩
      rw [Finset.sum_eq_single T₀]
      · rw [stepMat_eq_sign hr₀ hq rfl]
        have hcomp :
            Function.update (basisTuple S) r₀ (matEFlat q) =
              fun t => matEFlat (Function.update (basisEmb S : Fin k → Fin (n * n)) r₀ q t) := by
          funext t
          by_cases ht : t = r₀
          · subst ht; simp
          · simp [basisTuple, Function.update_of_ne ht]
        rw [hcomp, alt_apply_matEFlat_eq ω _ (update_basisEmb_injective (hr₀.symm ▸ hq)) T₀
          (by rw [image_update_basisEmb, hr₀])]
      · intro T _ hne
        have hne' : insert q (S.1.erase p) ≠ T.1 := fun h => hne (Subtype.ext h.symm)
        simp [stepMat, hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    · push Not at hq
      have hlhs : ∑ T : BIdx n k, stepMat n k p q S T * coord ω T = 0 := by
        refine Finset.sum_eq_zero fun T _ => ?_
        simp [stepMat, hq]
      rw [hlhs]
      have hqS : q ∈ S.1 := Finset.mem_of_mem_erase hq
      have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
      have hr1_ex : ∃ r₁ : Fin k, basisEmb S r₁ = q := by
        have : q ∈ Set.range (basisEmb S) := by rw [basisEmb, Finset.range_orderEmbOfFin]; exact hqS
        exact this
      obtain ⟨r₁, hr₁⟩ := hr1_ex
      have hne : r₀ ≠ r₁ := fun h => hqp (hr₁.symm.trans (h ▸ hr₀))
      symm
      refine ω.map_eq_zero_of_eq _ ?_ hne
      simp [basisTuple, Function.update_of_ne hne.symm, hr₁]
  · have hlhs : ∑ T : BIdx n k, stepMat n k p q S T * coord ω T = 0 := by
      refine Finset.sum_eq_zero fun T _ => ?_
      simp [stepMat, hp]
    have hrhs :
        (∑ r : Fin k, if basisEmb S r = p then
            ω (Function.update (basisTuple S) r (matEFlat q))
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      have hne : basisEmb S r ≠ p := fun h => hp (h ▸ Finset.orderEmbOfFin_mem S.1 S.2 r)
      simp [hne]
    rw [hlhs, hrhs]

/-- Integer matrix representing `lieDeriv (matE a b)` in the standard basis `BIdx n k`. -/
noncomputable def LMat (n k : ℕ) (a b : Fin n) : Matrix (BIdx n k) (BIdx n k) ℤ :=
  (∑ c : Fin n, stepMat n k (finProdFinEquiv (c, a)) (finProdFinEquiv (c, b))) -
  (∑ d : Fin n, stepMat n k (finProdFinEquiv (b, d)) (finProdFinEquiv (a, d)))

lemma LMat_transpose (n k : ℕ) (a b : Fin n) :
    (LMat n k a b)ᵀ = LMat n k b a := by
  simp only [LMat, Matrix.transpose_sub, Matrix.transpose_sum, stepMat_transpose]

lemma coord_lieDeriv_matE {n k : ℕ} (a b : Fin n) (ω : CECochain n k) :
    coord (lieDeriv (matE a b) ω) = (LMat n k a b).mulVec (coord ω) := by
  funext S
  simp only [LMat, Matrix.sub_mulVec, Matrix.sum_mulVec, Pi.sub_apply, Finset.sum_apply,
    stepMat_mulVec_coord]
  change lieDeriv (matE a b) ω (basisTuple S) = _
  rw [lieDeriv_apply]
  have hterm : ∀ r : Fin k,
      - ω (Function.update (basisTuple S) r (lieBr (matE a b) (basisTuple S r))) =
        (if (finProdFinEquiv.symm (basisEmb S r)).2 = a then
          ω (Function.update (basisTuple S) r
            (matE (finProdFinEquiv.symm (basisEmb S r)).1 b))
        else 0) -
        (if b = (finProdFinEquiv.symm (basisEmb S r)).1 then
          ω (Function.update (basisTuple S) r
            (matE a (finProdFinEquiv.symm (basisEmb S r)).2))
        else 0) := by
    intro r
    change - ω (Function.update (basisTuple S) r
        (lieBr (matE a b) (matE (finProdFinEquiv.symm (basisEmb S r)).1
          (finProdFinEquiv.symm (basisEmb S r)).2))) = _
    rw [lieBr_matE, ω.map_update_sub]
    have h1 :
        ω (Function.update (basisTuple S) r
            (if b = (finProdFinEquiv.symm (basisEmb S r)).1 then
              matE a (finProdFinEquiv.symm (basisEmb S r)).2
            else 0)) =
          if b = (finProdFinEquiv.symm (basisEmb S r)).1 then
            ω (Function.update (basisTuple S) r
              (matE a (finProdFinEquiv.symm (basisEmb S r)).2))
          else 0 := by
      split_ifs
      · rfl
      · exact ω.map_update_zero _ _
    have h2 :
        ω (Function.update (basisTuple S) r
            (if (finProdFinEquiv.symm (basisEmb S r)).2 = a then
              matE (finProdFinEquiv.symm (basisEmb S r)).1 b
            else 0)) =
          if (finProdFinEquiv.symm (basisEmb S r)).2 = a then
            ω (Function.update (basisTuple S) r
              (matE (finProdFinEquiv.symm (basisEmb S r)).1 b))
          else 0 := by
      split_ifs
      · rfl
      · exact ω.map_update_zero _ _
    rw [h1, h2]
    ring
  rw [← Finset.sum_neg_distrib]
  simp_rw [hterm, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases ha : (finProdFinEquiv.symm (basisEmb S r)).2 = a
    · rw [if_pos ha, Finset.sum_eq_single (finProdFinEquiv.symm (basisEmb S r)).1]
      · have heq : basisEmb S r = finProdFinEquiv ((finProdFinEquiv.symm (basisEmb S r)).1, a) := by
          rw [← ha]; exact (finProdFinEquiv.apply_symm_apply _).symm
        rw [if_pos heq, matEFlat_finProd]
      · intro c _ hne
        have hne' : basisEmb S r ≠ finProdFinEquiv (c, a) := by
          intro h
          have := congrArg (fun x => (finProdFinEquiv.symm x).1) h
          simp at this
          exact hne this.symm
        rw [if_neg hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg ha]
      symm
      refine Finset.sum_eq_zero fun c _ => ?_
      have hne' : basisEmb S r ≠ finProdFinEquiv (c, a) := by
        intro h
        have := congrArg (fun x => (finProdFinEquiv.symm x).2) h
        simp at this
        exact ha this
      rw [if_neg hne']
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hb : b = (finProdFinEquiv.symm (basisEmb S r)).1
    · rw [if_pos hb, Finset.sum_eq_single (finProdFinEquiv.symm (basisEmb S r)).2]
      · have heq : basisEmb S r = finProdFinEquiv (b, (finProdFinEquiv.symm (basisEmb S r)).2) := by
          rw [hb]; exact (finProdFinEquiv.apply_symm_apply _).symm
        rw [if_pos heq, matEFlat_finProd]
      · intro d _ hne
        have hne' : basisEmb S r ≠ finProdFinEquiv (b, d) := by
          intro h
          have := congrArg (fun x => (finProdFinEquiv.symm x).2) h
          simp at this
          exact hne this.symm
        rw [if_neg hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hb]
      symm
      refine Finset.sum_eq_zero fun d _ => ?_
      have hne' : basisEmb S r ≠ finProdFinEquiv (b, d) := by
        intro h
        have := congrArg (fun x => (finProdFinEquiv.symm x).1) h
        simp at this
        exact hb this.symm
      rw [if_neg hne']

/-- Weight of a basis subset `S : BIdx n k` on the Cartan subalgebra `H_a = E_{a, a}`. -/
def weight (n k : ℕ) (S : BIdx n k) (a : Fin n) : ℤ :=
  (∑ c : Fin n, if finProdFinEquiv (c, a) ∈ S.1 then (1 : ℤ) else 0) -
  (∑ d : Fin n, if finProdFinEquiv (a, d) ∈ S.1 then (1 : ℤ) else 0)

lemma LMat_diag (n k : ℕ) (a : Fin n) :
    LMat n k a a = Matrix.diagonal (fun S => weight n k S a) := by
  ext S T
  simp only [LMat, Matrix.sub_apply, Matrix.sum_apply, stepMat_diag_entry, Matrix.diagonal_apply]
  by_cases hST : S = T
  · subst hST
    simp [weight]
  · simp [hST]

lemma sum_weight_eq_zero (n k : ℕ) (S : BIdx n k) :
    ∑ a : Fin n, weight n k S a = 0 := by
  simp only [weight, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  exact sub_self _

lemma abs_weight_le (n k : ℕ) (S : BIdx n k) (a : Fin n) :
    |weight n k S a| ≤ (n : ℤ) - 1 := by
  have hrew :
      weight n k S a =
        (∑ c ∈ Finset.univ.erase a, if finProdFinEquiv (c, a) ∈ S.1 then (1 : ℤ) else 0) -
        (∑ d ∈ Finset.univ.erase a, if finProdFinEquiv (a, d) ∈ S.1 then (1 : ℤ) else 0) := by
    simp only [weight]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    ring
  rw [hrew]
  have hcard : ((Finset.univ.erase a : Finset (Fin n)).card : ℤ) = (n : ℤ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]
    have hn : 1 ≤ n := Nat.succ_le_of_lt a.pos
    omega
  have h1_nn : 0 ≤ ∑ c ∈ Finset.univ.erase a,
      if finProdFinEquiv (c, a) ∈ S.1 then (1 : ℤ) else 0 :=
    Finset.sum_nonneg fun c _ => by split_ifs <;> norm_num
  have h2_nn : 0 ≤ ∑ d ∈ Finset.univ.erase a,
      if finProdFinEquiv (a, d) ∈ S.1 then (1 : ℤ) else 0 :=
    Finset.sum_nonneg fun d _ => by split_ifs <;> norm_num
  have h1_le : ∑ c ∈ Finset.univ.erase a,
      (if finProdFinEquiv (c, a) ∈ S.1 then (1 : ℤ) else 0) ≤ (n : ℤ) - 1 := by
    calc
      ∑ c ∈ Finset.univ.erase a, (if finProdFinEquiv (c, a) ∈ S.1 then (1 : ℤ) else 0)
        ≤ ∑ _c ∈ Finset.univ.erase a, (1 : ℤ) :=
          Finset.sum_le_sum fun c _ => by split_ifs <;> norm_num
      _ = ((Finset.univ.erase a : Finset (Fin n)).card : ℤ) := by simp
      _ = (n : ℤ) - 1 := hcard
  have h2_le : ∑ d ∈ Finset.univ.erase a,
      (if finProdFinEquiv (a, d) ∈ S.1 then (1 : ℤ) else 0) ≤ (n : ℤ) - 1 := by
    calc
      ∑ d ∈ Finset.univ.erase a, (if finProdFinEquiv (a, d) ∈ S.1 then (1 : ℤ) else 0)
        ≤ ∑ _d ∈ Finset.univ.erase a, (1 : ℤ) :=
          Finset.sum_le_sum fun d _ => by split_ifs <;> norm_num
      _ = ((Finset.univ.erase a : Finset (Fin n)).card : ℤ) := by simp
      _ = (n : ℤ) - 1 := hcard
  rw [abs_le]
  constructor <;> linarith

/-- Integer matrix representing the Casimir operator `Ω = ∑_{i, j} L_{E_{ij}} ∘ L_{E_{ji}}`. -/
noncomputable def OmegaMat (n k : ℕ) : Matrix (BIdx n k) (BIdx n k) ℤ :=
  ∑ i : Fin n, ∑ j : Fin n, LMat n k i j * LMat n k j i

lemma coord_casimir {n k : ℕ} (ω : CECochain n k) :
    coord (casimir n k ω) = (OmegaMat n k).mulVec (coord ω) := by
  simp only [casimir, OmegaMat, LinearMap.sum_apply, LinearMap.comp_apply, map_sum,
    Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [coord_lieDeriv_matE, coord_lieDeriv_matE, Matrix.mulVec_mulVec]

lemma mat_eq_of_coord {n k : ℕ} {A B : Matrix (BIdx n k) (BIdx n k) ℤ}
    {F G : CECochain n k →ₗ[ℤ] CECochain n k}
    (hA : ∀ ω, coord (F ω) = A.mulVec (coord ω))
    (hB : ∀ ω, coord (G ω) = B.mulVec (coord ω))
    (hFG : ∀ ω, F ω = G ω) : A = B := by
  ext S T
  have h0 : A.mulVec (Pi.single T (1 : ℤ)) = B.mulVec (Pi.single T (1 : ℤ)) := by
    have h1 := congrArg coord (hFG (fromCoord (Pi.single T (1 : ℤ))))
    rw [hA, hB, coord_fromCoord] at h1
    exact h1
  have h := congrArg (fun f : BIdx n k → ℤ => f S) h0
  simpa [Matrix.mulVec_single_one] using h

lemma OmegaMat_comm_LMat (n k : ℕ) (a b : Fin n) :
    OmegaMat n k * LMat n k a b = LMat n k a b * OmegaMat n k := by
  refine mat_eq_of_coord
    (F := (casimir n k).comp (lieDeriv (matE a b)))
    (G := (lieDeriv (matE a b)).comp (casimir n k))
    (fun ω => by simp only [LinearMap.comp_apply, coord_casimir, coord_lieDeriv_matE,
      Matrix.mulVec_mulVec])
    (fun ω => by simp only [LinearMap.comp_apply, coord_casimir, coord_lieDeriv_matE,
      Matrix.mulVec_mulVec])
    (fun ω => by
      have h := congrArg (fun H : CECochain n k →ₗ[ℤ] CECochain n k => H ω)
        (casimir_comm_lieDeriv_matE n k a b)
      exact h)

lemma LMat_diag_comm_LMat (n k : ℕ) (r i j : Fin n) :
    LMat n k r r * LMat n k i j - LMat n k i j * LMat n k r r =
      ((if r = i then (1 : ℤ) else 0) - (if r = j then (1 : ℤ) else 0)) • LMat n k i j := by
  refine mat_eq_of_coord
    (F := (lieDeriv (matE r r)).comp (lieDeriv (matE i j)) -
          (lieDeriv (matE i j)).comp (lieDeriv (matE r r)))
    (G := ((if r = i then (1 : ℤ) else 0) - (if r = j then (1 : ℤ) else 0)) •
          lieDeriv (matE i j))
    (fun ω => by
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, Matrix.sub_mulVec,
        coord_lieDeriv_matE, Matrix.mulVec_mulVec])
    (fun ω => by
      simp only [LinearMap.smul_apply, map_smul, Matrix.smul_mulVec, coord_lieDeriv_matE])
    (fun ω => by
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply]
      rw [lieDeriv_bracket, lieBr_matE]
      have hbr :
          (if r = i then matE r j else 0) - (if j = r then matE i r else 0) =
            ((if r = i then (1 : ℤ) else 0) - (if r = j then (1 : ℤ) else 0)) • matE i j := by
        by_cases h1 : r = i <;> by_cases h2 : r = j
        · subst h1; subst h2; simp
        · subst h1; have h2' : j ≠ r := Ne.symm h2; simp [h2, h2']
        · subst h2; simp [h1]
        · have h2' : j ≠ r := Ne.symm h2; simp [h1, h2, h2']
      rw [hbr, lieDeriv_smul_left])

lemma OmegaMat_hw_decomp (n k : ℕ) :
    OmegaMat n k =
      (∑ i : Fin n, LMat n k i i * LMat n k i i) +
      (∑ i : Fin n, ∑ j : Fin n, if i < j then LMat n k i i - LMat n k j j else 0) +
      (2 : ℤ) • (∑ i : Fin n, ∑ j : Fin n, if i < j then LMat n k j i * LMat n k i j else 0) := by
  ext S T
  let ω : CECochain n k := fromCoord (Pi.single T (1 : ℤ))
  have hcoord : coord ω = Pi.single T (1 : ℤ) := coord_fromCoord _
  have h := congrArg coord (casimir_hw_decomp n k ω)
  have h_eq :
      (OmegaMat n k).mulVec (Pi.single T (1 : ℤ)) =
        ((∑ i : Fin n, LMat n k i i * LMat n k i i) +
         (∑ i : Fin n, ∑ j : Fin n, if i < j then LMat n k i i - LMat n k j j else 0) +
         (2 : ℤ) • (∑ i : Fin n, ∑ j : Fin n,
           if i < j then LMat n k j i * LMat n k i j else 0)).mulVec (Pi.single T (1 : ℤ)) := by
    rw [← hcoord, ← coord_casimir ω, h]
    simp only [map_add, map_sum, map_smul, Matrix.add_mulVec, Matrix.sum_mulVec,
      Matrix.smul_mulVec]
    have h1 :
        ∑ i : Fin n, coord (lieDeriv (matE i i) (lieDeriv (matE i i) ω)) =
          ∑ i : Fin n, (LMat n k i i * LMat n k i i).mulVec (coord ω) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [coord_lieDeriv_matE, coord_lieDeriv_matE, Matrix.mulVec_mulVec]
    have h2 :
        (∑ i : Fin n, ∑ j : Fin n,
          coord (if i < j then lieDeriv (matE i i) ω - lieDeriv (matE j j) ω else 0)) =
        (∑ i : Fin n, ∑ j : Fin n,
          (if i < j then LMat n k i i - LMat n k j j else 0).mulVec (coord ω)) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · rw [map_sub, coord_lieDeriv_matE, coord_lieDeriv_matE, Matrix.sub_mulVec]
      · simp
    have h3 :
        (∑ i : Fin n, ∑ j : Fin n,
          coord (if i < j then lieDeriv (matE j i) (lieDeriv (matE i j) ω) else 0)) =
        (∑ i : Fin n, ∑ j : Fin n,
          (if i < j then LMat n k j i * LMat n k i j else 0).mulVec (coord ω)) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · rw [coord_lieDeriv_matE, coord_lieDeriv_matE, Matrix.mulVec_mulVec]
      · simp
    rw [h1, h2, h3]
  have hS := congrArg (fun f : BIdx n k → ℤ => f S) h_eq
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hS
  exact hS

lemma coord_aeval_casimir {n k : ℕ} (p : Polynomial ℤ) (ω : CECochain n k) :
    coord (Polynomial.aeval (casimir n k) p ω) =
      (Polynomial.aeval (OmegaMat n k) p).mulVec (coord ω) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [map_add, LinearMap.add_apply, Matrix.add_mulVec, hp, hq]
  | monomial m a =>
      simp only [Polynomial.aeval_monomial]
      have hpow : ∀ r : ℕ, ∀ η : CECochain n k,
          coord (((casimir n k) ^ r) η) = ((OmegaMat n k) ^ r).mulVec (coord η) := by
        intro r
        induction r with
        | zero =>
            intro η; simp
        | succ r ih =>
            intro η
            rw [pow_succ, pow_succ, Module.End.mul_apply, ← Matrix.mulVec_mulVec, ih, coord_casimir]
      change coord ((a • (casimir n k ^ m)) ω) =
        (algebraMap ℤ (Matrix (BIdx n k) (BIdx n k) ℤ) a * OmegaMat n k ^ m).mulVec (coord ω)
      rw [LinearMap.smul_apply, map_smul, hpow, ← Matrix.smul_mulVec,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

/-! ### Section 5: Real Spectral Theorem, Highest-Weight Eigenvalue Bound, and Annihilation -/

/-- Ring homomorphism casting integer matrices to real matrices. -/
def matToR {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℤ →+* Matrix ι ι ℝ :=
  (Int.castRingHom ℝ).mapMatrix

noncomputable def LMatR (n k : ℕ) (a b : Fin n) : Matrix (BIdx n k) (BIdx n k) ℝ :=
  matToR (LMat n k a b)

noncomputable def OmegaMatR (n k : ℕ) : Matrix (BIdx n k) (BIdx n k) ℝ :=
  matToR (OmegaMat n k)

lemma matToR_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) (S T : ι) :
    matToR A S T = (A S T : ℝ) := rfl

lemma matToR_transpose {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) :
    (matToR A)ᵀ = matToR Aᵀ := by
  ext S T; rfl

lemma matToR_injective {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Function.Injective (matToR (ι := ι)) := by
  intro A B h
  ext S T
  exact Int.cast_injective (congrArg (fun M : Matrix ι ι ℝ => M S T) h)

lemma matToR_aeval {n k : ℕ} (p : Polynomial ℤ) :
    matToR (Polynomial.aeval (OmegaMat n k) p) = Polynomial.aeval (OmegaMatR n k) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [map_add, hp, hq]
  | monomial m a =>
      simp only [Polynomial.aeval_monomial, map_mul, map_pow, OmegaMatR]
      congr 1
      ext S T
      change (algebraMap ℤ (Matrix (BIdx n k) (BIdx n k) ℤ) a S T : ℝ) =
        algebraMap ℤ (Matrix (BIdx n k) (BIdx n k) ℝ) a S T
      simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply, zsmul_eq_mul]
      split_ifs <;> simp

lemma LMatR_transpose (n k : ℕ) (a b : Fin n) :
    (LMatR n k a b)ᵀ = LMatR n k b a := by
  rw [LMatR, LMatR, matToR_transpose, LMat_transpose]

lemma OmegaMatR_eq_sum_transpose_mul (n k : ℕ) :
    OmegaMatR n k = ∑ i : Fin n, ∑ j : Fin n, (LMatR n k j i)ᵀ * LMatR n k j i := by
  simp only [OmegaMatR, OmegaMat, map_sum, map_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [LMatR_transpose]; rfl

lemma OmegaMatR_isHermitian (n k : ℕ) : (OmegaMatR n k).IsHermitian := by
  rw [Matrix.IsHermitian, OmegaMatR_eq_sum_transpose_mul]
  ext S T
  simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun U _ => mul_comm _ _

lemma dotProduct_OmegaMatR (n k : ℕ) (u : BIdx n k → ℝ) :
    dotProduct u ((OmegaMatR n k).mulVec u) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ S : BIdx n k, ((LMatR n k j i).mulVec u S) ^ 2 := by
  rw [OmegaMatR_eq_sum_transpose_mul]
  simp only [Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [dotProduct, sq]

lemma eigen_nonneg_and_zero_kernel {n k : ℕ} {u : BIdx n k → ℝ} {c : ℝ}
    (hu : u ≠ 0) (heig : (OmegaMatR n k).mulVec u = c • u) :
    0 ≤ c ∧ (c = 0 → ∀ i j : Fin n, (LMatR n k j i).mulVec u = 0) := by
  have hnorm_pos : 0 < dotProduct u u := by
    have hne : ∃ S : BIdx n k, u S ≠ 0 := by
      by_contra h; push Not at h; exact hu (funext h)
    obtain ⟨S₀, hS₀⟩ := hne
    have hnn : ∀ S : BIdx n k, 0 ≤ u S * u S := fun S => mul_self_nonneg (u S)
    have hpos : 0 < u S₀ * u S₀ := mul_self_pos.mpr hS₀
    exact Finset.sum_pos' (fun S _ => hnn S) ⟨S₀, Finset.mem_univ S₀, hpos⟩
  have hquad :
      c * dotProduct u u =
        ∑ i : Fin n, ∑ j : Fin n, ∑ S : BIdx n k, ((LMatR n k j i).mulVec u S) ^ 2 := by
    rw [← dotProduct_OmegaMatR, heig, dotProduct_smul, smul_eq_mul]
  have hsum_nn :
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ S : BIdx n k, ((LMatR n k j i).mulVec u S) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨by nlinarith, fun hc i j => ?_⟩
  rw [hc, zero_mul] at hquad
  have h0 :
      ∑ i' : Fin n, ∑ j' : Fin n, ∑ S : BIdx n k, ((LMatR n k j' i').mulVec u S) ^ 2 = 0 :=
    hquad.symm
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp h0
      i (Finset.mem_univ i)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp h1 j (Finset.mem_univ j)
  funext S
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h2 S (Finset.mem_univ S)
  exact sq_eq_zero_iff.mp h3

lemma OmegaMatR_entry_eq_zero_of_weight_ne {n k : ℕ} {S T : BIdx n k}
    (hne : weight n k S ≠ weight n k T) :
    OmegaMatR n k S T = 0 := by
  have hr : ∃ r : Fin n, weight n k S r ≠ weight n k T r := by
    by_contra h; push Not at h; exact hne (funext h)
  obtain ⟨r, hwr⟩ := hr
  have hcomm := congrArg (fun M : Matrix (BIdx n k) (BIdx n k) ℤ => M S T)
    (OmegaMat_comm_LMat n k r r)
  simp only [LMat_diag, Matrix.mul_diagonal, Matrix.diagonal_mul] at hcomm
  have hZ : OmegaMat n k S T = 0 := by
    have hmul : OmegaMat n k S T * (weight n k T r - weight n k S r) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr (Ne.symm hwr))
  simp [OmegaMatR, matToR_apply, hZ]

/-- Weight-space projection of a real coordinate vector onto weight `μ`. -/
def wtProj (n k : ℕ) (μ : Fin n → ℤ) (v : BIdx n k → ℝ) : BIdx n k → ℝ :=
  fun S => if weight n k S = μ then v S else 0

lemma OmegaMatR_mulVec_wtProj {n k : ℕ} {v : BIdx n k → ℝ} {c : ℝ}
    (heig : (OmegaMatR n k).mulVec v = c • v) (μ : Fin n → ℤ) :
    (OmegaMatR n k).mulVec (wtProj n k μ v) = c • wtProj n k μ v := by
  funext S
  simp only [Matrix.mulVec, dotProduct, wtProj, Pi.smul_apply, smul_eq_mul]
  by_cases hS : weight n k S = μ
  · rw [if_pos hS]
    have hsum :
        ∑ T : BIdx n k, OmegaMatR n k S T * (if weight n k T = μ then v T else 0) =
          ∑ T : BIdx n k, OmegaMatR n k S T * v T := by
      refine Finset.sum_congr rfl fun T _ => ?_
      by_cases hT : weight n k T = μ
      · simp [hT]
      · rw [if_neg hT, mul_zero, OmegaMatR_entry_eq_zero_of_weight_ne (hS.symm ▸ Ne.symm hT),
          zero_mul]
    rw [hsum]
    have h := congrArg (fun f : BIdx n k → ℝ => f S) heig
    simpa [Matrix.mulVec, dotProduct] using h
  · rw [if_neg hS, mul_zero]
    refine Finset.sum_eq_zero fun T _ => ?_
    by_cases hT : weight n k T = μ
    · rw [OmegaMatR_entry_eq_zero_of_weight_ne (by rw [hT]; exact hS), zero_mul]
    · simp [hT]

/-- Linear functional `2ρ · μ = ∑ r, (n - 1 - 2r) * μ r` ordering weights. -/
def rhoDot {n : ℕ} (μ : Fin n → ℤ) : ℤ :=
  ∑ r : Fin n, ((n : ℤ) - 1 - 2 * (r.val : ℤ)) * μ r

lemma sum_lt_sub_eq_rhoDot {n : ℕ} (μ : Fin n → ℤ) :
    (∑ i : Fin n, ∑ j : Fin n, if i < j then μ i - μ j else 0) = rhoDot μ := by
  have hsplit :
      (∑ i : Fin n, ∑ j : Fin n, if i < j then μ i - μ j else 0) =
        (∑ i : Fin n, ∑ j : Fin n, if i < j then μ i else 0) -
        (∑ i : Fin n, ∑ j : Fin n, if i < j then μ j else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [hsplit, Finset.sum_comm (f := fun i j => if i < j then μ j else 0)]
  rw [← Finset.sum_sub_distrib]
  simp only [rhoDot]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hgt :
      (∑ j : Fin n, if r < j then μ r else 0) = ((n : ℤ) - 1 - (r.val : ℤ)) * μ r := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : (Finset.univ.filter (fun j : Fin n => r < j)).card = n - 1 - r.val := by
      have hbij :
          (Finset.univ.filter (fun j : Fin n => r < j)).card =
            (Finset.Ioo r.val n).card := by
        refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
        · intro j hj
          exact Finset.mem_Ioo.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro m hm
          have hm' := Finset.mem_Ioo.mp hm
          exact ⟨⟨m, hm'.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'.1⟩, rfl⟩
      rw [hbij, Nat.card_Ioo]
      omega
    rw [hcard]
    have hrlt : r.val + 1 ≤ n := r.isLt
    omega
  have hlt :
      (∑ i : Fin n, if i < r then μ r else 0) = (r.val : ℤ) * μ r := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : (Finset.univ.filter (fun i : Fin n => i < r)).card = r.val := by
      have hbij :
          (Finset.univ.filter (fun i : Fin n => i < r)).card =
            (Finset.range r.val).card := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro m hm
          have hm' := Finset.mem_range.mp hm
          exact ⟨⟨m, lt_trans hm' r.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
      rw [hbij, Finset.card_range]
    rw [hcard]
  rw [hgt, hlt]
  ring

lemma LMatR_shifts_weight {n k : ℕ} (i j : Fin n) {w : BIdx n k → ℝ} {μ : Fin n → ℤ}
    (hw : ∀ T : BIdx n k, w T ≠ 0 → weight n k T = μ) (S : BIdx n k)
    (hS : (LMatR n k i j).mulVec w S ≠ 0) :
    weight n k S =
      fun r : Fin n => μ r + (if r = i then (1 : ℤ) else 0) - (if r = j then (1 : ℤ) else 0) := by
  have hex : ∃ T : BIdx n k, LMatR n k i j S T ≠ 0 ∧ w T ≠ 0 := by
    by_contra h
    push Not at h
    apply hS
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun T _ => ?_
    by_cases h1 : LMatR n k i j S T = 0
    · simp [h1]
    · simp [h T h1]
  obtain ⟨T, hLT, hwT⟩ := hex
  have hLTZ : LMat n k i j S T ≠ 0 := by
    intro h0; apply hLT; simp [LMatR, matToR_apply, h0]
  have hwtT : weight n k T = μ := hw T hwT
  funext r
  have hcomm := congrArg (fun M : Matrix (BIdx n k) (BIdx n k) ℤ => M S T)
    (LMat_diag_comm_LMat n k r i j)
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, LMat_diag,
    Matrix.diagonal_mul, Matrix.mul_diagonal] at hcomm
  have hmul :
      (weight n k S r -
        (weight n k T r + (if r = i then (1 : ℤ) else 0) - (if r = j then (1 : ℤ) else 0))) *
        LMat n k i j S T = 0 := by
    linarith
  have heq := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hLTZ)
  rw [heq, hwtT]

lemma pos_eigenvalue_mem_even_Icc {n k : ℕ} {u : BIdx n k → ℝ} {c : ℝ}
    (hu : u ≠ 0) (heig : (OmegaMatR n k).mulVec u = c • u) (hc : 0 < c) :
    ∃ m ∈ Finset.Icc (1 : ℕ) (n * (n - 1) ^ 2), c = ((2 * (m : ℤ) : ℤ) : ℝ) := by
  classical
  let allWts : Finset (Fin n → ℤ) := Finset.univ.image (weight n k)
  let activeWts : Finset (Fin n → ℤ) :=
    allWts.filter (fun μ => ∃ w : BIdx n k → ℝ,
      w ≠ 0 ∧ (OmegaMatR n k).mulVec w = c • w ∧ ∀ S, w S ≠ 0 → weight n k S = μ)
  have hne_active : activeWts.Nonempty := by
    have hex : ∃ S₀ : BIdx n k, u S₀ ≠ 0 := by
      by_contra h; push Not at h; exact hu (funext h)
    obtain ⟨S₀, hS₀⟩ := hex
    refine ⟨weight n k S₀,
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ S₀), ?_⟩⟩
    refine ⟨wtProj n k (weight n k S₀) u, ?_, OmegaMatR_mulVec_wtProj heig _, ?_⟩
    · intro h0
      have := congrArg (fun f : BIdx n k → ℝ => f S₀) h0
      simp [wtProj] at this
      exact hS₀ this
    · intro S hS
      by_contra hne
      apply hS
      simp [wtProj, hne]
  obtain ⟨μ, hμ_mem, hμ_max⟩ := Finset.exists_max_image activeWts rhoDot hne_active
  have hμ_all : μ ∈ allWts := (Finset.mem_filter.mp hμ_mem).1
  obtain ⟨S₁, _, hS₁⟩ := Finset.mem_image.mp hμ_all
  obtain ⟨w, hw_ne, hw_eig, hw_wt⟩ := (Finset.mem_filter.mp hμ_mem).2
  have hraise : ∀ i j : Fin n, i < j → (LMatR n k i j).mulVec w = 0 := by
    intro i j hij
    by_contra hne
    let w' : BIdx n k → ℝ := (LMatR n k i j).mulVec w
    let μ' : Fin n → ℤ :=
      fun r => μ r + (if r = i then (1 : ℤ) else 0) - (if r = j then (1 : ℤ) else 0)
    have hw'_wt : ∀ S, w' S ≠ 0 → weight n k S = μ' :=
      LMatR_shifts_weight i j hw_wt
    have hw'_eig : (OmegaMatR n k).mulVec w' = c • w' := by
      have hcommR : OmegaMatR n k * LMatR n k i j = LMatR n k i j * OmegaMatR n k := by
        simp only [OmegaMatR, LMatR, ← map_mul, OmegaMat_comm_LMat]
      calc
        (OmegaMatR n k).mulVec w'
          = (OmegaMatR n k * LMatR n k i j).mulVec w := by rw [Matrix.mulVec_mulVec]
        _ = (LMatR n k i j * OmegaMatR n k).mulVec w := by rw [hcommR]
        _ = (LMatR n k i j).mulVec ((OmegaMatR n k).mulVec w) := by rw [← Matrix.mulVec_mulVec]
        _ = (LMatR n k i j).mulVec (c • w) := by rw [hw_eig]
        _ = c • w' := by rw [Matrix.mulVec_smul]
    have hμ'_mem : μ' ∈ activeWts := by
      have hex : ∃ S' : BIdx n k, w' S' ≠ 0 := by
        by_contra h; push Not at h; exact hne (funext h)
      obtain ⟨S', hS'⟩ := hex
      refine Finset.mem_filter.mpr ⟨?_, ⟨w', hne, hw'_eig, hw'_wt⟩⟩
      exact Finset.mem_image.mpr ⟨S', Finset.mem_univ _, hw'_wt S' hS'⟩
    have hle : rhoDot μ' ≤ rhoDot μ := hμ_max μ' hμ'_mem
    have hdiff : rhoDot μ' - rhoDot μ = 2 * ((j.val : ℤ) - (i.val : ℤ)) := by
      simp only [rhoDot, μ', ← Finset.sum_sub_distrib]
      have hij_ne : i ≠ j := ne_of_lt hij
      have hterm : ∀ r : Fin n,
          ((n : ℤ) - 1 - 2 * (r.val : ℤ)) *
              (μ r + (if r = i then (1 : ℤ) else 0) - (if r = j then (1 : ℤ) else 0)) -
          ((n : ℤ) - 1 - 2 * (r.val : ℤ)) * μ r =
            (if r = i then (n : ℤ) - 1 - 2 * (r.val : ℤ) else 0) -
            (if r = j then (n : ℤ) - 1 - 2 * (r.val : ℤ) else 0) := by
        intro r
        by_cases hri : r = i
        · subst hri; simp [hij_ne]; ring
        · by_cases hrj : r = j
          · subst hrj; simp [hij_ne.symm]; ring
          · simp [hri, hrj]
      simp_rw [hterm, Finset.sum_sub_distrib]
      simp
      ring
    have hij_val : (i.val : ℤ) < (j.val : ℤ) := Int.ofNat_lt.mpr hij
    linarith
  have hdiag : ∀ r : Fin n, (LMatR n k r r).mulVec w = (μ r : ℝ) • w := by
    intro r
    funext S
    simp only [LMatR, LMat_diag, Matrix.mulVec, dotProduct, matToR_apply, Matrix.diagonal_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single S]
    · simp only [↓reduceIte]
      by_cases h0 : w S = 0
      · simp [h0]
      · rw [hw_wt S h0]
    · intro T _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  let K : ℤ := (∑ i : Fin n, (μ i) ^ 2) + (∑ i : Fin n, ∑ j : Fin n, if i < j then μ i - μ j else 0)
  have hOmegaR_hw :
      OmegaMatR n k =
        (∑ i : Fin n, LMatR n k i i * LMatR n k i i) +
        (∑ i : Fin n, ∑ j : Fin n, if i < j then LMatR n k i i - LMatR n k j j else 0) +
        (2 : ℝ) •
          (∑ i : Fin n, ∑ j : Fin n, if i < j then LMatR n k j i * LMatR n k i j else 0) := by
    have h0 := congrArg (matToR (ι := BIdx n k)) (OmegaMat_hw_decomp n k)
    simp only [OmegaMatR, LMatR, map_add, map_sum, map_mul, map_zsmul] at h0 ⊢
    rw [h0]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp [map_sub]
    · rw [show (2 : ℤ) • (∑ i : Fin n, ∑ j : Fin n,
          matToR (if i < j then LMat n k j i * LMat n k i j else 0)) =
          (2 : ℝ) • (∑ i : Fin n, ∑ j : Fin n,
            matToR (if i < j then LMat n k j i * LMat n k i j else 0)) by
          rw [two_smul, two_smul]]
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp [map_mul]
  have hcw : c • w = (K : ℝ) • w := by
    rw [← hw_eig, hOmegaR_hw]
    simp only [Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec]
    have h1 :
        ∑ i : Fin n, (LMatR n k i i * LMatR n k i i).mulVec w =
          ((∑ i : Fin n, (μ i) ^ 2 : ℤ) : ℝ) • w := by
      simp only [Int.cast_sum, Int.cast_pow, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Matrix.mulVec_mulVec, hdiag i, Matrix.mulVec_smul, hdiag i, smul_smul, sq]
    have h2 :
        (∑ i : Fin n, ∑ j : Fin n,
          (if i < j then LMatR n k i i - LMatR n k j j else 0).mulVec w) =
        ((∑ i : Fin n, ∑ j : Fin n, if i < j then μ i - μ j else 0 : ℤ) : ℝ) • w := by
      simp only [Int.cast_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hij
      · simp [Matrix.sub_mulVec, hdiag, sub_smul]
      · simp
    have h3 :
        (∑ i : Fin n, ∑ j : Fin n,
          (if i < j then LMatR n k j i * LMatR n k i j else 0).mulVec w) = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hij
      · rw [← Matrix.mulVec_mulVec, hraise i j hij, Matrix.mulVec_zero]
      · simp
    rw [h1, h2, h3, smul_zero, add_zero, ← add_smul]
    simp [K]
  have hc_eq : c = (K : ℝ) := by
    have hex : ∃ S₂ : BIdx n k, w S₂ ≠ 0 := by
      by_contra h; push Not at h; exact hw_ne (funext h)
    obtain ⟨S₂, hS₂⟩ := hex
    have h := congrArg (fun f : BIdx n k → ℝ => f S₂) hcw
    simp only [Pi.smul_apply, smul_eq_mul] at h
    exact mul_right_cancel₀ hS₂ h
  have hK_pos : 0 < K := by
    rw [hc_eq] at hc
    exact Int.cast_pos.mp hc
  have hK_rho : K = (∑ r : Fin n, (μ r) ^ 2) + rhoDot μ := by
    simp only [K, sum_lt_sub_eq_rhoDot]
  have hsum_zero : ∑ r : Fin n, μ r = 0 := hS₁ ▸ sum_weight_eq_zero n k S₁
  have hK_even : 2 ∣ K := by
    rw [hK_rho]
    have hrew :
        (∑ r : Fin n, (μ r) ^ 2) + rhoDot μ =
          (∑ r : Fin n, ((μ r) ^ 2 - μ r)) +
          (n : ℤ) * (∑ r : Fin n, μ r) -
          2 * (∑ r : Fin n, (r.val : ℤ) * μ r) := by
      simp only [rhoDot, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    rw [hrew, hsum_zero, mul_zero, add_zero]
    refine dvd_sub ?_ (dvd_mul_right 2 _)
    refine Finset.dvd_sum fun r _ => ?_
    rcases Int.even_or_odd (μ r) with ⟨t, ht⟩ | ⟨t, ht⟩
    · refine ⟨2 * t ^ 2 - t, ?_⟩; rw [ht]; ring
    · refine ⟨2 * t ^ 2 + t, ?_⟩; rw [ht]; ring
  have hK_le : K ≤ 2 * (n : ℤ) * ((n - 1 : ℕ) : ℤ) ^ 2 := by
    rw [hK_rho]
    cases n with
    | zero =>
        simp [rhoDot] at hK_rho
        omega
    | succ n' =>
        simp only [rhoDot, ← Finset.sum_add_distrib]
        have hterm_le : ∀ r : Fin (n' + 1),
            (μ r) ^ 2 + (((n' + 1 : ℕ) : ℤ) - 1 - 2 * (r.val : ℤ)) * μ r ≤
              2 * ((n' : ℤ) ^ 2) := by
          intro r
          have habs : |μ r| ≤ (n' : ℤ) := by
            have := abs_weight_le (n' + 1) k S₁ r
            rw [hS₁] at this
            simpa using this
          have h1 : (μ r) ^ 2 ≤ (n' : ℤ) ^ 2 := by
            have hle := mul_self_le_mul_self (abs_nonneg (μ r)) habs
            simpa [sq, abs_mul_abs_self] using hle
          have hcoef : |((n' + 1 : ℕ) : ℤ) - 1 - 2 * (r.val : ℤ)| ≤ (n' : ℤ) := by
            rw [abs_le]
            have hr : (r.val : ℤ) ≤ (n' : ℤ) := Int.ofNat_le.mpr (Nat.le_of_lt_succ r.isLt)
            have hr0 : (0 : ℤ) ≤ (r.val : ℤ) := Int.natCast_nonneg _
            push_cast
            constructor <;> linarith
          have h2 : (((n' + 1 : ℕ) : ℤ) - 1 - 2 * (r.val : ℤ)) * μ r ≤ (n' : ℤ) ^ 2 := by
            calc
              (((n' + 1 : ℕ) : ℤ) - 1 - 2 * (r.val : ℤ)) * μ r
                ≤ |(((n' + 1 : ℕ) : ℤ) - 1 - 2 * (r.val : ℤ)) * μ r| := le_abs_self _
              _ = |((n' + 1 : ℕ) : ℤ) - 1 - 2 * (r.val : ℤ)| * |μ r| := abs_mul _ _
              _ ≤ (n' : ℤ) * (n' : ℤ) :=
                  mul_le_mul hcoef habs (abs_nonneg _) (Int.natCast_nonneg _)
              _ = (n' : ℤ) ^ 2 := (sq _).symm
          linarith
        calc
          ∑ r : Fin (n' + 1),
              ((μ r) ^ 2 + (((n' + 1 : ℕ) : ℤ) - 1 - 2 * (r.val : ℤ)) * μ r)
            ≤ ∑ _r : Fin (n' + 1), (2 * ((n' : ℤ) ^ 2)) :=
              Finset.sum_le_sum fun r _ => hterm_le r
          _ = ((n' + 1 : ℕ) : ℤ) * (2 * ((n' : ℤ) ^ 2)) := by simp
          _ = 2 * ((n' + 1 : ℕ) : ℤ) * (((n' + 1 - 1 : ℕ) : ℤ) ^ 2) := by simp; ring
  obtain ⟨mZ, hmZ⟩ := hK_even
  have hmZ_pos : 0 < mZ := by linarith
  have hmZ_le : mZ ≤ (n : ℤ) * ((n - 1 : ℕ) : ℤ) ^ 2 := by linarith
  refine ⟨mZ.toNat, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
  · omega
  · have : (mZ.toNat : ℤ) = mZ := Int.toNat_of_nonneg (le_of_lt hmZ_pos)
    have hnat : (mZ.toNat : ℤ) ≤ ((n * (n - 1) ^ 2 : ℕ) : ℤ) := by
      push_cast; linarith
    exact Int.ofNat_le.mp hnat
  · have : (mZ.toNat : ℤ) = mZ := Int.toNat_of_nonneg (le_of_lt hmZ_pos)
    rw [hc_eq, hmZ, this]

/-- The explicit integer annihilating polynomial `∏_{m=1}^{n(n-1)^2} (2m - X)`. -/
noncomputable def annPoly (n : ℕ) : Polynomial ℤ :=
  ∏ m ∈ Finset.Icc (1 : ℕ) (n * (n - 1) ^ 2), (Polynomial.C (2 * (m : ℤ)) - Polynomial.X)

lemma aeval_mulVec_eigen {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (u : ι → ℝ) (c : ℝ) (heig : A.mulVec u = c • u) (p : Polynomial ℤ) :
    (Polynomial.aeval A p).mulVec u = (Polynomial.aeval c p) • u := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [map_add, Matrix.add_mulVec, add_smul, hp, hq]
  | monomial m a =>
      simp only [Polynomial.aeval_monomial]
      have hpow : ∀ r : ℕ, (A ^ r).mulVec u = (c ^ r) • u := by
        intro r
        induction r with
        | zero => simp
        | succ r ih =>
            rw [pow_succ, pow_succ, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, ih,
              smul_smul, mul_comm]
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.smul_mulVec, hpow]
      funext S
      simp [zsmul_eq_mul, mul_assoc]

lemma LMatR_mul_aeval_annPoly_eq_zero (n k : ℕ) (a b : Fin n) :
    LMatR n k a b * Polynomial.aeval (OmegaMatR n k) (annPoly n) = 0 := by
  have hHerm : (OmegaMatR n k).IsHermitian := OmegaMatR_isHermitian n k
  let eB := hHerm.eigenvectorBasis
  have hbasis : ∀ j : BIdx n k,
      (LMatR n k a b * Polynomial.aeval (OmegaMatR n k) (annPoly n)).mulVec (eB j).ofLp = 0 := by
    intro j
    let u : BIdx n k → ℝ := (eB j).ofLp
    let c : ℝ := hHerm.eigenvalues j
    have heig : (OmegaMatR n k).mulVec u = c • u := hHerm.mulVec_eigenvectorBasis j
    have hu_ne : u ≠ 0 := by
      intro h0
      have hnorm : ‖eB j‖ = 1 := eB.orthonormal.1 j
      have he0 : eB j = 0 := by
        apply WithLp.ofLp_injective 2
        exact h0
      rw [he0, norm_zero] at hnorm
      norm_num at hnorm
    have ⟨hc_nn, hc_zero⟩ := eigen_nonneg_and_zero_kernel hu_ne heig
    rw [← Matrix.mulVec_mulVec, aeval_mulVec_eigen (OmegaMatR n k) u c heig (annPoly n),
      Matrix.mulVec_smul]
    by_cases hc0 : c = 0
    · rw [hc_zero hc0 b a, smul_zero]
    · have hc_pos : 0 < c := lt_of_le_of_ne hc_nn (Ne.symm hc0)
      obtain ⟨m, hm_mem, hm_eq⟩ := pos_eigenvalue_mem_even_Icc hu_ne heig hc_pos
      have hP0 : Polynomial.aeval c (annPoly n) = 0 := by
        simp only [annPoly, map_prod, map_sub, Polynomial.aeval_C, Polynomial.aeval_X]
        refine Finset.prod_eq_zero hm_mem ?_
        simp [hm_eq]
      rw [hP0, zero_smul]
  have hall : ∀ v : BIdx n k → ℝ,
      (LMatR n k a b * Polynomial.aeval (OmegaMatR n k) (annPoly n)).mulVec v = 0 := by
    intro v
    have hrep := congrArg WithLp.ofLp (eB.sum_repr' (WithLp.toLp 2 v))
    have hv : v = ∑ j : BIdx n k, inner ℝ (eB j) (WithLp.toLp 2 v) • (eB j).ofLp := by
      simpa [WithLp.ofLp_sum, WithLp.ofLp_smul] using hrep.symm
    rw [hv, Matrix.mulVec_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Matrix.mulVec_smul, hbasis j, smul_zero]
  ext S T
  have h := congrArg (fun f : BIdx n k → ℝ => f S) (hall (Pi.single T (1 : ℝ)))
  simpa [Matrix.mulVec_single_one] using h

lemma lieDeriv_aeval_annPoly_eq_zero (n k : ℕ) (X : GlZ n) (ω : CECochain n k) :
    lieDeriv X (Polynomial.aeval (casimir n k) (annPoly n) ω) = 0 := by
  have hmatE : ∀ a b : Fin n,
      lieDeriv (matE a b) (Polynomial.aeval (casimir n k) (annPoly n) ω) = 0 := by
    intro a b
    have hZ : LMat n k a b * Polynomial.aeval (OmegaMat n k) (annPoly n) = 0 := by
      apply matToR_injective
      rw [map_mul, map_zero, matToR_aeval]
      exact LMatR_mul_aeval_annPoly_eq_zero n k a b
    apply coord_injective
    rw [coord_lieDeriv_matE, coord_aeval_casimir, Matrix.mulVec_mulVec, hZ, Matrix.zero_mulVec,
      map_zero]
  rw [glZ_eq_sum_matEFlat X]
  have hsum : ∀ (s : Finset (Fin (n * n))) (c : Fin (n * n) → ℤ) (η : CECochain n k),
      (∀ p ∈ s, lieDeriv (matEFlat p) η = 0) →
      lieDeriv (∑ p ∈ s, c p • matEFlat p) η = 0 := by
    intro s c η hη
    induction s using Finset.cons_induction with
    | empty =>
        simp [lieDeriv_zero_left]
    | cons p s hps ih =>
        rw [Finset.sum_cons, lieDeriv_add_left, lieDeriv_smul_left,
          hη p (Finset.mem_cons_self p s), smul_zero, zero_add]
        exact ih fun q hq => hη q (Finset.mem_cons_of_mem hq)
  exact hsum Finset.univ _ _ fun p _ => hmatE _ _

/-! ### Section 6: Constant Term of `annPoly` and Torsion Annihilation Theorem -/

lemma prod_two_mul_Icc (N : ℕ) :
    (∏ m ∈ Finset.Icc 1 N, (2 * (m : ℤ))) = (2 : ℤ) ^ N * (N.factorial : ℤ) := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hins : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : N + 1 ∉ Finset.Icc 1 N := by simp
      rw [hins, Finset.prod_insert hnot, ih, Nat.factorial_succ, pow_succ]
      push_cast
      ring

lemma annPoly_eval_zero (n : ℕ) :
    (annPoly n).eval 0 = (torsionAnnihilator n : ℤ) := by
  simp only [annPoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_X, sub_zero, prod_two_mul_Icc, torsionAnnihilator]
  push_cast
  rfl

lemma ceDiff_aeval_casimir (n k : ℕ) (p : Polynomial ℤ) (ω : CECochain n k) :
    ceDiff n k (Polynomial.aeval (casimir n k) p ω) =
      Polynomial.aeval (casimir n (k + 1)) p (ceDiff n k ω) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial m a =>
      simp only [Polynomial.aeval_monomial]
      have hpow : ∀ r : ℕ, ∀ η : CECochain n k,
          ceDiff n k (((casimir n k) ^ r) η) = ((casimir n (k + 1)) ^ r) (ceDiff n k η) := by
        intro r
        induction r with
        | zero => intro η; simp
        | succ r ih =>
            intro η
            rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
            have h := congrArg (fun H : CECochain n k →ₗ[ℤ] CECochain n (k + 1) => H η)
              (casimir_comm_ceDiff n k)
            simpa [LinearMap.comp_apply] using congrArg ((casimir n (k + 1)) ^ r) h
      change ceDiff n k ((a • (casimir n k ^ m)) ω) = (a • (casimir n (k + 1) ^ m)) (ceDiff n k ω)
      rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hpow]

theorem main_proof :
    ∀ n : ℕ,
      torsionAnnihilator n > 0 ∧
      (∀ (k : ℕ) (ω : CECochain n k),
        ∃ dω : CECochain n (k + 1),
          (dω : (Fin (k + 1) → GlZ n) → ℤ) = ceDiffRaw n k ω ∧
          ceDiffRaw n (k + 1) dω = 0) ∧
      (∀ (k : ℕ) (ω : CECochain n k),
        IsCocycle n k ω →
        ∀ m : ℕ, m > 0 →
        IsCoboundary n k ((m : ℤ) • ω) →
        IsCoboundary n k ((torsionAnnihilator n : ℤ) • ω)) := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · exact Nat.mul_pos (pow_pos (by decide) _) (Nat.factorial_pos _)
  · intro k ω
    refine ⟨ceDiff n k ω, funext fun v => ceDiff_apply ω v, ?_⟩
    funext v
    rw [← ceDiff_apply, ceDiff_ceDiff, AlternatingMap.zero_apply]
    rfl
  · intro k ω hcyc m hm hcob
    cases k with
    | zero =>
        change (m : ℤ) • ω = 0 at hcob
        change (torsionAnnihilator n : ℤ) • ω = 0
        have hω : ω = 0 := by
          ext v
          have h := congrArg (fun f : CECochain n 0 => f v) hcob
          simp only [AlternatingMap.smul_apply, AlternatingMap.zero_apply, smul_eq_mul] at h ⊢
          exact (mul_eq_zero.mp h).resolve_left (Int.ofNat_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm))
        rw [hω, smul_zero]
    | succ r =>
        have hdω : ceDiff n (r + 1) ω = 0 := by
          ext v
          rw [ceDiff_apply]
          exact congrArg (fun f : (Fin (r + 2) → GlZ n) → ℤ => f v) hcyc
        obtain ⟨η, hη⟩ := hcob
        have hmω : (m : ℤ) • ω = ceDiff n r η := by
          ext v
          rw [ceDiff_apply]
          exact congrArg (fun f : (Fin (r + 1) → GlZ n) → ℤ => f v) hη
        have hPω : Polynomial.aeval (casimir n (r + 1)) (annPoly n) ω = 0 := by
          have hmP : (m : ℤ) • Polynomial.aeval (casimir n (r + 1)) (annPoly n) ω = 0 := by
            rw [← map_smul, hmω, ← ceDiff_aeval_casimir]
            exact ceDiff_eq_zero_of_invariant _ (fun X => lieDeriv_aeval_annPoly_eq_zero n r X η)
          ext v
          have h := congrArg (fun f : CECochain n (r + 1) => f v) hmP
          simp only [AlternatingMap.smul_apply, AlternatingMap.zero_apply, smul_eq_mul] at h ⊢
          exact (mul_eq_zero.mp h).resolve_left (Int.ofNat_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm))
        obtain ⟨R, hR⟩ := Polynomial.X_dvd_sub_C (p := annPoly n)
        have hcoeff : (annPoly n).coeff 0 = (torsionAnnihilator n : ℤ) := by
          rw [Polynomial.coeff_zero_eq_eval_zero, annPoly_eval_zero]
        rw [hcoeff] at hR
        let Q : Polynomial ℤ := -R
        have hpoly : Polynomial.C (torsionAnnihilator n : ℤ) = annPoly n + Polynomial.X * Q := by
          simp only [Q, mul_neg]
          have : annPoly n - Polynomial.C (torsionAnnihilator n : ℤ) = Polynomial.X * R := hR
          calc
            Polynomial.C (torsionAnnihilator n : ℤ)
              = annPoly n - (annPoly n - Polynomial.C (torsionAnnihilator n : ℤ)) := by ring
            _ = annPoly n - Polynomial.X * R := by rw [this]
            _ = annPoly n + -(Polynomial.X * R) := sub_eq_add_neg _ _
        let Qω : CECochain n (r + 1) := Polynomial.aeval (casimir n (r + 1)) Q ω
        have hMω : (torsionAnnihilator n : ℤ) • ω = casimir n (r + 1) Qω := by
          have haev := congrArg
            (fun p : Polynomial ℤ => Polynomial.aeval (casimir n (r + 1)) p ω) hpoly
          simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
            LinearMap.add_apply, Module.End.mul_apply, hPω, zero_add] at haev
          simpa [Algebra.algebraMap_eq_smul_one, Qω] using haev
        have hdQω : ceDiff n (r + 1) Qω = 0 := by
          simp only [Qω, ceDiff_aeval_casimir, hdω, map_zero]
        refine ⟨casimirHomotopy n r Qω, ?_⟩
        funext v
        rw [← ceDiff_apply]
        have hhom := casimir_eq_homotopy n r Qω
        rw [hdQω, map_zero, add_zero] at hhom
        rw [hMω, hhom]

end Proof455340

theorem OMA.solution : type_of% @OMA.S_mo_455340.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    exact (Proof455340.main_proof n).1
  · intro n k ω
    obtain ⟨dω, hd1, hd2⟩ := (Proof455340.main_proof n).2.1 k ω
    exact ⟨dω, fun v => congrArg (fun f => f v) hd1, hd2⟩
  · intro n k ω hcyc ⟨m, hm, hcob⟩
    exact (Proof455340.main_proof n).2.2 k ω hcyc m hm hcob
