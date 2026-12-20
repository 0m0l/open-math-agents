import OMAStatements.S_mo_290222
import Mathlib

-- Problem: mo-290222
-- Upstream: https://mathoverflow.net/questions/290222
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_290222
namespace OMA.Aux_mo_290222

theorem part0 : 
    -- Part 1: General GKO coset Virasoro theorem and highest-weight characterization (G_{k₁}/H_{k₂}).
    (∀ (V : Type) [AddCommGroup V] [Module ℚ V] (ι : Type)
       (LG LH : ℤ → (V →ₗ[ℚ] V)) (cG cH : ℚ) (JH : ι → ℤ → (V →ₗ[ℚ] V)),
       (∀ m n : ℤ,
         (LG m).comp (LG n) - (LG n).comp (LG m) =
           ((m - n : ℤ) : ℚ) • LG (m + n) +
           (if m + n = 0 then (cG / 12) * ((m ^ 3 - m : ℤ) : ℚ) else 0) • LinearMap.id) →
       (∀ m n : ℤ,
         (LH m).comp (LH n) - (LH n).comp (LH m) =
           ((m - n : ℤ) : ℚ) • LH (m + n) +
           (if m + n = 0 then (cH / 12) * ((m ^ 3 - m : ℤ) : ℚ) else 0) • LinearMap.id) →
       (∀ m n : ℤ,
         (LG m).comp (LH n) - (LH n).comp (LG m) =
           (LH m).comp (LH n) - (LH n).comp (LH m)) →
       (∀ (a : ι) (m n : ℤ),
         (LG m).comp (JH a n) - (JH a n).comp (LG m) =
           (LH m).comp (JH a n) - (JH a n).comp (LH m)) →
       let Lcoset : ℤ → (V →ₗ[ℚ] V) := fun n => LG n - LH n
       (∀ m n : ℤ, (Lcoset m).comp (LH n) = (LH n).comp (Lcoset m)) ∧
       (∀ (a : ι) (m n : ℤ), (Lcoset m).comp (JH a n) = (JH a n).comp (Lcoset m)) ∧
       (∀ m n : ℤ,
         (Lcoset m).comp (Lcoset n) - (Lcoset n).comp (Lcoset m) =
           ((m - n : ℤ) : ℚ) • Lcoset (m + n) +
           (if m + n = 0 then ((cG - cH) / 12) * ((m ^ 3 - m : ℤ) : ℚ) else 0) • LinearMap.id) ∧
       (∀ (hH : ℚ) (v : V),
         (∀ a : ι, ∀ n : ℤ, 0 < n → JH a n v = 0) →
         (∀ n : ℤ, 0 < n → LH n v = 0) →
         LH 0 v = hH • v →
         ∀ m : ℤ,
           (∀ a : ι, ∀ n : ℤ, 0 < n → JH a n (Lcoset m v) = 0) ∧
           (∀ n : ℤ, 0 < n → LH n (Lcoset m v) = 0) ∧
           LH 0 (Lcoset m v) = hH • Lcoset m v) ∧
       (∀ (hG hH : ℚ) (d : ℕ) (v : V),
         (∀ n : ℤ, 0 < n → LH n v = 0) →
         LH 0 v = hH • v →
         LG 0 v = (hG + (d : ℚ)) • v →
         Lcoset 0 v = (hG - hH + (d : ℚ)) • v ∧
         ((∀ n : ℤ, 0 < n → Lcoset n v = 0) ↔ (∀ n : ℤ, 0 < n → LG n v = 0)))) := by

  intro V _ _ ι G H cg ch J g h mix cur C
  have hc : ∀ m n, (C m).comp (H n) = (H n).comp (C m) := by
    intro m n
    simp only [C, LinearMap.sub_comp, LinearMap.comp_sub]
    have e := (mix m n)
    grind
  have jc : ∀ a m n, (C m).comp (J a n) = (J a n).comp (C m) := by
    intro a m n
    simp only [C, LinearMap.sub_comp, LinearMap.comp_sub]
    have e := (cur a m n)
    grind
  refine ⟨hc, jc, ?_, ?_, ?_⟩
  · intro m n
    have e := congrArg₂ (· - ·) (g m n) (h m n)
    rw [add_sub_add_comm, ← smul_sub, ← sub_smul] at e
    rw [← show (if m+n = 0 then cg / 12 * ((m^3-m : ℤ) : ℚ) else 0) -
        (if m+n = 0 then ch / 12 * ((m^3-m : ℤ) : ℚ) else 0) =
        (if m+n = 0 then (cg-ch) / 12 * ((m^3-m : ℤ) : ℚ) else 0) by split <;> ring]
    unfold C
    rw [← e]
    simp only [LinearMap.sub_comp, LinearMap.comp_sub]
    have a := mix m n
    have b := mix n m
    grind
  · intro r v jv hv ev m
    refine ⟨?_, ?_, ?_⟩
    · intro a n hn
      simpa [jv a n hn] using DFunLike.congr_fun (jc a m n).symm v
    · intro n hn
      simpa [hv n hn] using DFunLike.congr_fun (hc m n).symm v
    · simpa [ev] using DFunLike.congr_fun (hc m 0).symm v
  · intro r s d v hv eh eg
    constructor
    · simp only [C, LinearMap.sub_apply, eg, eh, ← sub_smul]
      congr 1
      ring
    · constructor <;> intro f n hn <;> simpa [C, hv n hn] using f n hn

section
variable {M N : ℕ} {p q : Bool}
variable {X Y : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℚ}

lemma productHom (a : isHomog p X) (b : isHomog q Y) :
    isHomog (xor p q) (X * Y) := by
  cases p <;> cases q <;> simp [isHomog] at a b ⊢ <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, a.1, a.2, b.1, b.2]

lemma cyclic (a : isHomog p X) (b : isHomog q Y) :
    superTrace (X * Y) = (if p && q then (-1 : ℚ) else 1) * superTrace (Y * X) := by
  cases p <;> cases q <;> simp [isHomog] at a b <;>
    simp [superTrace, Matrix.mul_apply, Fintype.sum_sum_type, a.1, a.2, b.1, b.2]
  all_goals
    conv_lhs =>
      arg 1
      rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      rw [Finset.sum_comm]
    simp [mul_comm, sub_eq_add_neg, add_comm]

lemma trSub (X Y : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℚ) (r : ℚ) :
    superTrace (X - r • Y) = superTrace X - r * superTrace Y := by
  simp only [superTrace, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

end

theorem part1 :     -- Part 2: Lie superalgebra gl(M|N): graded antisymmetry, graded Jacobi, supertrace invariance.
    (∀ (M N : ℕ) (pX pY pZ : Bool) (X Y Z : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℚ),
      superBracket pX pY X Y =
        -(if pX && pY then (-1 : ℚ) else 1) • superBracket pY pX Y X ∧
      superBracket pX (xor pY pZ) X (superBracket pY pZ Y Z) =
        superBracket (xor pX pY) pZ (superBracket pX pY X Y) Z +
        (if pX && pY then (-1 : ℚ) else 1) •
          superBracket pY (xor pX pZ) Y (superBracket pX pZ X Z) ∧
      (isHomog pX X → isHomog pY Y → superTrace (superBracket pX pY X Y) = 0) ∧
      (isHomog pX X → isHomog pY Y → isHomog pZ Z →
        superTrace (superBracket pX pY X Y * Z) =
          superTrace (X * superBracket pY pZ Y Z))) := by

  intro M N p q r X Y Z
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases p <;> cases q <;> simp [superBracket]
    abel
  · cases p <;> cases q <;> cases r <;>
      simp [superBracket, mul_add, add_mul, sub_mul, mul_sub, mul_assoc] <;> abel
  · intro a b
    rw [superBracket, trSub, cyclic a b, sub_self]
  · intro a b c
    rw [superBracket, superBracket, sub_mul, mul_sub, smul_mul_assoc,
      mul_smul_comm, trSub, trSub, mul_assoc, mul_assoc, ← mul_assoc X Z Y,
      cyclic b (productHom a c)]
    cases p <;> cases q <;> cases r <;> simp

section
variable {L M N : ℕ} (h : L ≤ M)
def idx (h : L ≤ M) (i : Fin L) : Fin M ⊕ Fin N := Sum.inl (Fin.castLE h i)

lemma inj : Function.Injective (idx (N := N) h) := by
  intro i j e
  simpa [idx] using e

variable (A : Matrix (Fin L) (Fin L) ℚ) (X : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℚ)

lemma inside (i j : Fin L) :
    embedGL (M := M) (N := N) A (idx (N := N) h i) (idx h j) = A i j := by
  simp [idx, embedGL]

lemma outside {x : Fin M ⊕ Fin N} (hx : x ∉ Set.range (idx h)) (y : Fin M ⊕ Fin N) :
    embedGL (M := M) (N := N) A x y = 0 ∧ embedGL (M := M) (N := N) A y x = 0 := by
  cases x with
  | inr j => cases y <;> simp [embedGL]
  | inl j =>
    have e : ¬ j.val < L := fun hj => hx ⟨⟨j.val, hj⟩, rfl⟩
    cases y <;> simp [embedGL, e]

lemma row (i : Fin L) (y : Fin M ⊕ Fin N) :
    (embedGL (M := M) (N := N) A * X) (idx h i) y = ∑ j, A i j * X (idx h j) y := by
  rw [Matrix.mul_apply]
  symm
  apply Fintype.sum_of_injective (idx h) (inj h)
  · intro x hx
    rw [(outside h A hx _).2, zero_mul]
  · intro j
    rw [inside]

lemma col (x : Fin M ⊕ Fin N) (i : Fin L) :
    (X * embedGL (M := M) (N := N) A) x (idx h i) = ∑ j, X x (idx h j) * A j i := by
  rw [Matrix.mul_apply]
  symm
  apply Fintype.sum_of_injective (idx h) (inj h)
  · intro y hy
    rw [(outside h A hy _).1, mul_zero]
  · intro j
    rw [inside]

lemma rowZero {x : Fin M ⊕ Fin N} (hx : x ∉ Set.range (idx h)) (y) :
    (embedGL (M := M) (N := N) A * X) x y = 0 := by
  simp [Matrix.mul_apply, fun z => (outside h A hx z).1]

lemma colZero {y : Fin M ⊕ Fin N} (hy : y ∉ Set.range (idx h)) (x) :
    (X * embedGL (M := M) (N := N) A) x y = 0 := by
  simp [Matrix.mul_apply, fun z => (outside h A hy z).2]

include h in
lemma mult (B : Matrix (Fin L) (Fin L) ℚ) :
    embedGL (M := M) (N := N) (A * B) = embedGL (M := M) (N := N) A * embedGL (M := M) (N := N) B := by
  ext x y
  by_cases hx : x ∈ Set.range (idx h)
  · by_cases hy : y ∈ Set.range (idx h)
    · obtain ⟨i,rfl⟩ := hx
      obtain ⟨j,rfl⟩ := hy
      rw [inside, row, Matrix.mul_apply]
      simp only [inside]
    · rw [(outside h _ hy x).2, colZero h B _ hy]
  · rw [(outside h _ hx y).1, rowZero h A _ hx]

include h in
lemma traceEmbed : superTrace (embedGL (M := M) (N := N) A) = Matrix.trace A := by
  unfold superTrace
  rw [Finset.sum_eq_zero (s := Finset.univ (α := Fin N)) (by intro j _; rfl), sub_zero]
  symm
  apply Fintype.sum_of_injective (Fin.castLE h) (by intro i j e; simpa using e)
  · intro j hj
    have e : ¬ j.val < L := fun g => hj ⟨⟨j.val, g⟩, rfl⟩
    simp [embedGL, e]
  · intro i
    exact (inside (N := N) h A i i).symm

lemma comm (h : L ≤ M) :
    (∀ B : Matrix (Fin L) (Fin L) ℚ, embedGL (M := M) (N := N) B * X = X * embedGL (M := M) (N := N) B) ↔
    (∃ c : ℚ, ∀ i j, X (idx h i) (idx h j) = if i = j then c else 0) ∧
    (∀ i y, y ∉ Set.range (idx h) → X (idx h i) y = 0 ∧ X y (idx h i) = 0) := by
  constructor
  · intro E
    constructor
    · by_cases u : Nonempty (Fin L)
      · obtain ⟨k⟩ := u
        refine ⟨X (idx h k) (idx h k), fun i j => ?_⟩
        have e := Matrix.ext_iff.mpr (E (Matrix.single k i 1)) (idx h k) (idx h j)
        rw [row, col] at e
        by_cases ij : i = j <;> simpa [Matrix.single_apply, ij] using e
      · exact ⟨0, fun i => (u ⟨i⟩).elim⟩
    · intro i y hy
      constructor
      · have e := Matrix.ext_iff.mpr (E 1) (idx h i) y
        rw [row, colZero h _ _ hy] at e
        simpa [Matrix.one_apply] using e
      · have e := Matrix.ext_iff.mpr (E 1) y (idx h i)
        rw [rowZero h _ _ hy, col] at e
        simpa [Matrix.one_apply] using e.symm
  · rintro ⟨⟨c,d⟩,z⟩ B
    ext x y
    by_cases hx : x ∈ Set.range (idx h)
    · obtain ⟨i,rfl⟩ := hx
      rw [row]
      by_cases hy : y ∈ Set.range (idx h)
      · obtain ⟨j,rfl⟩ := hy
        rw [col]
        simp [d, mul_comm]
      · rw [colZero h _ _ hy]
        simp [fun j => (z j y hy).1]
    · rw [rowZero h _ _ hx]
      by_cases hy : y ∈ Set.range (idx h)
      · obtain ⟨j,rfl⟩ := hy
        rw [col]
        simp [fun i => (z i x hx).2]
      · rw [colZero h _ _ hy]

end

theorem part2 :     -- Part 3: Block embedding gl(L) ↪ gl(M|N), unit Dynkin index, commutant, and M = L case.
    (∀ (L M N : ℕ) (hLM : L ≤ M),
      Function.Injective (embedGL (L := L) (M := M) (N := N)) ∧
      (∀ A B : Matrix (Fin L) (Fin L) ℚ,
        embedGL (M := M) (N := N) (A * B) =
          embedGL (M := M) (N := N) A * embedGL (M := M) (N := N) B ∧
        isHomog false (embedGL (M := M) (N := N) A) ∧
        superTrace (embedGL (M := M) (N := N) A * embedGL (M := M) (N := N) B) =
          Matrix.trace (A * B)) ∧
      (∀ X : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℚ,
        (∀ A : Matrix (Fin L) (Fin L) ℚ,
          embedGL (M := M) (N := N) A * X = X * embedGL (M := M) (N := N) A) ↔
        ((∃ c : ℚ, ∀ i j : Fin L,
            X (Sum.inl (Fin.castLE hLM i)) (Sum.inl (Fin.castLE hLM j)) = if i = j then c else 0) ∧
         (∀ (i : Fin L) (j : Fin M), L ≤ j.1 →
            X (Sum.inl (Fin.castLE hLM i)) (Sum.inl j) = 0 ∧
            X (Sum.inl j) (Sum.inl (Fin.castLE hLM i)) = 0) ∧
         (∀ (i : Fin L) (j : Fin N),
            X (Sum.inl (Fin.castLE hLM i)) (Sum.inr j) = 0 ∧
            X (Sum.inr j) (Sum.inl (Fin.castLE hLM i)) = 0)))) := by

  intro L M N h
  refine ⟨?_, ?_, ?_⟩
  · intro A B e
    ext i j
    rw [← inside (N := N) h A i j, e, inside]
  · intro A B
    refine ⟨mult h A B, by simp [isHomog, embedGL], ?_⟩
    rw [← mult h, traceEmbed h]
  · intro X
    rw [comm X h]
    apply and_congr_right
    intro _
    constructor
    · intro z
      constructor
      · intro i j hj
        apply z
        rintro ⟨k,e⟩
        have g : k.val = j.val := congrArg Fin.val (Sum.inl.inj e)
        omega
      · intro i j
        apply z
        simp [Set.mem_range, idx]
    · rintro ⟨a,b⟩ i (j|j) hj
      · exact a i j (le_of_not_gt fun g => hj ⟨⟨j.val,g⟩, rfl⟩)
      · exact b i j

theorem part3 :     (∀ (M N : ℕ) (X : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℚ),
      (∀ A : Matrix (Fin M) (Fin M) ℚ,
        embedGL (M := M) (N := N) A * X = X * embedGL (M := M) (N := N) A) ↔
      ∃ (c : ℚ) (D : Matrix (Fin N) (Fin N) ℚ),
        X = Matrix.fromBlocks (c • (1 : Matrix (Fin M) (Fin M) ℚ)) 0 0 D) := by

  intro M N X
  rw [(part2 M M N le_rfl).2.2 X]
  constructor
  · rintro ⟨⟨c,d⟩,_,z⟩
    refine ⟨c, Matrix.of fun i j => X (.inr i) (.inr j), ?_⟩
    ext (i|i) (j|j)
    · simpa [Matrix.one_apply] using d i j
    · exact (z i j).1
    · exact (z j i).2
    · rfl
  · rintro ⟨c,D,rfl⟩
    refine ⟨⟨c, ?_⟩, ?_, ?_⟩
    · intro i j
      simp [Matrix.one_apply]
    · intro i j hj
      omega
    · intro i j
      exact ⟨rfl,rfl⟩

theorem part4 :     -- Part 4: Explicit quadratic Casimir, conformal dimensions, and central charges for U(M|N)/U(L).
    ((∀ M N : ℕ, 1 ≤ M →
        casimirGLMN M N (fun i => if i.1 = 0 then 1 else 0) 0 = (M : ℚ) - (N : ℚ)) ∧
     (∀ M N : ℕ, 1 ≤ N →
        casimirGLMN M N 0 (fun j => if j.1 = N - 1 then -1 else 0) = (M : ℚ) - (N : ℚ)) ∧
     (∀ M N : ℕ, 1 ≤ M → 1 ≤ N →
        casimirGLMN M N (fun i => if i.1 = 0 then 1 else 0)
          (fun j => if j.1 = N - 1 then -1 else 0) = 2 * ((M : ℚ) - (N : ℚ)) ∧
        u1Charge M N (fun i => if i.1 = 0 then 1 else 0)
          (fun j => if j.1 = N - 1 then -1 else 0) = 0) ∧
     (∀ (M N : ℕ) (k : ℚ) (lam : Fin M → ℚ) (ν : Fin N → ℚ),
        (M : ℚ) - (N : ℚ) ≠ 0 → k ≠ 0 → k + (M : ℚ) - (N : ℚ) ≠ 0 →
        confDimUMN M N k lam ν =
          (casimirGLMN M N lam ν - (u1Charge M N lam ν) ^ 2 / ((M : ℚ) - (N : ℚ))) /
            (2 * (k + (M : ℚ) - (N : ℚ))) +
          (u1Charge M N lam ν) ^ 2 / (2 * k * ((M : ℚ) - (N : ℚ)))) ∧
     (∀ (k q : ℚ), k ≠ 0 → k + 1 ≠ 0 →
        confDimUMN 1 0 k (fun _ => q) Fin.elim0 = q ^ 2 / (2 * k) ∧
        centralChargeUMN 1 0 k = 1) ∧
     (∀ (M N : ℕ) (k : ℚ) (lam : Fin M → ℚ) (ν : Fin N → ℚ) (n : ℕ),
        centralChargeUMN M N k - centralChargeUMN M 0 k =
          k * (((M : ℚ) - (N : ℚ)) ^ 2 - 1) / (k + (M : ℚ) - (N : ℚ)) -
          k * ((M : ℚ) ^ 2 - 1) / (k + (M : ℚ)) ∧
        cosetConfDim M 0 M k k lam Fin.elim0 lam 0 = 0 ∧
        cosetConfDim M N M k k 0 ν 0 n =
          -(∑ j : Fin N, ν j * (ν j + (M : ℚ) + (N : ℚ) - 1 - 2 * (j.1 : ℚ))) /
            (2 * (k + (M : ℚ) - (N : ℚ))) +
          (∑ j : Fin N, ν j) ^ 2 / (2 * k * (k + (M : ℚ) - (N : ℚ))) + (n : ℚ))) := by

  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_|M) N h
    · omega
    simp [casimirGLMN]
    ring
  · rintro M (_|N) h
    · omega
    simp [casimirGLMN, Fin.sum_univ_castSucc, ne_of_lt (Fin.isLt _)]
    ring
  · rintro (_|M) (_|N) h g <;> try omega
    simp only [casimirGLMN, u1Charge]
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (n := N)]
    simp [Fin.sum_univ_succ (n := M), Fin.sum_univ_castSucc (n := N),
      ne_of_lt (Fin.isLt _)]
    ring
  · intro M N k l v h g f
    unfold confDimUMN
    field_simp
    ring
  · intro k q h g
    simp [confDimUMN, casimirGLMN, u1Charge, centralChargeUMN]
    field_simp
  · intro M N k l v n
    simp [centralChargeUMN, cosetConfDim, confDimUMN, casimirGLMN, u1Charge]

end OMA.Aux_mo_290222

open OMA.Aux_mo_290222

theorem OMA.solution : type_of% @OMA.S_mo_290222.main := by
  exact ⟨part0, part1, part2, part3, part4⟩
