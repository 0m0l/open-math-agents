import OMAStatements.S_mo_512692
import Mathlib

open OMA.S_mo_512692 Polynomial

namespace OMA.P512692

section Forms

variable {K Ω : Type*} [Field K] [Field Ω] (σ : K →+* Ω)

theorem evalForm_smul_args {d : ℕ} (f : BinaryForm K d) (t x z : Ω) :
    evalForm σ f (t * x) (t * z) = t ^ d * evalForm σ f x z := by
  unfold evalForm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : (j : ℕ) + (d - j) = d := Nat.add_sub_cancel' (Nat.lt_succ_iff.1 j.isLt)
  rw [mul_pow, mul_pow, show t ^ d = t ^ (j : ℕ) * t ^ (d - j) by rw [← pow_add, hj]]
  ring

theorem evalForm_map {Ω' : Type*} [Field Ω'] (j : Ω →+* Ω') {d : ℕ} (f : BinaryForm K d)
    (x z : Ω) : evalForm (j.comp σ) f (j x) (j z) = j (evalForm σ f x z) := by
  simp [evalForm, map_sum, map_mul, map_pow]

theorem evalForm_zero_form {d : ℕ} (x z : Ω) :
    evalForm σ (0 : BinaryForm K d) x z = 0 := by
  simp [evalForm]

theorem evalForm_add {d : ℕ} (f g : BinaryForm K d) (x z : Ω) :
    evalForm σ (f + g) x z = evalForm σ f x z + evalForm σ g x z := by
  simp [evalForm, add_mul, Finset.sum_add_distrib]

theorem evalForm_smul {d : ℕ} (c : K) (f : BinaryForm K d) (x z : Ω) :
    evalForm σ (c • f) x z = σ c * evalForm σ f x z := by
  simp [evalForm, Finset.mul_sum, mul_assoc]

def xmul {d : ℕ} (f : BinaryForm K d) : BinaryForm K (d + 1) := Fin.cons 0 f

def zmul {d : ℕ} (f : BinaryForm K d) : BinaryForm K (d + 1) := Fin.snoc f 0

theorem evalForm_xmul {d : ℕ} (f : BinaryForm K d) (x z : Ω) :
    evalForm σ (xmul f) x z = x * evalForm σ f x z := by
  unfold evalForm
  rw [Fin.sum_univ_succ (n := d + 1), Finset.mul_sum]
  simp only [xmul, Fin.cons_zero, Fin.cons_succ, map_zero, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.val_succ]
  have : d + 1 - (j + 1) = d - j := by omega
  rw [this]
  ring

theorem evalForm_zmul {d : ℕ} (f : BinaryForm K d) (x z : Ω) :
    evalForm σ (zmul f) x z = z * evalForm σ f x z := by
  unfold evalForm
  rw [Fin.sum_univ_castSucc (n := d + 1), Finset.mul_sum]
  simp only [zmul, Fin.snoc_castSucc, Fin.snoc_last, map_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.val_castSucc]
  have : d + 1 - j = (d - j) + 1 := by have := j.isLt; omega
  rw [this, pow_succ]
  ring

/-- Functions given by a binary form of degree `d` with coefficients in `K`. -/
def Rep (d : ℕ) : Set (Ω → Ω → Ω) :=
  {φ | ∃ F : BinaryForm K d, ∀ x z, φ x z = evalForm σ F x z}

variable {σ}

theorem rep_congr {d : ℕ} {φ ψ : Ω → Ω → Ω} (h : φ ∈ Rep σ d) (e : ∀ x z, ψ x z = φ x z) :
    ψ ∈ Rep σ d := by
  obtain ⟨F, hF⟩ := h
  exact ⟨F, fun x z => (e x z).trans (hF x z)⟩

theorem rep_form {d : ℕ} (F : BinaryForm K d) : (fun x z => evalForm σ F x z) ∈ Rep σ d :=
  ⟨F, fun _ _ => rfl⟩

theorem rep_zero (d : ℕ) : (fun _ _ => (0 : Ω)) ∈ Rep σ d :=
  ⟨0, fun x z => (evalForm_zero_form σ x z).symm⟩

theorem rep_add {d : ℕ} {φ ψ : Ω → Ω → Ω} (h1 : φ ∈ Rep σ d) (h2 : ψ ∈ Rep σ d) :
    (fun x z => φ x z + ψ x z) ∈ Rep σ d := by
  obtain ⟨F, hF⟩ := h1
  obtain ⟨G, hG⟩ := h2
  exact ⟨F + G, fun x z => by beta_reduce; rw [evalForm_add, hF, hG]⟩

theorem rep_smul {d : ℕ} (c : K) {φ : Ω → Ω → Ω} (h : φ ∈ Rep σ d) :
    (fun x z => σ c * φ x z) ∈ Rep σ d := by
  obtain ⟨F, hF⟩ := h
  exact ⟨c • F, fun x z => by beta_reduce; rw [evalForm_smul, hF]⟩

theorem rep_neg {d : ℕ} {φ : Ω → Ω → Ω} (h : φ ∈ Rep σ d) :
    (fun x z => -φ x z) ∈ Rep σ d :=
  rep_congr (rep_smul (-1) h) fun x z => by beta_reduce; simp

theorem rep_sub {d : ℕ} {φ ψ : Ω → Ω → Ω} (h1 : φ ∈ Rep σ d) (h2 : ψ ∈ Rep σ d) :
    (fun x z => φ x z - ψ x z) ∈ Rep σ d :=
  rep_congr (rep_add h1 (rep_neg h2)) fun x z => by beta_reduce; ring

theorem rep_sum {d : ℕ} {ι : Type*} (s : Finset ι) (φ : ι → Ω → Ω → Ω)
    (h : ∀ i ∈ s, φ i ∈ Rep σ d) : (fun x z => ∑ i ∈ s, φ i x z) ∈ Rep σ d := by
  classical
  induction s using Finset.induction_on with
  | empty => exact rep_congr (rep_zero d) fun x z => by beta_reduce; simp
  | insert a s ha ih =>
    refine rep_congr (rep_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))) fun x z => ?_
    beta_reduce
    rw [Finset.sum_insert ha]

theorem rep_xmul {d : ℕ} {φ : Ω → Ω → Ω} (h : φ ∈ Rep σ d) :
    (fun x z => x * φ x z) ∈ Rep σ (d + 1) := by
  obtain ⟨F, hF⟩ := h
  exact ⟨xmul F, fun x z => by beta_reduce; rw [evalForm_xmul, hF]⟩

theorem rep_zmul {d : ℕ} {φ : Ω → Ω → Ω} (h : φ ∈ Rep σ d) :
    (fun x z => z * φ x z) ∈ Rep σ (d + 1) := by
  obtain ⟨F, hF⟩ := h
  exact ⟨zmul F, fun x z => by beta_reduce; rw [evalForm_zmul, hF]⟩

theorem rep_one : (fun _ _ => (1 : Ω)) ∈ Rep σ 0 :=
  ⟨fun _ => 1, fun x z => by beta_reduce; simp [evalForm]⟩

theorem rep_lin {d : ℕ} (α β : K) {φ : Ω → Ω → Ω} (h : φ ∈ Rep σ d) :
    (fun x z => (σ α * x + σ β * z) * φ x z) ∈ Rep σ (d + 1) :=
  rep_congr (rep_add (rep_smul α (rep_xmul h)) (rep_smul β (rep_zmul h))) fun x z => by beta_reduce; ring

theorem rep_linpow (α β γ δ : K) (n m : ℕ) :
    (fun x z => (σ α * x + σ β * z) ^ n * (σ γ * x + σ δ * z) ^ m) ∈ Rep σ (n + m) := by
  induction n with
  | zero =>
    induction m with
    | zero => exact rep_congr rep_one fun x z => by beta_reduce; simp
    | succ m ih =>
      have := rep_lin γ δ ih
      rw [show 0 + (m + 1) = 0 + m + 1 by omega]
      exact rep_congr this fun x z => by beta_reduce; ring
  | succ n ih =>
    have := rep_lin α β ih
    rw [show n + 1 + m = n + m + 1 by omega]
    exact rep_congr this fun x z => by beta_reduce; ring

theorem rep_comp {d : ℕ} (a b c e : K) {φ : Ω → Ω → Ω} (h : φ ∈ Rep σ d) :
    (fun x z => φ (σ a * x + σ b * z) (σ c * x + σ e * z)) ∈ Rep σ d := by
  obtain ⟨F, hF⟩ := h
  refine rep_congr (rep_sum Finset.univ (fun (j : Fin (d + 1)) x z =>
    σ (F j) * ((σ a * x + σ b * z) ^ (j : ℕ) * (σ c * x + σ e * z) ^ (d - j))) ?_)
    fun x z => by beta_reduce; rw [hF]; simp only [evalForm]; refine Finset.sum_congr rfl fun j _ => ?_; ring
  intro j _
  have hj : (j : ℕ) + (d - j) = d := Nat.add_sub_cancel' (Nat.lt_succ_iff.1 j.isLt)
  have := rep_smul (F j) (rep_linpow (σ := σ) a b c e j (d - j))
  rw [hj] at this
  exact this

theorem rep_monomial {a : ℕ} {φ : Ω → Ω → Ω} (h : φ ∈ Rep σ a) (n m : ℕ) :
    (fun x z => φ x z * (x ^ n * z ^ m)) ∈ Rep σ (a + (n + m)) := by
  have h2 := rep_linpow (σ := σ) 1 0 0 1 n m
  obtain ⟨F, hF⟩ := h
  induction n generalizing m with
  | zero =>
    induction m with
    | zero => exact rep_congr ⟨F, hF⟩ fun x z => by beta_reduce; simp
    | succ m ih =>
      have := rep_zmul (ih (rep_linpow (σ := σ) 1 0 0 1 0 m))
      rw [show a + (0 + (m + 1)) = a + (0 + m) + 1 by omega]
      exact rep_congr this fun x z => by beta_reduce; ring
  | succ n ih =>
    have := rep_xmul (ih m (rep_linpow (σ := σ) 1 0 0 1 n m))
    rw [show a + (n + 1 + m) = a + (n + m) + 1 by omega]
    exact rep_congr this fun x z => by beta_reduce; ring

theorem rep_mul {a b : ℕ} {φ ψ : Ω → Ω → Ω} (h1 : φ ∈ Rep σ a) (h2 : ψ ∈ Rep σ b) :
    (fun x z => φ x z * ψ x z) ∈ Rep σ (a + b) := by
  obtain ⟨G, hG⟩ := h2
  refine rep_congr (rep_sum Finset.univ (fun (j : Fin (b + 1)) x z =>
    σ (G j) * (φ x z * (x ^ (j : ℕ) * z ^ (b - j)))) ?_)
    fun x z => by beta_reduce; rw [hG]; simp only [evalForm, Finset.mul_sum];
                  refine Finset.sum_congr rfl fun j _ => ?_; ring
  intro j _
  have hj : (j : ℕ) + (b - j) = b := Nat.add_sub_cancel' (Nat.lt_succ_iff.1 j.isLt)
  have := rep_smul (G j) (rep_monomial h1 j (b - j))
  rw [hj] at this
  exact this

variable (σ)

/-- The polynomial `F(x, 1)`. -/
noncomputable def poly1 {d : ℕ} (F : BinaryForm K d) : Polynomial Ω :=
  ∑ j : Fin (d + 1), C (σ (F j)) * X ^ (j : ℕ)

theorem poly1_eval {d : ℕ} (F : BinaryForm K d) (x : Ω) :
    (poly1 σ F).eval x = evalForm σ F x 1 := by
  simp [poly1, evalForm, eval_finsetSum]

theorem poly1_coeff {d : ℕ} (F : BinaryForm K d) (i : Fin (d + 1)) :
    (poly1 σ F).coeff i = σ (F i) := by
  simp only [poly1, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [if_neg]
    intro h
    exact hji (Fin.ext h.symm)
  · simp

theorem poly1_natDegree_le {d : ℕ} (F : BinaryForm K d) : (poly1 σ F).natDegree ≤ d := by
  unfold poly1
  refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 j.isLt)

theorem form_eq_of_eval [Infinite Ω] {d : ℕ} (F G : BinaryForm K d)
    (h : ∀ x : Ω, evalForm σ F x 1 = evalForm σ G x 1) : F = G := by
  have hP : poly1 σ F = poly1 σ G := Polynomial.funext fun x => by
    rw [poly1_eval, poly1_eval, h]
  funext i
  have := congrArg (fun P => P.coeff i) hP
  simp only [poly1_coeff] at this
  exact σ.injective this

end Forms

section Equation

variable {K Ω : Type*} [Field K] [Field Ω] (σ : K →+* Ω)

theorem equation_scale (M : Model K) (t x z y : Ω) :
    equation σ M (t * x) (t * z) (t ^ 3 * y) = t ^ 6 * equation σ M x z y := by
  unfold equation
  rw [evalForm_smul_args, evalForm_smul_args]
  ring

end Equation

section Count

variable {K L' : Type*} [Field K] [Field L'] [Fintype L'] (σ : K →+* L')

theorem equation_map {Ω' : Type*} [Field Ω'] (j : L' →+* Ω') (M : Model K) (x z y : L') :
    j (equation σ M x z y) = equation (j.comp σ) M (j x) (j z) (j y) := by
  simp only [equation, map_sub, map_add, map_mul, map_pow, evalForm_map]

/-- The affine cone over the points of the curve. -/
noncomputable def cone (M : Model K) : Finset (L' × L' × L') := by
  classical
  exact Finset.univ.filter (fun v => ¬ (v.1 = 0 ∧ v.2.1 = 0) ∧ equation σ M v.1 v.2.1 v.2.2 = 0)

theorem mem_cone (M : Model K) (v : L' × L' × L') :
    v ∈ cone σ M ↔ ¬ (v.1 = 0 ∧ v.2.1 = 0) ∧ equation σ M v.1 v.2.1 v.2.2 = 0 := by
  classical
  simp [cone]

theorem card_cone (M : Model K) :
    (cone σ M).card = (Fintype.card L' - 1) * pointCount σ M := by
  classical
  set T : Finset L' := Finset.univ.filter (fun t => t ≠ 0) with hT
  set P : Finset (L' × L') := Finset.univ.filter (fun w => equation σ M w.1 1 w.2 = 0) with hP
  set Q : Finset L' := Finset.univ.filter (fun y => equation σ M 1 0 y = 0) with hQ
  have hTc : T.card = Fintype.card L' - 1 := by
    rw [hT, Finset.filter_ne' Finset.univ (0 : L'), Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ]
  have hPc : P.card = ∑ x : L', Nat.card {y // equation σ M x 1 y = 0} := by
    rw [hP, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  have hQc : Q.card = Nat.card {y // equation σ M 1 0 y = 0} := by
    rw [hQ, Nat.card_eq_fintype_card, Fintype.card_subtype]
  let f1 : L' × L' × L' → L' × L' × L' := fun q => (q.1 * q.2.1, q.1, q.1 ^ 3 * q.2.2)
  let f0 : L' × L' → L' × L' × L' := fun q => (q.1, 0, q.1 ^ 3 * q.2)
  have hsplit : cone σ M = (T ×ˢ P).image f1 ∪ (T ×ˢ Q).image f0 := by
    ext ⟨X, Z, Y⟩
    simp only [mem_cone, Finset.mem_union, Finset.mem_image, Finset.mem_product, hT, hP, hQ,
      Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists, Prod.mk.injEq, f1, f0]
    constructor
    · rintro ⟨hne, heq⟩
      by_cases hZ : Z = 0
      · subst hZ
        have hX : X ≠ 0 := fun h => hne ⟨h, rfl⟩
        right
        refine ⟨X, Y / X ^ 3, ⟨hX, ?_⟩, rfl, rfl, by field_simp⟩
        have := equation_scale σ M X 1 0 (Y / X ^ 3)
        rw [mul_one, mul_zero, show X ^ 3 * (Y / X ^ 3) = Y by field_simp, heq] at this
        exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ hX)
      · left
        refine ⟨Z, X / Z, Y / Z ^ 3, ⟨hZ, ?_⟩, by field_simp, rfl, by field_simp⟩
        have := equation_scale σ M Z (X / Z) 1 (Y / Z ^ 3)
        rw [mul_one, show Z * (X / Z) = X by field_simp, show Z ^ 3 * (Y / Z ^ 3) = Y by field_simp,
          heq] at this
        exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ hZ)
    · rintro (⟨t, x, y, ⟨ht, hxy⟩, rfl, rfl, rfl⟩ | ⟨t, y, ⟨ht, hy⟩, rfl, rfl, rfl⟩)
      · refine ⟨fun h => ht h.2, ?_⟩
        have := equation_scale σ M t x 1 y
        rw [mul_one] at this
        rw [this, hxy, mul_zero]
      · refine ⟨fun h => ht h.1, ?_⟩
        have := equation_scale σ M t 1 0 y
        rw [mul_one, mul_zero] at this
        rw [this, hy, mul_zero]
  have hdisj : Disjoint ((T ×ˢ P).image f1) ((T ×ˢ Q).image f0) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv0
    simp only [Finset.mem_image, Finset.mem_product, hT, Finset.mem_filter, Finset.mem_univ,
      true_and, Prod.exists, f1, f0] at hv1 hv0
    obtain ⟨t, x, y, ⟨ht, -⟩, rfl⟩ := hv1
    obtain ⟨t', y', -, h⟩ := hv0
    simp only [Prod.mk.injEq] at h
    exact ht h.2.1.symm
  have hinj1 : Set.InjOn f1 (T ×ˢ P : Finset _) := by
    rintro ⟨t, x, y⟩ h1 ⟨t', x', y'⟩ _ h
    simp only [f1, Prod.mk.injEq] at h
    obtain ⟨h1', h2', h3'⟩ := h
    have ht : t ≠ 0 := by
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, hT, Finset.mem_filter] at h1
      exact h1.1.2
    subst h2'
    simp only [Prod.mk.injEq, true_and]
    exact ⟨mul_left_cancel₀ ht h1', mul_left_cancel₀ (pow_ne_zero 3 ht) h3'⟩
  have hinj0 : Set.InjOn f0 (T ×ˢ Q : Finset _) := by
    rintro ⟨t, y⟩ h1 ⟨t', y'⟩ _ h
    simp only [f0, Prod.mk.injEq] at h
    obtain ⟨h1', -, h3'⟩ := h
    have ht : t ≠ 0 := by
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, hT, Finset.mem_filter] at h1
      exact h1.1.2
    subst h1'
    simp only [Prod.mk.injEq, true_and]
    exact mul_left_cancel₀ (pow_ne_zero 3 ht) h3'
  rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj1,
    Finset.card_image_of_injOn hinj0, Finset.card_product, Finset.card_product, hTc, hPc, hQc,
    pointCount, mul_add]

end Count

section Iso

variable {K : Type*} [Field K]


/-- The relation `Isomorphic` with its witnesses. -/
def Rel (M N : Model K) (a b c d u : K) (r : BinaryForm K 3) : Prop :=
  a * d - b * c ≠ 0 ∧ u ≠ 0 ∧ ∀ x z : AlgebraicClosure K,
      let ι := algebraMap K (AlgebraicClosure K)
      let x' := ι a * x + ι b * z
      let z' := ι c * x + ι d * z
      let shift := evalForm ι r x z
      evalForm ι N.h x' z' = ι u * evalForm ι M.h x z - 2 * shift ∧
      evalForm ι N.f x' z' =
        (ι u) ^ 2 * evalForm ι M.f x z + shift ^ 2 + evalForm ι N.h x' z' * shift

theorem isomorphic_iff (M N : Model K) :
    Isomorphic M N ↔ ∃ a b c d u r, Rel M N a b c d u r := by
  constructor
  · rintro ⟨a, b, c, d, u, h1, h2, r, h⟩
    exact ⟨a, b, c, d, u, r, h1, h2, h⟩
  · rintro ⟨a, b, c, d, u, r, h1, h2, h⟩
    exact ⟨a, b, c, d, u, h1, h2, r, h⟩

variable {L' : Type*} [Field L'] [Fintype L'] (σ : K →+* L')

theorem rel_equation (j : L' →+* AlgebraicClosure K)
    (hj : ∀ a, j (σ a) = algebraMap K (AlgebraicClosure K) a)
    {M N : Model K} {a b c d u : K} {r : BinaryForm K 3} (h : Rel M N a b c d u r)
    (x z y : L') :
    equation σ N (σ a * x + σ b * z) (σ c * x + σ d * z) (σ u * y + evalForm σ r x z) =
      σ u ^ 2 * equation σ M x z y := by
  have hjc : j.comp σ = algebraMap K (AlgebraicClosure K) := RingHom.ext hj
  apply j.injective
  rw [equation_map, map_mul, map_pow, equation_map, hjc]
  simp only [map_add, map_mul, hj]
  rw [← evalForm_map σ j r x z, hjc]
  obtain ⟨-, -, H⟩ := h
  obtain ⟨H1, H2⟩ := H (j x) (j z)
  simp only [equation]
  rw [H2, H1]
  ring

theorem pointCount_eq (j : L' →+* AlgebraicClosure K)
    (hj : ∀ a, j (σ a) = algebraMap K (AlgebraicClosure K) a)
    {M N : Model K} (h : Isomorphic M N) : pointCount σ M = pointCount σ N := by
  classical
  obtain ⟨a, b, c, d, u, r, hR⟩ := (isomorphic_iff M N).1 h
  have hdet : σ a * σ d - σ b * σ c ≠ 0 := by
    rw [← map_mul, ← map_mul, ← map_sub]
    exact (map_ne_zero σ).2 hR.1
  have hu : σ u ≠ 0 := (map_ne_zero σ).2 hR.2.1
  let Φ : L' × L' × L' → L' × L' × L' := fun v =>
    (σ a * v.1 + σ b * v.2.1, σ c * v.1 + σ d * v.2.1, σ u * v.2.2 + evalForm σ r v.1 v.2.1)
  have hlin : ∀ x z : L', σ a * x + σ b * z = 0 → σ c * x + σ d * z = 0 → x = 0 ∧ z = 0 := by
    intro x z h1 h2
    constructor
    · have : (σ a * σ d - σ b * σ c) * x = 0 := by linear_combination σ d * h1 - σ b * h2
      exact (mul_eq_zero.1 this).resolve_left hdet
    · have : (σ a * σ d - σ b * σ c) * z = 0 := by linear_combination σ a * h2 - σ c * h1
      exact (mul_eq_zero.1 this).resolve_left hdet
  have hinj : Function.Injective Φ := by
    rintro ⟨x, z, y⟩ ⟨x', z', y'⟩ hxy
    simp only [Φ, Prod.mk.injEq] at hxy
    obtain ⟨h1, h2, h3⟩ := hxy
    obtain ⟨hx, hz⟩ := hlin (x - x') (z - z') (by linear_combination h1) (by linear_combination h2)
    have hx' : x = x' := sub_eq_zero.1 hx
    have hz' : z = z' := sub_eq_zero.1 hz
    subst hx' hz'
    have : y = y' := mul_left_cancel₀ hu (by linear_combination h3)
    rw [this]
  have hsurj : Function.Surjective Φ := Finite.injective_iff_surjective.1 hinj
  have himg : cone σ N = (cone σ M).image Φ := by
    ext w
    constructor
    · intro hw
      obtain ⟨v, rfl⟩ := hsurj w
      refine Finset.mem_image.2 ⟨v, ?_, rfl⟩
      rw [mem_cone] at hw ⊢
      obtain ⟨x, z, y⟩ := v
      refine ⟨fun h0 => hw.1 ⟨?_, ?_⟩, ?_⟩
      · obtain ⟨h0x, h0z⟩ := h0
        simp only at h0x h0z
        simp [Φ, h0x, h0z]
      · obtain ⟨h0x, h0z⟩ := h0
        simp only at h0x h0z
        simp [Φ, h0x, h0z]
      · have := rel_equation σ j hj hR x z y
        rw [hw.2] at this
        exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero 2 hu)
    · intro hw
      obtain ⟨⟨x, z, y⟩, hv, rfl⟩ := Finset.mem_image.1 hw
      rw [mem_cone] at hv ⊢
      refine ⟨fun h0 => hv.1 (hlin x z h0.1 h0.2), ?_⟩
      have := rel_equation σ j hj hR x z y
      simp only [Φ]
      rw [this, hv.2, mul_zero]
  have hcard : (cone σ M).card = (cone σ N).card := by
    rw [himg, Finset.card_image_of_injective _ hinj]
  rw [card_cone, card_cone] at hcard
  have hq : 0 < Fintype.card L' - 1 := by
    have := Fintype.one_lt_card (α := L')
    omega
  exact Nat.eq_of_mul_eq_mul_left hq hcard

end Iso

section Part1

theorem quadraticCharacter_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F] (a : F) :
    quadraticCharacter F a = quadraticChar F a := by
  unfold quadraticCharacter
  by_cases h0 : a = 0
  · simp [h0]
  · rw [if_neg h0]
    by_cases hs : ∃ x : F, x ^ 2 = a
    · rw [if_pos hs, (quadraticChar_one_iff_isSquare h0).2]
      obtain ⟨x, hx⟩ := hs
      exact ⟨x, by rw [← hx, sq]⟩
    · rw [if_neg hs, quadraticChar_neg_one_iff_not_isSquare.2]
      rintro ⟨x, hx⟩
      exact hs ⟨x, by rw [sq, hx]⟩

theorem card_sqrt {F : Type*} [Field F] [Fintype F] (h2 : (2 : F) ≠ 0) (a : F) :
    (Nat.card {y : F // y ^ 2 = a} : ℤ) = quadraticCharacter F a + 1 := by
  classical
  have hF : ringChar F ≠ 2 := by
    intro h
    have := ringChar.Nat.cast_ringChar (R := F)
    rw [h] at this
    exact h2 (by exact_mod_cast this)
  rw [quadraticCharacter_eq, ← quadraticChar_card_sqrts hF a, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Set.toFinset_ofPred]

variable {K L' : Type*} [Field K] [Field L'] [Fintype L'] (σ : K →+* L')

theorem pointCount_diag (h2 : (2 : L') ≠ 0) (f : BinaryForm K 6) :
    (pointCount σ (⟨0, f⟩ : Model K) : ℤ) = Fintype.card L' + 1 + characterSum σ f := by
  have key : ∀ x z : L', (Nat.card {y // equation σ (⟨0, f⟩ : Model K) x z y = 0} : ℤ) =
      quadraticCharacter L' (evalForm σ f x z) + 1 := by
    intro x z
    rw [← card_sqrt h2 (evalForm σ f x z)]
    congr 1
    exact Nat.card_congr (Equiv.subtypeEquivRight fun y => by
      simp [equation, evalForm_zero_form, sub_eq_zero])
  unfold pointCount characterSum
  push_cast
  rw [Finset.sum_congr rfl (fun x _ => key x 1), key 1 0, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  ring

end Part1

section Square

variable {K Ω : Type*} [Field K] [Field Ω] (σ : K →+* Ω)

def sq3 (h : BinaryForm K 3) : BinaryForm K 6 :=
  ![h 0 * h 0, 2 * h 0 * h 1, 2 * h 0 * h 2 + h 1 * h 1, 2 * h 0 * h 3 + 2 * h 1 * h 2,
    2 * h 1 * h 3 + h 2 * h 2, 2 * h 2 * h 3, h 3 * h 3]

theorem evalForm_sq3 (h : BinaryForm K 3) (x z : Ω) :
    evalForm σ (sq3 h) x z = evalForm σ h x z ^ 2 := by
  simp [evalForm, sq3, Fin.sum_univ_succ, map_ofNat]
  ring

theorem derivX_sq3 (h : BinaryForm K 3) (x : Ω) :
    derivativeX σ (sq3 h) x 1 = 2 * evalForm σ h x 1 * derivativeX σ h x 1 := by
  simp [derivativeX, evalForm, sq3, Fin.sum_univ_succ, map_ofNat]
  ring

theorem derivZ_sq3 (h : BinaryForm K 3) (z : Ω) :
    derivativeZ σ (sq3 h) 1 z = 2 * evalForm σ h 1 z * derivativeZ σ h 1 z := by
  simp [derivativeZ, evalForm, sq3, Fin.sum_univ_succ, map_ofNat]
  ring

theorem derivX_add_smul {d : ℕ} (f g : BinaryForm K d) (c : K) (x z : Ω) :
    derivativeX σ (f + c • g) x z = derivativeX σ f x z + σ c * derivativeX σ g x z := by
  simp only [derivativeX, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem derivZ_add_smul {d : ℕ} (f g : BinaryForm K d) (c : K) (x z : Ω) :
    derivativeZ σ (f + c • g) x z = derivativeZ σ f x z + σ c * derivativeZ σ g x z := by
  simp only [derivativeZ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem derivX_zero {d : ℕ} (x z : Ω) : derivativeX σ (0 : BinaryForm K d) x z = 0 := by
  simp [derivativeX]

theorem derivZ_zero {d : ℕ} (x z : Ω) : derivativeZ σ (0 : BinaryForm K d) x z = 0 := by
  simp [derivativeZ]

/-- Completing the square. -/
def csq (M : Model K) : BinaryForm K 6 := M.f + (1 / 4 : K) • sq3 M.h

theorem iso_csq (h2 : (2 : K) ≠ 0) (M : Model K) : Isomorphic M ⟨0, csq M⟩ := by
  rw [isomorphic_iff]
  refine ⟨1, 0, 0, 1, 1, (1 / 2 : K) • M.h, by simp, one_ne_zero, fun x z => ?_⟩
  set ι := algebraMap K (AlgebraicClosure K)
  have h12 : ι (1 / 2) * 2 = 1 := by
    rw [show (2 : AlgebraicClosure K) = ι 2 from (map_ofNat ι 2).symm, ← map_mul, div_mul_cancel₀ _ h2,
      map_one]
  have h14 : ι (1 / 4) = ι (1 / 2) ^ 2 := by
    rw [← map_pow]
    congr 1
    rw [div_pow]
    norm_num
  simp only [map_one, map_zero, one_mul, zero_mul, add_zero, zero_add, evalForm_zero_form,
    csq, evalForm_add, evalForm_smul, evalForm_sq3]
  constructor
  · linear_combination (evalForm ι M.h x z) * h12
  · rw [h14]
    ring

theorem smooth_csq (h2 : (2 : K) ≠ 0) (M : Model K) (hM : IsSmooth M) :
    IsSmooth (⟨0, csq M⟩ : Model K) := by
  set ι := algebraMap K (AlgebraicClosure K) with hι
  have h12 : ι (1 / 2) * 2 = 1 := by
    rw [show (2 : AlgebraicClosure K) = ι 2 from (map_ofNat ι 2).symm, ← map_mul, div_mul_cancel₀ _ h2,
      map_one]
  have h14 : ι (1 / 4) = ι (1 / 2) ^ 2 := by
    rw [← map_pow]
    congr 1
    rw [div_pow]
    norm_num
  have h2' : (2 : AlgebraicClosure K) ≠ 0 := by
    intro h
    rw [h, mul_zero] at h12
    exact zero_ne_one h12
  obtain ⟨hM1, hM2⟩ := hM
  constructor
  · intro x y hy
    by_contra hcon
    push Not at hcon
    obtain ⟨c1, c2⟩ := hcon
    simp only [equation, evalForm_zero_form, csq, evalForm_add, evalForm_smul, evalForm_sq3]
      at hy c1
    simp only [derivX_zero, csq, derivX_add_smul, derivX_sq3] at c2
    have hy0 : y = 0 := by
      have : 2 * y = 0 := by simpa using c1
      exact (mul_eq_zero.1 this).resolve_left h2'
    subst hy0
    set H := evalForm ι M.h x 1
    set y0 := -(ι (1 / 2) * H)
    have e1 : equation ι M x 1 y0 = 0 := by
      simp only [equation]
      rw [h14] at hy
      linear_combination hy + (H ^ 2 * ι (1 / 2)) * h12
    rcases hM1 x y0 e1 with h | h
    · apply h
      linear_combination (-H) * h12
    · apply h
      rw [h14] at c2
      linear_combination c2 + (H * derivativeX ι M.h x 1 * ι (1 / 2)) * h12
  · intro z y hy
    by_contra hcon
    push Not at hcon
    obtain ⟨c1, c2⟩ := hcon
    simp only [equation, evalForm_zero_form, csq, evalForm_add, evalForm_smul, evalForm_sq3]
      at hy c1
    simp only [derivZ_zero, csq, derivZ_add_smul, derivZ_sq3] at c2
    have hy0 : y = 0 := by
      have : 2 * y = 0 := by simpa using c1
      exact (mul_eq_zero.1 this).resolve_left h2'
    subst hy0
    set H := evalForm ι M.h 1 z
    set y0 := -(ι (1 / 2) * H)
    have e1 : equation ι M 1 z y0 = 0 := by
      simp only [equation]
      rw [h14] at hy
      linear_combination hy + (H ^ 2 * ι (1 / 2)) * h12
    rcases hM2 z y0 e1 with h | h
    · apply h
      linear_combination (-H) * h12
    · apply h
      rw [h14] at c2
      linear_combination c2 + (H * derivativeZ ι M.h 1 z * ι (1 / 2)) * h12

end Square

section Sextic

variable {K : Type*} [Field K]

/-- The sextic `h² + 4 f` whose roots are the Weierstrass points. -/
def FF (M : Model K) : BinaryForm K 6 := sq3 M.h + (4 : K) • M.f

variable {Ω : Type*} [Field Ω] (σ : K →+* Ω)

theorem evalForm_FF (M : Model K) (x z : Ω) :
    evalForm σ (FF M) x z = evalForm σ M.h x z ^ 2 + 4 * evalForm σ M.f x z := by
  rw [FF, evalForm_add, evalForm_smul, evalForm_sq3, map_ofNat]

theorem derivX_FF (M : Model K) (x : Ω) :
    derivativeX σ (FF M) x 1 =
      2 * evalForm σ M.h x 1 * derivativeX σ M.h x 1 + 4 * derivativeX σ M.f x 1 := by
  rw [FF, derivX_add_smul, derivX_sq3, map_ofNat]

theorem evalForm_one_zero (F : BinaryForm K 6) : evalForm σ F (1 : Ω) 0 = σ (F 6) := by
  simp [evalForm, Fin.sum_univ_succ]

theorem eval_derivative_poly1 {d : ℕ} (F : BinaryForm K d) (x : Ω) :
    (derivative (poly1 σ F)).eval x = derivativeX σ F x 1 := by
  simp only [poly1, derivative_sum, derivative_C_mul_X_pow, eval_finsetSum, eval_mul, eval_C,
    eval_pow, eval_X, derivativeX, one_pow, mul_one]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem FF_rel {M N : Model K} {a b c d u : K} {r : BinaryForm K 3} (h : Rel M N a b c d u r)
    (x z : AlgebraicClosure K) :
    evalForm (algebraMap K (AlgebraicClosure K)) (FF N)
      (algebraMap K (AlgebraicClosure K) a * x + algebraMap K (AlgebraicClosure K) b * z)
      (algebraMap K (AlgebraicClosure K) c * x + algebraMap K (AlgebraicClosure K) d * z) =
      (algebraMap K (AlgebraicClosure K) u) ^ 2 *
        evalForm (algebraMap K (AlgebraicClosure K)) (FF M) x z := by
  obtain ⟨-, -, H⟩ := h
  obtain ⟨H1, H2⟩ := H x z
  rw [evalForm_FF, evalForm_FF, H2, H1]
  ring

theorem smooth_three_roots (h2 : (2 : K) ≠ 0) (M : Model K) (hM : IsSmooth M) :
    poly1 (algebraMap K (AlgebraicClosure K)) (FF M) ≠ 0 ∧
    ∃ x₁ x₂ x₃ : AlgebraicClosure K, x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧
      evalForm (algebraMap K (AlgebraicClosure K)) (FF M) x₁ 1 = 0 ∧
      evalForm (algebraMap K (AlgebraicClosure K)) (FF M) x₂ 1 = 0 ∧
      evalForm (algebraMap K (AlgebraicClosure K)) (FF M) x₃ 1 = 0 := by
  classical
  set κ := algebraMap K (AlgebraicClosure K) with hκ
  set P := poly1 κ (FF M) with hP
  have h12 : κ (1 / 2) * 2 = 1 := by
    rw [show (2 : AlgebraicClosure K) = κ 2 from (map_ofNat κ 2).symm, ← map_mul,
      div_mul_cancel₀ _ h2, map_one]
  obtain ⟨hM1, hM2⟩ := hM
  -- the degree is at least five
  have hdeg : 5 ≤ P.natDegree := by
    by_contra hlt
    push Not at hlt
    have c5 : P.coeff 5 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have c6 : P.coeff 6 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have e5 : κ (FF M 5) = 0 := by rw [← c5]; exact (poly1_coeff κ (FF M) 5).symm
    have e6 : κ (FF M 6) = 0 := by rw [← c6]; exact (poly1_coeff κ (FF M) 6).symm
    simp only [FF, sq3, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e5 e6
    simp only [Matrix.cons_val, map_add, map_mul, map_ofNat] at e5 e6
    set y0 := -(κ (1 / 2) * κ (M.h 3))
    have hh : evalForm κ M.h (1 : AlgebraicClosure K) 0 = κ (M.h 3) := by
      simp [evalForm, Fin.sum_univ_succ]
    have hf : evalForm κ M.f (1 : AlgebraicClosure K) 0 = κ (M.f 6) := by
      simp [evalForm, Fin.sum_univ_succ]
    have dh : derivativeZ κ M.h (1 : AlgebraicClosure K) 0 = κ (M.h 2) := by
      simp [derivativeZ, Fin.sum_univ_succ]
    have df : derivativeZ κ M.f (1 : AlgebraicClosure K) 0 = κ (M.f 5) := by
      simp [derivativeZ, Fin.sum_univ_succ]
    have eq0 : equation κ M 1 0 y0 = 0 := by
      simp only [equation, hh, hf, y0]
      linear_combination (-(κ (1 / 2)) ^ 2) * e6 + (κ (M.h 3) ^ 2 * κ (1 / 2)) * h12 +
        (κ (M.f 6) * (2 * κ (1 / 2) + 1)) * h12
    rcases hM2 0 y0 eq0 with h | h
    · apply h
      rw [hh]
      linear_combination (-(κ (M.h 3))) * h12
    · apply h
      rw [dh, df]
      linear_combination (-(κ (1 / 2)) ^ 2) * e5 +
        (κ (M.h 2) * κ (M.h 3) * κ (1 / 2) + κ (M.f 5) * (2 * κ (1 / 2) + 1)) * h12
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hdeg
    omega
  refine ⟨hP0, ?_⟩
  -- no repeated roots
  have hsimple : ∀ x, ¬ 1 < P.rootMultiplicity x := by
    intro x hx
    rw [one_lt_rootMultiplicity_iff_isRoot hP0] at hx
    obtain ⟨r0, r1⟩ := hx
    rw [IsRoot, hP, poly1_eval, evalForm_FF] at r0
    rw [IsRoot, hP, eval_derivative_poly1, derivX_FF] at r1
    set H := evalForm κ M.h x 1
    set y0 := -(κ (1 / 2) * H)
    have eq0 : equation κ M x 1 y0 = 0 := by
      simp only [equation, y0]
      linear_combination (-(κ (1 / 2)) ^ 2) * r0 + (H ^ 2 * κ (1 / 2)) * h12 +
        (evalForm κ M.f x 1 * (2 * κ (1 / 2) + 1)) * h12
    rcases hM1 x y0 eq0 with h | h
    · apply h
      linear_combination (-H) * h12
    · apply h
      linear_combination (-(κ (1 / 2)) ^ 2) * r1 +
        (derivativeX κ M.h x 1 * κ (1 / 2) * H + derivativeX κ M.f x 1 * (2 * κ (1 / 2) + 1)) * h12
  -- at least three distinct roots
  have hcard : 2 < P.roots.toFinset.card := by
    by_contra hle
    push Not at hle
    have hsum := Multiset.toFinset_sum_count_eq P.roots
    have hall : ∀ a ∈ P.roots.toFinset, P.roots.count a ≤ 1 := by
      intro a _
      rw [count_roots]
      exact not_lt.1 (hsimple a)
    have := Finset.sum_le_sum hall
    rw [hsum, IsAlgClosed.card_roots_eq_natDegree] at this
    simp at this
    omega
  obtain ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, h12', h13, h23⟩ := Finset.two_lt_card.1 hcard
  refine ⟨x₁, x₂, x₃, h12', h13, h23, ?_, ?_, ?_⟩ <;>
  · rw [← poly1_eval]
    rename_i hx
    first
    | exact (mem_roots hP0).1 (Multiset.mem_toFinset.1 hx₁)
    | exact (mem_roots hP0).1 (Multiset.mem_toFinset.1 hx₂)
    | exact (mem_roots hP0).1 (Multiset.mem_toFinset.1 hx₃)

end Sextic

section Fiber

variable {K : Type*} [Field K]

noncomputable def nrm (w : AlgebraicClosure K × AlgebraicClosure K) :
    AlgebraicClosure K × AlgebraicClosure K := by
  classical
  exact if w.2 ≠ 0 then (w.1 / w.2, 1) else (1, 0)

theorem nrm_cross {w w' : AlgebraicClosure K × AlgebraicClosure K}
    (h : nrm w = nrm w') : w.1 * w'.2 = w'.1 * w.2 := by
  classical
  unfold nrm at h
  split_ifs at h with h1 h2 h2
  · rw [Prod.mk.injEq, div_eq_div_iff h1 h2] at h
    exact h.1
  · rw [Prod.mk.injEq] at h
    exact absurd h.2 one_ne_zero
  · rw [Prod.mk.injEq] at h
    exact absurd h.2.symm one_ne_zero
  · push Not at h1 h2
    rw [h1, h2]
    ring

theorem quad_zero {F : Type*} [Field F] {α β γ x₁ x₂ x₃ : F} (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃)
    (h23 : x₂ ≠ x₃) (e1 : α * x₁ ^ 2 + β * x₁ + γ = 0) (e2 : α * x₂ ^ 2 + β * x₂ + γ = 0)
    (e3 : α * x₃ ^ 2 + β * x₃ + γ = 0) : α = 0 ∧ β = 0 ∧ γ = 0 := by
  have f12 : (x₁ - x₂) * (α * (x₁ + x₂) + β) = 0 := by linear_combination e1 - e2
  have f13 : (x₁ - x₃) * (α * (x₁ + x₃) + β) = 0 := by linear_combination e1 - e3
  have g12 := (mul_eq_zero.1 f12).resolve_left (sub_ne_zero.2 h12)
  have g13 := (mul_eq_zero.1 f13).resolve_left (sub_ne_zero.2 h13)
  have k : (x₂ - x₃) * α = 0 := by linear_combination g12 - g13
  have hα := (mul_eq_zero.1 k).resolve_left (sub_ne_zero.2 h23)
  have hβ : β = 0 := by linear_combination g12 - (x₁ + x₂) * hα
  refine ⟨hα, hβ, ?_⟩
  linear_combination e1 - x₁ ^ 2 * hα - x₁ * hβ

theorem prop_of_cross {a b c d a' b' c' d' : K} (hdet : a' * d' - b' * c' ≠ 0)
    (E1 : a * c' - a' * c = 0) (E2 : b * d' - b' * d = 0)
    (E3 : a * d' + b * c' - a' * d - b' * c = 0) :
    ∃ l : K, a = l * a' ∧ b = l * b' ∧ c = l * c' ∧ d = l * d' := by
  refine ⟨(a * d' - b' * c) / (a' * d' - b' * c'), ?_, ?_, ?_, ?_⟩ <;>
    rw [div_mul_eq_mul_div, eq_div_iff hdet]
  · linear_combination (-b') * E1
  · linear_combination (-b') * E3 + a' * E2
  · linear_combination (-d') * E1
  · linear_combination (-d') * E3 + c' * E2

end Fiber

section FiberCard

theorem card_triples {α : Type*} [DecidableEq α] (Z : Finset α) (hZ : Z.card ≤ 6) :
    ((Z ×ˢ Z ×ˢ Z).filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)).card ≤ 120 := by
  have hsub : (Z ×ˢ Z ×ˢ Z).filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) ⊆
      Z.biUnion (fun w => ((Z.erase w).offDiag).image (fun q => (w, q.1, q.2))) := by
    intro t ht
    obtain ⟨w1, w2, w3⟩ := t
    simp only [Finset.mem_filter, Finset.mem_product] at ht
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_offDiag, Finset.mem_erase,
      Prod.exists, Prod.mk.injEq]
    exact ⟨w1, ht.1.1, w2, w3, ⟨⟨ht.2.1.symm, ht.1.2.1⟩, ⟨ht.2.2.1.symm, ht.1.2.2⟩, ht.2.2.2⟩,
      rfl, rfl, rfl⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ w ∈ Z, (((Z.erase w).offDiag).image (fun q => (w, q.1, q.2))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ w ∈ Z, ((Z.card - 1) * (Z.card - 1) - (Z.card - 1)) := by
        refine Finset.sum_le_sum fun w hw => ?_
        refine Finset.card_image_le.trans ?_
        rw [Finset.offDiag_card, Finset.card_erase_of_mem hw]
    _ = Z.card * ((Z.card - 1) * (Z.card - 1) - (Z.card - 1)) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 120 := by
        generalize Z.card = n at hZ ⊢
        interval_cases n <;> norm_num

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

open Classical in
noncomputable def fiberSet (M N : Model K) : Finset (K × K × K × K × K × (Fin 4 → K)) :=
  Finset.univ.filter (fun g => Rel M N g.1 g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2.1 g.2.2.2.2.2)

theorem mem_fiberSet {M N : Model K} {g : K × K × K × K × K × (Fin 4 → K)} :
    g ∈ fiberSet M N ↔ Rel M N g.1 g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2.1 g.2.2.2.2.2 := by
  classical
  simp [fiberSet]

theorem fiber_card (h2 : (2 : K) ≠ 0) (M N : Model K) (hM : IsSmooth M) :
    (fiberSet M N).card ≤ 240 * (Fintype.card K - 1) := by
  classical
  set κ := algebraMap K (AlgebraicClosure K) with hκ
  obtain ⟨hP0, x₁, x₂, x₃, h12, h13, h23, r1, r2, r3⟩ := smooth_three_roots h2 M hM
  obtain ⟨x0, hx0⟩ : ∃ x0, evalForm κ (FF M) x0 1 ≠ 0 := by
    obtain ⟨x0, hx0⟩ := Infinite.exists_notMem_finset (poly1 κ (FF M)).roots.toFinset
    refine ⟨x0, fun h => hx0 ?_⟩
    rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot, poly1_eval]
    exact h
  set S := fiberSet M N with hS
  rcases S.eq_empty_or_nonempty with hSe | ⟨g0, hg0⟩
  · rw [hSe]
    simp
  have h2b : (2 : AlgebraicClosure K) ≠ 0 := by
    rw [← map_ofNat κ 2]
    exact (map_ne_zero κ).2 h2
  have hPN : poly1 κ (FF N) ≠ 0 := by
    intro h0
    have hrel := mem_fiberSet.1 hg0
    have hFN : FF N = 0 := by
      funext i
      have := congrArg (fun P => P.coeff i) h0
      simp only [poly1_coeff, coeff_zero] at this
      exact (map_eq_zero κ).1 this
    have := FF_rel hrel x0 1
    rw [hFN, evalForm_zero_form] at this
    exact hx0 ((mul_eq_zero.1 this.symm).resolve_left
      (pow_ne_zero 2 ((map_ne_zero κ).2 hrel.2.1)))
  set Z : Finset (AlgebraicClosure K × AlgebraicClosure K) :=
    (poly1 κ (FF N)).roots.toFinset.image (fun x => (x, (1 : AlgebraicClosure K))) ∪
      (if FF N 6 = 0 then {((1 : AlgebraicClosure K), (0 : AlgebraicClosure K))} else ∅)
    with hZ
  have hZc : Z.card ≤ 6 := by
    by_cases h6 : FF N 6 = 0
    · have hdeg : (poly1 κ (FF N)).natDegree ≤ 5 := by
        have hle := poly1_natDegree_le κ (FF N)
        by_contra hgt
        have h6' : (poly1 κ (FF N)).natDegree = 6 := by omega
        have hc : (poly1 κ (FF N)).coeff 6 = κ (FF N 6) := poly1_coeff κ (FF N) 6
        have hlc : (poly1 κ (FF N)).leadingCoeff = 0 := by
          rw [leadingCoeff, h6', hc, h6, map_zero]
        exact hPN (leadingCoeff_eq_zero.1 hlc)
      rw [hZ, if_pos h6]
      calc _ ≤ _ := Finset.card_union_le _ _
        _ ≤ 5 + 1 := by
          gcongr
          · exact Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans
              ((card_roots' _).trans hdeg))
          · simp
    · rw [hZ, if_neg h6, Finset.union_empty]
      exact Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans
        ((card_roots' _).trans (poly1_natDegree_le κ (FF N))))
  have hdetx : ∀ {a b c d : K}, a * d - b * c ≠ 0 → ∀ x y : AlgebraicClosure K,
      (κ a * x + κ b) * (κ c * y + κ d) = (κ a * y + κ b) * (κ c * x + κ d) → x = y := by
    intro a b c d hdet x y h
    have hk : κ (a * d - b * c) * (x - y) = 0 := by
      rw [map_sub, map_mul, map_mul]
      linear_combination h
    exact sub_eq_zero.1 ((mul_eq_zero.1 hk).resolve_left ((map_ne_zero κ).2 hdet))
  have hmemZ : ∀ {a b c d u : K} {r : BinaryForm K 3}, Rel M N a b c d u r → ∀ x,
      evalForm κ (FF M) x 1 = 0 → nrm (κ a * x + κ b, κ c * x + κ d) ∈ Z := by
    intro a b c d u r hrel x hx
    have hF := FF_rel hrel x 1
    rw [hx, mul_zero, mul_one, mul_one] at hF
    have hdet := hrel.1
    unfold nrm
    by_cases hw2 : κ c * x + κ d = 0
    · rw [if_neg (not_not.2 hw2)]
      have hw1 : κ a * x + κ b ≠ 0 := by
        intro hw1
        apply hdet
        apply κ.injective
        rw [map_sub, map_mul, map_mul, map_zero]
        linear_combination (κ a) * hw2 - (κ c) * hw1
      have := evalForm_smul_args κ (FF N) (κ a * x + κ b) 1 0
      rw [mul_one, mul_zero] at this
      rw [hw2] at hF
      rw [hF, evalForm_one_zero] at this
      have h6 : κ (FF N 6) = 0 :=
        (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ hw1)
      have h6' : FF N 6 = 0 := (map_eq_zero κ).1 h6
      rw [hZ, if_pos h6']
      simp
    · rw [if_pos hw2]
      have := evalForm_smul_args κ (FF N) (κ c * x + κ d) ((κ a * x + κ b) / (κ c * x + κ d)) 1
      rw [mul_div_cancel₀ _ hw2, mul_one, hF] at this
      have hroot : evalForm κ (FF N) ((κ a * x + κ b) / (κ c * x + κ d)) 1 = 0 :=
        (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ hw2)
      rw [hZ]
      apply Finset.mem_union_left
      exact Finset.mem_image.2 ⟨_, Multiset.mem_toFinset.2 ((mem_roots hPN).2
        (by rw [IsRoot, poly1_eval]; exact hroot)), rfl⟩
  -- the projection to the matrix
  let πA : K × K × K × K × K × (Fin 4 → K) → K × K × K × K := fun g => (g.1, g.2.1, g.2.2.1, g.2.2.2.1)
  let Av : K × K × K × K → AlgebraicClosure K → AlgebraicClosure K × AlgebraicClosure K :=
    fun A x => (κ A.1 * x + κ A.2.1, κ A.2.2.1 * x + κ A.2.2.2)
  let τ : K × K × K × K → (AlgebraicClosure K × AlgebraicClosure K) ×
      (AlgebraicClosure K × AlgebraicClosure K) × (AlgebraicClosure K × AlgebraicClosure K) :=
    fun A => (nrm (Av A x₁), nrm (Av A x₂), nrm (Av A x₃))
  set SA := S.image πA with hSA
  have hSArel : ∀ A ∈ SA, ∃ u r, Rel M N A.1 A.2.1 A.2.2.1 A.2.2.2 u r := by
    intro A hA
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hA
    exact ⟨g.2.2.2.2.1, g.2.2.2.2.2, mem_fiberSet.1 hg⟩
  -- count the matrices
  have hSAcard : SA.card ≤ (Fintype.card K - 1) * 120 := by
    have himg : SA.image τ ⊆
        (Z ×ˢ Z ×ˢ Z).filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) := by
      intro t ht
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 ht
      obtain ⟨u, r, hrel⟩ := hSArel A hA
      obtain ⟨a, b, c, d⟩ := A
      have hdet := hrel.1
      simp only [Finset.mem_filter, Finset.mem_product, τ, Av]
      refine ⟨⟨hmemZ hrel x₁ r1, hmemZ hrel x₂ r2, hmemZ hrel x₃ r3⟩, ?_, ?_, ?_⟩
      · intro h
        exact h12 (hdetx hdet _ _ (nrm_cross h))
      · intro h
        exact h13 (hdetx hdet _ _ (nrm_cross h))
      · intro h
        exact h23 (hdetx hdet _ _ (nrm_cross h))
    have hfib : ∀ t ∈ SA.image τ, (SA.filter (fun A => τ A = t)).card ≤ Fintype.card K - 1 := by
      intro t _
      rcases (SA.filter (fun A => τ A = t)).eq_empty_or_nonempty with he | ⟨A0, hA0⟩
      · rw [he]
        simp
      rw [Finset.mem_filter] at hA0
      obtain ⟨u0, r0, hrel0⟩ := hSArel A0 hA0.1
      obtain ⟨a', b', c', d'⟩ := A0
      have hdet0 := hrel0.1
      have hsub : SA.filter (fun A => τ A = t) ⊆
          (Finset.univ.filter (fun l : K => l ≠ 0)).image
            (fun l => (l * a', l * b', l * c', l * d')) := by
        intro A hA
        rw [Finset.mem_filter] at hA
        obtain ⟨u, r, hrel⟩ := hSArel A hA.1
        obtain ⟨a, b, c, d⟩ := A
        have hdet := hrel.1
        have hτ : τ (a, b, c, d) = τ (a', b', c', d') := hA.2.trans hA0.2.symm
        simp only [τ, Av, Prod.mk.injEq] at hτ
        obtain ⟨q1, q2, q3⟩ := hτ
        have quad : ∀ x : AlgebraicClosure K,
            (κ a * x + κ b) * (κ c' * x + κ d') = (κ a' * x + κ b') * (κ c * x + κ d) →
            κ (a * c' - a' * c) * x ^ 2 + κ (a * d' + b * c' - a' * d - b' * c) * x +
              κ (b * d' - b' * d) = 0 := by
          intro x hx
          simp only [map_sub, map_add, map_mul]
          linear_combination hx
        obtain ⟨e1, e2, e3⟩ := quad_zero h12 h13 h23 (quad x₁ (nrm_cross q1))
          (quad x₂ (nrm_cross q2)) (quad x₃ (nrm_cross q3))
        obtain ⟨l, hla, hlb, hlc, hld⟩ := prop_of_cross hdet0 ((map_eq_zero κ).1 e1)
          ((map_eq_zero κ).1 e3) ((map_eq_zero κ).1 e2)
        have hl : l ≠ 0 := by
          rintro rfl
          apply hdet
          rw [hla, hlb, hlc, hld]
          ring
        refine Finset.mem_image.2 ⟨l, by simp [hl], ?_⟩
        rw [hla, hlb, hlc, hld]
      refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
      rw [Finset.filter_ne' Finset.univ (0 : K), Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ]
    calc SA.card ≤ (Fintype.card K - 1) * (SA.image τ).card :=
          Finset.card_le_mul_card_image (f := τ) SA _ hfib
      _ ≤ (Fintype.card K - 1) * 120 := by
          gcongr
          exact (Finset.card_le_card himg).trans (card_triples Z hZc)
  -- for a fixed matrix at most two elements of the fibre
  have hS2 : ∀ A ∈ S.image πA, (S.filter (fun g => πA g = A)).card ≤ 2 := by
    intro A _
    rcases (S.filter (fun g => πA g = A)).eq_empty_or_nonempty with he | ⟨g1, hg1⟩
    · rw [he]
      simp
    rw [Finset.mem_filter] at hg1
    have hrel1 := mem_fiberSet.1 hg1.1
    have hsub : (S.filter (fun g => πA g = A)).image (fun g => g.2.2.2.2.1) ⊆
        {g1.2.2.2.2.1, -g1.2.2.2.2.1} := by
      intro u hu
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hu
      rw [Finset.mem_filter] at hg
      have hrel := mem_fiberSet.1 hg.1
      have hA : πA g = πA g1 := hg.2.trans hg1.2.symm
      simp only [πA, Prod.mk.injEq] at hA
      obtain ⟨ha, hb, hc, hd⟩ := hA
      have f1 := FF_rel hrel x0 1
      have f2 := FF_rel hrel1 x0 1
      rw [ha, hb, hc, hd, f2] at f1
      have hsq : κ (g.2.2.2.2.1 ^ 2 - g1.2.2.2.2.1 ^ 2) = 0 := by
        rw [map_sub, map_pow, map_pow]
        have := mul_right_cancel₀ hx0 f1
        linear_combination -this
      have hsq' := (map_eq_zero κ).1 hsq
      have : (g.2.2.2.2.1 - g1.2.2.2.2.1) * (g.2.2.2.2.1 + g1.2.2.2.2.1) = 0 := by
        linear_combination hsq'
      rcases mul_eq_zero.1 this with h | h
      · simp [sub_eq_zero.1 h]
      · simp [eq_neg_of_add_eq_zero_left h]
    have hinj : Set.InjOn (fun g : K × K × K × K × K × (Fin 4 → K) => g.2.2.2.2.1)
        (S.filter (fun g => πA g = A) : Set _) := by
      rintro ⟨a, b, c, d, u, r⟩ hg ⟨a', b', c', d', u', r'⟩ hg' hu
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hg hg'
      simp only at hu
      subst hu
      have hA : πA (a, b, c, d, u, r) = πA (a', b', c', d', u, r') := hg.2.trans hg'.2.symm
      simp only [πA, Prod.mk.injEq] at hA
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hA
      have hrel := mem_fiberSet.1 hg.1
      have hrel' := mem_fiberSet.1 hg'.1
      have hr : r = r' := by
        refine form_eq_of_eval κ r r' fun x => ?_
        have e := (hrel.2.2 x 1).1
        have e' := (hrel'.2.2 x 1).1
        simp only at e e'
        rw [e] at e'
        have : 2 * (evalForm κ r x 1 - evalForm κ r' x 1) = 0 := by linear_combination -e'
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h2b)
      rw [hr]
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  calc S.card ≤ 2 * (S.image πA).card := Finset.card_le_mul_card_image (f := πA) S 2 hS2
    _ ≤ 2 * ((Fintype.card K - 1) * 120) := by
        gcongr
    _ = 240 * (Fintype.card K - 1) := by ring

end FiberCard

section Action

variable {K : Type*} [Field K]

theorem exists_target (M : Model K) {a b c d u : K} (hdet : a * d - b * c ≠ 0) (hu : u ≠ 0)
    (r : BinaryForm K 3) : ∃ N : Model K, Rel M N a b c d u r := by
  set κ := algebraMap K (AlgebraicClosure K) with hκ
  have hke : κ a * κ d - κ b * κ c ≠ 0 := by
    rw [← map_mul, ← map_mul, ← map_sub]
    exact (map_ne_zero κ).2 hdet
  set e := a * d - b * c with he
  let Hf : AlgebraicClosure K → AlgebraicClosure K → AlgebraicClosure K :=
    fun x z => κ u * evalForm κ M.h x z - 2 * evalForm κ r x z
  have hH : Hf ∈ Rep κ 3 :=
    rep_sub (rep_smul u (rep_form M.h))
      (rep_congr (rep_smul 2 (rep_form r)) fun x z => by beta_reduce; rw [map_ofNat])
  let Ff : AlgebraicClosure K → AlgebraicClosure K → AlgebraicClosure K :=
    fun x z => κ u ^ 2 * evalForm κ M.f x z + evalForm κ r x z ^ 2 + Hf x z * evalForm κ r x z
  have hF : Ff ∈ Rep κ 6 := by
    have h1 : (fun x z => κ u ^ 2 * evalForm κ M.f x z) ∈ Rep κ 6 :=
      rep_congr (rep_smul (u ^ 2) (rep_form M.f)) fun x z => by beta_reduce; rw [map_pow]
    have h2 : (fun x z => evalForm κ r x z * evalForm κ r x z) ∈ Rep κ 6 :=
      rep_mul (rep_form r) (rep_form r)
    have h3 : (fun x z => Hf x z * evalForm κ r x z) ∈ Rep κ 6 := rep_mul hH (rep_form r)
    exact rep_congr (rep_add (rep_add h1 h2) h3) fun x z => by beta_reduce; ring
  obtain ⟨Nh, hNh⟩ := rep_comp (d / e) (-b / e) (-c / e) (a / e) hH
  obtain ⟨Nf, hNf⟩ := rep_comp (d / e) (-b / e) (-c / e) (a / e) hF
  refine ⟨⟨Nh, Nf⟩, hdet, hu, fun x z => ?_⟩
  have hinv1 : κ (d / e) * (κ a * x + κ b * z) + κ (-b / e) * (κ c * x + κ d * z) = x := by
    simp only [map_div₀, map_neg, he, map_sub, map_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hke]
    ring
  have hinv2 : κ (-c / e) * (κ a * x + κ b * z) + κ (a / e) * (κ c * x + κ d * z) = z := by
    simp only [map_div₀, map_neg, he, map_sub, map_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hke]
    ring
  have eh : evalForm κ Nh (κ a * x + κ b * z) (κ c * x + κ d * z) = Hf x z := by
    rw [← hNh]
    beta_reduce
    rw [hinv1, hinv2]
  have ef : evalForm κ Nf (κ a * x + κ b * z) (κ c * x + κ d * z) = Ff x z := by
    rw [← hNf]
    beta_reduce
    rw [hinv1, hinv2]
  simp only
  rw [eh, ef]
  exact ⟨rfl, rfl⟩

theorem rel_trans {M1 M2 N : Model K} {a1 b1 c1 d1 u1 a2 b2 c2 d2 u2 : K}
    {r1 r2 : BinaryForm K 3} (h1 : Rel M1 N a1 b1 c1 d1 u1 r1) (h2 : Rel M2 N a2 b2 c2 d2 u2 r2) :
    Isomorphic M1 M2 := by
  set κ := algebraMap K (AlgebraicClosure K) with hκ
  obtain ⟨hd1, hu1, H1⟩ := h1
  obtain ⟨hd2, hu2, H2⟩ := h2
  set e2 := a2 * d2 - b2 * c2 with he2
  set a := (d2 * a1 - b2 * c1) / e2
  set b := (d2 * b1 - b2 * d1) / e2
  set c := (a2 * c1 - c2 * a1) / e2
  set d := (a2 * d1 - c2 * b1) / e2
  have hdet : a * d - b * c ≠ 0 := by
    have : a * d - b * c = (a1 * d1 - b1 * c1) / e2 := by
      simp only [a, b, c, d]
      field_simp
      ring
    rw [this]
    exact div_ne_zero hd1 hd2
  have hsR : (fun x z => κ (1 / u2) * (evalForm κ r1 x z -
      evalForm κ r2 (κ a * x + κ b * z) (κ c * x + κ d * z))) ∈ Rep κ 3 :=
    rep_smul (1 / u2) (rep_sub (rep_form r1) (rep_comp a b c d (rep_form r2)))
  obtain ⟨r, hr⟩ := hsR
  rw [isomorphic_iff]
  refine ⟨a, b, c, d, u1 / u2, r, hdet, div_ne_zero hu1 hu2, fun x z => ?_⟩
  dsimp only
  set w1 := κ a * x + κ b * z with hw1
  set w2 := κ c * x + κ d * z with hw2
  have hk2 : κ e2 ≠ 0 := (map_ne_zero κ).2 hd2
  have key1 : κ a2 * w1 + κ b2 * w2 = κ a1 * x + κ b1 * z := by
    simp only [hw1, hw2, a, b, c, d, map_div₀, map_sub, map_mul]
    field_simp
    rw [he2]
    simp only [map_sub, map_mul]
    ring
  have key2 : κ c2 * w1 + κ d2 * w2 = κ c1 * x + κ d1 * z := by
    simp only [hw1, hw2, a, b, c, d, map_div₀, map_sub, map_mul]
    field_simp
    rw [he2]
    simp only [map_sub, map_mul]
    ring
  obtain ⟨E1, E2⟩ := H2 w1 w2
  obtain ⟨E3, E4⟩ := H1 x z
  rw [key1, key2] at E1 E2
  have hiu : κ (1 / u2) * κ u2 = 1 := by
    rw [← map_mul, one_div, inv_mul_cancel₀ hu2, map_one]
  have hU : κ (u1 / u2) = κ u1 * κ (1 / u2) := by
    rw [← map_mul, mul_one_div]
  rw [← hr x z, hU]
  set iu := κ (1 / u2)
  set P := evalForm κ M2.h w1 w2
  set Q := evalForm κ M2.f w1 w2
  set Hn := evalForm κ N.h (κ a1 * x + κ b1 * z) (κ c1 * x + κ d1 * z)
  have hP : P = iu * (Hn + 2 * evalForm κ r2 w1 w2) := by
    linear_combination (-P) * hiu - iu * E1
  have hQ : Q = iu ^ 2 * (evalForm κ N.f (κ a1 * x + κ b1 * z) (κ c1 * x + κ d1 * z) -
      evalForm κ r2 w1 w2 ^ 2 - Hn * evalForm κ r2 w1 w2) := by
    linear_combination (-Q * (iu * κ u2 + 1)) * hiu - iu ^ 2 * E2
  constructor
  · rw [hP]
    linear_combination iu * E3
  · rw [hQ, hP]
    linear_combination iu ^ 2 * E4

theorem iso_trans {M1 M2 N : Model K} (h1 : Isomorphic M1 N) (h2 : Isomorphic M2 N) :
    Isomorphic M1 M2 := by
  obtain ⟨a1, b1, c1, d1, u1, r1, h1⟩ := (isomorphic_iff _ _).1 h1
  obtain ⟨a2, b2, c2, d2, u2, r2, h2⟩ := (isomorphic_iff _ _).1 h2
  exact rel_trans h1 h2

end Action

section Orbit

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

open Classical in
theorem orbit_big (h2 : (2 : K) ≠ 0) (M : Model K) (hM : IsSmooth M) [Fintype (Model K)] :
    Fintype.card (GL (Fin 2) K) * ((Fintype.card K - 1) * Fintype.card K ^ 4) ≤
      240 * (Fintype.card K - 1) * (Finset.univ.filter (Isomorphic M)).card := by
  classical
  set Dom : Finset (GL (Fin 2) K × K × (Fin 4 → K)) :=
    (Finset.univ : Finset (GL (Fin 2) K)) ×ˢ
      ((Finset.univ.filter (fun u : K => u ≠ 0)) ×ˢ (Finset.univ : Finset (Fin 4 → K)))
    with hDom
  have hcardDom : Dom.card = Fintype.card (GL (Fin 2) K) *
      ((Fintype.card K - 1) * Fintype.card K ^ 4) := by
    rw [hDom, Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Finset.filter_ne' Finset.univ (0 : K),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  let φ : GL (Fin 2) K × K × (Fin 4 → K) → K × K × K × K × K × (Fin 4 → K) := fun x =>
    ((x.1 : Matrix (Fin 2) (Fin 2) K) 0 0, (x.1 : Matrix (Fin 2) (Fin 2) K) 0 1,
      (x.1 : Matrix (Fin 2) (Fin 2) K) 1 0, (x.1 : Matrix (Fin 2) (Fin 2) K) 1 1, x.2.1, x.2.2)
  have hφdet : ∀ x : GL (Fin 2) K × K × (Fin 4 → K),
      (φ x).1 * (φ x).2.2.2.1 - (φ x).2.1 * (φ x).2.2.1 ≠ 0 := by
    intro x
    have h := (Matrix.isUnit_iff_isUnit_det _).1 x.1.isUnit
    rw [Matrix.det_fin_two] at h
    exact h.ne_zero
  have hφinj : Function.Injective φ := by
    rintro ⟨A, u, r⟩ ⟨A', u', r'⟩ h
    simp only [φ, Prod.mk.injEq] at h
    obtain ⟨h00, h01, h10, h11, hu, hr⟩ := h
    have hA : A = A' := by
      ext i j
      fin_cases i <;> fin_cases j <;> assumption
    rw [hA, hu, hr]
  have hex : ∀ x ∈ Dom, ∃ N : Model K, Rel M N (φ x).1 (φ x).2.1 (φ x).2.2.1 (φ x).2.2.2.1
      (φ x).2.2.2.2.1 (φ x).2.2.2.2.2 := by
    intro x hx
    rw [hDom, Finset.mem_product, Finset.mem_product, Finset.mem_filter] at hx
    exact exists_target M (hφdet x) hx.2.1.2 _
  let Ψ : GL (Fin 2) K × K × (Fin 4 → K) → Model K := fun x =>
    if hx : x ∈ Dom then Classical.choose (hex x hx) else M
  have hΨ : ∀ x ∈ Dom, Rel M (Ψ x) (φ x).1 (φ x).2.1 (φ x).2.2.1 (φ x).2.2.2.1
      (φ x).2.2.2.2.1 (φ x).2.2.2.2.2 := by
    intro x hx
    simp only [Ψ, dif_pos hx]
    exact Classical.choose_spec (hex x hx)
  have hfib : ∀ N ∈ Dom.image Ψ, (Dom.filter (fun x => Ψ x = N)).card ≤
      240 * (Fintype.card K - 1) := by
    intro N _
    refine le_trans ?_ (fiber_card h2 M N hM)
    refine Finset.card_le_card_of_injOn φ ?_ hφinj.injOn
    intro x hx
    rw [Finset.mem_coe, Finset.mem_filter] at hx
    rw [Finset.mem_coe, mem_fiberSet]
    have := hΨ x hx.1
    rw [hx.2] at this
    exact this
  have himg : Dom.image Ψ ⊆ Finset.univ.filter (Isomorphic M) := by
    intro N hN
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hN
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (isomorphic_iff _ _).2 ⟨_, _, _, _, _, _, hΨ x hx⟩⟩
  rw [← hcardDom]
  calc Dom.card ≤ 240 * (Fintype.card K - 1) * (Dom.image Ψ).card :=
        Finset.card_le_mul_card_image (f := Ψ) Dom _ hfib
    _ ≤ 240 * (Fintype.card K - 1) * (Finset.univ.filter (Isomorphic M)).card := by
        gcongr

end Orbit

section Main

variable {p : ℕ} [Fact p.Prime]

theorem two_ne_zero_zmod (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h')

theorem exists_emb {L : Type*} [Field L] [Fintype L] (ι : ZMod p →+* L) :
    ∃ j : L →+* AlgebraicClosure (ZMod p), ∀ a, j (ι a) = algebraMap (ZMod p) _ a := by
  letI := ι.toAlgebra
  haveI : Module.Finite (ZMod p) L := Module.Finite.of_finite
  haveI : Algebra.IsAlgebraic (ZMod p) L := Algebra.IsAlgebraic.of_finite (ZMod p) L
  exact ⟨(IsAlgClosed.lift : L →ₐ[ZMod p] AlgebraicClosure (ZMod p)).toRingHom,
    fun a => (IsAlgClosed.lift : L →ₐ[ZMod p] AlgebraicClosure (ZMod p)).commutes a⟩

theorem part1 {L : Type*} [Field L] [Fintype L] (ι : ZMod p →+* L)
    (hL : Fintype.card L = p ^ 2) (hp : p ≠ 2) (t : ℤ) (M : Model (ZMod p)) (hM : IsSmooth M) :
    HasWeilCoefficients ι 0 (2 * (p : ℤ) - t ^ 2) M ↔
        ∃ f : BinaryForm (ZMod p) 6, IsSmooth (⟨0, f⟩ : Model (ZMod p)) ∧
          Isomorphic M ⟨0, f⟩ ∧ characterSum (RingHom.id (ZMod p)) f = 0 ∧
          characterSum ι f = 4 * (p : ℤ) - 2 * t ^ 2 := by
  have h2 := two_ne_zero_zmod hp
  have h2L : (2 : L) ≠ 0 := by
    rw [← map_ofNat ι 2]
    exact (map_ne_zero ι).2 h2
  obtain ⟨j, hj⟩ := exists_emb ι
  have pcK : ∀ {M N : Model (ZMod p)}, Isomorphic M N →
      pointCount (RingHom.id _) M = pointCount (RingHom.id _) N :=
    fun h => pointCount_eq (RingHom.id _) (algebraMap _ _) (fun _ => rfl) h
  have pcL : ∀ {M N : Model (ZMod p)}, Isomorphic M N → pointCount ι M = pointCount ι N :=
    fun h => pointCount_eq ι j hj h
  have dK := pointCount_diag (RingHom.id (ZMod p)) h2
  have dL := pointCount_diag ι h2L
  simp only [ZMod.card] at dK
  simp only [hL] at dL
  simp only [HasWeilCoefficients, ZMod.card]
  constructor
  · rintro ⟨hK, hLw⟩
    refine ⟨csq M, smooth_csq h2 M hM, iso_csq h2 M, ?_, ?_⟩
    · have := dK (csq M)
      rw [← pcK (iso_csq h2 M), hK] at this
      linarith
    · have := dL (csq M)
      rw [← pcL (iso_csq h2 M), hLw] at this
      push_cast at this
      linarith
  · rintro ⟨f, -, hiso, hcK, hcL⟩
    constructor
    · rw [pcK hiso, dK f, hcK]
      try ring
    · rw [pcL hiso, dL f, hcL]
      push_cast
      ring

def modelEquiv (K : Type*) [Field K] : Model K ≃ (Fin 4 → K) × (Fin 7 → K) where
  toFun M := (M.h, M.f)
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_model : Nat.card (Model (ZMod p)) = p ^ 11 := by
  rw [Nat.card_congr (modelEquiv _), Nat.card_prod, Nat.card_fun, Nat.card_fun]
  simp
  ring

theorem classCount_le {L : Type*} [Field L] [Fintype L] (ι : ZMod p →+* L) (a₁ a₂ : ℤ) :
    classCount ι a₁ a₂ ≤ p ^ 11 := by
  have : Finite (Model (ZMod p)) := Finite.of_equiv _ (modelEquiv _).symm
  have : Finite (WeilModels ι a₁ a₂) := Subtype.finite
  unfold classCount
  calc Nat.card (Quot _) ≤ Nat.card (WeilModels ι a₁ a₂) :=
        Nat.card_le_card_of_surjective _ Quot.mk_surjective
    _ ≤ Nat.card (Model (ZMod p)) := Finite.card_subtype_le _
    _ = p ^ 11 := card_model

theorem part2b {L : Type*} [Field L] [Fintype L] (ι : ZMod p →+* L) (hp : p ≠ 2)
    (a₁ a₂ : ℤ) :
    classCount ι a₁ a₂ * ((p ^ 2 - 1) * (p ^ 2 - p)) ≤ 240 * p ^ 7 := by
  classical
  have h2 := two_ne_zero_zmod hp
  letI : Fintype (Model (ZMod p)) := Fintype.ofEquiv _ (modelEquiv _).symm
  have : Finite (WeilModels ι a₁ a₂) := Subtype.finite
  letI : Fintype (Quot (fun M N : WeilModels ι a₁ a₂ => Isomorphic M.val N.val)) :=
    Fintype.ofFinite _
  set Q := Quot (fun M N : WeilModels ι a₁ a₂ => Isomorphic M.val N.val) with hQ
  let O : Model (ZMod p) → Finset (Model (ZMod p)) := fun M => Finset.univ.filter (Isomorphic M)
  let rep : Q → Model (ZMod p) := fun c => (Quot.out c).val
  have hdisj : (Set.univ : Set Q).PairwiseDisjoint (fun c => O (rep c)) := by
    intro c _ c' _ hcc'
    rw [Function.onFun, Finset.disjoint_left]
    intro N hN hN'
    simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at hN hN'
    apply hcc'
    rw [← Quot.out_eq c, ← Quot.out_eq c']
    exact Quot.sound (iso_trans hN hN')
  have hsum : ∑ c : Q, (O (rep c)).card ≤ p ^ 11 := by
    rw [← Finset.card_biUnion (fun c _ c' _ h => hdisj (Set.mem_univ c) (Set.mem_univ c') h)]
    calc _ ≤ (Finset.univ : Finset (Model (ZMod p))).card := Finset.card_le_univ _
      _ = p ^ 11 := by rw [Finset.card_univ, ← Nat.card_eq_fintype_card, card_model]
  have hbig : ∀ c : Q, Fintype.card (GL (Fin 2) (ZMod p)) * ((p - 1) * p ^ 4) ≤
      240 * (p - 1) * (O (rep c)).card := by
    intro c
    have hsm : IsSmooth (rep c) := (Quot.out c).property.1
    have := orbit_big h2 (rep c) hsm
    simpa [ZMod.card] using this
  have hGL : Fintype.card (GL (Fin 2) (ZMod p)) = (p ^ 2 - 1) * (p ^ 2 - p) := by
    rw [← Nat.card_eq_fintype_card, Matrix.card_GL_field]
    simp [Fin.prod_univ_two, ZMod.card]
  have hcc : classCount ι a₁ a₂ = Fintype.card Q := by
    unfold classCount
    exact Nat.card_eq_fintype_card
  have htot : Fintype.card Q * (Fintype.card (GL (Fin 2) (ZMod p)) * ((p - 1) * p ^ 4)) ≤
      240 * (p - 1) * p ^ 11 := by
    calc Fintype.card Q * (Fintype.card (GL (Fin 2) (ZMod p)) * ((p - 1) * p ^ 4))
        = ∑ c : Q, Fintype.card (GL (Fin 2) (ZMod p)) * ((p - 1) * p ^ 4) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ ∑ c : Q, 240 * (p - 1) * (O (rep c)).card := Finset.sum_le_sum fun c _ => hbig c
      _ = 240 * (p - 1) * ∑ c : Q, (O (rep c)).card := by rw [Finset.mul_sum]
      _ ≤ 240 * (p - 1) * p ^ 11 := by gcongr
  have hp1 : 0 < (p - 1) * p ^ 4 := by
    have := (Fact.out : p.Prime).two_le
    exact Nat.mul_pos (by omega) (by positivity)
  rw [hcc, ← hGL]
  refine Nat.le_of_mul_le_mul_right ?_ hp1
  calc Fintype.card Q * Fintype.card (GL (Fin 2) (ZMod p)) * ((p - 1) * p ^ 4)
      = Fintype.card Q * (Fintype.card (GL (Fin 2) (ZMod p)) * ((p - 1) * p ^ 4)) := by ring
    _ ≤ 240 * (p - 1) * p ^ 11 := htot
    _ = 240 * p ^ 7 * ((p - 1) * p ^ 4) := by ring

end Main

end OMA.P512692

open OMA.P512692 in
theorem OMA.solution : type_of% @OMA.S_mo_512692.main := by
  intro p _ L _ _ ι hL
  refine ⟨fun hp t M hM => part1 ι hL hp t M hM, fun a₁ a₂ _ =>
    ⟨classCount_le ι a₁ a₂, fun hp => part2b ι hp a₁ a₂⟩⟩
