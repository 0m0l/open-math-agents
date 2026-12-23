import OMAStatements.S_mo_311551

namespace OMA.S_mo_311551

open Matrix Finset
open scoped Matrix

private abbrev V := Fin 40
private abbrev M := Matrix V V ℝ
private abbrev P := M × M

private def J : M := Matrix.of (fun _ _ => 1)

private def rows0 : Fin 40 → ℕ := ![
  15061803120, 157073089680, 587410321680, 346421471760, 8175,
  963955392593, 120494424113, 314146178066, 210865246228, 572348516376,
  628292354194, 180741636632, 301236060436, 4177935, 962307597185,
  122138164225, 314757886530, 211042707652, 571584030024, 627677669666,
  181504585896, 301058893348, 2139095055, 120283726721, 962085723137,
  627339055682, 301726451908, 180931872072, 313572755746, 571369754792,
  210525849124, 1095216660495, 12616926081, 6681009153, 140201202242,
  552315488452, 278141764936, 20553287970, 71221465256, 37095228964
]
private def rows1 : Fin 40 → ℕ := ![
  4133150, 157072499245, 314757366859, 627677628551, 15061750241,
  344269071058, 567272555700, 172908251256, 962307563025, 44033125666,
  71410273092, 21760673672, 122138190097, 554136949282, 146071467076,
  277165144200, 210864850977, 586850575489, 301792985665, 301238077473,
  586676732481, 211600024705, 343926932498, 172424774168, 568156891156,
  43424301442, 22190235976, 72059289892, 555700262978, 278443725864,
  146987553412, 168176026642, 320312780820, 626025841176, 242750330946,
  365115347588, 610025935912, 845045383554, 726391357732, 489912672584
]

private def edge (r : V → ℕ) (a b : V) : Bool := (r a).testBit b.val

private def adj (r : V → ℕ) : M :=
  Matrix.of fun a b => if edge r a b then 1 else 0

private def common (r : V → ℕ) (a b : V) : Finset V :=
  univ.filter fun i => edge r a i && edge r b i

private def wedgeCount (r : V → ℕ) (a b : V) : ℕ :=
  (common r a b).sum fun i => ((common r a b).filter fun j => edge r i j).card

private def triple (r : V → ℕ) (a b c : V) : Finset V :=
  univ.filter fun i => (r a &&& r b &&& r c).testBit i.val

private structure DataSpec (r : V → ℕ) : Prop where
  symm : ∀ a b, edge r a b = edge r b a
  diag : ∀ a, edge r a a = false
  degree : ∀ a, (univ.filter fun b => edge r a b).card = 12
  pair : ∀ a b, (common r a b).card = if a = b then 12 else if edge r a b then 2 else 4
  wedge : ∀ a b, wedgeCount r a b = if a = b then 24 else if edge r a b then 2 else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem data0 : DataSpec rows0 :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem data1 : DataSpec rows1 :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

private abbrev A : M := adj rows0
private abbrev B : M := adj rows1

private theorem adj_conditions {r : V → ℕ} (h : DataSpec r) : IsAdjacency (adj r) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext a b
    simp [adj, Matrix.transpose_apply, h.symm a b]
  · intro a
    simp [adj, h.diag]
  · intro a b
    by_cases e : edge r a b <;> simp [adj, e]
  · intro a
    have he : (((univ.filter fun b => edge r a b).card : ℕ) : ℝ) = 12 := by
      exact_mod_cast h.degree a
    simpa only [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter,
      adj, Matrix.of_apply, apply_ite, Nat.cast_zero] using he
  · ext a b
    have hcount : ((common r a b).card : ℝ) = ∑ j, adj r a j * adj r j b := by
      simp only [common, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      rw [show adj r j b = adj r b j by simp [adj, h.symm j b]]
      cases e₁ : edge r a j <;> cases e₂ : edge r b j <;> simp [adj, e₁, e₂]
    rw [Matrix.mul_apply, ← hcount, h.pair]
    by_cases e : a = b
    · subst b
      norm_num [adj, h.diag]
    · by_cases e' : edge r a b <;>
        norm_num [Matrix.one_apply, adj, e, e']

private def t (X Y Z U W : M) : M :=
  Matrix.of fun a b => ∑ i, ∑ j, X a i * Y a j * Z i j * U i b * W j b

private theorem t_adj_apply {r : V → ℕ} (h : DataSpec r) (a b : V) :
    t (adj r) (adj r) (adj r) (adj r) (adj r) a b = (wedgeCount r a b : ℝ) := by
  simp only [t, Matrix.of_apply, wedgeCount, Finset.card_eq_sum_ones, Nat.cast_sum,
    Finset.sum_filter, common]
  apply Finset.sum_congr rfl
  intro i _
  rw [show adj r i b = adj r b i by simp [adj, h.symm i b]]
  by_cases e₁ : edge r a i <;> by_cases e₂ : edge r b i <;>
    simp only [adj, Matrix.of_apply, e₁, e₂, Bool.true_and, Bool.false_and, Bool.and_false,
      if_true, if_false, Bool.false_eq_true, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_const_zero, Nat.cast_zero]
  simp only [Nat.cast_sum, apply_ite, Nat.cast_one, Nat.cast_zero]
  apply Finset.sum_congr rfl
  intro j _
  rw [h.symm j b]
  by_cases e₃ : edge r a j <;> by_cases e₄ : edge r b j <;> by_cases e₅ : edge r i j <;>
    simp [e₃, e₄, e₅]

private theorem t_adj {r : V → ℕ} (h : DataSpec r) :
    t (adj r) (adj r) (adj r) (adj r) (adj r) =
      (24 : ℝ) • (1 : M) + (2 : ℝ) • adj r := by
  ext a b
  rw [t_adj_apply h, h.wedge]
  by_cases e : a = b
  · subst b
    norm_num [adj, h.diag, Matrix.one_apply]
  · by_cases e' : edge r a b <;> norm_num [adj, e, e', Matrix.one_apply]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem no_two_ordered : ∀ a b c : V, a < b → b < c →
    (triple rows0 a b c).card ≠ 2 := by
  decide

private theorem no_two (a b c : V) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    (triple rows0 a b c).card ≠ 2 := by
  have hs : (a < b ∧ b < c) ∨ (a < c ∧ c < b) ∨ (b < a ∧ a < c) ∨
      (b < c ∧ c < a) ∨ (c < a ∧ a < b) ∨ (c < b ∧ b < a) := by
    have eab : a.val ≠ b.val := fun h => hab (Fin.ext h)
    have ebc : b.val ≠ c.val := fun h => hbc (Fin.ext h)
    have eac : a.val ≠ c.val := fun h => hac (Fin.ext h)
    simp only [Fin.lt_def]
    omega
  rcases hs with h | h | h | h | h | h
  · exact no_two_ordered a b c h.1 h.2
  · simpa [triple, Nat.and_assoc, Nat.and_left_comm, Nat.and_comm] using no_two_ordered a c b h.1 h.2
  · simpa [triple, Nat.and_assoc, Nat.and_left_comm, Nat.and_comm] using no_two_ordered b a c h.1 h.2
  · simpa [triple, Nat.and_assoc, Nat.and_left_comm, Nat.and_comm] using no_two_ordered b c a h.1 h.2
  · simpa [triple, Nat.and_assoc, Nat.and_left_comm, Nat.and_comm] using no_two_ordered c a b h.1 h.2
  · simpa [triple, Nat.and_assoc, Nat.and_left_comm, Nat.and_comm] using no_two_ordered c b a h.1 h.2

private theorem has_two : (triple rows1 0 5 11).card = 2 := by decide

private theorem no_relabel : ¬ ∃ σ : Equiv.Perm V, ∀ i j, A (σ i) (σ j) = B i j := by
  rintro ⟨σ, hσ⟩
  have hbit (a b : V) : edge rows0 (σ a) (σ b) = edge rows1 a b := by
    have h := hσ a b
    by_cases ha : edge rows0 (σ a) (σ b) <;> by_cases hb : edge rows1 a b <;>
      simp [A, B, adj, ha, hb] at h ⊢
  have hmap : (triple rows1 0 5 11).map σ.toEmbedding = triple rows0 (σ 0) (σ 5) (σ 11) := by
    ext j
    obtain ⟨i, rfl⟩ := σ.surjective j
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply, triple, Finset.mem_filter,
      Finset.mem_univ, true_and, Nat.testBit_and]
    change (edge rows1 0 i && edge rows1 5 i && edge rows1 11 i) = true ↔
      (edge rows0 (σ 0) (σ i) && edge rows0 (σ 5) (σ i) && edge rows0 (σ 11) (σ i)) = true
    simp only [hbit]
  have hc := congrArg Finset.card hmap
  rw [Finset.card_map, has_two] at hc
  exact no_two _ _ _ (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) hc.symm

private def base : Fin 3 → P := ![1, (A, B), (J, J)]

private def S : Submodule ℝ P := Submodule.span ℝ (Set.range base)

private theorem mem_base (i : Fin 3) : base i ∈ S := Submodule.subset_span ⟨i, rfl⟩

private theorem bilinear_mem (f : P →ₗ[ℝ] P →ₗ[ℝ] P)
    (hf : ∀ i j, f (base i) (base j) ∈ S) {p q : P} (hp : p ∈ S) (hq : q ∈ S) :
    f p q ∈ S := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ (v := base)).mp hp
  obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ (v := base)).mp hq
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
  exact S.sum_mem fun i _ => S.smul_mem _ (S.sum_mem fun j _ => S.smul_mem _ (hf j i))

private theorem adj_mul_J {D : M} (h : IsAdjacency D) :
    D * J = (12 : ℝ) • J := by
  ext a b
  simp [Matrix.mul_apply, J, h.2.2.2.1]

private theorem J_mul_adj {D : M} (h : IsAdjacency D) :
    J * D = (12 : ℝ) • J := by
  have ht := congrArg Matrix.transpose (adj_mul_J h)
  have hj : Jᵀ = J := rfl
  simpa only [Matrix.transpose_mul, Matrix.transpose_smul, h.1, hj] using ht

private theorem J_mul_J : J * J = (40 : ℝ) • J := by
  ext a b
  norm_num [Matrix.mul_apply, J]

private theorem mul_mem_S {p q : P} (hp : p ∈ S) (hq : q ∈ S) : p * q ∈ S := by
  apply bilinear_mem (LinearMap.mul ℝ P) ?_ hp hq
  intro i j
  change base i * base j ∈ S
  have h0 : (1 : P) ∈ S := mem_base 0
  have h1 : ((A, B) : P) ∈ S := mem_base 1
  have h2 : ((J, J) : P) ∈ S := mem_base 2
  fin_cases i <;> fin_cases j
  · change (1 : P) * 1 ∈ S; simpa using h0
  · change (1 : P) * (A, B) ∈ S; simpa using h1
  · change (1 : P) * (J, J) ∈ S; simpa using h2
  · change ((A, B) : P) * 1 ∈ S; simpa using h1
  · change (A * A, B * B) ∈ S
    rw [(adj_conditions data0).2.2.2.2, (adj_conditions data1).2.2.2.2]
    exact S.add_mem (S.sub_mem (S.smul_mem 8 h0) (S.smul_mem 2 h1)) (S.smul_mem 4 h2)
  · change (A * J, B * J) ∈ S
    rw [adj_mul_J (adj_conditions data0), adj_mul_J (adj_conditions data1)]
    exact S.smul_mem 12 h2
  · change ((J, J) : P) * 1 ∈ S; simpa using h2
  · change (J * A, J * B) ∈ S
    rw [J_mul_adj (adj_conditions data0), J_mul_adj (adj_conditions data1)]
    exact S.smul_mem 12 h2
  · change (J * J, J * J) ∈ S
    rw [J_mul_J]
    exact S.smul_mem 40 h2

private def had (p q : P) : P := (p.1 ⊙ q.1, p.2 ⊙ q.2)

private def hadLinear : P →ₗ[ℝ] P →ₗ[ℝ] P :=
  LinearMap.mk₂ ℝ had
    (fun a b c => by simp [had, Matrix.add_hadamard])
    (fun c a b => by simp [had])
    (fun a b c => by simp [had, Matrix.hadamard_add])
    (fun c a b => by simp [had])

private theorem had_one_left {D : M} (h : ∀ i, D i i = 0) :
    (1 : M) ⊙ D = 0 := by
  ext i j
  by_cases e : i = j
  · subst j
    simp [Matrix.hadamard_apply, h]
  · simp [Matrix.hadamard_apply, e]

private theorem had_self {D : M} (h : ∀ i j, D i j = 0 ∨ D i j = 1) :
    D ⊙ D = D := by
  ext i j
  rcases h i j with he | he <;> simp [Matrix.hadamard_apply, he]

private theorem had_J (D : M) : D ⊙ J = D := by
  ext i j
  simp [J, Matrix.hadamard_apply]

private theorem had_I_I : (1 : M) ⊙ 1 = 1 :=
  had_self fun i j => by by_cases e : i = j <;> simp [Matrix.one_apply, e]

private theorem had_comm (p q : P) : had p q = had q p := by
  simp only [had, Matrix.hadamard_comm p.1, Matrix.hadamard_comm p.2]

private theorem had_mem_S {p q : P} (hp : p ∈ S) (hq : q ∈ S) : had p q ∈ S := by
  apply bilinear_mem hadLinear ?_ hp hq
  intro i j
  change had (base i) (base j) ∈ S
  have h0 : (1 : P) ∈ S := mem_base 0
  have h1 : ((A, B) : P) ∈ S := mem_base 1
  have h2 : ((J, J) : P) ∈ S := mem_base 2
  have hzero : had (1 : P) (A, B) = 0 := by
    change ((1 ⊙ A), (1 ⊙ B)) = 0
    rw [had_one_left (adj_conditions data0).2.1, had_one_left (adj_conditions data1).2.1]
    rfl
  have hright (x : P) : had x (J, J) = x := by
    simp [had, had_J]
  fin_cases i <;> fin_cases j
  · change ((1 : M) ⊙ 1, (1 : M) ⊙ 1) ∈ S
    rw [had_I_I]
    exact h0
  · change had (1 : P) (A, B) ∈ S; rw [hzero]; exact S.zero_mem
  · change had (1 : P) (J, J) ∈ S; rwa [hright]
  · change had (A, B) (1 : P) ∈ S; rw [had_comm, hzero]; exact S.zero_mem
  · change (A ⊙ A, B ⊙ B) ∈ S
    rw [had_self (adj_conditions data0).2.2.1, had_self (adj_conditions data1).2.2.1]
    exact h1
  · change had (A, B) (J, J) ∈ S; rwa [hright]
  · change had (J, J) (1 : P) ∈ S; rwa [had_comm, hright]
  · change had (J, J) (A, B) ∈ S; rwa [had_comm, hright]
  · change had (J, J) (J, J) ∈ S; rwa [hright]

private def flip (p : P) : P := (p.1ᵀ, p.2ᵀ)

private theorem flip_base (i : Fin 3) : flip (base i) = base i := by
  fin_cases i
  · change ((1 : M)ᵀ, (1 : M)ᵀ) = (1 : P)
    simp
  · change (Aᵀ, Bᵀ) = (A, B)
    rw [(adj_conditions data0).1, (adj_conditions data1).1]
  · rfl

private theorem flip_eq {p : P} (hp : p ∈ S) : flip p = p := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact flip_base i
  | zero => rfl
  | add x y _ _ hx hy =>
      have he : flip (x + y) = flip x + flip y := by simp [flip, Matrix.transpose_add]
      rw [he, hx, hy]
  | smul r x _ hx =>
      have he : flip (r • x) = r • flip x := by simp [flip, Matrix.transpose_smul]
      rw [he, hx]

private theorem mem_flip_iff (p : P) : flip p ∈ S ↔ p ∈ S := by
  constructor
  · intro hp
    have he := flip_eq hp
    exact (show p = flip p by simpa [flip] using he) ▸ hp
  · intro hp
    rwa [flip_eq hp]

private theorem adj_trace {D : M} (h : IsAdjacency D) : trace D = 0 := by
  simp [Matrix.trace, Matrix.diag, h.2.1]

private theorem traces_equal {p : P} (hp : p ∈ S) : trace p.1 = trace p.2 := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      fin_cases i
      · rfl
      · change trace A = trace B
        rw [adj_trace (adj_conditions data0), adj_trace (adj_conditions data1)]
      · rfl
  | zero => rfl
  | add x y _ _ hx hy => simp [Matrix.trace_add, hx, hy]
  | smul r x _ hx => simp [Matrix.trace_smul, hx]

private theorem pow_mem_S {p : P} (hp : p ∈ S) (k : ℕ) : p ^ k ∈ S := by
  induction k with
  | zero =>
    have h : (1 : P) ∈ S := mem_base 0
    simpa using h
  | succ k ih => rw [pow_succ]; exact mul_mem_S ih hp

private theorem t_I_left (Y Z U W : M) :
    t 1 Y Z U W = U ⊙ ((Y ⊙ Z) * W) := by
  ext a b
  simp only [t, Matrix.of_apply, Matrix.hadamard_apply, Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_eq_single a]
  · simp only [Matrix.one_apply_eq, one_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · intro i _ hia
    simp [Matrix.one_apply_ne hia.symm]
  · simp

private theorem t_J_left (Y Z U W : M) :
    t J Y Z U W = Y * ((Zᵀ * U) ⊙ W) := by
  ext a b
  simp only [t, J, Matrix.of_apply, one_mul, Matrix.hadamard_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem t_I_middle (X Y U W : M) :
    t X Y 1 U W = (X ⊙ Y) * (U ⊙ W) := by
  ext a b
  simp only [t, Matrix.of_apply, Matrix.hadamard_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp [Matrix.one_apply_eq, mul_assoc]
  · intro j _ hji
    simp [Matrix.one_apply_ne hji.symm]
  · simp

private theorem t_J_middle (X Y U W : M) :
    t X Y J U W = (X * U) ⊙ (Y * W) := by
  ext a b
  simp only [t, J, Matrix.of_apply, mul_one, Matrix.hadamard_apply, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem t_swap (X Y Z U W : M) :
    t X Y Z U W = t Y X Zᵀ W U := by
  ext a b
  simp only [t, Matrix.of_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem t_reverse (X Y Z U W : M) :
    (t X Y Z U W)ᵀ = t Uᵀ Wᵀ Z Xᵀ Yᵀ := by
  ext a b
  simp only [t, Matrix.of_apply, Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private def tPair (a b c d e : P) : P :=
  (t a.1 b.1 c.1 d.1 e.1, t a.2 b.2 c.2 d.2 e.2)

private theorem left_I_mem {b c d e : P} (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (he : e ∈ S) :
    tPair 1 b c d e ∈ S := by
  have h : tPair 1 b c d e = had d (had b c * e) := by
    exact Prod.ext (t_I_left _ _ _ _) (t_I_left _ _ _ _)
  rw [h]
  exact had_mem_S hd (mul_mem_S (had_mem_S hb hc) he)

private theorem left_J_mem {b c d e : P} (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (he : e ∈ S) :
    tPair (J, J) b c d e ∈ S := by
  have h : tPair (J, J) b c d e = b * had (flip c * d) e := by
    exact Prod.ext (t_J_left _ _ _ _) (t_J_left _ _ _ _)
  rw [h, flip_eq hc]
  exact mul_mem_S hb (had_mem_S (mul_mem_S hc hd) he)

private theorem middle_I_mem {a b d e : P} (ha : a ∈ S) (hb : b ∈ S) (hd : d ∈ S) (he : e ∈ S) :
    tPair a b 1 d e ∈ S := by
  have h : tPair a b 1 d e = had a b * had d e := by
    exact Prod.ext (t_I_middle _ _ _ _) (t_I_middle _ _ _ _)
  rw [h]
  exact mul_mem_S (had_mem_S ha hb) (had_mem_S hd he)

private theorem middle_J_mem {a b d e : P} (ha : a ∈ S) (hb : b ∈ S) (hd : d ∈ S) (he : e ∈ S) :
    tPair a b (J, J) d e ∈ S := by
  have h : tPair a b (J, J) d e = had (a * d) (b * e) := by
    exact Prod.ext (t_J_middle _ _ _ _) (t_J_middle _ _ _ _)
  rw [h]
  exact had_mem_S (mul_mem_S ha hd) (mul_mem_S hb he)

private theorem left_basis_mem {a : Fin 3} (ha : a ≠ 1)
    {b c d e : P} (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (he : e ∈ S) :
    tPair (base a) b c d e ∈ S := by
  fin_cases a
  · exact left_I_mem hb hc hd he
  · exact (ha rfl).elim
  · exact left_J_mem hb hc hd he

private theorem middle_basis_mem {c : Fin 3} (hc : c ≠ 1)
    {a b d e : P} (ha : a ∈ S) (hb : b ∈ S) (hd : d ∈ S) (he : e ∈ S) :
    tPair a b (base c) d e ∈ S := by
  fin_cases c
  · exact middle_I_mem ha hb hd he
  · exact (hc rfl).elim
  · exact middle_J_mem ha hb hd he

private theorem tPair_swap (a b c d e : P) (hc : flip c = c) :
    tPair a b c d e = tPair b a c e d := by
  have h : tPair a b c d e = tPair b a (flip c) e d :=
    Prod.ext (t_swap _ _ _ _ _) (t_swap _ _ _ _ _)
  rwa [hc] at h

private theorem tPair_reverse (a b c d e : P)
    (ha : flip a = a) (hb : flip b = b) (hd : flip d = d) (he : flip e = e) :
    flip (tPair a b c d e) = tPair d e c a b := by
  have h : flip (tPair a b c d e) = tPair (flip d) (flip e) c (flip a) (flip b) :=
    Prod.ext (t_reverse _ _ _ _ _) (t_reverse _ _ _ _ _)
  rwa [ha, hb, hd, he] at h

private theorem t_basis_mem (a b c d e : Fin 3) :
    tPair (base a) (base b) (base c) (base d) (base e) ∈ S := by
  by_cases ha : a = 1
  · by_cases hb : b = 1
    · by_cases hc : c = 1
      · by_cases hd : d = 1
        · by_cases he : e = 1
          · subst a b c d e
            change (t A A A A A, t B B B B B) ∈ S
            rw [t_adj data0, t_adj data1]
            exact S.add_mem (S.smul_mem 24 (mem_base 0)) (S.smul_mem 2 (mem_base 1))
          · apply (mem_flip_iff _).mp
            rw [tPair_reverse _ _ _ _ _ (flip_base a) (flip_base b) (flip_base d) (flip_base e),
              tPair_swap _ _ _ _ _ (flip_base c)]
            exact left_basis_mem he (mem_base d) (mem_base c) (mem_base b) (mem_base a)
        · apply (mem_flip_iff _).mp
          rw [tPair_reverse _ _ _ _ _ (flip_base a) (flip_base b) (flip_base d) (flip_base e)]
          exact left_basis_mem hd (mem_base e) (mem_base c) (mem_base a) (mem_base b)
      · exact middle_basis_mem hc (mem_base a) (mem_base b) (mem_base d) (mem_base e)
    · rw [tPair_swap _ _ _ _ _ (flip_base c)]
      exact left_basis_mem hb (mem_base a) (mem_base c) (mem_base e) (mem_base d)
  · exact left_basis_mem ha (mem_base b) (mem_base c) (mem_base d) (mem_base e)

private def entry (a b : V) : M →ₗ[ℝ] ℝ where
  toFun D := D a b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def patternLinear : MultilinearMap ℝ (fun _ : Fin 5 => M) M :=
  (Matrix.ofLinearEquiv ℝ).toLinearMap.compMultilinearMap <|
    MultilinearMap.pi fun a : V =>
      MultilinearMap.pi fun b : V =>
        ∑ i : V, ∑ j : V,
          (MultilinearMap.mkPiAlgebra ℝ (Fin 5) ℝ).compLinearMap
            ![entry a i, entry a j, entry i j, entry i b, entry j b]

private theorem patternLinear_apply (p : Fin 5 → M) : patternLinear p = pattern p := by
  ext a b
  simp [patternLinear, pattern, entry, Fin.prod_univ_five]
  rfl

private def patternPair : MultilinearMap ℝ (fun _ : Fin 5 => P) P :=
  (patternLinear.compLinearMap (fun _ => LinearMap.fst ℝ M M)).prod
    (patternLinear.compLinearMap (fun _ => LinearMap.snd ℝ M M))

private theorem patternPair_apply (p : Fin 5 → P) :
    patternPair p = (pattern (fun i => (p i).1), pattern (fun i => (p i).2)) := by
  simp only [patternPair, MultilinearMap.prod_apply, MultilinearMap.compLinearMap_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, patternLinear_apply]

private theorem pattern_mem (p : Fin 5 → P) (hp : ∀ i, p i ∈ S) :
    patternPair p ∈ S := by
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun ℝ (v := base)).mp (hp i)
  have hp' : p = fun i => ∑ j, c i j • base j := funext fun i => (hc i).symm
  rw [hp', MultilinearMap.map_sum]
  apply S.sum_mem
  intro v _
  rw [MultilinearMap.map_smul_univ]
  apply S.smul_mem
  rw [patternPair_apply]
  change tPair (base (v 0)) (base (v 1)) (base (v 2)) (base (v 3)) (base (v 4)) ∈ S
  exact t_basis_mem _ _ _ _ _

end OMA.S_mo_311551

open OMA.S_mo_311551 in
theorem OMA.solution : type_of% @OMA.S_mo_311551.main := by
  refine ⟨A, B, adj_conditions data0, adj_conditions data1, ?_, ?_, no_relabel⟩
  · intro k
    exact traces_equal (pow_mem_S (mem_base 1) k)
  · intro l k
    have hp := pattern_mem (fun i => ((A, B) : P) ^ l i)
      (fun i => pow_mem_S (mem_base 1) (l i))
    rw [patternPair_apply] at hp
    exact traces_equal (pow_mem_S hp k)
