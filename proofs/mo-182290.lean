import OMAStatements.S_mo_182290
import Mathlib

open scoped BigOperators Classical Topology
open Filter Finset OMA.S_mo_182290

namespace OMA.Mo182290

private noncomputable def adj {n : ℕ} (G : Graph n) (i j : Fin n) : ℝ :=
  if G.Adj i j then 1 else 0

private lemma adj_symm {n : ℕ} (G : Graph n) (i j : Fin n) : adj G j i = adj G i j := by
  simp only [adj, G.adj_comm j i]

private lemma adj_diag {n : ℕ} (G : Graph n) (i : Fin n) : adj G i i = 0 := by
  simp [adj]

private lemma adj_nonneg {n : ℕ} (G : Graph n) (i j : Fin n) : 0 ≤ adj G i j := by
  unfold adj
  split <;> norm_num

private lemma sum_adj {n : ℕ} (G : Graph n) (i : Fin n) :
    ∑ j, adj G i j = degree G i := by
  classical
  simp [adj, degree, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]

private lemma adj_rows {n : ℕ} (G : Graph n) (f : Fin n → ℝ) :
    ∑ i, ∑ j, adj G i j * f i = ∑ i, degree G i * f i := by
  simp_rw [← sum_mul, sum_adj]

private lemma adj_cols {n : ℕ} (G : Graph n) (f : Fin n → ℝ) :
    ∑ i, ∑ j, adj G i j * f j = ∑ j, degree G j * f j := by
  rw [sum_comm]
  simp_rw [adj_symm G _ _, ← sum_mul, sum_adj]

private noncomputable def volume {n : ℕ} (G : Graph n) : ℝ :=
  ∑ i, degree G i

private noncomputable def squareDegrees {n : ℕ} (G : Graph n) : ℝ :=
  ∑ i, degree G i ^ 2

private noncomputable def centered {n : ℕ} (G : Graph n) (i : Fin n) : ℝ :=
  degree G i - squareDegrees G / volume G

private noncomputable def quad {n : ℕ} (M : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, M i j * (x i * x j)

private lemma degree_nonneg {n : ℕ} (G : Graph n) (i : Fin n) :
    0 ≤ degree G i := by
  exact Nat.cast_nonneg _

private lemma volume_nonneg {n : ℕ} (G : Graph n) : 0 ≤ volume G :=
  sum_nonneg fun i _ => degree_nonneg G i

private lemma denominator_zero_of_volume_zero {n : ℕ} (G : Graph n) (h : volume G = 0) :
    denominator G = 0 := by
  have hd : ∀ i, degree G i = 0 :=
    fun i => (sum_eq_zero_iff_of_nonneg fun i _ => degree_nonneg G i).mp h i (mem_univ i)
  simp [denominator, hd]

private lemma centered_sum {n : ℕ} (G : Graph n) (h : volume G ≠ 0) :
    ∑ i, degree G i * centered G i = 0 := by
  simp_rw [centered, mul_sub, sum_sub_distrib, ← sum_mul, ← pow_two]
  change squareDegrees G - volume G * (squareDegrees G / volume G) = 0
  field_simp
  ring

-- Center at the mean degree of an endpoint of a uniformly chosen oriented edge.
private lemma denominator_eq {n : ℕ} (G : Graph n) (h : volume G ≠ 0) :
    denominator G = volume G * ∑ i, degree G i * (centered G i)^2 := by
  let c := squareDegrees G / volume G
  have hc : volume G * c = squareDegrees G := by dsimp [c]; field_simp
  have hsum : ∑ i, degree G i * (centered G i)^2 =
      (∑ i, degree G i ^ 3) - (∑ i, degree G i ^ 2) * (2*c) + (∑ i, degree G i) * c^2 := by
    simp_rw [sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    change degree G i * (degree G i - c)^2 =
      degree G i ^ 3 - degree G i ^ 2 * (2*c) + degree G i * c^2
    ring
  rw [hsum]
  change volume G * (∑ i, degree G i ^ 3) - (squareDegrees G)^2 =
    volume G * ((∑ i, degree G i ^ 3) - squareDegrees G * (2*c) + volume G * c^2)
  rw [← hc]
  ring

private lemma numerator_eq {n : ℕ} (G : Graph n) (h : volume G ≠ 0) :
    numerator G = volume G * quad (adj G) (centered G) := by
  let c := squareDegrees G / volume G
  have hc : volume G * c = squareDegrees G := by dsimp [c]; field_simp
  have hsum : quad (adj G) (centered G) =
      quad (adj G) (degree G) -
      (∑ i, ∑ j, adj G i j * degree G i) * c -
      (∑ i, ∑ j, adj G i j * degree G j) * c +
      (∑ i, ∑ j, adj G i j * (1 : ℝ)) * c^2 := by
    unfold quad
    simp_rw [sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    change adj G i j * ((degree G i-c)*(degree G j-c)) = _
    ring
  have hnum : numerator G = volume G * quad (adj G) (degree G) - (squareDegrees G)^2 := by
    have hedge : (∑ i, ∑ j, if G.Adj i j then degree G i * degree G j else 0) =
        quad (adj G) (degree G) := by
      unfold quad
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      by_cases hij : G.Adj i j <;> simp [adj, hij]
    exact congrArg (fun e => volume G * e - (squareDegrees G)^2) hedge
  rw [hnum, hsum, adj_rows G (degree G), adj_cols G (degree G), adj_rows G (fun _ => 1)]
  simp_rw [← pow_two, mul_one]
  change volume G * quad (adj G) (degree G) - (squareDegrees G)^2 =
    volume G * (quad (adj G) (degree G) - squareDegrees G*c - squareDegrees G*c + volume G*c^2)
  rw [← hc]
  ring

private lemma abs_quad_adj_le {n : ℕ} (G : Graph n) (x : Fin n → ℝ) :
    |quad (adj G) x| ≤ ∑ i, degree G i * (x i)^2 := by
  have h : ∑ i, ∑ j, (2 * |adj G i j * (x i * x j)|) ≤
      ∑ i, ∑ j, (adj G i j * (x i)^2 + adj G i j * (x j)^2) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [abs_mul, abs_of_nonneg (adj_nonneg G i j), abs_mul]
    have habs : 2 * (|x i| * |x j|) ≤ (x i)^2 + (x j)^2 := by
      nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
    nlinarith [mul_le_mul_of_nonneg_left habs (adj_nonneg G i j)]
  simp_rw [← mul_sum, sum_add_distrib] at h
  rw [adj_rows G (fun i => (x i)^2), adj_cols G (fun i => (x i)^2)] at h
  have hs : |quad (adj G) x| ≤ ∑ i, ∑ j, |adj G i j * (x i * x j)| :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => abs_sum_le_sum_abs _ _)
  linarith

private lemma denominator_nonneg {n : ℕ} (G : Graph n) : 0 ≤ denominator G := by
  by_cases h : volume G = 0
  · rw [denominator_zero_of_volume_zero G h]
  · rw [denominator_eq G h]
    exact mul_nonneg (volume_nonneg G) (sum_nonneg fun i _ =>
      mul_nonneg (degree_nonneg G i) (sq_nonneg _))

private lemma abs_ratio_le_one {n : ℕ} (G : Graph n) :
    |numerator G / denominator G| ≤ 1 := by
  by_cases h : denominator G = 0
  · simp [h]
  · have hv : volume G ≠ 0 := fun hz => h (denominator_zero_of_volume_zero G hz)
    rw [abs_div, abs_of_nonneg (denominator_nonneg G),
      div_le_iff₀ (lt_of_le_of_ne (denominator_nonneg G) (Ne.symm h)), one_mul,
      numerator_eq G hv, denominator_eq G hv, abs_mul, abs_of_nonneg (volume_nonneg G)]
    exact mul_le_mul_of_nonneg_left (abs_quad_adj_le G _) (volume_nonneg G)

-- The graph weights factor into Bernoulli weights on the possible edges.
private abbrev Edge (n : ℕ) := (⊤ : Graph n).edgeSet

local instance (n : ℕ) : BEq (Edge n) := instBEqOfDecidableEq
local instance (n : ℕ) : LawfulBEq (Edge n) where
  eq_of_beq := by intro a b h; exact of_decide_eq_true h
  rfl := by intro a; exact decide_eq_true rfl

private noncomputable def bits {n : ℕ} (G : Graph n) (e : Edge n) : Bool :=
  decide (e.val ∈ G.edgeSet)

private def graphOfBits {n : ℕ} (b : Edge n → Bool) : Graph n :=
  SimpleGraph.fromEdgeSet {e | ∃ h : e ∈ (⊤ : Graph n).edgeSet, b ⟨e, h⟩ = true}

private lemma mem_graphOfBits {n : ℕ} (b : Edge n → Bool) (e : Edge n) :
    e.val ∈ (graphOfBits b).edgeSet ↔ b e = true := by
  rw [graphOfBits, SimpleGraph.edgeSet_fromEdgeSet]
  have hd := SimpleGraph.not_isDiag_of_mem_edgeSet _ e.property
  simp [Sym2.mem_diagSet, hd]

private noncomputable def graphBits (n : ℕ) : Graph n ≃ (Edge n → Bool) where
  toFun := bits
  invFun := graphOfBits
  left_inv G := by
    ext i j
    by_cases h : i = j
    · subst j
      simp
    · let e : Edge n := ⟨s(i,j), by simpa using h⟩
      change e.val ∈ (graphOfBits (bits G)).edgeSet ↔ e.val ∈ G.edgeSet
      rw [mem_graphOfBits]
      simp [bits]
  right_inv b := by
    funext e
    unfold bits
    cases hb : b e <;> simp [mem_graphOfBits, hb]

private lemma card_edge {n : ℕ} : Fintype.card (Edge n) = n.choose 2 := by
  rw [SimpleGraph.card_edgeSet, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

private lemma filter_bits_card {n : ℕ} (G : Graph n) :
    ((univ : Finset (Edge n)).filter fun e => bits G e = true).card = G.edgeFinset.card := by
  have hu : (univ : Finset (Edge n)).subtype (fun e => bits G e = true) = univ := by
    ext e
    simp
  rw [← card_subtype, hu, card_univ, ← SimpleGraph.card_edgeSet]
  apply Fintype.card_congr
  exact
    { toFun := fun e => ⟨e.val.val, of_decide_eq_true e.property⟩
      invFun := fun e => ⟨⟨e.val, (SimpleGraph.edgeSet_mono (show G ≤ ⊤ from le_top)) e.property⟩, decide_eq_true e.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private def bernoulli (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p

private lemma weight_eq_prod {n : ℕ} (p : ℝ) (G : Graph n) :
    weight p G = ∏ e : Edge n, bernoulli p (bits G e) := by
  have hc := card_filter_add_card_filter_not (s := (univ : Finset (Edge n)))
    (p := fun e => bits G e = true)
  rw [filter_bits_card, card_univ, card_edge] at hc
  unfold weight bernoulli
  rw [prod_ite, prod_const, prod_const, filter_bits_card]
  congr 2
  omega

private lemma expected_eq_bits (n : ℕ) (p : ℝ) (f : Graph n → ℝ) :
    expected n p f =
      ∑ b : Edge n → Bool, (∏ e, bernoulli p (b e)) * f (graphOfBits b) := by
  unfold expected
  refine Fintype.sum_equiv (graphBits n) _ _ fun G => ?_
  have h : graphOfBits (bits G) = G := (graphBits n).left_inv G
  change weight p G * f G = (∏ e, bernoulli p (bits G e)) * f (graphOfBits (bits G))
  rw [h, weight_eq_prod]

private lemma expected_prod_bits (n : ℕ) (p : ℝ) (f : Edge n → Bool → ℝ) :
    expected n p (fun G => ∏ e, f e (bits G e)) =
      ∏ e, ((1-p) * f e false + p * f e true) := by
  rw [expected_eq_bits]
  have hb (b : Edge n → Bool) (e : Edge n) : bits (graphOfBits b) e = b e :=
    congrFun ((graphBits n).right_inv b) e
  simp_rw [hb, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun e (b : Bool) => bernoulli p b * f e b)]
  apply prod_congr rfl
  intro e _
  simp [bernoulli, add_comm]

private lemma expected_one (n : ℕ) (p : ℝ) :
    expected n p (fun _ => 1) = 1 := by
  simpa using expected_prod_bits n p (fun _ _ => 1)

private lemma expected_mono {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {f g : Graph n → ℝ} (h : ∀ G, f G ≤ g G) : expected n p f ≤ expected n p g := by
  exact sum_le_sum fun G _ => mul_le_mul_of_nonneg_left (h G)
    (mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _))

private lemma expected_sum {n : ℕ} (p : ℝ) {ι : Type*} (s : Finset ι)
    (f : ι → Graph n → ℝ) :
    expected n p (fun G => ∑ i ∈ s, f i G) = ∑ i ∈ s, expected n p (f i) := by
  unfold expected
  simp only [mul_sum]
  exact sum_comm

private lemma expected_const_mul {n : ℕ} (p c : ℝ) (f : Graph n → ℝ) :
    expected n p (fun G => c * f G) = c * expected n p f := by
  unfold expected
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

private noncomputable def normSq {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i, x i ^ 2

private lemma normSq_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ normSq x :=
  sum_nonneg fun _ _ => sq_nonneg _

private noncomputable def matSq {n : ℕ} (M : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∑ k, M i k * M k j

private noncomputable def traceMoment {n : ℕ} (M : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, matSq M i j ^ 2

private lemma matSq_quad_eq {n : ℕ} (M : Fin n → Fin n → ℝ)
    (hs : ∀ i j, M i j = M j i) (x : Fin n → ℝ) :
    quad (matSq M) x = ∑ k, (∑ i, M k i * x i)^2 := by
  calc
    quad (matSq M) x = ∑ i, ∑ j, ∑ k, (M k i * x i) * (M k j * x j) := by
      unfold quad matSq
      simp only [sum_mul]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
      rw [hs i k]
      ring
    _ = ∑ k, ∑ i, ∑ j, (M k i * x i) * (M k j * x j) := by
      conv_lhs =>
        enter [2, i]
        rw [sum_comm]
      rw [sum_comm]
    _ = _ := by simp_rw [← mul_sum, ← sum_mul, ← pow_two]

-- Two applications of Cauchy–Schwarz bound the fourth power by the trace of M⁴.
private lemma quad_fourth_le {n : ℕ} (M : Fin n → Fin n → ℝ)
    (hs : ∀ i j, M i j = M j i) (x : Fin n → ℝ) :
    quad M x ^ 4 ≤ traceMoment M * normSq x ^ 4 := by
  have he : quad M x = ∑ i, x i * ∑ j, M i j * x j := by
    unfold quad
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have h₁ : quad M x ^ 2 ≤ normSq x * quad (matSq M) x := by
    rw [he, matSq_quad_eq M hs]
    exact sum_mul_sq_le_sq_mul_sq univ x (fun i => ∑ j, M i j * x j)
  have h₂ : quad (matSq M) x ^ 2 ≤ traceMoment M * normSq x ^ 2 := by
    have hc := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n × Fin n))
      (fun ij => matSq M ij.1 ij.2) (fun ij => x ij.1 * x ij.2)
    simp only [Fintype.sum_prod_type] at hc
    have hn : (∑ i, ∑ j, (x i * x j)^2) = normSq x ^ 2 := by
      unfold normSq
      rw [pow_two, sum_mul]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [hn] at hc
    exact hc
  calc
    quad M x ^ 4 = (quad M x ^ 2)^2 := by ring
    _ ≤ (normSq x * quad (matSq M) x)^2 := by
      exact pow_le_pow_left₀ (sq_nonneg _) h₁ _
    _ = normSq x ^ 2 * quad (matSq M) x ^ 2 := by ring
    _ ≤ normSq x ^ 2 * (traceMoment M * normSq x ^ 2) :=
      mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
    _ = _ := by ring

private noncomputable def centeredAdj {n : ℕ} (p : ℝ) (G : Graph n) (i j : Fin n) : ℝ :=
  adj G i j - (if i = j then 0 else p)

private lemma centeredAdj_symm {n : ℕ} (p : ℝ) (G : Graph n) (i j : Fin n) :
    centeredAdj p G i j = centeredAdj p G j i := by
  simp [centeredAdj, adj_symm G j i, eq_comm (a := j) (b := i)]

private lemma quad_split {n : ℕ} (p : ℝ) (G : Graph n) (x : Fin n → ℝ) :
    quad (adj G) x = quad (centeredAdj p G) x + p * ((∑ i, x i)^2 - normSq x) := by
  have hp : p * ((∑ i, x i)^2 - normSq x) =
      ∑ i, ∑ j, (if i = j then 0 else p) * (x i * x j) := by
    have h : (∑ i, x i)^2 = ∑ i, ∑ j, x i * x j := by
      simp_rw [pow_two, sum_mul, mul_sum]
    rw [h, normSq, mul_sub]
    simp only [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    have hi : p * x i ^ 2 = ∑ j : Fin n, if j = i then p * x i ^ 2 else 0 := by simp
    rw [hi, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    by_cases hij : i = j
    · subst j
      simp
      ring
    · simp [hij, Ne.symm hij]
  rw [hp]
  unfold quad
  simp only [← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by unfold centeredAdj; ring

private noncomputable def degreeDeviation {n : ℕ} (m : ℝ) (G : Graph n) : ℝ :=
  ∑ i, (degree G i - m)^2

private lemma mean_projection {n : ℕ} (m : ℝ) (G : Graph n) (hv : volume G ≠ 0) :
    m^2 * (∑ i, centered G i)^2 ≤ degreeDeviation m G * normSq (centered G) := by
  have hlin : m * (∑ i, centered G i) = ∑ i, (m-degree G i) * centered G i := by
    simp_rw [sub_mul, sum_sub_distrib, ← mul_sum, centered_sum G hv, sub_zero]
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun i => m - degree G i) (centered G)
  rw [← hlin, mul_pow] at hc
  have hh : (∑ i, (m-degree G i)^2) = degreeDeviation m G :=
    sum_congr rfl fun i _ => by ring
  rw [hh] at hc
  exact hc

private lemma expected_list_moment {n : ℕ} (p : ℝ) (l : List (Edge n)) (f : Bool → ℝ) :
    expected n p (fun G => (l.map (fun e => f (bits G e))).prod) =
      ∏ e : Edge n, ((1-p) * f false ^ l.count e + p * f true ^ l.count e) := by
  calc
    _ = expected n p (fun G => ∏ e, f (bits G e) ^ l.count e) := by
      apply congrArg (expected n p)
      funext G
      calc
        _ = ∏ e ∈ l.toFinset, f (bits G e) ^ l.count e := prod_list_map_count l _
        _ = _ := by
          apply Finset.prod_subset (subset_univ l.toFinset)
          intro e _ he
          simp [List.count_eq_zero_of_not_mem (fun he' => he (List.mem_toFinset.mpr he'))]
    _ = _ := expected_prod_bits n p (fun e b => f b ^ l.count e)

private def bitVal (b : Bool) : ℝ := if b then 1 else 0

private lemma expected_list_adj {n : ℕ} (p : ℝ) (l : List (Edge n)) :
    expected n p (fun G => (l.map (fun e => bitVal (bits G e))).prod) = p ^ l.toFinset.card := by
  rw [expected_list_moment p l bitVal]
  calc
    _ = ∏ e ∈ l.toFinset, ((1-p) * bitVal false ^ l.count e + p * bitVal true ^ l.count e) := by
      symm
      apply Finset.prod_subset (subset_univ l.toFinset)
      intro e _ he
      simp [List.count_eq_zero_of_not_mem (fun he' => he (List.mem_toFinset.mpr he'))]
    _ = ∏ _ ∈ l.toFinset, p := by
      apply prod_congr rfl
      intro e he
      have hpos : 0 < l.count e := List.count_pos_iff.mpr (List.mem_toFinset.mp he)
      simp [bitVal, zero_pow hpos.ne']
    _ = p ^ l.toFinset.card := prod_const _

private lemma expected_list_center_singleton {n : ℕ} (p : ℝ) (l : List (Edge n))
    (e : Edge n) (h : l.count e = 1) :
    expected n p (fun G => (l.map (fun e => bitVal (bits G e) - p)).prod) = 0 := by
  rw [expected_list_moment p l (fun b => bitVal b - p)]
  refine prod_eq_zero (mem_univ e) ?_
  simp [bitVal, h]
  ring

private lemma expected_abs_le {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (f : Graph n → ℝ) :
    |expected n p f| ≤ expected n p (fun G => |f G|) := by
  unfold expected
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  apply sum_congr rfl
  intro G _
  unfold weight
  rw [abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _))]

private lemma expected_list_center_upper {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (l : List (Edge n)) :
    expected n p (fun G => (l.map (fun e => bitVal (bits G e) - p)).prod) ≤ 1 := by
  rw [← expected_one n p]
  apply expected_mono hp hp'
  intro G
  apply le_trans (le_abs_self _)
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [List.map_cons, List.prod_cons, abs_mul]
    have h : |bitVal (bits G e) - p| ≤ 1 := by
      cases bits G e <;> simp [bitVal, abs_le] <;> constructor <;> linarith
    simpa using mul_le_mul h ih (abs_nonneg _) zero_le_one

private def legalEdge {n : ℕ} {i j : Fin n} (h : i ≠ j) : Edge n :=
  ⟨s(i,j), by simpa using h⟩

private lemma adj_eq_bitVal {n : ℕ} (G : Graph n) {i j : Fin n} (h : i ≠ j) :
    adj G i j = bitVal (bits G (legalEdge h)) := by
  classical
  by_cases hg : G.Adj i j <;> simp [adj, bitVal, bits, legalEdge, hg]

private lemma centeredAdj_eq_bitVal {n : ℕ} (p : ℝ) (G : Graph n) {i j : Fin n} (h : i ≠ j) :
    centeredAdj p G i j = bitVal (bits G (legalEdge h)) - p := by
  simp [centeredAdj, h, adj_eq_bitVal G h]

private lemma centeredAdj_diag {n : ℕ} (p : ℝ) (G : Graph n) (i : Fin n) :
    centeredAdj p G i i = 0 := by simp [centeredAdj, adj_diag]

private lemma legalEdge_eq {n : ℕ} {i j k l : Fin n} (h : i ≠ j) (h' : k ≠ l) :
    legalEdge h = legalEdge h' ↔ (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  simp [legalEdge]

-- Label each block of a vertex partition by its least element.
private abbrev Pattern (k : ℕ) :=
  {r : Fin k → Fin k // (∀ i, r i ≤ i) ∧ (∀ i, r (r i) = r i)}

private def reductRep {k : ℕ} (f : ∀ i : Fin k, Fin (i.val+1)) (i : Fin k) : Fin k :=
  ⟨(f i).val, lt_of_le_of_lt (Nat.lt_succ_iff.mp (f i).isLt) i.isLt⟩

private abbrev SmallPattern (k : ℕ) :=
  {f : (∀ i : Fin k, Fin (i.val+1)) // ∀ i, reductRep f (reductRep f i) = reductRep f i}

private def smallPatternEquiv (k : ℕ) : SmallPattern k ≃ Pattern k where
  toFun f := ⟨reductRep f.val, fun i => Nat.lt_succ_iff.mp (f.val i).isLt, f.property⟩
  invFun r := ⟨fun i => ⟨(r.val i).val, Nat.lt_succ_iff.mpr (r.property.1 i)⟩, r.property.2⟩
  left_inv f := by ext i; rfl
  right_inv r := by ext i; rfl

local instance (k : ℕ) : Fintype (Pattern k) :=
  Fintype.ofEquiv (SmallPattern k) (smallPatternEquiv k)

private abbrev Blocks {k : ℕ} (r : Pattern k) := {i : Fin k // r.val i = i}

private noncomputable def firstInFiber {k : ℕ} {α : Type*} (f : Fin k → α) (i : Fin k) :
    Fin k :=
  (univ.filter fun j => f j = f i).min' ⟨i, by simp⟩

private lemma firstInFiber_eq {k : ℕ} {α : Type*} (f : Fin k → α) (i : Fin k) :
    f (firstInFiber f i) = f i := by
  have h : firstInFiber f i ∈ (univ : Finset (Fin k)).filter (fun j => f j = f i) :=
    min'_mem _ _
  exact (mem_filter.mp h).2

private lemma firstInFiber_le {k : ℕ} {α : Type*} (f : Fin k → α) (i : Fin k) :
    firstInFiber f i ≤ i :=
  min'_le _ _ (by simp)

private lemma firstInFiber_congr {k : ℕ} {α : Type*} (f : Fin k → α)
    {i j : Fin k} (h : f i = f j) : firstInFiber f i = firstInFiber f j := by
  unfold firstInFiber
  congr 1
  simp [h]

private noncomputable def eqPattern {k : ℕ} {α : Type*} (f : Fin k → α) : Pattern k :=
  ⟨firstInFiber f, firstInFiber_le f,
    fun i => firstInFiber_congr f (firstInFiber_eq f i)⟩

private def block {k : ℕ} (r : Pattern k) (i : Fin k) : Blocks r :=
  ⟨r.val i, r.property.2 i⟩

private lemma block_embedding_heq {k : ℕ} {α : Type*} {r s : Pattern k}
    (h : r = s) (a : Blocks r ↪ α) (b : Blocks s ↪ α)
    (hval : ∀ i j, i.val = j.val → a i = b j) : HEq a b := by
  subst s
  apply heq_of_eq
  ext i
  exact hval i i rfl

private noncomputable def partitionEquiv (k : ℕ) (α : Type*) :
    (Fin k → α) ≃ (Σ r : Pattern k, Blocks r ↪ α) where
  toFun f := ⟨eqPattern f, ⟨fun i => f i.val, by
    intro i j h
    apply Subtype.ext
    have hh := firstInFiber_congr f h
    exact i.property.symm.trans (hh.trans j.property)⟩⟩
  invFun r i := r.2 (block r.1 i)
  left_inv f := funext (firstInFiber_eq f)
  right_inv := by
    rintro ⟨r, e⟩
    let f : Fin k → α := fun i => e (block r i)
    have hpat : eqPattern f = r := by
      apply Subtype.ext
      funext i
      change firstInFiber f i = r.val i
      have hh : f (r.val i) = f i := by
        apply congrArg e
        apply Subtype.ext
        exact r.property.2 i
      have h₁ : firstInFiber f i ≤ r.val i :=
        min'_le ((univ : Finset (Fin k)).filter fun j => f j = f i) _ (by simp [hh])
      have h₂ : r.val i ≤ firstInFiber f i := by
        have hrr : r.val (firstInFiber f i) = r.val i :=
          congrArg Subtype.val (e.injective (firstInFiber_eq f i))
        rw [← hrr]
        exact r.property.1 _
      exact le_antisymm h₁ h₂
    apply Sigma.ext hpat
    apply block_embedding_heq hpat
    intro i j hij
    change e (block r i.val) = e j
    apply congrArg e
    apply Subtype.ext
    rw [hij]
    exact j.property

private lemma sum_by_partition {k : ℕ} {α : Type*} [Fintype α]
    (F : (Fin k → α) → ℝ) (C : Pattern k → ℝ)
    (h : ∀ (r : Pattern k) (e : Blocks r ↪ α), F (fun i => e (block r i)) = C r) :
    (∑ f : Fin k → α, F f) =
      ∑ r : Pattern k, (Nat.descFactorial (Fintype.card α) (Fintype.card (Blocks r)) : ℝ) * C r := by
  calc
    _ = ∑ re : Σ r : Pattern k, Blocks r ↪ α, C re.1 := by
      refine Fintype.sum_equiv (partitionEquiv k α) _ _ fun f => ?_
      have hh := h (partitionEquiv k α f).1 (partitionEquiv k α f).2
      change F ((partitionEquiv k α).symm (partitionEquiv k α f)) = _ at hh
      simpa only [Equiv.symm_apply_apply] using hh
    _ = _ := by
      rw [Fintype.sum_sigma]
      simp_rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_embedding_eq]

private lemma expected_add {n : ℕ} (p : ℝ) (f g : Graph n → ℝ) :
    expected n p (fun G => f G + g G) = expected n p f + expected n p g := by
  unfold expected
  simp only [mul_add, sum_add_distrib]

private lemma expected_zero (n : ℕ) (p : ℝ) : expected n p (fun _ => 0) = 0 := by
  simp [expected]

private lemma trace_expand {n : ℕ} (M : Fin n → Fin n → ℝ) :
    traceMoment M = ∑ i, ∑ j, ∑ k, ∑ l, (M i k * M k j) * (M i l * M l j) := by
  simp only [traceMoment, matSq, pow_two, sum_mul, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_comm

private lemma trace_term_upper {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (i j k l : Fin n) :
    expected n p (fun G =>
      (centeredAdj p G i k * centeredAdj p G k j) *
      (centeredAdj p G i l * centeredAdj p G l j)) ≤
      (if i = j then 1 else 0) + (if k = l then 1 else 0) := by
  by_cases hik : i = k
  · subst k
    simp [centeredAdj_diag, expected_zero]
    split <;> (try split) <;> norm_num
  by_cases hkj : k = j
  · subst k
    simp [centeredAdj_diag, expected_zero]
    split <;> (try split) <;> norm_num
  by_cases hil : i = l
  · subst l
    simp [centeredAdj_diag, expected_zero]
    split <;> (try split) <;> norm_num
  by_cases hlj : l = j
  · subst l
    simp [centeredAdj_diag, expected_zero]
    split <;> norm_num
  simp_rw [centeredAdj_eq_bitVal p _ hik, centeredAdj_eq_bitVal p _ hkj,
    centeredAdj_eq_bitVal p _ hil, centeredAdj_eq_bitVal p _ hlj]
  let L : List (Edge n) := [legalEdge hik, legalEdge hkj, legalEdge hil, legalEdge hlj]
  have hform : ∀ G : Graph n,
      (bitVal (bits G (legalEdge hik)) - p) * (bitVal (bits G (legalEdge hkj)) - p) *
      ((bitVal (bits G (legalEdge hil)) - p) * (bitVal (bits G (legalEdge hlj)) - p)) =
      (L.map (fun e => bitVal (bits G e) - p)).prod := by
    intro G
    simp [L]
    ring
  simp_rw [hform]
  have hle := expected_list_center_upper hp hp' L
  by_cases hij : i = j
  · by_cases hkl : k = l <;> simp [hij, hkl] <;> linarith
  by_cases hkl : k = l
  · simpa [hij, hkl] using hle
  have he₁ : legalEdge hik ≠ legalEdge hkj := by rw [ne_eq, legalEdge_eq]; grind
  have he₂ : legalEdge hik ≠ legalEdge hil := by rw [ne_eq, legalEdge_eq]; grind
  have he₃ : legalEdge hik ≠ legalEdge hlj := by rw [ne_eq, legalEdge_eq]; grind
  have hc : L.count (legalEdge hik) = 1 := by
    simp [L, Ne.symm he₁, Ne.symm he₂, Ne.symm he₃]
  rw [expected_list_center_singleton p L _ hc]
  simp [hij, hkl]

private lemma expected_trace_le {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    expected n p (fun G => traceMoment (centeredAdj p G)) ≤ 2 * (n : ℝ)^3 := by
  simp_rw [trace_expand, expected_sum]
  calc
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        ((if i = j then 1 else 0 : ℝ) + (if k = l then 1 else 0 : ℝ)) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => sum_le_sum fun l _ =>
        trace_term_upper hp hp' i j k l
    _ = _ := by
      simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true, mul_one]
      ring

private def patternEdge {k m : ℕ} (T : Fin m → Fin k × Fin k)
    (r : Pattern k) (t : Fin m) : Sym2 (Fin k) :=
  s(r.val (T t).1, r.val (T t).2)

private def hasLoop {k m : ℕ} (T : Fin m → Fin k × Fin k) (r : Pattern k) : Prop :=
  ∃ t, r.val (T t).1 = r.val (T t).2

private instance decHasLoop {k m : ℕ} (T : Fin m → Fin k × Fin k) (r : Pattern k) :
    Decidable (hasLoop T r) := inferInstanceAs (Decidable (∃ t, r.val (T t).1 = r.val (T t).2))

private def edgeCount {k m : ℕ} (T : Fin m → Fin k × Fin k) (r : Pattern k) : ℕ :=
  (univ.image (patternEdge T r)).card

private noncomputable def templateSum {n k m : ℕ} (T : Fin m → Fin k × Fin k) (G : Graph n) : ℝ :=
  ∑ f : Fin k → Fin n, ∏ t, adj G (f (T t).1) (f (T t).2)

private lemma image_card_comp {ι α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset ι) (g : ι → α) (e : α → β) (he : Function.Injective e) :
    (s.image (e ∘ g)).card = (s.image g).card := by
  rw [← image_image, card_image_of_injective _ he]

private lemma expected_template {n k m : ℕ} (p : ℝ) (T : Fin m → Fin k × Fin k) :
    expected n p (templateSum T) =
      ∑ r : Pattern k, (n.descFactorial (Fintype.card (Blocks r)) : ℝ) *
        (if hasLoop T r then 0 else p ^ edgeCount T r) := by
  unfold templateSum
  rw [expected_sum]
  have hh := sum_by_partition
    (fun f : Fin k → Fin n => expected n p (fun G => ∏ t, adj G (f (T t).1) (f (T t).2)))
    (fun r : Pattern k => if hasLoop T r then 0 else p ^ edgeCount T r)
  rw [Fintype.card_fin] at hh
  apply hh
  intro r e
  by_cases hl : hasLoop T r
  · rw [if_pos hl]
    obtain ⟨t, ht⟩ := hl
    have h : ∀ G : Graph n, (∏ t, adj G (e (block r (T t).1)) (e (block r (T t).2))) = 0 := by
      intro G
      refine prod_eq_zero (mem_univ t) ?_
      have hh : block r (T t).1 = block r (T t).2 := Subtype.ext ht
      rw [hh, adj_diag]
    simp_rw [h, expected_zero]
  · rw [if_neg hl]
    have hn (t : Fin m) : e (block r (T t).1) ≠ e (block r (T t).2) := by
      intro hh
      exact hl ⟨t, congrArg Subtype.val (e.injective hh)⟩
    let l := List.ofFn (fun t => legalEdge (hn t))
    have hh (G : Graph n) :
        (∏ t, adj G (e (block r (T t).1)) (e (block r (T t).2))) =
          (l.map (fun x => bitVal (bits G x))).prod := by
      rw [show l = List.ofFn (fun t => legalEdge (hn t)) from rfl, List.map_ofFn, List.prod_ofFn]
      exact prod_congr rfl fun t _ => adj_eq_bitVal G (hn t)
    simp_rw [hh]
    rw [expected_list_adj]
    congr 1
    have hlist : l.toFinset = univ.image (fun t => legalEdge (hn t)) := by
      ext x
      simp [l, List.mem_ofFn]
    rw [hlist, edgeCount]
    let base : Fin m → Sym2 (Blocks r) := fun t => s(block r (T t).1, block r (T t).2)
    have h₁ : (univ.image (fun t => legalEdge (hn t))).card =
        (univ.image (fun t => (legalEdge (hn t)).val)).card :=
      (image_card_comp univ _ _ Subtype.val_injective).symm
    rw [h₁]
    exact (image_card_comp univ base (Sym2.map e) (Sym2.map.injective e.injective)).trans
      (image_card_comp univ base (Sym2.map Subtype.val) (Sym2.map.injective Subtype.val_injective)).symm

private def crossTemplate : Fin 4 → Fin 6 × Fin 6 := ![(0,1),(0,2),(3,1),(4,5)]
private def starTemplate : Fin 4 → Fin 6 × Fin 6 := ![(0,1),(0,2),(0,3),(4,5)]
private def squareTemplate : Fin 4 → Fin 6 × Fin 6 := ![(0,1),(0,2),(3,4),(3,5)]

private lemma sum_tuple {k : ℕ} {α : Type*} [Fintype α] (f : (Fin (k+1) → α) → ℝ) :
    (∑ x, f x) = ∑ a : α, ∑ x : Fin k → α, f (Fin.cons a x) := by
  calc
    _ = ∑ ax : α × (Fin k → α), f (Fin.cons ax.1 ax.2) := by
      exact Fintype.sum_equiv (Fin.consEquiv (fun _ => α)).symm _ _ fun x => by
        exact congrArg f ((Fin.consEquiv (fun _ => α)).apply_symm_apply x).symm
    _ = _ := Fintype.sum_prod_type _

private lemma sum_tuple_zero {α : Type*} [Fintype α] (f : (Fin 0 → α) → ℝ) :
    (∑ x, f x) = f Fin.elim0 := by
  let : Unique (Fin 0 → α) := ⟨⟨Fin.elim0⟩, fun x => funext (fun i => Fin.elim0 i)⟩
  exact Fintype.sum_unique _

private lemma sum_tuple_six {α : Type*} [Fintype α] (f : (Fin 6 → α) → ℝ) :
    (∑ x, f x) = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f ![a,b,c,d,e,g] := by
  simp only [sum_tuple, sum_tuple_zero]
  congr 6

private lemma cross_template_eq {n : ℕ} (G : Graph n) :
    templateSum crossTemplate G = volume G * quad (adj G) (degree G) := by
  rw [templateSum, sum_tuple_six]
  simp only [Fin.prod_univ_four]
  change (∑ i, ∑ j, ∑ a, ∑ b, ∑ c, ∑ d,
    adj G i j * adj G i a * adj G b j * adj G c d) = _
  rw [mul_comm, quad, sum_mul]
  simp_rw [sum_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have h (a b : Fin n) : (∑ c, ∑ d, adj G i j * adj G i a * adj G b j * adj G c d) =
      adj G i j * adj G i a * adj G j b * volume G := by
    rw [adj_symm G b j]
    simp only [← mul_sum, sum_adj, volume]
  simp_rw [h, ← sum_mul]
  simp_rw [← mul_sum, sum_adj]
  have ha (a : Fin n) : adj G i j * adj G i a * degree G j =
      (adj G i j * degree G j) * adj G i a := by ring
  simp_rw [ha, ← mul_sum, sum_adj]
  ring

private lemma star_template_eq {n : ℕ} (G : Graph n) :
    templateSum starTemplate G = volume G * ∑ i, degree G i ^ 3 := by
  rw [templateSum, sum_tuple_six]
  simp only [Fin.prod_univ_four]
  change (∑ i, ∑ j, ∑ a, ∑ b, ∑ c, ∑ d,
    adj G i j * adj G i a * adj G i b * adj G c d) = _
  rw [mul_comm, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have h (j a b : Fin n) : (∑ c, ∑ d, adj G i j * adj G i a * adj G i b * adj G c d) =
      adj G i j * adj G i a * adj G i b * volume G := by
    simp only [← mul_sum, sum_adj, volume]
  simp_rw [h, ← sum_mul]
  simp_rw [← mul_sum, sum_adj]
  have ha (a j : Fin n) : adj G i j * adj G i a * degree G i =
      (adj G i j * degree G i) * adj G i a := by ring
  simp_rw [ha, ← mul_sum, sum_adj]
  have hj (j : Fin n) : adj G i j * degree G i * degree G i =
      adj G i j * (degree G i)^2 := by ring
  simp_rw [hj, ← sum_mul, sum_adj]
  ring

private lemma square_template_eq {n : ℕ} (G : Graph n) :
    templateSum squareTemplate G = squareDegrees G ^ 2 := by
  rw [templateSum, sum_tuple_six]
  simp only [Fin.prod_univ_four]
  change (∑ i, ∑ j, ∑ a, ∑ b, ∑ c, ∑ d,
    adj G i j * adj G i a * adj G b c * adj G b d) = _
  have h (i j a b : Fin n) : (∑ c, ∑ d, adj G i j * adj G i a * adj G b c * adj G b d) =
      (adj G i j * adj G i a) * degree G b ^ 2 := by
    simp_rw [← mul_sum, sum_adj]
    rw [show (∑ c, adj G i j * adj G i a * adj G b c * degree G b) =
        ∑ c, (adj G i j * adj G i a) * (adj G b c * degree G b) by
      exact sum_congr rfl fun _ _ => by ring]
    rw [← mul_sum, ← sum_mul, sum_adj, pow_two]
  simp_rw [h, ← mul_sum]
  change (∑ i, ∑ j, ∑ a, adj G i j * adj G i a * squareDegrees G) = _
  conv_rhs =>
    rw [pow_two]
    lhs
    unfold squareDegrees
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have ha (j : Fin n) : (∑ a, adj G i j * adj G i a * squareDegrees G) =
      adj G i j * (degree G i * squareDegrees G) := by
    rw [← sum_mul, ← mul_sum, sum_adj]
    ring
  simp_rw [ha, ← sum_mul, sum_adj]
  ring

private lemma row_center_eq {n : ℕ} (p : ℝ) (G : Graph n) (i : Fin n) :
    (∑ j, centeredAdj p G i j) = degree G i - ((n : ℝ) - 1) * p := by
  simp only [centeredAdj, sum_sub_distrib, sum_adj]
  congr 1
  have he (j : Fin n) : (if i = j then 0 else p) = p - (if i = j then p else 0) := by
    split <;> simp
  simp only [he, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    sum_ite_eq, mem_univ, if_true]
  ring

private lemma fourth_sum {n : ℕ} (f : Fin n → ℝ) :
    (∑ j, f j)^4 = ∑ a, ∑ b, ∑ c, ∑ d, f a * (f b * (f c * f d)) := by
  rw [show (∑ j, f j)^4 = (∑ j, f j)*((∑ j, f j)*((∑ j, f j)*(∑ j, f j))) by ring]
  simp only [mul_sum, sum_mul]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
    sum_congr rfl fun d _ => by ring

private lemma list_singleton_of_no_pairings {α : Type*} [DecidableEq α] [BEq α] [LawfulBEq α]
    (a b c d : α) (h₁ : ¬ (a = b ∧ c = d)) (h₂ : ¬ (a = c ∧ b = d))
    (h₃ : ¬ (a = d ∧ b = c)) : ∃ e, ([a,b,c,d] : List α).count e = 1 := by
  have h : (a ≠ b ∧ a ≠ c ∧ a ≠ d) ∨ (b ≠ a ∧ b ≠ c ∧ b ≠ d) ∨
      (c ≠ a ∧ c ≠ b ∧ c ≠ d) ∨ (d ≠ a ∧ d ≠ b ∧ d ≠ c) := by
    by_cases hab : a = b <;> by_cases hac : a = c <;> by_cases had : a = d <;>
      by_cases hbc : b = c <;> by_cases hbd : b = d <;> by_cases hcd : c = d <;> grind
  rcases h with ha | hb | hc | hd
  · exact ⟨a, by simp [Ne.symm ha.1, Ne.symm ha.2.1, Ne.symm ha.2.2]⟩
  · exact ⟨b, by simp [Ne.symm hb.1, Ne.symm hb.2.1, Ne.symm hb.2.2]⟩
  · exact ⟨c, by simp [hc.2.2, Ne.symm hc.1, Ne.symm hc.2.1]⟩
  · exact ⟨d, by simp [Ne.symm hd.1, Ne.symm hd.2.1, Ne.symm hd.2.2]⟩

private lemma degree_term_upper {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (i a b c d : Fin n) :
    expected n p (fun G => centeredAdj p G i a *
      (centeredAdj p G i b * (centeredAdj p G i c * centeredAdj p G i d))) ≤
        (if a = b ∧ c = d then 1 else 0) +
        (if a = c ∧ b = d then 1 else 0) + (if a = d ∧ b = c then 1 else 0) := by
  have hn : (0 : ℝ) ≤ (if a = b ∧ c = d then 1 else 0) +
        (if a = c ∧ b = d then 1 else 0) + (if a = d ∧ b = c then 1 else 0) := by positivity
  by_cases ha : i = a
  · subst a
    simpa [centeredAdj_diag, expected_zero] using hn
  by_cases hb : i = b
  · subst b
    simpa [centeredAdj_diag, expected_zero] using hn
  by_cases hc : i = c
  · subst c
    simpa [centeredAdj_diag, expected_zero] using hn
  by_cases hd : i = d
  · subst d
    simpa [centeredAdj_diag, expected_zero] using hn
  simp_rw [centeredAdj_eq_bitVal p _ ha, centeredAdj_eq_bitVal p _ hb,
    centeredAdj_eq_bitVal p _ hc, centeredAdj_eq_bitVal p _ hd]
  let L : List (Edge n) := [legalEdge ha, legalEdge hb, legalEdge hc, legalEdge hd]
  have hL (G : Graph n) : (L.map (fun e => bitVal (bits G e) - p)).prod =
      (bitVal (bits G (legalEdge ha)) - p) *
      ((bitVal (bits G (legalEdge hb)) - p) *
      ((bitVal (bits G (legalEdge hc)) - p) * (bitVal (bits G (legalEdge hd)) - p))) := by
    simp [L]
  simp_rw [← hL]
  have hx := expected_list_center_upper hp hp' L
  by_cases h₁ : a = b ∧ c = d
  · simp only [if_pos h₁]
    exact hx.trans (by linarith [show (0:ℝ) ≤ (if a = c ∧ b = d then 1 else 0) by positivity,
      show (0:ℝ) ≤ (if a = d ∧ b = c then 1 else 0) by positivity])
  by_cases h₂ : a = c ∧ b = d
  · simp only [if_pos h₂, if_neg h₁, zero_add]
    exact hx.trans (by linarith [show (0:ℝ) ≤ (if a = d ∧ b = c then 1 else 0) by positivity])
  by_cases h₃ : a = d ∧ b = c
  · simpa only [if_neg h₁, if_neg h₂, if_pos h₃, zero_add] using hx
  have eqEndpoint (j k : Fin n) (hj : i ≠ j) (hk : i ≠ k) :
      legalEdge hj = legalEdge hk ↔ j = k := by
    rw [legalEdge_eq]
    simp [hk]
  obtain ⟨e, he⟩ := list_singleton_of_no_pairings (legalEdge ha) (legalEdge hb)
    (legalEdge hc) (legalEdge hd)
    (by simpa only [eqEndpoint] using h₁) (by simpa only [eqEndpoint] using h₂)
    (by simpa only [eqEndpoint] using h₃)
  rw [expected_list_center_singleton p L e he]
  exact hn

private lemma expected_degree_fourth_le {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (i : Fin n) :
    expected n p (fun G => (degree G i - ((n : ℝ)-1)*p)^4) ≤ 3 * (n : ℝ)^2 := by
  simp_rw [← row_center_eq p _ i, fourth_sum, expected_sum]
  calc
    _ ≤ ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        ((if a = b ∧ c = d then 1 else 0 : ℝ) + (if a = c ∧ b = d then 1 else 0 : ℝ) +
          (if a = d ∧ b = c then 1 else 0 : ℝ)) :=
      sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun c _ => sum_le_sum fun d _ =>
        degree_term_upper hp hp' i a b c d
    _ = _ := by
      simp only [sum_add_distrib, ite_and, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ,
        if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      ring

private def patternCount (T : Fin 4 → Fin 6 × Fin 6) (a b : ℕ) : ℕ :=
  (univ.filter fun r : Pattern 6 => ¬ hasLoop T r ∧
    Fintype.card (Blocks r) = a ∧ edgeCount T r = b).card

private lemma trace_nonneg {n : ℕ} (M : Fin n → Fin n → ℝ) : 0 ≤ traceMoment M :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

private lemma abs_quad_center_le {n : ℕ} (p : ℝ) (G : Graph n) (x : Fin n → ℝ) :
    |quad (centeredAdj p G) x| ≤
      Real.sqrt (Real.sqrt (traceMoment (centeredAdj p G))) * normSq x := by
  let T := traceMoment (centeredAdj p G)
  have ht : 0 ≤ T := trace_nonneg _
  have hx : 0 ≤ normSq x := normSq_nonneg x
  have hc := quad_fourth_le (centeredAdj p G) (centeredAdj_symm p G) x
  have hs : (Real.sqrt (Real.sqrt T) * normSq x)^4 = T * normSq x ^ 4 := by
    rw [mul_pow]
    congr 1
    rw [show (4 : ℕ) = 2*2 from rfl, pow_mul,
      Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt ht]
  apply le_of_not_gt
  intro hh
  have hlt := pow_lt_pow_left₀ hh (mul_nonneg (Real.sqrt_nonneg _) hx) (by decide : 4 ≠ 0)
  rw [hs, show |quad (centeredAdj p G) x|^4 = quad (centeredAdj p G) x ^ 4 by
    rw [show (4 : ℕ) = 2*2 from rfl, pow_mul, pow_mul, sq_abs]] at hlt
  exact (not_lt_of_ge hc) hlt

private lemma ratio_on_good {n : ℕ} {p m : ℝ} (hp : 0 ≤ p) (hm : 0 < m)
    (G : Graph n) (hg : ∀ i, m/2 ≤ degree G i) :
    |numerator G / denominator G| ≤ (2/m) *
      (Real.sqrt (Real.sqrt (traceMoment (centeredAdj p G))) +
        p * degreeDeviation m G / m^2 + p) := by
  let x := centered G
  let H := degreeDeviation m G
  let t := Real.sqrt (Real.sqrt (traceMoment (centeredAdj p G)))
  let C := t + p*H/m^2 + p
  have hH : 0 ≤ H := sum_nonneg fun _ _ => sq_nonneg _
  have hC : 0 ≤ C := by dsimp [C]; positivity
  change _ ≤ (2/m)*C
  by_cases hb : denominator G = 0
  · rw [hb, div_zero, abs_zero]
    exact mul_nonneg (by positivity) hC
  have hv : volume G ≠ 0 := fun h => hb (denominator_zero_of_volume_zero G h)
  have hV : 0 < volume G := lt_of_le_of_ne (volume_nonneg G) hv.symm
  have hD : 0 < denominator G := lt_of_le_of_ne (denominator_nonneg G) (Ne.symm hb)
  have hproj : (∑ i, x i)^2 ≤ (H/m^2) * normSq x := by
    have hh := mean_projection m G hv
    calc
      _ ≤ H * normSq x / m^2 := by
        apply (le_div_iff₀ (sq_pos_of_pos hm)).mpr
        rw [mul_comm]
        exact hh
      _ = _ := by ring
  have hq : |quad (adj G) x| ≤ C * normSq x := by
    rw [quad_split]
    calc
      _ ≤ |quad (centeredAdj p G) x| + |p * ((∑ i, x i)^2 - normSq x)| := abs_add_le _ _
      _ ≤ t * normSq x + p * ((H/m^2) * normSq x + normSq x) := by
        apply add_le_add (abs_quad_center_le p G x)
        rw [abs_mul, abs_of_nonneg hp]
        refine mul_le_mul_of_nonneg_left ?_ hp
        calc
          _ ≤ |(∑ i, x i)^2| + |-normSq x| := by rw [sub_eq_add_neg]; exact abs_add_le _ _
          _ = (∑ i, x i)^2 + normSq x := by simp [abs_of_nonneg (normSq_nonneg x)]
          _ ≤ _ := add_le_add_left hproj _
      _ = _ := by dsimp [C]; ring
  have hlow : (m/2) * normSq x ≤ ∑ i, degree G i * (x i)^2 := by
    rw [normSq, mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hg i) (sq_nonneg _)
  rw [abs_div, abs_of_pos hD, div_le_iff₀ hD, numerator_eq G hv, denominator_eq G hv,
    abs_mul, abs_of_pos hV]
  change volume G * |quad (adj G) x| ≤ (2/m*C) * (volume G * ∑ i, degree G i * (x i)^2)
  calc
    _ ≤ volume G * (C * normSq x) := mul_le_mul_of_nonneg_left hq hV.le
    _ = (2/m*C*volume G) * ((m/2) * normSq x) := by field_simp
    _ ≤ _ := by
      rw [mul_assoc (2/m*C)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlow hV.le) (by positivity)

private noncomputable def prob {n : ℕ} (p : ℝ) (P : Graph n → Prop) : ℝ :=
  expected n p (fun G => if P G then 1 else 0)

private lemma markov {n : ℕ} {p c : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hc : 0 < c)
    (f : Graph n → ℝ) (hf : ∀ G, 0 ≤ f G) :
    prob p (fun G => c ≤ f G) ≤ expected n p f / c := by
  unfold prob
  rw [div_eq_inv_mul, ← expected_const_mul]
  apply expected_mono hp hp'
  intro G
  by_cases h : c ≤ f G
  · rw [if_pos h, ← div_eq_inv_mul, le_div_iff₀ hc, one_mul]
    exact h
  · simpa only [if_neg h, mul_zero] using mul_nonneg (inv_nonneg.mpr hc.le) (hf G)

private lemma prob_exists_le {n : ℕ} {ι : Type*} [Fintype ι] {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (P : ι → Graph n → Prop) :
    prob p (fun G => ∃ i, P i G) ≤ ∑ i, prob p (P i) := by
  unfold prob
  rw [← expected_sum]
  apply expected_mono hp hp'
  intro G
  by_cases h : ∃ i, P i G
  · obtain ⟨i, hi⟩ := h
    rw [if_pos ⟨i, hi⟩]
    have hsingle := single_le_sum (f := fun i => if P i G then (1:ℝ) else 0)
      (fun j _ => by positivity) (mem_univ i)
    simpa only [if_pos hi] using hsingle
  · rw [if_neg h]
    exact sum_nonneg fun i _ => by positivity

private lemma expected_sqrt_le {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (f : Graph n → ℝ)
    (hf : ∀ G, 0 ≤ f G) :
    expected n p (fun G => Real.sqrt (f G)) ≤ Real.sqrt (expected n p f) := by
  have hw (G : Graph n) : 0 ≤ weight p G :=
    mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _)
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Graph n))
    (fun G => Real.sqrt (weight p G)) (fun G => Real.sqrt (weight p G * f G))
  have hl (G : Graph n) : Real.sqrt (weight p G) * Real.sqrt (weight p G * f G) =
      weight p G * Real.sqrt (f G) := by
    rw [Real.sqrt_mul (hw G), ← mul_assoc, ← pow_two, Real.sq_sqrt (hw G)]
  simp_rw [hl, Real.sq_sqrt (hw _), Real.sq_sqrt (mul_nonneg (hw _) (hf _))] at h
  have hone : (∑ G : Graph n, weight p G) = 1 := by simpa [expected] using expected_one n p
  rw [hone, one_mul] at h
  exact Real.le_sqrt_of_sq_le h

private lemma expected_trace_root_le {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    expected n p (fun G => Real.sqrt (Real.sqrt (traceMoment (centeredAdj p G)))) ≤
      Real.sqrt (Real.sqrt (2 * (n : ℝ)^3)) := by
  let f : Graph n → ℝ := fun G => traceMoment (centeredAdj p G)
  exact (expected_sqrt_le hp hp' (fun G => Real.sqrt (f G)) (fun _ => Real.sqrt_nonneg _)).trans
    (Real.sqrt_le_sqrt ((expected_sqrt_le hp hp' f (fun _ => trace_nonneg _)).trans
      (Real.sqrt_le_sqrt (expected_trace_le hp hp'))))

private lemma expected_deviation_le {n : ℕ} {p : ℝ} (hn : 0 < n) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    expected n p (degreeDeviation (((n : ℝ)-1)*p)) ≤ 4 * (n : ℝ)^2 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold degreeDeviation
  rw [expected_sum]
  calc
    _ ≤ ∑ _ : Fin n, 4 * (n : ℝ) := by
      refine sum_le_sum fun i _ => ?_
      let f : Graph n → ℝ := fun G => degree G i - ((n : ℝ)-1)*p
      change expected n p (fun G => f G ^ 2) ≤ _
      calc
        _ ≤ expected n p (fun G => (n : ℝ) + (n : ℝ)⁻¹ * f G ^ 4) := by
          apply expected_mono hp hp'
          intro G
          rw [← div_eq_inv_mul]
          apply (sub_le_iff_le_add').mp
          apply (le_div_iff₀ hn').mpr
          nlinarith [sq_nonneg ((f G)^2 - (n : ℝ))]
        _ = (n : ℝ) + (n : ℝ)⁻¹ * expected n p (fun G => f G ^ 4) := by
          rw [expected_add, expected_const_mul]
          have he : expected n p (fun _ => (n : ℝ)) = n := by
            simpa [expected_const_mul, expected_one] using
              (expected_const_mul (n := n) p (n : ℝ) (fun _ => 1))
          rw [he]
        _ ≤ 4 * (n : ℝ) := by
          calc
            _ ≤ (n : ℝ) + (n : ℝ)⁻¹ * (3*(n : ℝ)^2) :=
              add_le_add_right (mul_le_mul_of_nonneg_left (expected_degree_fourth_le hp hp' i)
                (inv_nonneg.mpr hn'.le)) _
            _ = _ := by field_simp; ring
    _ = _ := by simp; ring

private lemma bad_degree_prob_le {n : ℕ} {p : ℝ} (hn : 1 < n) (hp : 0 < p) (hp' : p ≤ 1) :
    let m := ((n : ℝ)-1)*p
    prob p (fun G : Graph n => ∃ i, degree G i < m/2) ≤ 3 * (n : ℝ)^3 / (m/2)^4 := by
  dsimp only
  let m := ((n : ℝ)-1)*p
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hm : 0 < m := mul_pos (sub_pos.mpr hn') hp
  have hc : 0 < (m/2)^4 := by positivity
  calc
    _ ≤ ∑ i : Fin n, prob p (fun G => degree G i < m/2) :=
      prob_exists_le hp.le hp' _
    _ ≤ ∑ _ : Fin n, (3*(n : ℝ)^2) / (m/2)^4 := by
      refine sum_le_sum fun i _ => ?_
      let f : Graph n → ℝ := fun G => (degree G i - m)^4
      calc
        _ ≤ prob p (fun G => (m/2)^4 ≤ f G) := by
          unfold prob
          apply expected_mono hp.le hp'
          intro G
          by_cases h : degree G i < m/2
          · have hh : m/2 ≤ m - degree G i := by linarith
            have hpow := pow_le_pow_left₀ (show 0 ≤ m/2 by positivity) hh 4
            have hpow' : (m/2)^4 ≤ f G := by
              have hh' : (m - degree G i)^4 = f G := by dsimp [f]; ring
              rwa [hh'] at hpow
            simp [h, hpow']
          · simp only [if_neg h]
            positivity
        _ ≤ expected n p f / (m/2)^4 :=
          markov hp.le hp' hc _ (fun G => by dsimp [f]; positivity)
        _ ≤ _ := div_le_div_of_nonneg_right (expected_degree_fourth_le hp.le hp' i) hc.le
    _ = _ := by simp; ring

private def countTable (T : Fin 4 → Fin 6 × Fin 6) : Fin 7 × Fin 5 → ℕ :=
  fun ab => patternCount T ab.1.val ab.2.val

-- The rows count vertex identifications by the number of blocks and distinct edges.
private def crossTable : Fin 7 → Fin 5 → ℕ :=
  ![![0,0,0,0,0], ![0,0,0,0,0], ![0,2,0,0,0], ![0,0,12,10,0],
    ![0,0,1,18,12], ![0,0,0,2,9], ![0,0,0,0,1]]
private def starTable : Fin 7 → Fin 5 → ℕ :=
  ![![0,0,0,0,0], ![0,0,0,0,0], ![0,2,0,0,0], ![0,0,16,6,0],
    ![0,0,1,24,6], ![0,0,0,3,8], ![0,0,0,0,1]]
private def squareTable : Fin 7 → Fin 5 → ℕ :=
  ![![0,0,0,0,0], ![0,0,0,0,0], ![0,2,0,0,0], ![0,0,14,8,0],
    ![0,0,1,20,10], ![0,0,0,2,9], ![0,0,0,0,1]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private lemma cross_table_correct : ∀ a : Fin 7, ∀ b : Fin 5,
    countTable crossTemplate (a,b) = crossTable a b := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private lemma star_table_correct : ∀ a : Fin 7, ∀ b : Fin 5,
    countTable starTemplate (a,b) = starTable a b := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private lemma square_table_correct : ∀ a : Fin 7, ∀ b : Fin 5,
    countTable squareTemplate (a,b) = squareTable a b := by decide

private lemma expected_template_table {n : ℕ} (p : ℝ) (T : Fin 4 → Fin 6 × Fin 6) :
    expected n p (templateSum T) =
      ∑ ab : Fin 7 × Fin 5, (countTable T ab : ℝ) *
        ((n.descFactorial ab.1.val : ℝ) * p ^ ab.2.val) := by
  let s := (univ : Finset (Pattern 6)).filter fun r => ¬ hasLoop T r
  let stat : Pattern 6 → Fin 7 × Fin 5 := fun r =>
    (⟨Fintype.card (Blocks r), Nat.lt_succ_of_le
      (by simpa using Fintype.card_le_of_embedding (Function.Embedding.subtype (fun i => r.val i = i)))⟩,
      ⟨edgeCount T r, Nat.lt_succ_of_le (by simpa [edgeCount] using
        (card_image_le (s := (univ : Finset (Fin 4))) (f := patternEdge T r)))⟩)
  let F : Fin 7 × Fin 5 → ℝ := fun ab => (n.descFactorial ab.1.val : ℝ) * p ^ ab.2.val
  rw [expected_template]
  calc
    _ = ∑ r ∈ s, F (stat r) := by
      unfold s
      rw [sum_filter]
      refine sum_congr rfl fun r _ => ?_
      by_cases h : hasLoop T r <;> simp [h, F, stat]
    _ = ∑ ab : Fin 7 × Fin 5, ∑ _r ∈ s with stat _r = ab, F ab :=
      (sum_fiberwise_of_maps_to' (fun _ _ => mem_univ _) F).symm
    _ = _ := by
      refine sum_congr rfl fun ab _ => ?_
      have hf : (s.filter fun r => stat r = ab) =
          univ.filter (fun r : Pattern 6 => ¬ hasLoop T r ∧
            Fintype.card (Blocks r) = ab.1.val ∧ edgeCount T r = ab.2.val) := by
        ext r
        simp [s, stat, Prod.ext_iff, Fin.ext_iff]
      rw [sum_const, nsmul_eq_mul, hf]
      rfl

private lemma expected_sub {n : ℕ} (p : ℝ) (f g : Graph n → ℝ) :
    expected n p (fun G => f G - g G) = expected n p f - expected n p g := by
  unfold expected
  simp only [mul_sub, sum_sub_distrib]

private lemma numerator_templates {n : ℕ} (G : Graph n) :
    numerator G = templateSum crossTemplate G - templateSum squareTemplate G := by
  rw [cross_template_eq, square_template_eq]
  have h : (∑ i, ∑ j, if G.Adj i j then degree G i * degree G j else 0) =
      quad (adj G) (degree G) := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases hij : G.Adj i j <;> simp [adj, hij]
  simp only [numerator, volume, squareDegrees, h]

private lemma denominator_templates {n : ℕ} (G : Graph n) :
    denominator G = templateSum starTemplate G - templateSum squareTemplate G := by
  rw [star_template_eq, square_template_eq]
  rfl

private lemma expected_numerator_exact (n : ℕ) (p : ℝ) :
    expected n p numerator =
      -2 * (n.descFactorial 3 : ℝ) * p^2 * (1-p) -
        2 * (n.descFactorial 4 : ℝ) * p^3 * (1-p) := by
  rw [show @numerator n = (fun G => templateSum crossTemplate G - templateSum squareTemplate G)
    from funext numerator_templates, expected_sub, expected_template_table, expected_template_table]
  simp_rw [Fintype.sum_prod_type, cross_table_correct, square_table_correct]
  norm_num [Fin.sum_univ_succ, crossTable, squareTable]
  ring

private lemma expected_denominator_exact (n : ℕ) (p : ℝ) :
    expected n p denominator =
      2 * (n.descFactorial 3 : ℝ) * p^2 * (1-p) +
        4 * (n.descFactorial 4 : ℝ) * p^3 * (1-p) +
          (n.descFactorial 5 : ℝ) * p^3 * (1-p) := by
  rw [show @denominator n = (fun G => templateSum starTemplate G - templateSum squareTemplate G)
    from funext denominator_templates, expected_sub, expected_template_table, expected_template_table]
  simp_rw [Fintype.sum_prod_type, star_table_correct, square_table_correct]
  norm_num [Fin.sum_univ_succ, starTable, squareTable]
  ring

private lemma denominator_positive_of_degree_diff {n : ℕ} (G : Graph n) {i j : Fin n}
    (hi : 0 < degree G i) (hj : 0 < degree G j) (hne : degree G i ≠ degree G j) :
    0 < denominator G := by
  have hv : 0 < volume G := lt_of_lt_of_le hi
    (single_le_sum (f := degree G) (fun k _ => degree_nonneg G k) (mem_univ i))
  rw [denominator_eq G hv.ne']
  apply mul_pos hv
  have h : centered G i ≠ 0 ∨ centered G j ≠ 0 := by
    by_contra! h
    apply hne
    unfold centered at h
    linarith [h.1, h.2]
  rcases h with h | h
  · exact lt_of_lt_of_le (mul_pos hi (sq_pos_of_ne_zero h))
      (single_le_sum (fun k _ => mul_nonneg (degree_nonneg G k) (sq_nonneg _)) (mem_univ i))
  · exact lt_of_lt_of_le (mul_pos hj (sq_pos_of_ne_zero h))
      (single_le_sum (fun k _ => mul_nonneg (degree_nonneg G k) (sq_nonneg _)) (mem_univ j))

private lemma unconditioned_ratio_bound {n : ℕ} {p : ℝ} (hn : 1 < n) (hp : 0 < p) (hp' : p ≤ 1) :
    let m := ((n : ℝ)-1)*p
    |expected n p (fun G => numerator G / denominator G)| ≤
      (2/m) * (Real.sqrt (Real.sqrt (2*(n : ℝ)^3)) + p*(4*(n : ℝ)^2)/m^2 + p) +
        3*(n : ℝ)^3/(m/2)^4 := by
  dsimp only
  let m := ((n : ℝ)-1)*p
  have hm : 0 < m := mul_pos (sub_pos.mpr (by exact_mod_cast hn)) hp
  let bad : Graph n → Prop := fun G => ∃ i, degree G i < m/2
  let T : Graph n → ℝ := fun G => Real.sqrt (Real.sqrt (traceMoment (centeredAdj p G)))
  let H : Graph n → ℝ := degreeDeviation m
  have hb (G : Graph n) : |numerator G / denominator G| ≤
      (2/m) * (T G + (p/m^2) * H G + p) + (if bad G then 1 else 0) := by
    by_cases h : bad G
    · have hfac : 0 ≤ (2/m) * (T G + (p/m^2) * H G + p) := by
        have hH : 0 ≤ H G := sum_nonneg fun _ _ => sq_nonneg _
        have hT : 0 ≤ T G := Real.sqrt_nonneg _
        positivity
      rw [if_pos h]
      linarith [abs_ratio_le_one G]
    · have hg (i : Fin n) : m/2 ≤ degree G i := le_of_not_gt fun hi => h ⟨i, hi⟩
      rw [if_neg h, add_zero]
      have he : (p/m^2) * H G = p * H G / m^2 := by ring
      rw [he]
      exact ratio_on_good hp.le hm G hg
  calc
    _ ≤ expected n p (fun G => |numerator G / denominator G|) := expected_abs_le hp.le hp' _
    _ ≤ expected n p (fun G => (2/m) * (T G + (p/m^2) * H G + p) +
        (if bad G then 1 else 0)) := expected_mono hp.le hp' hb
    _ = (2/m)*(expected n p T + (p/m^2)*expected n p H + p) + prob p bad := by
      rw [expected_add, expected_const_mul, expected_add, expected_add, expected_const_mul]
      have hconst : expected n p (fun _ => p) = p := by
        simpa [expected_one] using expected_const_mul (n := n) p p (fun _ => 1)
      rw [hconst]
      unfold prob
      congr 1
      apply congrArg (expected n p)
      funext G
      by_cases hh : bad G <;> simp [hh]
    _ ≤ _ := by
      have hT := expected_trace_root_le (n := n) hp.le hp'
      have hH := expected_deviation_le (show 0 < n by omega) hp.le hp'
      have hd := bad_degree_prob_le hn hp hp'
      have h₁ : 0 ≤ (2/m) := by positivity
      have h₂ : 0 ≤ p/m^2 := by positivity
      have he : (p/m^2)*(4*(n:ℝ)^2) = p*(4*(n:ℝ)^2)/m^2 := by ring
      rw [← he]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (add_le_add_left (add_le_add hT (mul_le_mul_of_nonneg_left hH h₂)) p) h₁) hd

private def putBit {n : ℕ} (e : Edge n) (v : Bool) (b : {j : Edge n // j ≠ e} → Bool)
    (j : Edge n) : Bool := if h : j = e then v else b ⟨j,h⟩

private def splitBit {n : ℕ} (e : Edge n) :
    (Edge n → Bool) ≃ (({j : Edge n // j ≠ e} → Bool) × Bool) where
  toFun b := (fun j => b j.val, b e)
  invFun bv := putBit e bv.2 bv.1
  left_inv b := by
    funext j
    by_cases h : j = e <;> simp [putBit, h]
  right_inv bv := by
    apply Prod.ext
    · funext j
      simp [putBit, j.property]
    · simp [putBit]

private lemma prob_lower_from_bit {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (e : Edge n)
    (P : Graph n → Prop)
    (hP : ∀ b, P (graphOfBits (putBit e false b)) ∨ P (graphOfBits (putBit e true b))) :
    min p (1-p) ≤ prob p P := by
  let B := {j : Edge n // j ≠ e}
  let W : (B → Bool) → ℝ := fun b => ∏ j, bernoulli p (b j)
  let c := min p (1-p)
  have hw (b : B → Bool) : 0 ≤ W b :=
    prod_nonneg fun j _ => by cases b j <;> simp [bernoulli, hp, sub_nonneg.mpr hp']
  have hone : (∑ b, W b) = 1 := by
    unfold W
    rw [← Fintype.prod_sum (fun (_ : B) => bernoulli p)]
    simp [bernoulli]
  have hsplit : prob p P = ∑ b : B → Bool, W b *
      ((1-p) * (if P (graphOfBits (putBit e false b)) then 1 else 0) +
        p * (if P (graphOfBits (putBit e true b)) then 1 else 0)) := by
    unfold prob
    rw [expected_eq_bits]
    calc
      _ = ∑ bv : (B → Bool) × Bool, (∏ j, bernoulli p (putBit e bv.2 bv.1 j)) *
          (if P (graphOfBits (putBit e bv.2 bv.1)) then 1 else 0) := by
        refine Fintype.sum_equiv (splitBit e) _ _ fun b => ?_
        have h : putBit e ((splitBit e b).2) ((splitBit e b).1) = b := (splitBit e).left_inv b
        rw [h]
      _ = _ := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun b _ => ?_
        simp_rw [Fintype.prod_eq_mul_prod_subtype_ne _ e]
        have hbit (v : Bool) : putBit e v b e = v := by simp [putBit]
        have hrest (v : Bool) (j : B) : putBit e v b j.val = b j := by simp [putBit, j.property]
        simp only [hbit, hrest]
        by_cases h₀ : P (graphOfBits (putBit e false b)) <;>
          by_cases h₁ : P (graphOfBits (putBit e true b)) <;>
          simp [bernoulli, W, h₀, h₁] <;> ring
  rw [hsplit]
  calc
    c = ∑ b, W b * c := by rw [← sum_mul, hone, one_mul]
    _ ≤ _ := by
      refine sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (hw b)
      have hl := hP b
      by_cases h₀ : P (graphOfBits (putBit e false b)) <;>
        by_cases h₁ : P (graphOfBits (putBit e true b)) <;>
        simp only [h₀, h₁, if_true, if_false, mul_one, mul_zero, zero_add, add_zero] at *
      · exact (min_le_left _ _).trans (by linarith)
      · exact min_le_right _ _
      · exact min_le_left _ _
      · contradiction

-- Flipping one edge incident to i and disjoint from j changes their degree difference by one.
private lemma degree_diff_prob_lower {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    min p (1-p) ≤ prob p (fun G => degree G i ≠ degree G j) := by
  let e := legalEdge hik
  apply prob_lower_from_bit hp hp' e
  intro b
  let G₀ := graphOfBits (putBit e false b)
  let G₁ := graphOfBits (putBit e true b)
  have hbits (v : Bool) (u : Edge n) :
      bits (graphOfBits (putBit e v b)) u = putBit e v b u :=
    congrFun ((graphBits n).right_inv _) u
  have hrow (u l : Fin n) (hne : u ≠ l) :
      adj G₀ u l = adj G₁ u l + (if legalEdge hne = e then -1 else 0) := by
    rw [adj_eq_bitVal G₀ hne, adj_eq_bitVal G₁ hne]
    dsimp [G₀, G₁]
    rw [hbits, hbits]
    by_cases h : legalEdge hne = e <;> simp [putBit, h, bitVal]
  have hi : degree G₀ i = degree G₁ i - 1 := by
    rw [← sum_adj, ← sum_adj]
    have h (l : Fin n) : adj G₀ i l = adj G₁ i l - (if l = k then 1 else 0) := by
      by_cases hne : i = l
      · subst l
        simp [adj_diag, hik]
      have he : legalEdge hne = e ↔ l = k := by
        change legalEdge hne = legalEdge hik ↔ _
        rw [legalEdge_eq]
        simp [hik]
      rw [hrow i l hne]
      by_cases hl : l = k
      · rw [if_pos (he.mpr hl), if_pos hl]
        ring
      · rw [if_neg (fun h => hl (he.mp h)), if_neg hl]
        ring
    simp only [h, sum_sub_distrib, sum_ite_eq', mem_univ, if_true]
  have hj : degree G₀ j = degree G₁ j := by
    rw [← sum_adj, ← sum_adj]
    refine sum_congr rfl fun l _ => ?_
    by_cases h : j = l
    · subst l
      simp [adj_diag]
    rw [hrow j l h]
    have he : legalEdge h ≠ e := by
      change legalEdge h ≠ legalEdge hik
      rw [ne_eq, legalEdge_eq]
      simp [hij.symm, hjk]
    simp [he]
  change degree G₀ i ≠ degree G₀ j ∨ degree G₁ i ≠ degree G₁ j
  by_contra! h
  linarith [h.1, h.2]

private lemma conditioning_prob_lower {n : ℕ} {p : ℝ} (hn : 2 < n) (hp : 0 < p) (hp' : p ≤ 1) :
    let m := ((n : ℝ)-1)*p
    min p (1-p) ≤ prob p (fun G : Graph n => denominator G ≠ 0) +
      3 * (n : ℝ)^3 / (m/2)^4 := by
  dsimp only
  let m := ((n : ℝ)-1)*p
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  let k : Fin n := ⟨2, hn⟩
  have hh : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hm : 0 < m/2 := by dsimp [m]; positivity
  calc
    _ ≤ prob p (fun G => degree G i ≠ degree G j) :=
      degree_diff_prob_lower hp.le hp'
        (show i ≠ j by intro h; have h' := congrArg Fin.val h; simp [i,j] at h')
        (show i ≠ k by intro h; have h' := congrArg Fin.val h; simp [i,k] at h')
        (show j ≠ k by intro h; have h' := congrArg Fin.val h; simp [j,k] at h')
    _ ≤ prob p (fun G : Graph n => denominator G ≠ 0) +
        prob p (fun G : Graph n => ∃ a, degree G a < m/2) := by
      unfold prob
      rw [← expected_add]
      apply expected_mono hp.le hp'
      intro G
      by_cases h : degree G i ≠ degree G j
      · by_cases hb : ∃ a, degree G a < m/2
        · simp only [if_pos h, if_pos hb]
          by_cases hD : denominator G ≠ 0 <;> simp [hD]
        · have hi : 0 < degree G i := hm.trans_le (le_of_not_gt fun h' => hb ⟨i,h'⟩)
          have hj : 0 < degree G j := hm.trans_le (le_of_not_gt fun h' => hb ⟨j,h'⟩)
          simp [h, hb, (denominator_positive_of_degree_diff G hi hj h).ne']
      · rw [if_neg h]
        positivity
    _ ≤ _ := add_le_add_right (bad_degree_prob_le (show 1 < n by omega) hp hp') _

private lemma badDegreeScalarTendsto (p : ℝ) (hp : 0 < p) :
    Tendsto (fun n : ℕ => 3*(n : ℝ)^3/((((n : ℝ)-1)*p)/2)^4) atTop (𝓝 0) := by
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hq : Tendsto (fun n : ℕ => ((1-(n : ℝ)⁻¹)*p)/2) atTop (𝓝 (p/2)) := by
    simpa using (((tendsto_const_nhds (x := (1:ℝ))).sub hi).mul_const p).div_const 2
  have h := (hi.const_mul 3).div (hq.pow 4) (by positivity)
  simp only [mul_zero, zero_div] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hn' : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := (sub_pos.mpr hn').ne'
  change 3 * (n : ℝ)⁻¹ / (((1-(n : ℝ)⁻¹)*p)/2)^4 =
    3*(n : ℝ)^3/((((n : ℝ)-1)*p)/2)^4
  field_simp [hn0, hn1, hp.ne']

private lemma conditional_tendsto_of_scalar_bounds {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hbad : Tendsto (fun n : ℕ => 3*(n : ℝ)^3/((((n : ℝ)-1)*p)/2)^4) atTop (𝓝 0))
    (hbound : Tendsto (fun n : ℕ =>
      let m := ((n : ℝ)-1)*p
      (2/m) * (Real.sqrt (Real.sqrt (2*(n : ℝ)^3)) + p*(4*(n : ℝ)^2)/m^2 + p) +
        3*(n : ℝ)^3/(m/2)^4) atTop (𝓝 0)) :
    Tendsto (fun n => conditionalRatio n p) atTop (𝓝 0) := by
  let c := min p (1-p) / 2
  have hc : 0 < c := div_pos (lt_min hp (sub_pos.mpr hp')) (by norm_num)
  rw [Metric.tendsto_atTop] at hbad hbound ⊢
  intro ε hε
  obtain ⟨N₁, h₁⟩ := hbad c hc
  obtain ⟨N₂, h₂⟩ := hbound (ε*c) (mul_pos hε hc)
  refine ⟨max 3 (max N₁ N₂), fun n hn => ?_⟩
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn₂ : N₂ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hn₃ : 2 < n := lt_of_lt_of_le (by decide : 2 < (3:ℕ)) ((le_max_left _ _).trans hn)
  have hb := conditioning_prob_lower hn₃ hp hp'.le
  have hbadAbs := h₁ n hn₁
  rw [Real.dist_eq, sub_zero] at hbadAbs
  have hbad' := (le_abs_self _).trans_lt hbadAbs
  have hprob : c ≤ prob p (fun G : Graph n => denominator G ≠ 0) := by dsimp [c] at *; linarith
  have hboundAbs := h₂ n hn₂
  rw [Real.dist_eq, sub_zero] at hboundAbs
  have hnum := (unconditioned_ratio_bound (show 1 < n by omega) hp hp'.le).trans_lt
    ((le_abs_self _).trans_lt hboundAbs)
  have hre : conditionalRatio n p =
      expected n p (fun G => numerator G / denominator G) / prob p (fun G : Graph n => denominator G ≠ 0) := by
    unfold conditionalRatio prob
    congr 1
    · apply congrArg (expected n p)
      funext G
      by_cases h : denominator G = 0 <;> simp [h]
    · apply congrArg (expected n p)
      funext G
      by_cases h : denominator G = 0 <;> simp [h]
  rw [hre, Real.dist_eq, sub_zero, abs_div, abs_of_pos (hc.trans_le hprob),
    div_lt_iff₀ (hc.trans_le hprob)]
  exact hnum.trans_le (mul_le_mul_of_nonneg_left hprob hε.le)

private lemma unconditionedScalarTendsto (p : ℝ) (hp : 0 < p) :
    Tendsto (fun n : ℕ =>
      let m := ((n : ℝ)-1)*p
      (2/m) * (Real.sqrt (Real.sqrt (2*(n : ℝ)^3)) + p*(4*(n : ℝ)^2)/m^2 + p) +
        3*(n : ℝ)^3/(m/2)^4) atTop (𝓝 0) := by
  let t (n : ℕ) : ℝ := (n : ℝ)⁻¹
  let u (n : ℕ) : ℝ := (1-t n)*p
  have ht : Tendsto t atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hu : Tendsto u atTop (𝓝 p) := by
    simpa [u] using ((tendsto_const_nhds (x := (1 : ℝ))).sub ht).mul_const p
  have hr : Tendsto (fun n => Real.sqrt (Real.sqrt (2*t n))) atTop (𝓝 0) := by
    simpa using (ht.const_mul (2 : ℝ)).sqrt.sqrt
  have hv : Tendsto (fun n => p*4/(u n)^2 + p) atTop (𝓝 (p*4/p^2+p)) :=
    ((tendsto_const_nhds (x := p*4)).div (hu.pow 2) (pow_ne_zero _ hp.ne')).add_const p
  have h := ((tendsto_const_nhds (x := (2 : ℝ))).div hu hp.ne').mul (hr.add (hv.mul ht))
  have hs : Tendsto (fun n => (2/u n) *
      (Real.sqrt (Real.sqrt (2*t n)) + (p*4/(u n)^2+p)*t n)) atTop (𝓝 0) := by
    simpa only [Pi.div_apply, mul_zero, add_zero] using h
  have hb := badDegreeScalarTendsto p hp
  have hall := hs.add hb
  rw [add_zero] at hall
  apply hall.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  let x : ℝ := n
  have hx : 0 < x := by dsimp [x]; exact_mod_cast (show 0 < n by omega)
  have hx1 : 0 < x-1 := sub_pos.mpr (by dsimp [x]; exact_mod_cast (show 1 < n by omega))
  have hroot : Real.sqrt (Real.sqrt (2*x^3)) = x * Real.sqrt (Real.sqrt (2*x⁻¹)) := by
    have he : 2*x^3 = (x^2)^2 * (2*x⁻¹) := by field_simp [hx.ne']
    rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _),
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hx.le]
  change (2 / ((1-x⁻¹)*p)) *
    (Real.sqrt (Real.sqrt (2*x⁻¹)) + (p*4/((1-x⁻¹)*p)^2+p)*x⁻¹) + _ =
    (2 / ((x-1)*p)) * (Real.sqrt (Real.sqrt (2*x^3)) + p*(4*x^2)/((x-1)*p)^2+p) + _
  rw [hroot]
  congr 1
  have he : (1-x⁻¹)*p = ((x-1)*p)/x := by field_simp [hx.ne']
  rw [he]
  field_simp [hx.ne', hx1.ne', hp.ne']
  ring

private lemma expectedRatioTendsto (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    Tendsto (fun n : ℕ => expected n p numerator / expected n p denominator) atTop (𝓝 0) := by
  let t (n : ℕ) : ℝ := (n : ℝ)⁻¹
  have ht : Tendsto t atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h₃ : Tendsto (fun n => 1-3*t n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (ht.const_mul 3)
  have h₄ : Tendsto (fun n => 1-4*t n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (ht.const_mul 4)
  have hnum : Tendsto (fun n => -2*(t n^2+(1-3*t n)*p*t n)) atTop (𝓝 0) := by
    simpa using ((ht.pow 2).add ((h₃.mul_const p).mul ht)).const_mul (-2)
  have hden : Tendsto (fun n => 2*t n^2+4*(1-3*t n)*p*t n+(1-4*t n)*(1-3*t n)*p)
      atTop (𝓝 p) := by
    simpa using (((ht.pow 2).const_mul 2).add (((h₃.const_mul 4).mul_const p).mul ht)).add
      ((h₄.mul h₃).mul_const p)
  have h := hnum.div hden hp.ne'
  rw [zero_div] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (5 : ℕ)] with n hn
  let x : ℝ := n
  change -2 * (x⁻¹ ^ 2 + (1 - 3 * x⁻¹) * p * x⁻¹) /
    (2 * x⁻¹ ^ 2 + 4 * (1 - 3 * x⁻¹) * p * x⁻¹ + (1 - 4 * x⁻¹) * (1 - 3 * x⁻¹) * p) =
      expected n p numerator / expected n p denominator
  have hx : 0 < x := by dsimp [x]; exact_mod_cast (show 0 < n by omega)
  have hc : 0 < (n.descFactorial 3 : ℝ) := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (show 3 ≤ n by omega))
  have h₃n : ((n - 3 : ℕ) : ℝ) = x-3 := Nat.cast_sub (by omega)
  have h₄n : ((n - 4 : ℕ) : ℝ) = x-4 := Nat.cast_sub (by omega)
  rw [expected_numerator_exact, expected_denominator_exact,
    show n.descFactorial 5 = (n-4)*n.descFactorial 4 from Nat.descFactorial_succ n 4,
    show n.descFactorial 4 = (n-3)*n.descFactorial 3 from Nat.descFactorial_succ n 3]
  push_cast
  rw [h₃n, h₄n]
  let c := (n.descFactorial 3 : ℝ)*p^2*(1-p)*x^2
  have hc' : c ≠ 0 := by
    dsimp [c]
    exact (mul_pos (mul_pos (mul_pos hc (pow_pos hp _)) (sub_pos.mpr hp')) (pow_pos hx _)).ne'
  refine Eq.trans ?_ (div_div_div_cancel_right₀ hc' _ _)
  apply congrArg₂ (· / ·)
  · dsimp only [c]
    field_simp [hx.ne', hc.ne', hp.ne', (sub_pos.mpr hp').ne']
    ring
  · dsimp only [c]
    field_simp [hx.ne', hc.ne', hp.ne', (sub_pos.mpr hp').ne']

end OMA.Mo182290

theorem OMA.solution : type_of% @OMA.S_mo_182290.main := by
  intro p hp hp'
  have hc := OMA.Mo182290.conditional_tendsto_of_scalar_bounds hp hp'
    (OMA.Mo182290.badDegreeScalarTendsto p hp) (OMA.Mo182290.unconditionedScalarTendsto p hp)
  have he := OMA.Mo182290.expectedRatioTendsto p hp hp'
  simpa only [sub_zero] using hc.sub he
