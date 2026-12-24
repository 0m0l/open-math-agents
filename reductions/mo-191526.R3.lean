import OMAStatements.S_mo_191526

-- Reduction mo-191526.R3 of Families of Sets with Two Intersection Numbers
-- Credit: @jangsa

/-!
# From the pencil geometry to a contradiction by counting ordered pairs

The file proves the 21-point inequality and both equality-design assertions.
It also proves that four pairwise adjacent blocks are concurrent. The
remaining proof on 49 points has three stated inputs.

* H1 says each edge extends to a four-clique. The construction in the
  notes by ECqwq and brennanmceachran gives an SRG(245,52,3,13)
  with a 49-coclique. Makhnev's Theorem 1 (2002), if used, must be
  justified here. In Lemma 3.8 the binomial second moment 22 appears
  to count vertices with two neighbours without the contribution of
  those with three. Thus this input is left explicit.

  To prove concurrency, write z for the sum of the four incidence
  vectors of a clique minus the all-ones vector. It has sum 3 and squared norm 9. If nonconcurrent
  it has at least two negative entries p,r, since at most one point
  belongs to three blocks. The block sums are multiples of three with
  second moment three times the first. Each is 0 or 3. The sum
  through p is zero, so all products there vanish. Let d count blocks
  through p,r and each point, including p and r. The 13 blocks meet
  in four, giving sum 169 and squared norm 793 for d. Since d.z = 0,
  the integer vector d - 3 - 2z has sum 16 and squared norm 292.
  Deleting the two entries of 12 gives sum -8 and squared norm 4,
  impossible.
  Since adjacent blocks have two common neighbours, H1 amounts to
  excluding induced diamonds. The lemma pencil_of_completion uses the
  fact that the three neighbours in a four-clique exhaust all three
  possible neighbours through the intersection point.

* For H2 pick p, and let Z be the incidence matrix of the other 48
  points and the 52 blocks through p with p removed. The pencil property
  gives thirteen partitions into four cells, cells from distinct partitions meeting
  in three points. Then G = 12I + 3J - ZZᵀ is an integral Gram matrix
  with G² = 12G. For each external block b and q in b, the line through
  them contains one cell through p and three external blocks. Take the
  two ordered pairs of the other two external blocks at q = f b.
  The pair determines the line and b. The sum of the three block
  vectors is three times the vector of q.

  An isolated 12-set would span a plane by the frame identity, giving
  four copies each of three roots summing to zero. External blocks meet
  it in 1 or 4 by the congruence and design moments. Their projections
  are a root or minus twice a root. A cell containing exactly three of
  the twelve would force the three blocks on a line through a point
  outside the twelve to have intersection sizes 1,4,4, contradicting
  the line sum modulo 2. Each cell meets the twelve in a multiple 3k
  of three, by its zero sum. Hence in each partition the four k sum
  to 4 with none equal to 1. This gives sum of squares at least 104
  across the thirteen partitions, whereas ZZᵀ gives only 64.

* In H3 the roots with Gram matrix G generate an even rank-eight
  lattice. A block sum has all scalar products with these roots
  congruent to -1 modulo 3. The frame identity and zero sum rule out
  D and all A components other than A₂. An A₂ component would be an
  isolated 12-set. This leaves E₈. In the nine-coordinate model take a
  shortest representative c of the block sum modulo three times the
  lattice. Its scalar products are -1 or 2, hence its norm squared is
  8 and it is not twice a root. Move c to 3e₁ - j/3 by reflections,
  where j is the all-ones vector. The 48 roots are then incidence
  vectors of triples minus j/3. Every label occurs 16 times and every
  pair four times. If every triple occurred four times, disjoint
  triples would form groups of three spanning isolated planes.

  An external block sum equals 3(eᵢ + eⱼ - eₖ) - j/3. Exactly one
  point of the block has triple ijk. The other twelve triples meet
  ijk in one label each. A triple of multiplicity m has 24+3m such
  neighbours. At the distinguished point the two other signed
  triples sum to 2eₖ, forcing the same unsigned type.

The Lean count below uses the Cauchy inequality on the two disjoint
supports separately. A type of multiplicity m assigned to h blocks has
at most h + 3m ordered pairs and strictly fewer if m < 4. The global
budget is 144 + 3·48 = 288, already exhausted by the opposite pairs.

-/

namespace OMA.R_mo_191526_R3
open Finset OMA.S_mo_191526

/-- Each edge in the block graph extends to a four-clique. -/
def H1 : Prop :=
  ∀ F : Finset (Finset (Fin 49)), TwoIntersecting 49 13 1 4 F → F.card = 196 →
    (∀ p, (F.filter fun A => p ∈ A).card = 52) →
    (∀ p q, p ≠ q → (F.filter fun A => p ∈ A ∧ q ∈ A).card = 13) →
    ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).card = 1 →
      ∃ K ⊆ F, K.card = 4 ∧ A ∈ K ∧ B ∈ K ∧
        ∀ U ∈ K, ∀ V ∈ K, U ≠ V → (U ∩ V).card = 1

/-- The integral Gram matrix on the 48 remaining points, the 144 external
blocks, and the two ordered pairs opposite each chosen incidence. -/
def H2 : Prop :=
  ∀ F : Finset (Finset (Fin 49)), TwoIntersecting 49 13 1 4 F → F.card = 196 →
    (∀ p, (F.filter fun A => p ∈ A).card = 52) →
    (∀ p q, p ≠ q → (F.filter fun A => p ∈ A ∧ q ∈ A).card = 13) →
    (∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, ∀ p, A ≠ C →
      A ∩ B = {p} → B ∩ C = {p} → (A ∩ C).card = 1) →
    ∃ (G : Fin 48 → Fin 48 → ℤ) (X : Fin 144 → Finset (Fin 48)),
      (∀ i j, G i j = G j i) ∧ (∀ i, G i i = 2) ∧ (∀ i, ∑ j, G i j = 0) ∧
      (∀ i j, ∑ k, G i k * G k j = 12 * G i j) ∧
      (∀ U : Finset (Fin 48), U.card = 12 → ∃ i ∈ U, ∃ j ∉ U, G i j ≠ 0) ∧
      (∀ b, (X b).card = 13) ∧ (∀ i j, i ≠ j → (X i ∩ X j).card ≤ 4) ∧
      (∀ b i, (∑ j ∈ X b, G i j) % 3 = 2) ∧
      (∀ b, ∀ i ∈ X b, ∑ j ∈ X b, G i j = 2) ∧
      ∀ f : Fin 144 → Fin 48, (∀ b, f b ∈ X b) →
        ∃ E : Finset (Fin 144 × Fin 144), E.card = 288 ∧
        ∀ e ∈ E, e.1 ≠ e.2 ∧ (X e.1 ∩ X e.2).card = 1 ∧
          ∃ b, ∀ i, (∑ j ∈ X b, G i j) + (∑ j ∈ X e.1, G i j) +
            (∑ j ∈ X e.2, G i j) = 3 * G i (f b)

/-- Classify the integral frame independently of the pencil geometry.
S indexes the occurring triples, m their multiplicities, and t the type
of each external block. D is the fibre of a triple, U consists of its
orthogonal neighbours, and f selects the distinguished point. -/
def H3 : Prop :=
  ∀ (G : Fin 48 → Fin 48 → ℤ) (X : Fin 144 → Finset (Fin 48)),
    (∀ i j, G i j = G j i) → (∀ i, G i i = 2) → (∀ i, ∑ j, G i j = 0) →
    (∀ i j, ∑ k, G i k * G k j = 12 * G i j) →
    (∀ U : Finset (Fin 48), U.card = 12 → ∃ i ∈ U, ∃ j ∉ U, G i j ≠ 0) →
    (∀ b, (X b).card = 13) →
    (∀ b i, (∑ j ∈ X b, G i j) % 3 = 2) →
    (∀ b, ∀ i ∈ X b, ∑ j ∈ X b, G i j = 2) →
    ∃ (S : Finset (Fin 84)) (m : Fin 84 → ℕ) (t : Fin 144 → Fin 84)
      (D U : Fin 84 → Finset (Fin 48))
      (f : Fin 144 → Fin 48),
      (∑ i ∈ S, m i) = 48 ∧ (∃ i ∈ S, m i < 4) ∧
      (∀ i ∈ S, 1 ≤ m i ∧ m i ≤ 4 ∧ (D i).card = m i ∧
        (U i).card = 24 + 3*m i ∧ Disjoint (D i) (U i)) ∧
      (∀ b, t b ∈ S ∧ f b ∈ X b ∧
        (X b ∩ D (t b)).card = 1 ∧ (X b ∩ U (t b)).card = 12) ∧
      ∀ b x y, (∀ i, (∑ j ∈ X b, G i j) + (∑ j ∈ X x, G i j) +
        (∑ j ∈ X y, G i j) = 3 * G i (f b)) → t x = t y



lemma energy (X : Fin 144 → Finset (Fin 48)) (B : Finset (Fin 144))
    (U : Finset (Fin 48)) (k : ℕ) (hk : ∀ b ∈ B, (X b ∩ U).card = k) :
    ((B.card : ℤ) * k)^2 ≤ (U.card : ℤ) *
      (∑ b ∈ B, ∑ c ∈ B, (((X b ∩ X c) ∩ U).card : ℤ)) := by
  let d (q : Fin 48) := ∑ b ∈ B, if q ∈ X b then (1 : ℤ) else 0
  have count (A : Finset (Fin 48)) :
      (∑ q ∈ U, if q ∈ A then (1 : ℤ) else 0) = ((A ∩ U).card : ℤ) := by
    rw [sum_boole, filter_mem_eq_inter, Finset.inter_comm]
  have first : (∑ q ∈ U, d q) = (B.card : ℤ) * k := by
    simp only [d]
    rw [sum_comm]
    calc
      _ = ∑ _b ∈ B, (k : ℤ) := by
        refine sum_congr rfl ?_
        intro b hb
        rw [count, hk b hb]
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have second : (∑ q ∈ U, (d q)^2) =
      ∑ b ∈ B, ∑ c ∈ B, (((X b ∩ X c) ∩ U).card : ℤ) := by
    simp only [d, sq, sum_mul]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro b _
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro c _
    rw [← count (X b ∩ X c)]
    refine sum_congr rfl ?_
    intro q _
    by_cases hb : q ∈ X b <;> simp [hb]
  rw [← first, ← second]
  exact sq_sum_le_card_mul_sum_sq



lemma upper (X : Fin 144 → Finset (Fin 48)) (B : Finset (Fin 144))
    (E : Finset (Fin 144 × Fin 144)) (hx : ∀ i, (X i).card = 13)
    (hp : ∀ i j, i ≠ j → (X i ∩ X j).card ≤ 4)
    (he : ∀ e ∈ E, e.1 ∈ B ∧ e.2 ∈ B ∧ e.1 ≠ e.2 ∧ (X e.1 ∩ X e.2).card = 1) :
    (∑ b ∈ B, ∑ c ∈ B, ((X b ∩ X c).card : ℤ)) + 3 * (E.card : ℤ) ≤
      4 * (B.card : ℤ)^2 + 9 * (B.card : ℤ) := by
  have hsub : E ⊆ B ×ˢ B := by
    intro e h
    exact mem_product.mpr ⟨(he e h).1, (he e h).2.1⟩
  have hE : (∑ e ∈ B ×ˢ B, if e ∈ E then (3 : ℤ) else 0) = 3 * (E.card : ℤ) := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub]
    simp [mul_comm]
  have hD : (∑ e ∈ B ×ˢ B, if e.1 = e.2 then (9 : ℤ) else 0) = 9 * (B.card : ℤ) := by
    rw [sum_product]
    calc
      _ = ∑ _ ∈ B, (9 : ℤ) := by
        refine sum_congr rfl ?_
        intro b hb
        exact sum_ite_eq_of_mem B b (fun _ => (9 : ℤ)) hb
      _ = _ := by simp [mul_comm]
  have hB : (∑ _ ∈ B ×ˢ B, (4 : ℤ)) = 4 * (B.card : ℤ)^2 := by
    simp [card_product, pow_two, mul_comm]
  rw [← sum_product', ← hE, ← hD, ← hB, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum ?_
  intro e _
  by_cases h : e ∈ E
  · obtain ⟨_, _, hne, hone⟩ := he e h
    simp [h, hne, hone]
  · rw [if_neg h]
    by_cases h' : e.1 = e.2
    · simp [h', hx]
    · rw [if_neg h']
      have hle := hp e.1 e.2 h'
      omega


set_option maxHeartbeats 500000 in
/-- Two Cauchy bounds on disjoint parts of the support. Equality in the
global pair budget requires every multiplicity to be four. -/
lemma pair_bound (X : Fin 144 → Finset (Fin 48)) (B : Finset (Fin 144))
    (E : Finset (Fin 144 × Fin 144)) (D U : Finset (Fin 48)) (m : ℕ)
    (hm : 1 ≤ m) (hm' : m ≤ 4)
    (hd : D.card = m) (hu : U.card = 24 + 3*m) (hdu : Disjoint D U)
    (hx : ∀ i, (X i).card = 13) (hp : ∀ i j, i ≠ j → (X i ∩ X j).card ≤ 4)
    (hdx : ∀ b ∈ B, (X b ∩ D).card = 1) (hux : ∀ b ∈ B, (X b ∩ U).card = 12)
    (he : ∀ e ∈ E, e.1 ∈ B ∧ e.2 ∈ B ∧ e.1 ≠ e.2 ∧ (X e.1 ∩ X e.2).card = 1) :
    E.card ≤ B.card + 3*m ∧ (m < 4 → E.card < B.card + 3*m) := by
  let w (V : Finset (Fin 48)) :=
    ∑ b ∈ B, ∑ c ∈ B, (((X b ∩ X c) ∩ V).card : ℤ)
  have both : w D + w U ≤ ∑ b ∈ B, ∑ c ∈ B, ((X b ∩ X c).card : ℤ) := by
    unfold w
    rw [← sum_add_distrib]
    refine sum_le_sum fun b _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun c _ => ?_
    let Y := X b ∩ X c
    have dis : Disjoint (Y ∩ D) (Y ∩ U) :=
      hdu.mono inter_subset_right inter_subset_right
    have hc : (Y ∩ D).card + (Y ∩ U).card ≤ Y.card := by
      rw [← card_union_of_disjoint dis]
      exact card_le_card (union_subset inter_subset_left inter_subset_left)
    exact_mod_cast hc
  have hi := (add_le_add_left both (3 * (E.card : ℤ))).trans (upper X B E hx hp he)
  have ld : ((B.card : ℤ) * (1 : ℕ))^2 ≤ (D.card : ℤ) * w D := energy X B D 1 hdx
  have lu : ((B.card : ℤ) * (12 : ℕ))^2 ≤ (U.card : ℤ) * w U := energy X B U 12 hux
  rw [hd] at ld
  rw [hu] at lu
  push_cast at ld lu
  have minD : 6 * (B.card : ℤ) - 9 * m ≤ w D := by
    apply le_of_mul_le_mul_left _ (show (0 : ℤ) < m by omega)
    linarith only [ld, sq_nonneg ((B.card : ℤ) - 3*m)]
  have minU : 4 * (B.card : ℤ)^2 ≤ w U := by
    have wn : 0 ≤ w U := by unfold w; positivity
    have big := mul_le_mul_of_nonneg_right (show (24 : ℤ) + 3*m ≤ 36 by omega) wn
    linarith only [lu, big]
  constructor
  · have : (E.card : ℤ) ≤ B.card + 3 * (m : ℤ) := by
      linarith only [minU, minD, hi]
    omega
  · intro small
    by_cases z : B.card = 0
    · have he0 : E = ∅ := by
        refine eq_empty_of_forall_notMem fun e heE => ?_
        have h := (he e heE).1
        rw [card_eq_zero.mp z] at h
        exact notMem_empty _ h
      rw [he0, card_empty]
      omega
    have wp : 0 < w U := lt_of_lt_of_le (by positivity) minU
    have strict := mul_lt_mul_of_pos_right (show (24 : ℤ) + 3*m < 36 by omega) wp
    have : (E.card : ℤ) < B.card + 3 * (m : ℤ) := by
      linarith only [strict, lu, minD, hi]
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/241891
-- The moment identities and sum-of-squares proof through design21 are
-- by survexman. Both design lemmas here retain the diagonal counts too.
lemma card_inter_eq {n : ℕ} (A B : Finset (Fin n)) :
    ((A ∩ B).card : ℤ) = ∑ p, (if p ∈ A then (1 : ℤ) else 0) * (if p ∈ B then (1 : ℤ) else 0) := by
  simp only [← ite_and, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_boole]
  congr 2
  ext p; simp [and_comm]

lemma card_eq {n : ℕ} (A : Finset (Fin n)) : (A.card : ℤ) = ∑ p, (if p ∈ A then (1 : ℤ) else 0) := by
  have := card_inter_eq A A
  simp only [Finset.inter_self] at this
  rw [this]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp

lemma swap4 {α β γ δ : Type*} (f : α → β → γ → δ → ℤ) (s : Finset α) (t : Finset β)
    (u : Finset γ) (v : Finset δ) :
    ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, ∑ d ∈ v, f a b c d =
      ∑ c ∈ u, ∑ d ∈ v, ∑ a ∈ s, ∑ b ∈ t, f a b c d := by
  calc _ = ∑ a ∈ s, ∑ c ∈ u, ∑ b ∈ t, ∑ d ∈ v, f a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c ∈ u, ∑ a ∈ s, ∑ b ∈ t, ∑ d ∈ v, f a b c d := Finset.sum_comm
    _ = ∑ c ∈ u, ∑ a ∈ s, ∑ d ∈ v, ∑ b ∈ t, f a b c d :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun c _ => Finset.sum_comm

/-- moments of a two-intersection family -/
lemma moments {n k x y : ℕ} (F : Finset (Finset (Fin n))) (hF : TwoIntersecting n k x y F) :
    let r : Fin n → ℤ := fun p => ∑ A ∈ F, (if p ∈ A then (1 : ℤ) else 0)
    let l : Fin n → Fin n → ℤ := fun p q => ∑ A ∈ F, (if p ∈ A then (1 : ℤ) else 0) * (if q ∈ A then (1 : ℤ) else 0)
    (∑ p, r p = k * F.card) ∧ (∀ p, ∑ q, l p q = k * r p) ∧ (∀ q, ∑ p, l p q = k * r q) ∧
    (∀ p, l p p = r p) ∧
    (∑ p, ∑ q, l p q ^ 2 = ((x : ℤ) + y) * ∑ p, r p ^ 2 - (x : ℤ) * y * (F.card : ℤ) ^ 2
        + ((k : ℤ) ^ 2 - ((x : ℤ) + y) * k + (x : ℤ) * y) * F.card) := by
  intro r l
  have hk : ∀ A ∈ F, ∑ p, (if p ∈ A then (1 : ℤ) else 0) = (k : ℤ) := fun A hA => by
    rw [← card_eq, hF.1 A hA]
  have hii : ∀ (A : Finset (Fin n)) (p : Fin n), (if p ∈ A then (1 : ℤ) else 0) * (if p ∈ A then (1 : ℤ) else 0) = (if p ∈ A then (1 : ℤ) else 0) := fun A p => by
    split_ifs <;> simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [r]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl hk]
    simp [mul_comm]
  · intro p
    simp only [l, r]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [← Finset.mul_sum, hk A hA, mul_comm]
  · intro q
    simp only [l, r]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [← Finset.sum_mul, hk A hA, mul_comm]
  · intro p
    simp only [l, r, hii]
  · -- sum of squares
    have h1 : ∑ p, ∑ q, l p q ^ 2 = ∑ A ∈ F, ∑ B ∈ F, (∑ p, (if p ∈ A then (1 : ℤ) else 0) * (if p ∈ B then (1 : ℤ) else 0)) ^ 2 := by
      have e1 : ∀ p q, l p q ^ 2 = ∑ A ∈ F, ∑ B ∈ F, ((if p ∈ A then (1 : ℤ) else 0) * (if p ∈ B then (1 : ℤ) else 0)) * ((if q ∈ A then (1 : ℤ) else 0) * (if q ∈ B then (1 : ℤ) else 0)) :=
        fun p q => by
          simp only [l, sq, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => by ring
      have e2 : ∀ A B : Finset (Fin n), (∑ p,(if p ∈ A then (1 : ℤ) else 0) * (if p ∈ B then (1 : ℤ) else 0)) ^ 2 =
          ∑ p, ∑ q, ((if p ∈ A then (1 : ℤ) else 0) * (if p ∈ B then (1 : ℤ) else 0)) * ((if q ∈ A then (1 : ℤ) else 0) * (if q ∈ B then (1 : ℤ) else 0)) := fun A B => by
        rw [sq, Finset.sum_mul_sum]
      simp only [e1, e2]
      exact swap4 _ _ _ _ _
    have h2 : ∑ p, r p ^ 2 = ∑ A ∈ F, ∑ B ∈ F, (∑ p, (if p ∈ A then (1 : ℤ) else 0) * (if p ∈ B then (1 : ℤ) else 0)) := by
      simp only [r, sq, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.sum_comm]
    have h3 : ∀ A ∈ F, ∀ B ∈ F, (∑ p, (if p ∈ A then (1 : ℤ) else 0) * (if p ∈ B then (1 : ℤ) else 0)) ^ 2 =
        ((x : ℤ) + y) * (∑ p, (if p ∈ A then (1 : ℤ) else 0) * (if p ∈ B then (1 : ℤ) else 0)) - (x : ℤ) * y +
          (if A = B then ((k : ℤ) ^ 2 - ((x : ℤ) + y) * k + (x : ℤ) * y) else 0) := by
      intro A hA B hB
      rw [← card_inter_eq]
      split_ifs with hAB
      · subst hAB; rw [Finset.inter_self, hF.1 A hA]; ring
      · rcases hF.2 A hA B hB hAB with h | h <;> rw [h] <;> ring
    have hite : ∑ A ∈ F, ∑ B ∈ F, (if A = B then ((k : ℤ) ^ 2 - ((x : ℤ) + y) * k + (x : ℤ) * y)
        else 0) = ((k : ℤ) ^ 2 - ((x : ℤ) + y) * k + (x : ℤ) * y) * F.card := by
      rw [Finset.sum_congr rfl (g := fun _ => ((k : ℤ) ^ 2 - ((x : ℤ) + y) * k + (x : ℤ) * y))
        (fun A hA => by simp [Finset.sum_ite_eq F A, hA])]
      simp [mul_comm]
    rw [h1, h2]
    rw [Finset.sum_congr rfl fun A hA => Finset.sum_congr rfl fun B hB => h3 A hA B hB]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hite, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
    ring

lemma expand {n : ℕ} (r : Fin n → ℤ) (l : Fin n → Fin n → ℤ) (k : ℤ)
    (hrow : ∀ p, ∑ q, l p q = k * r p) (hcol : ∀ q, ∑ p, l p q = k * r q)
    (hdiag : ∀ p, l p p = r p) (a d β c0 : ℤ) :
    ∑ p, ∑ q, (a * l p q - a * β * (if p = q then 1 else 0) - d * r p - d * r q - c0) ^ 2 =
      a ^ 2 * (∑ p, ∑ q, l p q ^ 2) + a ^ 2 * β ^ 2 * n + 2 * n * d ^ 2 * (∑ p, r p ^ 2)
      + (n : ℤ) ^ 2 * c0 ^ 2 - 2 * a ^ 2 * β * (∑ p, r p) - 4 * a * d * k * (∑ p, r p ^ 2)
      - 2 * a * c0 * k * (∑ p, r p) + 4 * a * β * d * (∑ p, r p) + 2 * a * β * c0 * n
      + 2 * d ^ 2 * (∑ p, r p) ^ 2 + 4 * n * d * c0 * (∑ p, r p) := by
  have hterm : ∀ p q, (a * l p q - a * β * (if p = q then 1 else 0) - d * r p - d * r q - c0) ^ 2
      = a ^ 2 * l p q ^ 2 + a ^ 2 * β ^ 2 * (if p = q then 1 else 0) + d ^ 2 * r p ^ 2
        + d ^ 2 * r q ^ 2 + c0 ^ 2 - 2 * a ^ 2 * β * (if p = q then l p p else 0)
        - 2 * a * d * (l p q * r p) - 2 * a * d * (l p q * r q) - 2 * a * c0 * l p q
        + 2 * a * β * d * (if p = q then r p else 0) + 2 * a * β * d * (if p = q then r p else 0)
        + 2 * a * β * c0 * (if p = q then 1 else 0)
        + 2 * d ^ 2 * (r p * r q) + 2 * d * c0 * r p + 2 * d * c0 * r q := by
    intro p q
    split_ifs with h
    · subst h; ring
    · ring
  simp only [hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, hdiag]
  have e1 : ∑ p, ∑ q, l p q * r p = k * ∑ p, r p ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_mul, hrow]; ring
  have e2 : ∑ p, ∑ q, l p q * r q = k * ∑ p, r p ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.sum_mul, hcol]; ring
  have e3 : ∑ p, ∑ q, l p q = k * ∑ p, r p := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => hrow p
  have e4 : ∑ p, ∑ q, r p * r q = (∑ p, r p) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
  have e5 : ∑ i, r i * ∑ j, r j = (∑ i, r i) ^ 2 := by rw [sq, Finset.sum_mul]
  rw [e1, e2, e3, e5]
  ring

lemma force {n : ℕ} (r : Fin n → ℤ) (l : Fin n → Fin n → ℤ) (k b x y c : ℤ)
    (hrow : ∀ p, ∑ q, l p q = k * r p) (hcol : ∀ q, ∑ p, l p q = k * r q)
    (hdiag : ∀ p, l p p = r p) (hRs : ∑ p, r p = k * b)
    (hL2 : ∑ p, ∑ q, l p q ^ 2 = (x + y) * ∑ p, r p ^ 2 - x * y * b ^ 2 + c * b)
    (a d β c0 r0 α m : ℤ) (hm : 0 < m) (ha : a ≠ 0) (hα : a * α = 2 * d * r0 + c0)
    (hid : ∀ Rr : ℤ, a ^ 2 * ((x + y) * Rr - x * y * b ^ 2 + c * b) + a ^ 2 * β ^ 2 * n
      + 2 * n * d ^ 2 * Rr + (n : ℤ) ^ 2 * c0 ^ 2 - 2 * a ^ 2 * β * (k * b) - 4 * a * d * k * Rr
      - 2 * a * c0 * k * (k * b) + 4 * a * β * d * (k * b) + 2 * a * β * c0 * n
      + 2 * d ^ 2 * (k * b) ^ 2 + 4 * n * d * c0 * (k * b)
      = -m * (Rr - 2 * r0 * (k * b) + n * r0 ^ 2)) :
    (∀ p, r p = r0) ∧ ∀ p q, p ≠ q → l p q = α := by
  have hQ := expand r l k hrow hcol hdiag a d β c0
  rw [hL2, hRs, hid] at hQ
  have hE : ∑ p, (r p - r0) ^ 2 = ∑ p, r p ^ 2 - 2 * r0 * (k * b) + n * r0 ^ 2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, hRs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [← hE] at hQ
  have hQ0 : 0 ≤ ∑ p, ∑ q, (a * l p q - a * β * (if p = q then 1 else 0) - d * r p - d * r q
      - c0) ^ 2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hE0 : 0 ≤ ∑ p, (r p - r0) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hEz : ∑ p, (r p - r0) ^ 2 = 0 := by nlinarith
  have hQz : ∑ p, ∑ q, (a * l p q - a * β * (if p = q then 1 else 0) - d * r p - d * r q
      - c0) ^ 2 = 0 := by nlinarith
  have hr : ∀ p, r p = r0 := by
    intro p
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 hEz p
      (Finset.mem_univ _)
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    linarith
  refine ⟨hr, fun p q hpq => ?_⟩
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).1 hQz p (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 h1 q
    (Finset.mem_univ _)
  have h3 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
  rw [if_neg hpq, hr p, hr q] at h3
  have : a * l p q = a * α := by linarith
  exact mul_left_cancel₀ ha this

lemma l_eq_card {n : ℕ} (F : Finset (Finset (Fin n))) (p q : Fin n) :
    ∑ A ∈ F, (if p ∈ A then (1 : ℤ) else 0) * (if q ∈ A then (1 : ℤ) else 0) = ((F.filter (fun A => p ∈ A ∧ q ∈ A)).card : ℤ) := by
  simp only [← ite_and, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_boole]
  simp only [and_comm]

lemma two_sub {n k x y : ℕ} {F G : Finset (Finset (Fin n))} (hGF : G ⊆ F)
    (hF : TwoIntersecting n k x y F) : TwoIntersecting n k x y G :=
  ⟨fun A hA => hF.1 A (hGF hA), fun A hA B hB h => hF.2 A (hGF hA) B (hGF hB) h⟩

lemma design49 (F : Finset (Finset (Fin 49))) (hF : TwoIntersecting 49 13 1 4 F)
    (hb : F.card = 196) :
    (∀ p, (F.filter fun A => p ∈ A).card = 52) ∧
    ∀ p q : Fin 49, p ≠ q → (F.filter (fun A => p ∈ A ∧ q ∈ A)).card = 13 := by
  obtain ⟨hRs, hrow, hcol, hdiag, hL2⟩ := moments F hF
  rw [hb] at hRs hL2
  have := force _ _ 13 196 1 4 108 hrow hcol hdiag (by simpa using hRs) (by simpa using hL2)
    4 1 39 (-52) 52 13 30 (by norm_num) (by norm_num) (by norm_num) (fun Rr => by push_cast; ring)
  constructor
  · intro p
    have h := this.1 p
    simp only [Finset.sum_boole] at h
    exact_mod_cast h
  intro p q hpq
  have h := this.2 p q hpq
  simp only [l_eq_card] at h
  exact_mod_cast h

lemma design21 (F : Finset (Finset (Fin 21))) (hF : TwoIntersecting 21 13 7 9 F)
    (hb : F.card = 105) :
    (∀ p, (F.filter fun A => p ∈ A).card = 65) ∧
    ∀ p q : Fin 21, p ≠ q → (F.filter (fun A => p ∈ A ∧ q ∈ A)).card = 39 := by
  obtain ⟨hRs, hrow, hcol, hdiag, hL2⟩ := moments F hF
  rw [hb] at hRs hL2
  have := force _ _ 13 105 7 9 24 hrow hcol hdiag (by simpa using hRs) (by simpa using hL2)
    13 8 26 (-533) 65 39 16 (by norm_num) (by norm_num) (by norm_num) (fun Rr => by push_cast; ring)
  constructor
  · intro p
    have h := this.1 p
    simp only [Finset.sum_boole] at h
    exact_mod_cast h
  intro p q hpq
  have h := this.2 p q hpq
  simp only [l_eq_card] at h
  exact_mod_cast h



lemma pencil_count (F : Finset (Finset (Fin 49)))
    (reg : ∀ p, (F.filter fun A => p ∈ A).card = 52)
    (pairs : ∀ p q, p ≠ q → (F.filter fun A => p ∈ A ∧ q ∈ A).card = 13)
    (sizes : ∀ A ∈ F, A.card = 13)
    (hp : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card = 1 ∨ (A ∩ B).card = 4)
    (B : Finset (Fin 49)) (hb : B ∈ F) (p : Fin 49) (hpb : p ∈ B) :
    (F.filter fun C => p ∈ C ∧ (B ∩ C).card = 1).card = 3 := by
  let P := F.filter fun A => p ∈ A
  have hP : P.card = 52 := reg p
  have hB : B ∈ P := mem_filter.mpr ⟨hb, hpb⟩
  have count (q : Fin 49) :
      (P.filter fun C => q ∈ C).card = 13 + (if p = q then 39 else 0) := by
    by_cases h : p = q
    · subst q
      rw [if_pos rfl]
      simpa only [P, filter_filter, and_self] using reg p
    · rw [if_neg h, Nat.add_zero]
      unfold P
      rw [filter_filter]
      exact pairs p q h
  have hsum : ∑ C ∈ P, (B ∩ C).card = 208 := by
    calc
      _ = ∑ C ∈ P, ∑ q ∈ B, if q ∈ C then (1 : ℕ) else 0 := by
        simp only [sum_boole, filter_mem_eq_inter, Nat.cast_id]
      _ = ∑ q ∈ B, (13 + if p = q then 39 else 0) := by
        rw [sum_comm]
        refine sum_congr rfl ?_
        intro q _
        rw [sum_boole, Nat.cast_id, count]
      _ = 208 := by
        rw [sum_add_distrib, sum_ite_eq_of_mem B p (fun _ => (39 : ℕ)) hpb]
        norm_num [sum_const, sizes B hb]
  have weights :
      (∑ C ∈ P, ((B ∩ C).card + 3 * (if (B ∩ C).card = 1 then 1 else 0))) =
        ∑ C ∈ P, (4 + if B = C then 9 else 0) := by
    refine sum_congr rfl ?_
    intro C hC
    by_cases h : B = C
    · subst C
      simp [sizes B hb]
    · rcases hp B hb C (mem_filter.mp hC).1 h with h1 | h4
      · simp [h, h1]
      · simp [h, h4]
  rw [sum_add_distrib, sum_add_distrib, hsum, ← mul_sum, sum_boole, Nat.cast_id,
    sum_ite_eq_of_mem P B (fun _ => (9 : ℕ)) hB, sum_const, hP] at weights
  unfold P at weights
  rw [filter_filter] at weights
  norm_num at weights
  omega



lemma clique_contradiction (z d : Fin 49 → ℤ) (p r : Fin 49) (h : p ≠ r)
    (zp : z p = -1) (zr : z r = -1) (dp : d p = 13) (dr : d r = 13)
    (zs : ∑ i, z i = 3) (z2 : ∑ i, z i ^ 2 = 9) (ds : ∑ i, d i = 169)
    (d2 : ∑ i, d i ^ 2 = 793) (zd : ∑ i, z i * d i = 0) : False := by
  let a (i : Fin 49) := d i - 3 - 2 * z i
  have total : (∑ i, (a i ^ 2 + a i)) = 308 := by
    calc
      _ = ∑ i, (d i ^ 2 + 6 + 4 * z i ^ 2 - 5 * d i - 4 * (z i * d i) + 10 * z i) := by
        refine sum_congr rfl ?_
        intro i _
        dsimp [a]
        ring
      _ = _ := by
        simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, zs, z2, ds, d2, zd]
        norm_num [nsmul_eq_mul]
  have lower : (∑ i : Fin 49, ((if i = p then (156 : ℤ) else 0) +
      (if i = r then (156 : ℤ) else 0))) ≤ ∑ i, (a i ^ 2 + a i) := by
    refine sum_le_sum ?_
    intro i _
    by_cases hip : i = p
    · subst i
      norm_num [h, a, dp, zp]
    by_cases hir : i = r
    · subst i
      norm_num [h.symm, a, dr, zr]
    rw [if_neg hip, if_neg hir, zero_add]
    have hs : 0 ≤ a i ∨ a i ≤ -1 := by omega
    have ht : 0 ≤ a i * (a i + 1) := by
      rcases hs with hs | hs
      · exact mul_nonneg hs (by omega)
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    linarith only [ht]
  rw [total, sum_add_distrib] at lower
  norm_num at lower

lemma two_negative (K : Finset (Finset (Fin 49))) (hk : K.card = 4)
    (hp : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card = 1) (z : Fin 49 → ℤ)
    (hz : ∀ i, z i = ((K.filter fun A => i ∈ A).card : ℤ) - 1)
    (zs : ∑ i, z i = 3) (z2 : ∑ i, z i ^ 2 = 9)
    (hn : ¬ ∃ p, ∀ A ∈ K, p ∈ A) :
    ∃ p r, p ≠ r ∧ z p = -1 ∧ z r = -1 := by
  let L (i : Fin 49) := K.filter fun A => i ∈ A
  have sub (i : Fin 49) : L i ⊆ K := filter_subset _ _
  have zi (i : Fin 49) : z i = ((L i).card : ℤ) - 1 := hz i
  have bound (i : Fin 49) : (L i).card < 4 := by
    by_contra! hge
    have heq := eq_of_subset_of_card_le (sub i) (by omega)
    apply hn
    refine ⟨i, ?_⟩
    intro A hA
    have hAi : A ∈ L i := heq.symm ▸ hA
    exact (mem_filter.mp hAi).2
  have twos : (univ.filter fun i => z i = 2).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    have hi' := (mem_filter.mp hi).2
    have hj' := (mem_filter.mp hj).2
    have hu := card_le_card (union_subset (sub i) (sub j))
    have hsum := card_inter_add_card_union (L i) (L j)
    have hbig : 1 < (L i ∩ L j).card := by
      have ei := zi i
      have ej := zi j
      omega
    obtain ⟨A, hA, B, hB, hAB⟩ := one_lt_card.mp hbig
    obtain ⟨hAi, hAj⟩ := mem_inter.mp hA
    obtain ⟨hBi, hBj⟩ := mem_inter.mp hB
    have he := hp A (sub i hAi) B (sub i hBi) hAB
    exact card_le_one.mp he.le i (mem_inter.mpr ⟨(mem_filter.mp hAi).2, (mem_filter.mp hBi).2⟩)
      j (mem_inter.mpr ⟨(mem_filter.mp hAj).2, (mem_filter.mp hBj).2⟩)
  by_contra hneg
  have negs : (univ.filter fun i => z i = -1).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    by_contra hij
    exact hneg ⟨i, j, hij, (mem_filter.mp hi).2, (mem_filter.mp hj).2⟩
  have count : (∑ i, (z i ^ 2 - z i)) =
      2 * (∑ i, if z i = -1 then (1 : ℤ) else 0) +
      2 * (∑ i, if z i = 2 then (1 : ℤ) else 0) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl ?_
    intro i _
    have hb := bound i
    have hi := zi i
    have hcases : z i = -1 ∨ z i = 0 ∨ z i = 1 ∨ z i = 2 := by omega
    rcases hcases with he | he | he | he <;> norm_num [he]
  rw [sum_sub_distrib, z2, zs, sum_boole, sum_boole] at count
  omega


/-- First and second moments of the point degrees of a constant-intersection family. -/
lemma degree_sums (K : Finset (Finset (Fin 49))) (s : ℤ)
    (sizes : ∀ A ∈ K, A.card = 13)
    (meet : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → ((A ∩ B).card : ℤ) = s)
    (v : Fin 49 → ℤ) (hv : ∀ i, v i = ((K.filter fun A => i ∈ A).card : ℤ)) :
    (∑ i, v i) = K.card * (13 : ℤ) ∧
    (∑ i, v i ^ 2) = (K.card : ℤ) * ((K.card : ℤ) * s + (13 - s)) := by
  have rep (i : Fin 49) : v i = ∑ A ∈ K, if i ∈ A then (1 : ℤ) else 0 := by
    rw [hv, sum_boole]
  constructor
  · simp only [rep]
    rw [sum_comm]
    have eq (A) (ha : A ∈ K) :
        (∑ i, if i ∈ A then (1 : ℤ) else 0) = 13 := by rw [← card_eq, sizes A ha]; rfl
    rw [sum_congr rfl eq, sum_const, nsmul_eq_mul]
  · have per (A) (ha : A ∈ K) :
        ∑ B ∈ K, ((A ∩ B).card : ℤ) = (K.card : ℤ) * s + (13 - s) := by
      have val (B) (hb : B ∈ K) :
          ((A ∩ B).card : ℤ) = s + if A = B then 13 - s else 0 := by
        by_cases h : A = B
        · subst B
          rw [inter_self, sizes A ha, if_pos rfl]
          push_cast
          ring
        · rw [meet A ha B hb h, if_neg h, add_zero]
      rw [sum_congr rfl val, sum_add_distrib, sum_const, nsmul_eq_mul]
      simp [ha]
    calc
      _ = ∑ A ∈ K, ∑ B ∈ K, ((A ∩ B).card : ℤ) := by
        simp only [rep, sq, sum_mul_sum, card_inter_eq]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
      _ = _ := by rw [sum_congr rfl per, sum_const, nsmul_eq_mul]

lemma point_dot (F : Finset (Finset (Fin 49))) (z : Fin 49 → ℤ) :
    (∑ A ∈ F, ∑ i ∈ A, z i) =
      ∑ i, z i * ((F.filter fun A => i ∈ A).card : ℤ) := by
  have rep (i : Fin 49) : ((F.filter fun A => i ∈ A).card : ℤ) =
      ∑ A ∈ F, if i ∈ A then (1 : ℤ) else 0 := by rw [sum_boole]
  simp only [rep, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm (s := univ) (t := F)]
  refine sum_congr rfl fun A _ => ?_
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]

lemma through_point (F : Finset (Finset (Fin 49))) (z : Fin 49 → ℤ)
    (reg : ∀ p, (F.filter fun A => p ∈ A).card = 52)
    (pairs : ∀ p q, p ≠ q → (F.filter fun A => p ∈ A ∧ q ∈ A).card = 13)
    (zs : ∑ i, z i = 3) (p : Fin 49) :
    (∑ A ∈ F with p ∈ A, ∑ i ∈ A, z i) = 39 * z p + 39 := by
  rw [point_dot]
  have term (i : Fin 49) (_ : i ∈ univ) :
      z i * ((((F.filter fun A => p ∈ A).filter fun A => i ∈ A).card) : ℤ) =
      z i * 13 + if p = i then 39 * z p else 0 := by
    by_cases h : p = i
    · subst i
      rw [filter_filter]
      simp only [and_self, reg, if_true]
      push_cast
      ring
    · rw [filter_filter, pairs p i h, if_neg h, add_zero]
      rfl
  rw [sum_congr rfl term, sum_add_distrib, ← sum_mul, zs]
  simp
  ring

/-- The block sums of the four-clique vector are nonnegative. Multiples
of three with second moment three times the first can only be 0 or 3. -/
lemma nonnegative_products (F K : Finset (Finset (Fin 49)))
    (hf : TwoIntersecting 49 13 1 4 F)
    (reg : ∀ p, (F.filter fun A => p ∈ A).card = 52)
    (pairs : ∀ p q, p ≠ q → (F.filter fun A => p ∈ A ∧ q ∈ A).card = 13)
    (sub : K ⊆ F) (hk : K.card = 4)
    (z : Fin 49 → ℤ) (hz : ∀ i, z i = ((K.filter fun A => i ∈ A).card : ℤ) - 1)
    (zs : ∑ i, z i = 3) (z2 : ∑ i, z i ^ 2 = 9) :
    ∀ A ∈ F, 0 ≤ ∑ i ∈ A, z i := by
  let x (A : Finset (Fin 49)) := ∑ i ∈ A, z i
  have div (A) (ha : A ∈ F) : 3 ∣ x A := by
    have hx : x A = ∑ B ∈ K, (((A ∩ B).card : ℤ) - 1) - 9 := by
      have t (B : Finset (Fin 49)) (_ : B ∈ K) :
          ((A ∩ B).card : ℤ) = ∑ i ∈ A, if i ∈ B then (1 : ℤ) else 0 := by
        rw [sum_boole, filter_mem_eq_inter]
      unfold x
      simp only [hz, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, hf.1 A ha, hk]
      rw [sum_congr rfl t, sum_comm (s := K) (t := A)]
      simp only [sum_boole]
      push_cast
      ring
    rw [hx]
    refine dvd_sub (Finset.dvd_sum ?_) (by decide)
    intro B hb
    by_cases h : A = B
    · subst B
      rw [inter_self, hf.1 A ha]
      decide
    · rcases hf.2 A ha B (sub hb) h with hc | hc <;> rw [hc] <;> decide
  have first : ∑ A ∈ F, x A = 156 := by
    unfold x
    rw [point_dot]
    simp only [reg, ← sum_mul, zs]
    norm_num
  have second : ∑ A ∈ F, (x A)^2 = 468 := by
    calc
      _ = ∑ A ∈ F, ∑ i, z i * (if i ∈ A then x A else 0) := by
        refine sum_congr rfl fun A _ => ?_
        simp only [mul_ite, mul_zero]
        rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← sum_mul, sq]
      _ = ∑ i, (39 * z i ^ 2 + 39 * z i) := by
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [← mul_sum, ← sum_filter]
        change z i * (∑ A ∈ F with i ∈ A, ∑ j ∈ A, z j) = _
        rw [through_point F z reg pairs zs i]
        ring
      _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, z2, zs]; norm_num
  have zero : ∑ A ∈ F, ((x A)^2 - 3 * x A) = 0 := by
    rw [sum_sub_distrib, ← mul_sum, first, second]
    norm_num
  have nonneg (A) (ha : A ∈ F) : 0 ≤ (x A)^2 - 3 * x A := by
    rcases show x A ≤ 0 ∨ 3 ≤ x A by have := div A ha; omega with h | h
    · nlinarith
    · nlinarith
  intro A ha
  have h := (sum_eq_zero_iff_of_nonneg nonneg).mp zero A ha
  change 0 ≤ x A
  nlinarith

/-- Any four pairwise adjacent blocks must have a common point. -/
lemma concurrent (F K : Finset (Finset (Fin 49))) (hf : TwoIntersecting 49 13 1 4 F)
    (reg : ∀ p, (F.filter fun A => p ∈ A).card = 52)
    (pairs : ∀ p q, p ≠ q → (F.filter fun A => p ∈ A ∧ q ∈ A).card = 13)
    (sub : K ⊆ F) (hk : K.card = 4)
    (meet : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card = 1) :
    ∃ p, ∀ A ∈ K, p ∈ A := by
  let v (i : Fin 49) : ℤ := (K.filter fun A => i ∈ A).card
  obtain ⟨vs, v2⟩ := degree_sums K 1 (fun A ha => hf.1 A (sub ha))
    (fun A ha B hb h => by rw [meet A ha B hb h]; rfl) v (fun _ => rfl)
  rw [hk] at vs v2
  let z (i : Fin 49) := v i - 1
  have zs : ∑ i, z i = 3 := by
    simp only [z, sum_sub_distrib, vs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have z2 : ∑ i, z i ^ 2 = 9 := by
    simp only [z, sub_sq, mul_one, sum_add_distrib, sum_sub_distrib, ← mul_sum,
      vs, v2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  by_contra hn
  obtain ⟨p, r, h, zp, zr⟩ := two_negative K hk meet z (fun _ => rfl) zs z2 hn
  have nonneg := nonnegative_products F K hf reg pairs sub hk z (fun _ => rfl) zs z2
  have eq := through_point F z reg pairs zs p
  rw [zp] at eq
  norm_num at eq
  have zero := (sum_eq_zero_iff_of_nonneg (fun A ha => nonneg A (mem_filter.mp ha).1)).mp eq
  let L := F.filter fun A => p ∈ A ∧ r ∈ A
  have lh : L.card = 13 := pairs p r h
  let d (i : Fin 49) : ℤ := (L.filter fun A => i ∈ A).card
  have same (A) (ha : A ∈ L) (B) (hb : B ∈ L) (ne : A ≠ B) :
      ((A ∩ B).card : ℤ) = 4 := by
    obtain ⟨af, pa, ra⟩ := mem_filter.mp ha
    obtain ⟨bf, pb, rb⟩ := mem_filter.mp hb
    have sub' : ({p,r} : Finset (Fin 49)) ⊆ A ∩ B := by
      simp only [insert_subset_iff, singleton_subset_iff, mem_inter]
      exact ⟨⟨pa,pb⟩,ra,rb⟩
    have hl := card_le_card sub'
    rw [card_pair h] at hl
    rcases hf.2 A af B bf ne with bad | good
    · omega
    rw [good]
    rfl
  obtain ⟨ds,d2⟩ := degree_sums L 4 (fun A ha => hf.1 A (mem_filter.mp ha).1)
    same d (fun _ => rfl)
  rw [lh] at ds d2
  norm_num at ds d2
  have atpoint (i : Fin 49) (hi : ∀ A ∈ L, i ∈ A) : d i = 13 := by
    unfold d
    rw [filter_true_of_mem hi, lh]
    rfl
  have zd : ∑ i, z i * d i = 0 := by
    unfold d
    rw [← point_dot]
    refine sum_eq_zero fun A ha => zero A ?_
    obtain ⟨af,pa,_⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨af,pa⟩
  exact clique_contradiction z d p r h zp zr
    (atpoint p fun _ ha => (mem_filter.mp ha).2.1)
    (atpoint r fun _ ha => (mem_filter.mp ha).2.2) zs z2 ds d2 zd

/-- Once each edge extends to a four-clique, that clique exhausts
all three possible neighbours through the intersection point. -/
lemma pencil_of_completion (F : Finset (Finset (Fin 49))) (hf : TwoIntersecting 49 13 1 4 F)
    (reg : ∀ p, (F.filter fun A => p ∈ A).card = 52)
    (pairs : ∀ p q, p ≠ q → (F.filter fun A => p ∈ A ∧ q ∈ A).card = 13)
    (complete : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).card = 1 →
      ∃ K ⊆ F, K.card = 4 ∧ A ∈ K ∧ B ∈ K ∧
        ∀ U ∈ K, ∀ V ∈ K, U ≠ V → (U ∩ V).card = 1)
    (A) (ha : A ∈ F) (B) (hb : B ∈ F) (C) (hc : C ∈ F) (p : Fin 49)
    (ac : A ≠ C) (ab : A ∩ B = {p}) (bc : B ∩ C = {p}) : (A ∩ C).card = 1 := by
  obtain ⟨K, sub, hk, ak, bk, meet⟩ := complete A ha B hb (by rw [ab, card_singleton])
  obtain ⟨q,hq⟩ := concurrent F K hf reg pairs sub hk meet
  have eq : q = p := mem_singleton.mp (ab ▸ (mem_inter.mpr ⟨hq A ak,hq B bk⟩ : q ∈ A ∩ B))
  subst q
  have sub' : K.erase B ⊆ F.filter fun Y => p ∈ Y ∧ (B ∩ Y).card = 1 := by
    intro Y hy
    obtain ⟨ne,yk⟩ := mem_erase.mp hy
    exact mem_filter.mpr ⟨sub yk, hq Y yk, meet B bk Y yk ne.symm⟩
  have all := eq_of_subset_of_card_le sub' (by
    rw [pencil_count F reg pairs hf.1 hf.2 B hb p (hq B bk), card_erase_of_mem bk, hk])
  have ck : C ∈ K.erase B := by
    rw [all]
    have pc : p ∈ B ∩ C := by rw [bc]; simp
    exact mem_filter.mpr ⟨hc, (mem_inter.mp pc).2, by rw [bc, card_singleton]⟩
  exact meet A ak C (mem_of_mem_erase ck) ac

/-- Complement the 21-point design and record its replications and pair counts. -/
lemma complement_counts (F : Finset (Finset (Fin 21))) (hF : TwoIntersecting 21 13 7 9 F)
    (hb : F.card = 105) :
    (∀ A ∈ F, (Aᶜ).card = 8) ∧
    (∀ A ∈ F, ∀ B ∈ F, (Aᶜ ∩ Bᶜ).card % 2 = 0) ∧
    (∀ p, (F.filter fun A => p ∈ Aᶜ).card = 40) ∧
    (∀ p q, p ≠ q → (F.filter fun A => p ∈ Aᶜ ∧ q ∈ Aᶜ).card = 14) := by
  obtain ⟨rep, pair⟩ := design21 F hF hb
  have h8 (A) (ha : A ∈ F) : (Aᶜ).card = 8 := by
    rw [Finset.card_compl, Fintype.card_fin, hF.1 A ha]
  refine ⟨h8, ?_, ?_, ?_⟩
  · intro A ha B hb'
    by_cases e : A = B
    · subst B
      rw [inter_self, h8 A ha]
    have deMorgan : Aᶜ ∩ Bᶜ = (A ∪ B)ᶜ := by
      ext p
      simp
    rw [deMorgan, Finset.card_compl, Fintype.card_fin]
    have hc := card_union_add_card_inter A B
    rw [hF.1 A ha, hF.1 B hb'] at hc
    have h := hF.2 A ha B hb' e
    change (21 - (A ∪ B).card) % 2 = 0
    omega
  · intro p
    simp only [mem_compl]
    have h := card_filter_add_card_filter_not (s := F) (fun A => p ∈ A)
    rw [rep, hb] at h
    omega
  · intro p q pq
    let P := F.filter (fun A => p ∈ A)
    let Q := F.filter (fun A => q ∈ A)
    have ei : P ∩ Q = F.filter (fun A => p ∈ A ∧ q ∈ A) := by
      ext A
      simp [P, Q, and_left_comm, and_assoc]
    have c := card_union_add_card_inter P Q
    rw [ei, pair p q pq, show P.card = 65 from rep p, show Q.card = 65 from rep q] at c
    have ec : (F.filter fun A => p ∈ Aᶜ ∧ q ∈ Aᶜ) = F \ (P ∪ Q) := by
      ext A
      simp only [P, Q, mem_filter, mem_compl, mem_sdiff, mem_union]
      tauto
    have sub : P ∪ Q ⊆ F := union_subset (filter_subset _ _) (filter_subset _ _)
    rw [ec, card_sdiff_of_subset sub, hb]
    omega


-- The parity cancellation and congruence argument follow ECqwq's
-- notes on https://lefttosolve.com/p/mo-191526 .


lemma parity_total : (∑ Z : Finset (Fin 21),
    (if Z.card % 4 = 0 then (1 : ℤ) else if Z.card % 4 = 2 then -1 else 0)) < 0 := by
  let f : ℕ → ℤ := fun k => if k % 4 = 0 then 1 else if k % 4 = 2 then -1 else 0
  change (∑ Z : Finset (Fin 21), f Z.card) < 0
  rw [← powerset_univ, sum_powerset_apply_card, card_univ, Fintype.card_fin]
  norm_num [Finset.sum_range_succ, f, Nat.choose]

open scoped symmDiff in
lemma parity_witness (F : Finset (Finset (Fin 21))) (h8 : ∀ A ∈ F, (Aᶜ).card = 8)
    (heven : ∀ A ∈ F, ∀ B ∈ F, (Aᶜ ∩ Bᶜ).card % 2 = 0) :
    ∃ Z : Finset (Fin 21), Z.card % 4 = 2 ∧ ∀ A ∈ F, (Z ∩ Aᶜ).card % 2 = 0 := by
  classical
  have size (U V : Finset (Fin 21)) :
      (U ∆ V).card + 2 * (U ∩ V).card = U.card + V.card := by
    have hu := card_sdiff_add_card_inter U V
    have hv := card_sdiff_add_card_inter V U
    rw [inter_comm V U] at hv
    have hd : Disjoint (U \ V) (V \ U) := by
      exact disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1
    rw [Finset.symmDiff_def, card_union_of_disjoint hd]
    omega
  let bad (Z : Finset (Fin 21)) := F.filter fun A => (Z ∩ Aᶜ).card % 2 ≠ 0
  let pick (T : Finset (Finset (Fin 21))) : Finset (Fin 21) :=
    if h : T.Nonempty then Classical.choose h else ∅
  have picked (T : Finset (Finset (Fin 21))) (ht : T.Nonempty) : pick T ∈ T := by
    simpa only [pick, dif_pos ht] using Classical.choose_spec ht
  let g (Z : Finset (Fin 21)) := Z ∆ (pick (bad Z))ᶜ
  let f (Z : Finset (Fin 21)) : ℤ :=
    if Z.card % 4 = 0 then 1 else if Z.card % 4 = 2 then -1 else 0
  have preserve (Z : Finset (Fin 21)) (h : (bad Z).Nonempty) : bad (g Z) = bad Z := by
    have ha := (mem_filter.mp (picked _ h)).1
    ext B
    simp only [bad, mem_filter]
    refine and_congr_right fun hb => ?_
    have hh := heven _ ha _ hb
    have dist : g Z ∩ Bᶜ = (Z ∩ Bᶜ) ∆ ((pick (bad Z))ᶜ ∩ Bᶜ) :=
      inf_symmDiff_distrib_right _ _ _
    rw [dist]
    have ht := size (Z ∩ Bᶜ) ((pick (bad Z))ᶜ ∩ Bᶜ)
    change ((pick (bad Z))ᶜ ∩ Bᶜ).card % 2 = 0 at hh
    have mod_two (a b c d : ℕ) (hs : a + 2 * b = c + d) (hd : d % 2 = 0) :
        a % 2 ≠ 0 ↔ c % 2 ≠ 0 := by
      have hm : (a + 2 * b) % 2 = (c + d) % 2 := congrArg (fun n : ℕ => n % 2) hs
      rw [Nat.add_mul_mod_self_left, Nat.add_mod, hd, Nat.add_zero, Nat.mod_mod] at hm
      rw [hm]
    exact mod_two _ _ _ _ ht hh
  have flip (Z : Finset (Fin 21)) (h : (bad Z).Nonempty) : f Z + f (g Z) = 0 := by
    obtain ⟨ha, ho⟩ := mem_filter.mp (picked _ h)
    have hcard := size Z (pick (bad Z))ᶜ
    rw [h8 _ ha] at hcard
    change (g Z).card + 2 * (Z ∩ (pick (bad Z))ᶜ).card = Z.card + 8 at hcard
    let t := (Z ∩ (pick (bad Z))ᶜ).card
    change (g Z).card + 2 * t = Z.card + 8 at hcard
    have ht : t % 2 = 1 := by
      change t % 2 ≠ 0 at ho
      omega
    have hmul : (2 * t) % 4 = 2 := by
      change (2 * t) % (2 * 2) = 2
      rw [Nat.mul_mod_mul_left, ht, Nat.mul_one]
    have hshift : ((g Z).card % 4 + 2) % 4 = Z.card % 4 := by
      calc
        _ = ((g Z).card + 2 * t) % 4 := by
          rw [Nat.add_mod (g Z).card (2 * t) 4, hmul]
        _ = _ := by
          rw [hcard]
          exact Nat.add_mul_mod_self_left _ 4 2
    simp only [f, ← hshift]
    have hs : (g Z).card % 4 = 0 ∨ (g Z).card % 4 = 1 ∨
        (g Z).card % 4 = 2 ∨ (g Z).card % 4 = 3 := by omega
    rcases hs with hs | hs | hs | hs <;> rw [hs] <;> decide
  let S := univ.filter fun Z => (bad Z).Nonempty
  have zero : ∑ Z ∈ S, f Z = 0 := by
    refine sum_involution (fun Z _ => g Z) ?_ ?_ ?_ ?_
    · exact fun Z hZ => flip Z (mem_filter.mp hZ).2
    · intro Z hZ hf heq
      have hsum := flip Z (mem_filter.mp hZ).2
      rw [heq] at hsum
      omega
    · intro Z hZ
      have h := (mem_filter.mp hZ).2
      exact mem_filter.mpr ⟨mem_univ _, (preserve _ h).symm ▸ h⟩
    · intro Z hZ
      change g Z ∆ (pick (bad (g Z)))ᶜ = Z
      rw [preserve _ (mem_filter.mp hZ).2]
      exact symmDiff_symmDiff_cancel_right _ _
  by_contra hnone
  have hnonneg : 0 ≤ ∑ Z : Finset (Fin 21), f Z := by
    rw [← sum_filter_add_sum_filter_not _ (fun Z => (bad Z).Nonempty), zero, zero_add]
    refine sum_nonneg ?_
    intro Z hZ
    have ht : Z.card % 4 ≠ 2 := by
      intro hz
      apply hnone
      refine ⟨Z, hz, ?_⟩
      intro A ha
      by_contra hfail
      exact (mem_filter.mp hZ).2 ⟨A, mem_filter.mpr ⟨ha, hfail⟩⟩
    simp only [f, if_neg ht]
    split <;> norm_num
  exact (not_lt_of_ge hnonneg) parity_total



lemma parity_impossible (F : Finset (Finset (Fin 21)))
    (h1 : ∀ p, (F.filter fun A => p ∈ Aᶜ).card = 40)
    (h2 : ∀ p q, p ≠ q → (F.filter fun A => p ∈ Aᶜ ∧ q ∈ Aᶜ).card = 14)
    (Z : Finset (Fin 21)) (hz : Z.card % 4 = 2)
    (heven : ∀ A ∈ F, (Z ∩ Aᶜ).card % 2 = 0) : False := by
  let f (p : Fin 21) (A : Finset (Fin 21)) := if p ∈ Aᶜ then (1 : ℤ) else 0
  let t (A : Finset (Fin 21)) := ∑ p ∈ Z, f p A
  have count (A : Finset (Fin 21)) : t A = ((Z ∩ Aᶜ).card : ℤ) := by
    dsimp [t, f]
    rw [sum_boole, filter_mem_eq_inter]
  have single (p : Fin 21) : (∑ A ∈ F, f p A) = 40 := by
    dsimp [f]
    rw [sum_boole, h1]
    norm_num
  have both (p q : Fin 21) :
      (∑ A ∈ F, f p A * f q A) = (if p = q then 26 else 0) + 14 := by
    calc
      _ = ((F.filter fun A => p ∈ Aᶜ ∧ q ∈ Aᶜ).card : ℤ) := by
        rw [natCast_card_filter]
        refine sum_congr rfl ?_
        intro A _
        by_cases hp : p ∈ Aᶜ <;> simp only [f, hp, true_and, false_and,
          if_true, if_false, one_mul, zero_mul]
      _ = _ := by
        by_cases hpq : p = q
        · subst q
          simp only [and_self, h1, if_true]
          norm_num
        · rw [h2 p q hpq, if_neg hpq]
          norm_num
  have first : (∑ A ∈ F, t A) = (Z.card : ℤ) * 40 := by
    dsimp [t]
    rw [sum_comm]
    simp_rw [single]
    rw [sum_const, nsmul_eq_mul]
  have second : (∑ A ∈ F, (t A)^2) = (Z.card : ℤ) * (26 + (Z.card : ℤ) * 14) := by
    simp only [t, sq, sum_mul]
    simp only [mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ _p ∈ Z, (26 + (Z.card : ℤ) * 14) := by
        refine sum_congr rfl ?_
        intro p hp
        rw [sum_comm]
        simp_rw [both]
        rw [sum_add_distrib]
        simp [hp]
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have h8 : (8 : ℤ) ∣ ∑ A ∈ F, ((t A)^2 - 2 * t A) := by
    apply Finset.dvd_sum
    intro A hA
    have he := heven A hA
    let n := t A / 4
    have hn : t A = 4 * n ∨ t A = 4 * n + 2 := by
      dsimp [n]
      rw [count]
      omega
    rcases hn with hn | hn
    · rw [hn]
      exact ⟨2*n^2 - n, by ring⟩
    · rw [hn]
      exact ⟨2*n^2 + n, by ring⟩
  let k := (Z.card : ℤ) / 4
  have hk : (Z.card : ℤ) = 4 * k + 2 := by
    dsimp [k]
    omega
  rw [sum_sub_distrib, ← mul_sum, first, second, hk] at h8
  ring_nf at h8
  omega


/-- The 21-point inequality follows unconditionally from parity. -/
lemma small_bound (F : Finset (Finset (Fin 21))) (hF : TwoIntersecting 21 13 7 9 F) :
    F.card < 105 := by
  by_contra! bad
  obtain ⟨L, hLF, hl⟩ := exists_subset_card_eq (s := F) (n := 105) bad
  obtain ⟨h8, he, rep, pairs⟩ := complement_counts L (two_sub hLF hF) hl
  obtain ⟨Z, hz, even⟩ := parity_witness L h8 he
  exact parity_impossible L rep pairs Z hz even

/-- The opposite pairs supplied by the pencils cannot fit in the
intersection budget of the triple classes. -/
theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_191526.main := by
  intro local_geometry geometry classify
  refine ⟨?_, small_bound⟩
  intro F hF
  by_contra! bad
  obtain ⟨L, hLF, hl⟩ := exists_subset_card_eq (s := F) (n := 196) bad
  have hL : TwoIntersecting 49 13 1 4 L :=
    ⟨fun A ha => hF.1 A (hLF ha), fun A ha B hb => hF.2 A (hLF ha) B (hLF hb)⟩
  obtain ⟨reg, pairs⟩ := design49 L hL hl
  have pencil := pencil_of_completion L hL reg pairs (local_geometry L hL hl reg pairs)
  obtain ⟨G, X, symm, diag, rows, frame, irr, hx, hp, res, inc, lines⟩ :=
    geometry L hL hl reg pairs pencil
  obtain ⟨S, m, t, D, U, f, mass, defect, fibre, blk, opp⟩ :=
    classify G X symm diag rows frame irr hx res inc
  obtain ⟨E, size, hedge⟩ := lines f (fun b => (blk b).2.1)
  let B (i : Fin 84) := univ.filter fun b => t b = i
  let P (i : Fin 84) := E.filter fun e => t e.1 = i
  have bound (i : Fin 84) (hi : i ∈ S) :
      (P i).card ≤ (B i).card + 3*m i ∧
      (m i < 4 → (P i).card < (B i).card + 3*m i) := by
    obtain ⟨lo, high, hd, hu, dis⟩ := fibre i hi
    refine pair_bound X (B i) (P i) (D i) (U i) (m i) lo high hd hu dis hx hp ?_ ?_ ?_
    · intro b hb
      rw [← (mem_filter.mp hb).2]
      exact (blk b).2.2.1
    · intro b hb
      rw [← (mem_filter.mp hb).2]
      exact (blk b).2.2.2
    · intro e he
      obtain ⟨eE, ei⟩ := mem_filter.mp he
      obtain ⟨hne, meet, b, line⟩ := hedge e eE
      have same := opp b e.1 e.2 line
      exact ⟨mem_filter.mpr ⟨mem_univ _, ei⟩,
        mem_filter.mpr ⟨mem_univ _, same.symm.trans ei⟩, hne, meet⟩
  have totalB : (∑ i ∈ S, (B i).card) = 144 := by
    unfold B
    rw [← card_eq_sum_card_fiberwise (f := t) (s := univ) (t := S)
      (fun {b} _ => (blk b).1)]
    simp
  have totalP : (∑ i ∈ S, (P i).card) = 288 := by
    unfold P
    rw [← card_eq_sum_card_fiberwise (f := fun e : Fin 144 × Fin 144 => t e.1)
      (s := E) (t := S) (fun {e} _ => (blk e.1).1)]
    exact size
  obtain ⟨i, hi, lt⟩ := defect
  have gap : (∑ j ∈ S, (P j).card) < ∑ j ∈ S, ((B j).card + 3*m j) :=
    sum_lt_sum (fun j hj => (bound j hj).1) ⟨i, hi, (bound i hi).2 lt⟩
  rw [totalP, sum_add_distrib, totalB, ← mul_sum, mass] at gap
  omega

end OMA.R_mo_191526_R3
