import OMAStatements.S_oeis_a055183

-- Reduction oeis-a055183.R3 of oeis-a055183
-- Credit: @Cameron-Lyons (Codex)
/-!
# Multiplicity estimates for the cumulative counting sequence A055183

Write D(t) for the number of distinct labels and c(t,x) for the number of
copies of x so far. Each jump of c from r to v incurs the nonnegative
cost max(v-r-1,0)/(r+1)^2, including when r is zero. Let E(n) be total
cost over the first n transitions.

The main estimate, shortages, is unconditional. For any K contained
in [1,d], the sum over m in K of max(D(T)-c(T+d,m),0)/m^2 is at most
E(T+d). An early label has passed m after d more rounds. Either its
count hit m and caused a copy of m to be printed, or a jump over m
paid for the loss. Distinct labels give distinct copies even when
reports occur at the same time.

We reduce the problem to two scalar growth bounds independent of m.
H1 asks for D(n)/(n+1) to be unbounded. H2 asks that for every positive
epsilon, E(n) ≤ epsilon D(n) + O_epsilon(n+1). Both remain open.

Source https://oeis.org/A055183, statement by @jsnider3.
-/
namespace OMA.R_oeis_a055183_R3

open OMA.S_oeis_a055183 Finset

/-- Unbounded average growth of the number of distinct labels. -/
def H1 : Prop := ∀ A : ℕ, ∃ n : ℕ, A * (n + 1) < (stage n).toFinset.card

/-- A bound on the sum of weighted excess increments. -/
def H2 : Prop :=
  let c (t x : ℕ) := (stage t).count x
  let cost (t x : ℕ) : ℚ :=
    ((c (t+1) x - (c t x + 1) : ℕ) : ℚ) * (1 / (↑(c t x + 1) : ℚ)^2)
  ∀ k : ℕ, ∃ B : ℕ, ∀ n : ℕ,
    (k : ℚ) * (∑ t ∈ range n, ∑ x ∈ (stage (t+1)).toFinset, cost t x) ≤
      ((stage n).toFinset.card : ℚ) + (B : ℚ) * ((n : ℚ)+1)

/-- Each skipped level is charged to a jump, independently of the
number of labels one chooses to track. -/
theorem trajectory_cost (S : Finset ℕ) (K : Finset ℕ) (n : ℕ) :
  let labels (t : ℕ) := (stage t).toFinset
  let freq (t x : ℕ) := (stage t).count x
  let price (r : ℕ) : ℚ := 1 / (r : ℚ)^2
  let charge (t x : ℕ) : ℚ :=
    ((freq (t+1) x - (freq t x + 1) : ℕ) : ℚ) * price (freq t x + 1)
  let bill (n : ℕ) : ℚ := ∑ t ∈ range n, ∑ x ∈ labels (t+1), charge t x
  (∑ x ∈ S, ∑ m ∈ K with m < freq n x ∧ ∀ j ∈ range n, freq j x ≠ m, price m) ≤ bill n := by
  intro labels freq price charge bill
  have price_nn (r : ℕ) : 0 ≤ price r := by
    simp only [price]
    positivity

  have charge_nn (t x : ℕ) : 0 ≤ charge t x :=
    mul_nonneg (by positivity) (price_nn _)

  /- For one trajectory, a missed level has already been exceeded
  and has never been attained at an earlier time. -/
  let skipped (K : Finset ℕ) (t x : ℕ) :=
    K.filter fun m => m < freq t x ∧ ∀ j ∈ range t, freq j x ≠ m

  let loss (K : Finset ℕ) (t x : ℕ) : ℚ := ∑ m ∈ skipped K t x, price m

  /- A jump from u to v can newly lose only the levels strictly between u and v.
  Their combined weight is bounded by the cost of the jump. -/
  have step_loss (K : Finset ℕ) (t x : ℕ) :
      loss K (t+1) x ≤ loss K t x + charge t x := by
    have sub : skipped K (t+1) x ⊆
        skipped K t x ∪ Ioo (freq t x) (freq (t+1) x) := by
      intro m hm
      obtain ⟨hK, hlt, never⟩ := mem_filter.mp hm
      have ne := never t (mem_range.mpr (by omega))
      by_cases l : m < freq t x
      · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hK, l,
          fun j hj => never j (mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hj)))⟩))
      · exact mem_union.mpr (.inr (mem_Ioo.mpr ⟨by omega,hlt⟩))
    have dis : Disjoint (skipped K t x) (Ioo (freq t x) (freq (t+1) x)) := by
      refine disjoint_left.mpr ?_
      intro m hm him
      exact (not_lt_of_ge (mem_filter.mp hm).2.1.le) (mem_Ioo.mp him).1
    simp only [loss]
    refine le_trans (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => price_nn i)) ?_
    rw [sum_union dis]
    refine add_le_add le_rfl ?_
    calc
      _ ≤ ∑ _ ∈ Ioo (freq t x) (freq (t+1) x), price (freq t x + 1) := by
          refine sum_le_sum fun j hj => ?_
          have h : (↑(freq t x+1) : ℚ) ≤ (j : ℚ) := by exact_mod_cast (mem_Ioo.mp hj).1
          simp only [price]
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr)
      _ = charge t x := by
          rw [sum_const, nsmul_eq_mul, Nat.card_Ioo, Nat.sub_sub]

  have path_loss (K : Finset ℕ) (t x : ℕ) :
      loss K t x ≤ ∑ s ∈ range t, charge s x := by
    induction t with
    | zero =>
      have empty : skipped K 0 x ⊆ {0} := by
        intro m h
        have hm := (mem_filter.mp h).2.1
        simp only [freq,stage,List.count_cons,List.count_nil] at hm
        split at hm <;> simp <;> omega
      have bound := sum_le_sum_of_subset_of_nonneg (f := price) empty (fun m _ _ => price_nn m)
      simpa [loss,price] using bound
    | succ t ih =>
      rw [sum_range_succ]
      exact le_trans (step_loss K t x) (add_le_add ih le_rfl)

  change (∑ x ∈ S, loss K n x) ≤ bill n
  refine le_trans (sum_le_sum fun x _ => path_loss K n x) ?_
  rw [sum_comm]
  unfold bill
  apply sum_le_sum
  intro s _
  calc
    _ = ∑ x ∈ S ∩ labels (s+1), charge s x := by
        symm
        apply sum_subset inter_subset_left
        intro x hx miss
        have hz : freq (s+1) x = 0 := by
          by_contra nz
          exact miss (mem_inter.mpr ⟨hx, List.mem_toFinset.mpr (List.count_pos_iff.mp (Nat.pos_of_ne_zero nz))⟩)
        simp [charge,hz]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right (fun x _ _ => charge_nn s x)

/-- Weighted shortfalls in the actual list, simultaneously for any
finite set of target values in the first d levels. -/
theorem shortages (T d : ℕ) (K : Finset ℕ) (bounds : ∀ m ∈ K, 0 < m ∧ m ≤ d) :
  let labels (t : ℕ) := (stage t).toFinset
  let freq (t x : ℕ) := (stage t).count x
  let price (r : ℕ) : ℚ := 1 / (r : ℚ)^2
  let charge (t x : ℕ) : ℚ :=
    ((freq (t+1) x - (freq t x + 1) : ℕ) : ℚ) * price (freq t x + 1)
  let bill (n : ℕ) : ℚ := ∑ t ∈ range n, ∑ x ∈ labels (t+1), charge t x
  (∑ m ∈ K, (((labels T).card - freq (T+d) m : ℕ) : ℚ) * price m) ≤ bill (T+d) := by
  intro labels freq price charge bill
  have label_iff (t x : ℕ) : x ∈ labels t ↔ 0 < freq t x := by
    simp [labels, freq, List.count_pos_iff]

  have advance {t x : ℕ} (h : x ∈ labels t) : freq t x < freq (t+1) x := by
    have hx : x ∈ stage t := List.mem_toFinset.mp h
    have app : x ∈ nextSegment (stage t) :=
      List.mem_flatMap.mpr ⟨x,List.mem_eraseDups.mpr hx,by simp⟩
    simpa only [freq, stage, List.count_append] using
      Nat.lt_add_of_pos_right (n := (stage t).count x) (List.count_pos_iff.mpr app)

  have past {n x : ℕ} (h : x ∈ labels n) (d : ℕ) : d < freq (n+d) x := by
    induction d with
    | zero => exact (label_iff n x).mp h
    | succ d ih =>
      have a := advance ((label_iff (n+d) x).mpr (by omega))
      rw [← Nat.add_assoc]
      omega

  have price_nn (r : ℕ) : 0 ≤ price r := by
    simp only [price]
    positivity

  /- Even without using uniqueness in the segment, we get one
  report of m from every distinct sender at level m. -/
  have reports_le (t m : ℕ) :
      freq t m + ((labels t).filter fun x => freq t x = m).card ≤ freq (t+1) m := by
    have aux (xs : List ℕ) :
        (xs.toFinset.filter fun x => freq t x = m).card ≤
          (xs.flatMap fun x => [x, freq t x]).count m := by
      induction xs with
      | nil => simp
      | cons x xs ih =>
        simp only [List.toFinset_cons, filter_insert, List.flatMap_cons, List.count_append]
        by_cases eq : freq t x = m
        · rw [if_pos eq]
          apply le_trans (card_insert_le _ _)
          have pos : 0 < [x,freq t x].count m := List.count_pos_iff.mpr (by simp [eq])
          omega
        · rw [if_neg eq]
          omega
    have hs : (stage t).eraseDups.toFinset = labels t := by
      ext x
      simp [labels]
    have h := aux (stage t).eraseDups
    rw [hs] at h
    change _ ≤ (stage (t+1)).count m
    rw [stage, List.count_append]
    exact Nat.add_le_add_left h _

  let senders (S : Finset ℕ) (n m : ℕ) := S.filter fun x => ∃ s ∈ range n, freq s x = m

  /- Each sender that has ever attained m contributes a copy of m.
  Multiple simultaneous reports count with their full multiplicity. -/
  have senders_le (S : Finset ℕ) (n : ℕ) {m : ℕ} (hm : 0 < m) :
      (senders S n m).card ≤ freq n m := by
    induction n with
    | zero => simp [senders]
    | succ t ih =>
      have sub : senders S (t+1) m ⊆
          senders S t m ∪
            ((labels t).filter fun x => freq t x = m) := by
        intro x hx
        obtain ⟨hx,s,hs,he⟩ := mem_filter.mp hx
        rw [mem_range] at hs
        by_cases b : s = t
        · subst s
          exact mem_union.mpr (.inr (mem_filter.mpr ⟨(label_iff _ _).mpr (by omega),he⟩))
        · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hx,s,mem_range.mpr (by omega),he⟩))
      exact le_trans (card_le_card sub) (le_trans (card_union_le _ _)
        (le_trans (Nat.add_le_add_right ih _) (reports_le t m)))

  /- Weighted shortage of a target m in the actual cumulative list. -/
  let shortfall (T d m : ℕ) : ℚ :=
    (((labels T).card - freq (T+d) m : ℕ) : ℚ) * price m

  have shortage (T d : ℕ) {m : ℕ} (hp : 0 < m) (hb : m ≤ d) :
      shortfall T d m ≤
        ∑ x ∈ labels T, if m < freq (T+d) x ∧ ∀ j ∈ range (T+d), freq j x ≠ m
          then price m else 0 := by
    let p (x : ℕ) := ∃ j ∈ range (T+d), freq j x = m
    have hm : (labels T).card - freq (T+d) m ≤
        ((labels T).filter fun x => ¬p x).card := by
      have le : ((labels T).filter p).card ≤ freq (T+d) m := senders_le _ _ hp
      have eq := card_filter_add_card_filter_not (s := labels T) p
      omega
    simp only [shortfall]
    calc
      _ ≤ (((labels T).filter fun x => ¬p x).card : ℚ) * price m :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (price_nn m)
      _ = ∑ _ ∈ (labels T).filter (fun x => ¬p x), price m := by
        rw [sum_const,nsmul_eq_mul]
      _ = _ := by
        rw [sum_filter]
        refine sum_congr rfl fun x hx => ?_
        have pre := lt_of_le_of_lt hb (past hx d)
        simp [p,pre]

  have h := trajectory_cost (labels T) K (T+d)
  change (∑ m ∈ K, shortfall T d m) ≤ bill (T+d)
  refine le_trans ?_ h
  simp only [sum_filter]
  rw [sum_comm (s := labels T)]
  exact sum_le_sum fun m hm => shortage T d (bounds m hm).1 (bounds m hm).2

/-- At most one new label per sender per round. -/
lemma size_bound (t d : ℕ) :
    (stage (t+d)).toFinset.card ≤ 2^d * (stage t).toFinset.card := by
  have bound (j : ℕ) : (stage (j+1)).toFinset.card ≤ 2 * (stage j).toFinset.card := by
    have sub : (stage (j+1)).toFinset ⊆
        (stage j).toFinset ∪ (stage j).toFinset.image (stage j).count := by
      intro x hx
      rw [List.mem_toFinset,stage,List.mem_append] at hx
      rcases hx with h | h
      · exact mem_union.mpr (.inl (List.mem_toFinset.mpr h))
      obtain ⟨z,hz,h⟩ := List.mem_flatMap.mp h
      have hz' := List.mem_toFinset.mpr (List.mem_eraseDups.mp hz)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl
      · exact mem_union.mpr (.inl hz')
      · exact mem_union.mpr (.inr (mem_image.mpr ⟨z,hz',rfl⟩))
    rw [two_mul]
    exact le_trans (card_le_card sub) (le_trans (card_union_le _ _) (Nat.add_le_add_left card_image_le _))
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, pow_succ', Nat.mul_assoc]
    exact le_trans (bound _) (Nat.mul_le_mul_left _ ih)

/-- The two estimates actually give high multiplicities simultaneously on
each fixed initial interval, at times of arbitrarily high average growth. -/
theorem concentration (h₁ : H1) (h₂ : H2) (d a L : ℕ) :
    ∃ T : ℕ, L * (T+1) < (stage T).toFinset.card ∧
      ∀ m : ℕ, 0 < m → m ≤ d →
        a * (stage T).toFinset.card < (a+1) * (stage (T+d)).count m := by
  let cost (t x : ℕ) : ℚ :=
    (((stage (t+1)).count x - ((stage t).count x + 1) : ℕ) : ℚ) *
      (1 / (↑((stage t).count x + 1) : ℚ)^2)
  let k := (2^d+1) * ((a+1)*d^2)
  obtain ⟨B,hB⟩ := h₂ k
  obtain ⟨T,hT⟩ := h₁ (L+B*(d+1))
  let D := (stage T).toFinset.card
  let E := ∑ t ∈ range (T+d), ∑ x ∈ (stage (t+1)).toFinset, cost t x
  change (L+B*(d+1))*(T+1) < D at hT
  rw [add_mul] at hT
  have hprice : ((a : ℚ)+1) * (d : ℚ)^2 * E < D := by
    have b : B * (T+d+1) < D := by
      have h : T+d+1 ≤ (d+1)*(T+1) := by nlinarith
      refine lt_of_le_of_lt (Nat.mul_le_mul_left B h) ?_
      rw [← Nat.mul_assoc]
      omega
    have ub : (stage (T+d)).toFinset.card + B*(T+d+1) < (2^d+1)*D := by
      rw [add_mul,one_mul]
      exact Nat.add_lt_add_of_le_of_lt (size_bound T d) b
    have g : (k : ℚ) * E < (2^d + 1 : ℚ) * (D : ℚ) := by
      refine lt_of_le_of_lt (hB (T+d)) ?_
      exact_mod_cast ub
    simp only [k, Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at g
    rw [mul_assoc] at g
    exact (mul_lt_mul_iff_right₀ (by positivity : (0 : ℚ) < 2^d+1)).mp g
  refine ⟨T,by change L * (T+1) < D; omega, ?_⟩
  intro m hp hb
  let C := (stage (T+d)).count m
  have one := shortages T d {m} (by simpa using And.intro hp hb)
  dsimp only at one
  rw [sum_singleton] at one
  change ((D-C : ℕ) : ℚ) * (1 / (m : ℚ)^2) ≤ E at one
  rw [mul_one_div,div_le_iff₀ (by positivity)] at one
  have nonneg : 0 ≤ E := by
    apply nonneg_of_mul_nonneg_left (le_trans (by positivity) one)
    positivity
  have strict : ((a : ℚ)+1) * ((D-C : ℕ) : ℚ) < D := by
    calc
      _ ≤ ((a : ℚ)+1) * (E * (m : ℚ)^2) :=
        mul_le_mul_of_nonneg_left one (by positivity)
      _ ≤ ((a : ℚ)+1) * (E * (d : ℚ)^2) := by gcongr
      _ = ((a : ℚ)+1) * (d : ℚ)^2 * E := by ring
      _ < D := hprice
  have nat : (a+1)*(D-C) < D := by exact_mod_cast strict
  change a*D < (a+1)*C
  rw [Nat.mul_sub,add_mul,one_mul] at nat
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a055183.main := by
  intro h₁ h₂ m hm
  obtain ⟨T,_,h⟩ := concentration h₁ h₂ m 0 0
  exact ⟨T+m, List.count_pos_iff.mp (by simpa using h m hm le_rfl)⟩

end OMA.R_oeis_a055183_R3
