import OMAReductions.R_Erdos64_erdos_64_R1
import Mathlib

-- Reduction Erdos64.erdos_64.R1.H2.R3 of step Erdos64.erdos_64.R1.H2
-- Credit: @samyycX

/-! A refinement of the cubic and noncubic split for the Erdős–Gyárfás conjecture.
The shadow graph on the high-degree vertices joins the two high-degree
neighbors of a cubic vertex. In a minimum-order counterexample the shadow
has no 3-core, as any dyadic cycle of the core doubles to a dyadic cycle
of the original graph. See Ducoffe and Dumitru, arXiv:2609.28594, Lemma 3.5.
The degree-based induction adapts the parent reduction by JamesSlash. -/

namespace OMA.R_Erdos64_erdos_64_R1_H2_R3

open SimpleGraph Finset

/-- The cubic case after excluding four-cycles. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    Nonempty V → (∀ v, G.degree v = 3) →
    (∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- The mixed-degree case with no four-cycle and a 2-degenerate shadow. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree → (∃ v, 3 < G.degree v) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3) →
    (∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y) →
    (∀ S : Set {v : V // 3 < G.degree v}, S.Nonempty →
      ∃ v ∈ S, ({w | w ∈ S ∧ w ≠ v ∧ ∃ x : V,
        G.degree x = 3 ∧ G.Adj v.val x ∧ G.Adj w.val x} : Set _).ncard < 3) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

-- The cycle conversion and lifting lemmas below come from Erdos64.erdos_64.R1.H2.R2.

/-- A periodic sequence of consecutive adjacent vertices, injective on one period,
spans a copy of the cycle graph. -/
theorem copy_of_periodic {X : Type} (K : SimpleGraph X) (N : ℕ) (_hN : 2 ≤ N) (d : ℕ → X)
    (hper : ∀ n, d (n + N) = d n) (hadj : ∀ n, K.Adj (d n) (d (n + 1)))
    (hinj : ∀ a b, a < N → b < N → d a = d b → a = b) : cycleGraph N ⊑ K := by
  have step : ∀ t t' : Fin N, (t' - t).val = 1 → K.Adj (d t.val) (d t'.val) := by
    intro t t' h
    rw [Fin.val_sub] at h
    have ht := t.isLt
    have ht' := t'.isLt
    by_cases hs : N - t.val + t'.val < N
    · rw [Nat.mod_eq_of_lt hs] at h
      have h0 : t'.val = 0 := by omega
      have h1 : t.val + 1 = N := by omega
      have e : d t'.val = d (t.val + 1) := by rw [h0, h1, ← hper 0, Nat.zero_add]
      rw [e]
      exact hadj _
    · have hs2 : N - t.val + t'.val - N < N := by omega
      rw [Nat.mod_eq_sub_mod (show N - t.val + t'.val ≥ N by omega), Nat.mod_eq_of_lt hs2] at h
      have h1 : t'.val = t.val + 1 := by omega
      rw [h1]
      exact hadj _
  refine ⟨⟨⟨fun t => d t.val, ?_⟩, ?_⟩⟩
  · intro t t' h
    rw [cycleGraph_adj'] at h
    rcases h with h | h
    · exact (step t' t h).symm
    · exact step t t' h
  · intro t t' h
    change d t.val = d t'.val at h
    exact Fin.ext (hinj _ _ t.isLt t'.isLt h)

/-- A copy of a cycle graph gives a periodic sequence of consecutive adjacent vertices. -/
theorem seq_of_copy {X : Type} (K : SimpleGraph X) (N : ℕ) (hN : 2 ≤ N) (h : cycleGraph N ⊑ K) :
    ∃ c : ℕ → X, (∀ n, c (n + N) = c n) ∧ (∀ n, K.Adj (c n) (c (n + 1))) ∧
      (∀ a b, a < N → b < N → c a = c b → a = b) := by
  obtain ⟨f⟩ := h
  have hpos : 0 < N := by omega
  refine ⟨fun n => f.toHom ⟨n % N, Nat.mod_lt _ hpos⟩, ?_, ?_, ?_⟩
  · intro n
    simp only [Nat.add_mod_right]
  · intro n
    apply f.toHom.map_adj
    rw [cycleGraph_adj']
    right
    show (N - n % N + (n + 1) % N) % N = 1
    have hr := Nat.mod_lt n hpos
    have h1N : 1 < N := by omega
    have e1 : (n + 1) % N = (n % N + 1) % N := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt h1N]
    rw [e1]
    rcases Nat.lt_or_ge (n % N + 1) N with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt, show N - n % N + (n % N + 1) = N + 1 by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt h1N]
    · have he : n % N + 1 = N := by omega
      rw [he, Nat.mod_self, Nat.add_zero, show N - n % N = 1 by omega, Nat.mod_eq_of_lt h1N]
  · intro a b ha hb hab
    have := f.injective' hab
    rw [Fin.mk.injEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact this

/-- A 4-cycle given by its vertices. -/
theorem copy_four {X : Type} (K : SimpleGraph X) (a x b y : X) (h1 : K.Adj a x) (h2 : K.Adj x b)
    (h3 : K.Adj b y) (h4 : K.Adj y a) (hab : a ≠ b) (hxy : x ≠ y) : cycleGraph 4 ⊑ K := by
  have n1 := K.ne_of_adj h1
  have n2 := K.ne_of_adj h2
  have n3 := K.ne_of_adj h3
  have n4 := K.ne_of_adj h4
  apply copy_of_periodic K 4 (by norm_num)
    (fun n => if n % 4 = 0 then a else if n % 4 = 1 then x else if n % 4 = 2 then b else y)
  · intro n
    simp only [Nat.add_mod_right]
  · intro n
    have e : (n + 1) % 4 = (n % 4 + 1) % 4 := by omega
    obtain h | h | h | h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    all_goals simp [e, h, h1, h2, h3, h4]
  · intro i j hi hj hij
    interval_cases i <;> interval_cases j <;> simp at hij ⊢ <;> simp_all

/-- A cycle of length m in a graph whose edges are replaced by internally disjoint
paths of length two gives a cycle of length 2m. -/
theorem lift_double {X Y : Type} (G : SimpleGraph X) (H : SimpleGraph Y) (emb : Y → X)
    (emb_inj : Function.Injective emb) (mid : Y → Y → X)
    (hmid : ∀ v w, H.Adj v w → G.Adj (emb v) (mid v w) ∧ G.Adj (mid v w) (emb w))
    (hne : ∀ v w z, H.Adj v w → mid v w ≠ emb z)
    (hsame : ∀ v w v' w', H.Adj v w → H.Adj v' w' → mid v w = mid v' w' →
      v' = v ∨ v' = w)
    (m : ℕ) (hm : 3 ≤ m) (h : cycleGraph m ⊑ H) : cycleGraph (2 * m) ⊑ G := by
  obtain ⟨c, hper, hadj, hinj⟩ := seq_of_copy H m (by omega) h
  have succ_eq : ∀ i, i < m → c (i + 1) = c (if i + 1 < m then i + 1 else 0) := by
    intro i hi
    by_cases h' : i + 1 < m
    · rw [if_pos h']
    · rw [if_neg h', show i + 1 = 0 + m by omega, hper]
  apply copy_of_periodic G (2 * m) (by omega)
    (fun n => if n % 2 = 0 then emb (c (n / 2)) else mid (c (n / 2)) (c (n / 2 + 1)))
  · intro n
    try simp only
    rw [show (n + 2 * m) % 2 = n % 2 by omega, show (n + 2 * m) / 2 = n / 2 + m by omega, hper,
      show n / 2 + m + 1 = (n / 2 + 1) + m by omega, hper]
  · intro n
    try simp only
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h0
    · rw [if_pos h0, if_neg (show ¬ (n + 1) % 2 = 0 by omega), show (n + 1) / 2 = n / 2 by omega]
      exact (hmid _ _ (hadj _)).1
    · rw [if_neg (show ¬ n % 2 = 0 by omega), if_pos (show (n + 1) % 2 = 0 by omega),
        show (n + 1) / 2 = n / 2 + 1 by omega]
      exact (hmid _ _ (hadj _)).2
  · intro a b ha hb hab
    try simp only at hab
    have ha2 : a / 2 < m := by omega
    have hb2 : b / 2 < m := by omega
    rcases Nat.mod_two_eq_zero_or_one a with h0 | h0 <;>
      rcases Nat.mod_two_eq_zero_or_one b with h1 | h1
    · rw [if_pos h0, if_pos h1] at hab
      have := hinj _ _ ha2 hb2 (emb_inj hab)
      omega
    · rw [if_pos h0, if_neg (show ¬ b % 2 = 0 by omega)] at hab
      exact absurd hab.symm (hne _ _ _ (hadj _))
    · rw [if_neg (show ¬ a % 2 = 0 by omega), if_pos h1] at hab
      exact absurd hab (hne _ _ _ (hadj _))
    · rw [if_neg (show ¬ a % 2 = 0 by omega), if_neg (show ¬ b % 2 = 0 by omega)] at hab
      rcases hsame _ _ _ _ (hadj (a / 2)) (hadj (b / 2)) hab with s1 | s1
      · have := hinj _ _ hb2 ha2 s1
        omega
      · rcases hsame _ _ _ _ (hadj (b / 2)) (hadj (a / 2)) hab.symm with s2 | s2
        · have := hinj _ _ ha2 hb2 s2
          omega
        · rw [succ_eq _ ha2] at s1
          rw [succ_eq _ hb2] at s2
          have hq : b / 2 = (if a / 2 + 1 < m then a / 2 + 1 else 0) :=
            hinj _ _ hb2 (by split_ifs <;> omega) s1
          have hp : a / 2 = (if b / 2 + 1 < m then b / 2 + 1 else 0) :=
            hinj _ _ ha2 (by split_ifs <;> omega) s2
          split_ifs at hq hp <;> omega

/-- A cubic vertex with a cubic neighbor can have at most two high-degree neighbors. -/
theorem shadow_two_high_neighbors {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdom : ∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3)
    {x a b c : V} (hx : G.degree x = 3) (ha : 3 < G.degree a) (hb : 3 < G.degree b)
    (hc : 3 < G.degree c) (hxa : G.Adj x a) (hxb : G.Adj x b) (hxc : G.Adj x c)
    (hab : a ≠ b) : c = a ∨ c = b := by
  classical
  by_contra! hn
  obtain ⟨d, hxd, hd⟩ := hdom x
  have had : a ≠ d := fun h => (not_lt_of_ge (by omega : G.degree d ≤ 3)) (h ▸ ha)
  have hbd : b ≠ d := fun h => (not_lt_of_ge (by omega : G.degree d ≤ 3)) (h ▸ hb)
  have hcd : c ≠ d := fun h => (not_lt_of_ge (by omega : G.degree d ≤ 3)) (h ▸ hc)
  have hfour : 3 < (G.neighborFinset x).card := Finset.three_lt_card.mpr
    ⟨a, (G.mem_neighborFinset x a).mpr hxa, b, (G.mem_neighborFinset x b).mpr hxb,
      c, (G.mem_neighborFinset x c).mpr hxc, d, (G.mem_neighborFinset x d).mpr hxd,
      hab, hn.1.symm, had, hn.2.symm, hbd, hcd⟩
  rw [G.card_neighborFinset_eq_degree, hx] at hfour
  exact (Nat.lt_irrefl _ hfour)

/-- A nonempty induced subgraph of the shadow with minimum degree three
has fewer vertices, and a dyadic cycle in it lifts at twice the length. -/
theorem shadow_close {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdom : ∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3)
    (S : Set {v : V // 3 < G.degree v}) (hne : S.Nonempty)
    (hfloor : ∀ v ∈ S, 3 ≤ ({w | w ∈ S ∧ w ≠ v ∧ ∃ x : V,
      G.degree x = 3 ∧ G.Adj v.val x ∧ G.Adj w.val x} : Set _).ncard)
    (smaller : ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ H.minDegree →
      ∃ (k : ℕ) (v : W) (c : H.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  let emb : S → V := fun v => v.val.val
  have emb_inj : Function.Injective emb := fun _ _ h => Subtype.ext (Subtype.ext h)
  obtain ⟨a, ha⟩ := hne
  have : Nonempty S := ⟨⟨a, ha⟩⟩
  let H : SimpleGraph S :=
    { Adj := fun v w => v ≠ w ∧ ∃ x, G.degree x = 3 ∧ G.Adj (emb v) x ∧ G.Adj (emb w) x
      symm := ⟨by rintro v w ⟨hvw, x, hx, hvx, hwx⟩; exact ⟨hvw.symm, x, hx, hwx, hvx⟩⟩
      loopless := ⟨fun v hv => hv.1 rfl⟩ }
  let : DecidableRel H.Adj := fun _ _ => Classical.propDecidable _
  have H_adj (v w : S) : H.Adj v w ↔ v ≠ w ∧ ∃ x, G.degree x = 3 ∧
      G.Adj (emb v) x ∧ G.Adj (emb w) x := Iff.rfl
  have card_lt : Fintype.card S < Fintype.card V := by
    obtain ⟨b, _, hb⟩ := hdom a.val
    apply Fintype.card_lt_of_injective_of_notMem emb emb_inj (b := b)
    rintro ⟨v, hv⟩
    have hhigh : 3 < G.degree (emb v) := v.val.property
    rw [hv, hb] at hhigh
    exact (Nat.lt_irrefl _ hhigh)
  have min_H : 3 ≤ H.minDegree := by
    apply H.le_minDegree_of_forall_le_degree
    intro v
    have neighbors : Subtype.val '' H.neighborSet v =
        {w | w ∈ S ∧ w ≠ v.val ∧ ∃ x : V,
          G.degree x = 3 ∧ G.Adj v.val.val x ∧ G.Adj w.val x} := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨hne, hx⟩ := (H_adj v z).mp ((H.mem_neighborSet v z).mp hz)
        exact ⟨z.property, (fun h => hne (Subtype.ext h.symm)), hx⟩
      · rintro ⟨hw, hne, hx⟩
        let z : S := ⟨w, hw⟩
        exact ⟨z, (H.mem_neighborSet v z).mpr ((H_adj v z).mpr
          ⟨fun h => hne (congrArg Subtype.val h).symm, hx⟩), rfl⟩
    have degree_eq : (H.neighborSet v).ncard = H.degree v := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, H.card_neighborSet_eq_degree]
    have lower := hfloor v.val v.property
    rw [← neighbors, Set.ncard_image_of_injective _ Subtype.val_injective, degree_eq] at lower
    exact lower
  obtain ⟨k, v, c, hk, hc, hl⟩ := smaller S H card_lt min_H
  have h4 : 4 ≤ 2 ^ k :=
    (show 4 = (2 : ℕ) ^ 2 by norm_num).le.trans (Nat.pow_le_pow_right (by decide) hk)
  have hcopy : cycleGraph (2 ^ k) ⊑ H :=
    (cycleGraph_isContained_iff (by omega)).mpr ⟨v, c, hc, hl⟩
  have exmid (u w : S) : ∃ x : V, H.Adj u w →
      G.degree x = 3 ∧ G.Adj (emb u) x ∧ G.Adj (emb w) x := by
    by_cases huv : H.Adj u w
    · obtain ⟨_, x, hx⟩ := (H_adj u w).mp huv
      exact ⟨x, fun _ => hx⟩
    · exact ⟨emb u, fun h => (huv h).elim⟩
  choose mid hmid using exmid
  have lift : cycleGraph (2 * 2 ^ k) ⊑ G := by
    refine lift_double G H emb emb_inj mid
      (fun u w h => ⟨(hmid u w h).2.1, (hmid u w h).2.2.symm⟩) ?_ ?_ _ (by omega) hcopy
    · intro u w z h heq
      have hcubic := (hmid u w h).1
      have hhigh : 3 < G.degree (emb z) := z.val.property
      rw [heq] at hcubic
      omega
    · intro u w u' w' huw huw' heq
      have hne' : emb u ≠ emb w := fun h => huw.ne (emb_inj h)
      have hu'x : G.Adj (emb u') (mid u w) := by rw [heq]; exact (hmid u' w' huw').2.1
      exact (shadow_two_high_neighbors G hdom (hmid u w huw).1
        u.val.property w.val.property u'.val.property (hmid u w huw).2.1.symm
        (hmid u w huw).2.2.symm hu'x.symm hne').imp (fun h => emb_inj h) (fun h => emb_inj h)
  obtain ⟨w, d, hd, hlen⟩ := (cycleGraph_isContained_iff (by omega)).mp lift
  exact ⟨k + 1, w, d, by omega, hd, by simpa [pow_succ, Nat.mul_comm] using hlen⟩


private theorem solve (cubic : H1) (mixed : H2) (n : ℕ) :
    ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      Fintype.card V ^ 3 + G.edgeFinset.card = n → 3 ≤ G.minDegree →
      ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V G finite dec measure minimum
    classical
    have : Nonempty V := OMA.R_Erdos64_erdos_64_R1.nonempty_of_min_degree G minimum
    by_cases noC4 : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y
    swap
    · push Not at noC4
      obtain ⟨a, x, b, y, hax, hxb, hby, hya, hab, hxy⟩ := noC4
      obtain ⟨v, c, hc, hl⟩ := (cycleGraph_isContained_iff (by decide : 3 ≤ (4 : ℕ))).mp
        (copy_four G a x b y hax hxb hby hya hab hxy)
      exact ⟨2, v, c, le_rfl, hc, hl⟩
    have smallerOrder (W : Type) (K : SimpleGraph W) [Fintype W] [DecidableRel K.Adj]
        (hW : Fintype.card W < Fintype.card V) (hK : 3 ≤ K.minDegree) :
        ∃ (k : ℕ) (v : W) (c : K.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
      have hE : K.edgeFinset.card ≤ Fintype.card W ^ 2 :=
        K.card_edgeFinset_le_card_choose_two.trans (Nat.choose_le_pow _ _)
      have h2 : Fintype.card W ^ 2 < Fintype.card V ^ 2 := Nat.pow_lt_pow_left hW two_ne_zero
      have hv : 0 < Fintype.card V := by omega
      have bound : Fintype.card W ^ 3 + K.edgeFinset.card < Fintype.card V ^ 3 := by
        calc
          _ ≤ Fintype.card W ^ 3 + Fintype.card W ^ 2 := Nat.add_le_add_left hE _
          _ = Fintype.card W ^ 2 * (Fintype.card W + 1) := by ring
          _ ≤ Fintype.card W ^ 2 * Fintype.card V := Nat.mul_le_mul_left _ hW
          _ < Fintype.card V ^ 2 * Fintype.card V := Nat.mul_lt_mul_of_pos_right h2 hv
          _ = _ := by ring
      exact ih _ (by omega) W K rfl hK
    by_cases uniform : ∀ v, G.degree v = 3
    · exact cubic V G inferInstance uniform noC4
    have mixedDegrees : ∃ v, 3 < G.degree v := by
      rw [not_forall] at uniform
      obtain ⟨v, hv⟩ := uniform
      have lower := minimum.trans (G.minDegree_le_degree v)
      exact ⟨v, by omega⟩
    by_cases edgeCondition : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3
    · by_cases vertexCondition : ∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3
      · by_cases shadowCondition : ∀ S : Set {v : V // 3 < G.degree v}, S.Nonempty →
            ∃ v ∈ S, ({w | w ∈ S ∧ w ≠ v ∧ ∃ x : V,
              G.degree x = 3 ∧ G.Adj v.val x ∧ G.Adj w.val x} : Set _).ncard < 3
        · exact mixed V G minimum mixedDegrees edgeCondition vertexCondition noC4 shadowCondition
        · push Not at shadowCondition
          obtain ⟨S, hS, hfloor⟩ := shadowCondition
          exact shadow_close G vertexCondition S hS hfloor (fun W K _ _ => smallerOrder W K)
      · rw [not_forall] at vertexCondition
        obtain ⟨a, bad⟩ := vertexCondition
        let S : Set V := {v | v ≠ a}
        let H := G.induce S
        have positive : 0 < G.degree a := Nat.lt_of_lt_of_le (by decide)
          (minimum.trans (G.minDegree_le_degree a))
        obtain ⟨neighbor, hneighbor⟩ := (G.degree_pos_iff_exists_adj a).mp positive
        have : Nonempty S := ⟨⟨neighbor, hneighbor.ne.symm⟩⟩
        have minimumH : 3 ≤ H.minDegree := by
          apply H.le_minDegree_of_forall_le_degree
          intro x
          have lower := minimum.trans (G.minDegree_le_degree x.val)
          by_cases hx : G.Adj x.val a
          · have higher : 3 < G.degree x.val := by
              have ne : G.degree x.val ≠ 3 := fun eq => bad ⟨x.val, hx.symm, eq⟩
              omega
            have erased : (H.neighborFinset x).map (.subtype (· ∈ S)) =
                (G.neighborFinset x.val).erase a := by
              rw [SimpleGraph.map_neighborFinset_induce]
              ext y
              simp [S, and_comm]
            have cards := congrArg Finset.card erased
            rw [Finset.card_map, card_neighborFinset_eq_degree,
              Finset.card_erase_of_mem ((G.mem_neighborFinset x.val a).mpr hx),
              card_neighborFinset_eq_degree] at cards
            omega
          · have unchanged : H.degree x = G.degree x.val :=
              SimpleGraph.degree_induce_of_neighborSet_subset
                (fun y hy eq => hx (eq ▸ hy))
            omega
        have hv : Fintype.card S < Fintype.card V :=
          Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
            (b := a) (fun ⟨x, eq⟩ => x.property eq)
        obtain ⟨k, v, c, hk, hc, hl⟩ := smallerOrder S H hv minimumH
        let lift : H →g G := ⟨Subtype.val, fun h => h⟩
        exact ⟨k, v.val, c.map lift, hk, hc.map Subtype.val_injective, by simpa using hl⟩
    · push Not at edgeCondition
      obtain ⟨a, b, hadj, ha, hb⟩ := edgeCondition
      have hda := minimum.trans (G.minDegree_le_degree a)
      have hdb := minimum.trans (G.minDegree_le_degree b)
      let H := G.deleteEdges {s(a, b)}
      have minimumH : 3 ≤ H.minDegree :=
        H.le_minDegree_of_forall_le_degree 3
          (OMA.R_Erdos64_erdos_64_R1.delete_edge_degree G a b minimum (by omega) (by omega))
      have reduced : H.edgeFinset = G.edgeFinset.erase s(a, b) := by
        ext e
        simp [H, edgeSet_deleteEdges, and_comm]
      have edgeOf : s(a, b) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
      have strict : H.edgeFinset.card < G.edgeFinset.card := by
        rw [reduced]
        exact Finset.card_erase_lt_of_mem edgeOf
      have smaller : Fintype.card V ^ 3 + H.edgeFinset.card < n := by omega
      obtain ⟨k, v, c, hk, hc, hl⟩ := ih _ smaller V H rfl minimumH
      let leG : H ≤ G := G.deleteEdges_le _
      exact ⟨k, v, c.mapLe leG, hk, hc.mapLe leG, by simpa using hl⟩


theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1.H2 := by
  intro cubic mixed V G _ _ minimum _ _ _
  classical
  exact solve cubic mixed _ V G rfl minimum

end OMA.R_Erdos64_erdos_64_R1_H2_R3
