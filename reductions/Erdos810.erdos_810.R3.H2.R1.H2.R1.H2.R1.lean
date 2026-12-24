import OMAReductions.R_Erdos810_erdos_810_R3_H2_R1_H2_R1

/-
# Erdős 810 via counting after hereditary restrictions

Count distinct edge supports, ignoring the number of ways to color them.
H2 asks for an exponential lower bound relative to every family closed
under taking subsets. Each support only needs to lie in a union of n safe
matchings, in a host that may depend on the support.

H1 extracts one large support from a count by a finite generating function.
The converse projects a hereditary family onto a packed union. In particular
even restrictions excluding all large, nearly full alternating arrays are
available if they retain sufficiently many subsets. No such arrays are
assumed in this reduction.
-/

namespace OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1

open Finset SimpleGraph Filter

/-- An exponential family of subsets of at most N points has a large member. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (N L : ℕ) (A : Finset (Finset V)),
    Fintype.card V ≤ N → 0 < L → 2 ^ N ≤ A.card ^ L →
    ∃ S ∈ A, N ≤ 8 * L ^ 2 * S.card

/-- D is an arbitrary hereditary test. Its loss of counting measure
is charged exactly once, regardless of the number of excluded patterns. -/
def H2 : Prop :=
  ∃ L : ℕ, 0 < L ∧ ∀ᶠ n : ℕ in atTop,
    ∀ D : Finset (Finset (Sym2 (Fin n))),
      (∀ T ∈ D, ∀ S, S ⊆ T → S ∈ D) →
      ∃ A : Finset (Finset (Sym2 (Fin n))), A ⊆ D ∧
        2 ^ (n ^ 2) * D.card ^ L ≤
          (2 ^ Fintype.card (Sym2 (Fin n))) ^ L * A.card ^ L ∧
        ∀ S ∈ A, ∃ (G : SimpleGraph (Fin n)) (M : Fin n → Finset (Sym2 (Fin n))),
          S ⊆ univ.biUnion M ∧
          ∀ i, (↑(M i) : Set (Sym2 (Fin n))) ⊆ G.edgeSet ∧
            (∀ v x y, s(v,x) ∈ M i → s(v,y) ∈ M i → x = y) ∧
            (∀ a b c d, Erdos810.IsC4 G a b c d → s(a,b) ∈ M i → s(c,d) ∉ M i)


/-- Finite Bernoulli bound, with all denominators cleared. -/
lemma power_bound (L : ℕ) (hL : 0 < L) :
    (4 * L + 1) ^ (2 * L) ≤ 2 * (4 * L) ^ (2 * L) := by
  let b := 4 * L
  have h (j : ℕ) (hj : j ≤ 2 * L) :
      (b + 1) ^ j * (b - j) ≤ b ^ j * b := by
    induction j with
    | zero => simp
    | succ j ih =>
      have e : b - j = (b - (j + 1)) + 1 := by unfold b; omega
      have step : (b + 1) * (b - (j + 1)) ≤ (b - j) * b := by
        rw [e]
        nlinarith only [Nat.sub_le b (j + 1)]
      rw [pow_succ, pow_succ, mul_assoc]
      exact (Nat.mul_le_mul_left _ step).trans (by
        rw [← mul_assoc]
        exact (Nat.mul_le_mul_right b (ih (by omega))).trans_eq (by ring))
  have hx := h (2 * L) le_rfl
  rw [show b - 2 * L = 2 * L by unfold b; omega] at hx
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 * L by omega)
  exact hx.trans_eq (by unfold b; ring)

/-- Give each missing point weight b and use the full powerset as an upper bound. -/
lemma weighted_count {V : Type} [Fintype V] (A : Finset (Finset V))
    (b k : ℕ) (hb : 0 < b) (hk : ∀ S ∈ A, S.card ≤ k) :
    A.card * b ^ Fintype.card V ≤ (b + 1) ^ Fintype.card V * b ^ k := by
  classical
  let U : Finset V := univ
  have hsum : (∑ S ∈ U.powerset, b ^ (U \ S).card) = (b + 1) ^ Fintype.card V := by
    simpa only [prod_const, one_pow, one_mul, U, card_univ, add_comm (1 : ℕ) b] using
      (prod_add (fun _ : V => (1 : ℕ)) (fun _ => b) U).symm
  have sub : A ⊆ U.powerset := fun S _ => mem_powerset.mpr (subset_univ S)
  calc
    _ = ∑ _S ∈ A, b ^ Fintype.card V := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ S ∈ A, b ^ (U \ S).card * b ^ k := by
      refine sum_le_sum fun S hS => ?_
      rw [← pow_add, card_sdiff_of_subset (show S ⊆ U from subset_univ S)]
      apply Nat.pow_le_pow_right hb
      have := hk S hS
      unfold U
      rw [card_univ]
      omega
    _ ≤ (∑ S ∈ U.powerset, b ^ (U \ S).card) * b ^ k := by
      rw [← sum_mul]
      exact Nat.mul_le_mul_right _ (sum_le_sum_of_subset sub)
    _ = _ := by rw [hsum]
theorem extract : H1 := by
  intro V _ N L A hN hL hA
  have hn : A.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he, card_empty, zero_pow hL.ne'] at hA
    exact (Nat.not_lt_of_ge hA) (by positivity)
  obtain ⟨S, hs, hk⟩ := exists_max_image A card hn
  refine ⟨S, hs, ?_⟩
  let b := 4 * L
  let u := Fintype.card V
  let r := 2 * L
  have hb : 0 < b := by unfold b; positivity
  have hu : (b + 1) ^ r ≤ 2 * b ^ r := power_bound L hL
  have hf : ((b + 1) ^ u) ^ r ≤ 2 ^ N * (b ^ u) ^ r := by
    rw [← pow_mul (b+1) u r, ← pow_mul b u r, mul_comm u r, pow_mul (b+1) r u, pow_mul b r u]
    exact (Nat.pow_le_pow_left hu u).trans (by
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hN))
  have htwo : 2 ^ N * 2 ^ N ≤ A.card ^ r := by
    unfold r
    rw [mul_comm 2, pow_mul, sq]
    exact Nat.mul_le_mul hA hA
  have map : 2 ^ N ≤ (b ^ S.card) ^ r := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 ^ N * (b ^ u) ^ r by positivity)
    calc
      _ = 2 ^ N * 2 ^ N * (b ^ u) ^ r := by ring
      _ ≤ A.card ^ r * (b ^ u) ^ r := Nat.mul_le_mul_right _ htwo
      _ ≤ ((b + 1) ^ u) ^ r * (b ^ S.card) ^ r := by
        rw [← mul_pow, ← mul_pow]
        exact Nat.pow_le_pow_left (weighted_count A b S.card hb hk) _
      _ ≤ _ := Nat.mul_le_mul_right _ hf
  apply (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp
  have hl : b ≤ 2 ^ b := Nat.le_of_lt Nat.lt_two_pow_self
  exact map.trans ((Nat.pow_le_pow_left (Nat.pow_le_pow_left hl S.card) r).trans_eq (by
    rw [← pow_mul, ← pow_mul]
    congr 1
    unfold b r
    ring))

/-- Project a test family onto T. The missing coordinates
account for at most one factor of two each. -/
theorem project {V : Type} [Fintype V] [DecidableEq V] (D : Finset (Finset V))
    (T : Finset V) :
    2 ^ T.card * D.card ≤ 2 ^ Fintype.card V * (D.image (fun X => X ∩ T)).card := by
  let A := D.image (fun X => X ∩ T)
  let U := (univ : Finset V) \ T
  have hc : D.card ≤ (A ×ˢ U.powerset).card := by
    apply card_le_card_of_injOn (fun X => (X ∩ T, X \ T))
    · intro X hx
      apply mem_product.mpr
      refine ⟨mem_image.mpr ⟨X, hx, rfl⟩, mem_powerset.mpr ?_⟩
      intro y hy
      exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hy).2⟩
    · intro X _ Y _ h
      have hi : X ∩ T = Y ∩ T := congrArg Prod.fst h
      have hs : X \ T = Y \ T := congrArg Prod.snd h
      ext v
      by_cases ht : v ∈ T
      · simpa [ht] using (show v ∈ X ∩ T ↔ v ∈ Y ∩ T by rw [hi])
      · simpa [ht] using (show v ∈ X \ T ↔ v ∈ Y \ T by rw [hs])
  rw [card_product, card_powerset] at hc
  have hsum : T.card + U.card = Fintype.card V := by
    unfold U
    rw [card_sdiff_of_subset (subset_univ T), card_univ, Nat.add_sub_of_le (card_le_univ _)]
  exact (Nat.mul_le_mul_left (2 ^ T.card) hc).trans_eq (by
    rw [← hsum, pow_add]
    change 2 ^ T.card * (A.card * 2 ^ U.card) = 2 ^ T.card * 2 ^ U.card * A.card
    ring)


/-- With the unrestricted test, extract a single support. Removing any
small set of edges leaves a large member of the covering family. -/
theorem main : H1 → H2 → OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1.H2 := by
  classical
  rintro large ⟨L, hL, ev⟩
  apply OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1.necessary
  let K := 8 * L ^ 2
  refine ⟨2 * K, by unfold K; positivity, ?_⟩
  filter_upwards [ev, eventually_gt_atTop 0] with n hn hn0
  obtain ⟨A, _, hc, hw⟩ := hn (univ : Finset (Sym2 (Fin n))).powerset
    (fun _ _ S _ => mem_powerset.mpr (subset_univ S))
  rw [card_powerset, card_univ, mul_comm _ (A.card ^ L)] at hc
  have he : 2 ^ (n ^ 2) ≤ A.card ^ L := Nat.le_of_mul_le_mul_right hc (by positivity)
  have hu : Fintype.card (Sym2 (Fin n)) ≤ n ^ 2 := by
    rw [Sym2.card, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel]
    have : n ≤ n ^ 2 := by nlinarith
    rw [add_mul, one_mul, ← sq]
    omega
  obtain ⟨S, hs, hsize⟩ := large _ _ L A hu hL he
  obtain ⟨G, M, sub, good⟩ := hw S hs
  refine ⟨G, ?_⟩
  intro U hU
  let B := fun i => M i \ U
  have cover : S \ U ⊆ univ.biUnion B := by
    intro e h
    obtain ⟨i, hi, hmem⟩ := mem_biUnion.mp (sub (mem_sdiff.mp h).1)
    exact mem_biUnion.mpr ⟨i, hi, mem_sdiff.mpr ⟨hmem, (mem_sdiff.mp h).2⟩⟩
  have hcard : S.card ≤ (∑ i, (B i).card) + U.card :=
    card_le_card_sdiff_add_card.trans
      (Nat.add_le_add_right ((card_le_card cover).trans card_biUnion_le) _)
  have hsize' : n ^ 2 ≤ 2 * K * ∑ i, (B i).card := by
    have h := hsize.trans (Nat.mul_le_mul_left K hcard)
    rw [mul_add] at h
    rw [mul_assoc] at hU ⊢
    omega
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn0⟩, mem_univ _⟩
  have pick : ∃ i ∈ (univ : Finset (Fin n)), n ≤ 2 * K * (B i).card := by
    apply Finset.exists_le_of_sum_le hne (f := fun _ => n) (g := fun i => 2 * K * (B i).card)
    rw [← Finset.mul_sum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← sq]
    exact hsize'
  obtain ⟨i, _, hi⟩ := pick
  have keep : B i ⊆ M i := sdiff_subset
  refine ⟨B i, ⟨fun _ h => (good i).1 (keep h), ?_, ?_⟩, sdiff_disjoint, hi⟩
  · exact fun v x y hx hy => (good i).2.1 v x y (keep hx) (keep hy)
  · exact fun a b c d h hx hy => (good i).2.2 a b c d h (keep hx) (keep hy)

/-- The same packed union works simultaneously for every hereditary test,
and costs no additional factor in the exponent. -/
theorem necessary : OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1.H2 → H2 := by
  classical
  intro h
  obtain ⟨L, hL, ev⟩ := OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1.equivalence.mpr h
  refine ⟨L, hL, ?_⟩
  filter_upwards [ev] with n hn
  obtain ⟨G, hh⟩ := hn
  let P := fun S : Finset (Sym2 (Fin n)) =>
    (↑S : Set (Sym2 (Fin n))) ⊆ G.edgeSet ∧
    (∀ v x y : Fin n, s(v,x) ∈ S → s(v,y) ∈ S → x = y) ∧
    (∀ a b c d : Fin n, Erdos810.IsC4 G a b c d → s(a,b) ∈ S → s(c,d) ∉ S)
  have hp : P ∅ := ⟨by simp, by simp, by simp⟩
  obtain ⟨M, hm, hd⟩ := OMA.R_Erdos810_erdos_810_R3_H2_R1.packing _ n L P hp hh
  let T := univ.biUnion M
  change n ^ 2 ≤ L * T.card at hd
  intro D down
  let A := D.image (fun X => X ∩ T)
  refine ⟨A, ?_, ?_, ?_⟩
  · intro S hS
    obtain ⟨X, hx, rfl⟩ := mem_image.mp hS
    exact down X hx _ inter_subset_left
  · calc
      _ ≤ 2 ^ (L * T.card) * D.card ^ L :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hd)
      _ = (2 ^ T.card * D.card) ^ L := by rw [mul_comm L, pow_mul, mul_pow]
      _ ≤ (2 ^ Fintype.card (Sym2 (Fin n)) * A.card) ^ L :=
        Nat.pow_le_pow_left (project D T) _
      _ = _ := mul_pow _ _ _
  · intro S hS
    obtain ⟨X, _, rfl⟩ := mem_image.mp hS
    exact ⟨G, M, inter_subset_right, hm⟩

theorem equivalence : OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1.H2 ↔ H2 :=
  ⟨necessary, main extract⟩

end OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1
