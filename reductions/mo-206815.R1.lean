import OMAStatements.S_mo_206815

/-!
# Prime Shuffle via a bounded search over exponent positions

Source: https://mathoverflow.net/questions/206815 (Marzio De Biasi)
Credit: @mk1over137-source

This is a conditional reduction of the accepted deterministic machine question.
The main open difficulty remains H1. No polynomial running time is inferred
from the candidate count, which can be superpolynomial.

For a threshold of width r, a winning product has total exponent at most r.
Each exponent pays for both of its labels, even for repeated indices. Thus
the m distinct exponent positions satisfy m² + 3m ≤ 2r. Once those labels are
fixed, the free positions can be completed by sorting. Exchange arguments
give existence and uniqueness with a canonical tie break. This leaves at most
r^m assignments, with at most N² + 1 bits per admissible product for input
length N. The remaining optimization uses only the precision, not the actual
threshold. A signed comparison recovers the original strict inequality.
-/

namespace OMA.R_mo_206815_R1

open OMA.S_mo_206815 Finset

private theorem word_length (x : ℕ) : (number x).length = x.size + 1 := by
  simp [number, Nat.size_eq_bits_len]

private theorem blocks_lower {α : Type} (l : List α) (f : α → List (Fin 5))
    (h : ∀ x, 1 ≤ (f x).length) :
    l.length ≤ (l.flatMap f).length ∧ ∀ x ∈ l, (f x).length ≤ (l.flatMap f).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    refine ⟨by have := h x; omega, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · omega
    · exact (ih.2 y hy).trans (Nat.le_add_left _ _)

/-- Every individual label, the list lengths and the binary threshold
are controlled by the length of the accepted encoding. -/
theorem encode_lower (s : Input) :
    s.n ≤ (encode s).length ∧ s.triples.length ≤ (encode s).length ∧
    (∀ i, s.primes i ≤ 2 ^ (encode s).length) ∧
    Nat.log 2 s.bound.natAbs + 1 ≤ (encode s).length := by
  obtain ⟨hl, hm⟩ := blocks_lower (List.ofFn s.primes) number (by
    intro x
    rw [word_length]
    omega)
  rw [List.length_ofFn] at hl
  have ht := (blocks_lower s.triples (fun (i,j,k) =>
    number (s.primes i) ++ number (s.primes j) ++ number (s.primes k)) (by
      rintro ⟨i,j,k⟩
      simp only [List.length_append, word_length]
      omega)).1
  have hb : Nat.log 2 s.bound.natAbs ≤ s.bound.natAbs.size := by
    by_cases h : s.bound.natAbs = 0
    · simp [h]
    · exact (Nat.log_lt_of_lt_pow h (Nat.lt_size_self _)).le
  unfold encode
  simp only [List.length_append, List.length_cons, List.length_nil] at ht ⊢
  rw [word_length]
  refine ⟨by omega, by omega, ?_, by omega⟩
  intro i
  have h := hm _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  rw [word_length] at h
  exact (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (by omega))

/-- Distinct integer labels at least two have total at least 2+3+...+(m+1). -/
private theorem support_sum_lower (S : Finset ℕ) (h : ∀ x ∈ S, 2 ≤ x) :
    S.card ^ 2 + 3 * S.card ≤ 2 * ∑ x ∈ S, x := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S ha ih =>
    have hl (x) (hx : x ∈ S) := h x (mem_insert_of_mem hx)
    have hsub : S ⊆ Ico 2 a := fun x hx => mem_Ico.mpr ⟨hl x hx, ha x hx⟩
    have hcard := card_le_card hsub
    rw [Nat.card_Ico] at hcard
    have hmin := h a (mem_insert_self a S)
    have hbound : S.card + 2 ≤ a := by omega
    have hnot : a ∉ S := fun hx => lt_irrefl _ (ha a hx)
    rw [card_insert_of_notMem hnot, sum_insert hnot]
    nlinarith [ih hl]

/-- An exponent pays for its two slots, even if they coincide. Repetitions
between triples only decrease the sum over the union. -/
private theorem support_sum_upper {V : Type} [DecidableEq V]
    (T : Finset (V × V × V)) (q : V → ℕ) (hq : ∀ i, 2 ≤ q i) :
    ∑ i ∈ T.biUnion (fun e => {e.2.1, e.2.2}), q i ≤
      ∑ e ∈ T, q e.2.1 * q e.2.2 := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert e T he ih =>
    rw [biUnion_insert, sum_insert he]
    have hpair : ∑ i ∈ ({e.2.1, e.2.2} : Finset V), q i ≤ q e.2.1 + q e.2.2 := by
      by_cases h : e.2.1 = e.2.2
      · simp [h]
      · exact (sum_pair h).le
    have hmul : q e.2.1 + q e.2.2 ≤ q e.2.1 * q e.2.2 := by
      nlinarith [hq e.2.1, hq e.2.2]
    refine le_trans ?_ (Nat.add_le_add (hpair.trans hmul) ih)
    rw [← sum_union_inter]
    exact Nat.le_add_right _ _

/-- Every winning permutation assigns small labels to the exponent positions.
Their number is bounded by the square root of twice the threshold bit length. -/
theorem exponent_budget (s : Input) (π : Equiv.Perm (Fin s.n))
    (h : ((s.triples.map (fun (i,j,k) =>
      (s.primes (π i)) ^ (s.primes (π j) * s.primes (π k)))).prod : ℕ) < s.bound) :
    let A := s.triples.toFinset.biUnion (fun e => {e.2.1, e.2.2})
    (∑ e ∈ s.triples.toFinset, s.primes (π e.2.1) * s.primes (π e.2.2)) ≤
      Nat.log 2 s.bound.natAbs + 1 ∧
      A.card ^ 2 + 3 * A.card ≤ 2 * (Nat.log 2 s.bound.natAbs + 1) ∧
      ∀ i ∈ A, s.primes (π i) ≤ Nat.log 2 s.bound.natAbs + 1 := by
  intro A
  let q (i : Fin s.n) := s.primes (π i)
  have hq (i) : 2 ≤ q i := (s.prime _).two_le
  have hqinj : Function.Injective q := s.distinct.comp π.injective
  let E (e : Fin s.n × Fin s.n × Fin s.n) := q e.2.1 * q e.2.2
  have hbound : (∏ e ∈ s.triples.toFinset, q e.1 ^ E e) < s.bound.natAbs := by
    rw [List.prod_toFinset _ s.nodup, ← Int.ofNat_lt, Int.natAbs_of_nonneg (by omega)]
    exact h
  have hexp : ∑ e ∈ s.triples.toFinset, E e ≤ Nat.log 2 s.bound.natAbs := by
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    rw [← prod_pow_eq_pow_sum]
    exact (prod_le_prod' fun e _ => Nat.pow_le_pow_left (hq e.1) (E e)).trans hbound.le
  have hsum : ∑ i ∈ A, q i ≤ Nat.log 2 s.bound.natAbs :=
    (support_sum_upper _ q hq).trans hexp
  refine ⟨hexp.trans (Nat.le_succ _), ?_⟩
  constructor
  · have hsmall := support_sum_lower (A.image q) (by
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact hq i)
    rw [card_image_of_injective A hqinj, sum_image hqinj.injOn] at hsmall
    omega
  · intro i hi
    exact (single_le_sum (f := q) (fun _ _ => Nat.zero_le _) hi).trans
      (hsum.trans (Nat.le_succ _))

/-- Regroup the factors by their base position. -/
private theorem group_prime_factors {n : ℕ} (E : List (Fin n × Fin n × Fin n))
    (hE : E.Nodup) (p : Fin n → ℕ) :
    (E.map (fun (i,j,k) => (p i) ^ (p j * p k))).prod =
    ∏ i, p i ^ (E.map (fun e => if e.1 = i then p e.2.1 * p e.2.2 else 0)).sum := by
  simp_rw [← List.prod_toFinset _ hE, ← List.sum_toFinset _ hE, ← prod_pow_eq_pow_sum]
  rw [prod_comm]
  refine prod_congr rfl ?_
  intro e _
  rw [prod_eq_single e.1]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

private theorem pair_prod_split {n : ℕ} (f : Fin n → ℕ) {a b : Fin n} (hab : a ≠ b) :
    (∏ i, f i) = f a * f b * ∏ i ∈ (univ.erase a).erase b, f i := by
  rw [← mul_prod_erase univ f (mem_univ a),
    ← mul_prod_erase (univ.erase a) f (mem_erase.mpr ⟨Ne.symm hab, mem_univ b⟩), mul_assoc]

private theorem pair_sum_split {n : ℕ} (f : Fin n → ℕ) {a b : Fin n} (hab : a ≠ b) :
    (∑ i, f i) = f a + f b + ∑ i ∈ (univ.erase a).erase b, f i := by
  rw [← add_sum_erase univ f (mem_univ a),
    ← add_sum_erase (univ.erase a) f (mem_erase.mpr ⟨Ne.symm hab, mem_univ b⟩), add_assoc]

private theorem crossed_powers {x y A B : ℕ} (hx : 0 < x) (hxy : x < y) (hAB : B < A) :
    x^A * y^B < y^A * x^B := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hAB.le
  have hy : 0 < y := hx.trans hxy
  have hl : x^d < y^d := Nat.pow_lt_pow_left hxy (by omega)
  calc
    x^A * y^B = x^d * (x^B * y^B) := by rw [hd, pow_add]; ring
    _ < y^d * (x^B * y^B) := Nat.mul_lt_mul_of_pos_right hl (by positivity)
    _ = y^A * x^B := by rw [hd, pow_add]; ring

/-- Assign labels among free positions by decreasing weight, breaking ties
by increasing index. Keep the remaining positions fixed. -/
private theorem weighted_completion {n : ℕ} (p W : Fin n → ℕ) (hp : ∀ i, 0 < p i)
    (hinj : Function.Injective p) (free : Fin n → Prop) (π₀ : Equiv.Perm (Fin n)) :
    ∃ π : Equiv.Perm (Fin n), (∀ i, ¬free i → π i = π₀ i) ∧
      (∏ i, p (π i) ^ W i) ≤ (∏ i, p (π₀ i) ^ W i) ∧
      ∀ a b, free a → free b → (W b < W a ∨ (W a = W b ∧ a < b)) →
        p (π a) < p (π b) := by
  classical
  let admissible := univ.filter (fun π : Equiv.Perm (Fin n) => ∀ i, ¬free i → π i = π₀ i)
  let objective (π : Equiv.Perm (Fin n)) := ∏ i, p (π i) ^ W i
  let score (π : Equiv.Perm (Fin n)) := ∑ i, i.val * p (π i)
  have h₀ : π₀ ∈ admissible := by simp [admissible]
  obtain ⟨ρ, hρ, hmin⟩ := exists_min_image admissible objective ⟨π₀, h₀⟩
  let best := admissible.filter (fun π => objective π = objective ρ)
  obtain ⟨π, hπ, hmax⟩ := exists_max_image best score ⟨ρ, mem_filter.mpr ⟨hρ, rfl⟩⟩
  obtain ⟨hπ', hm⟩ := mem_filter.mp hπ
  have hfix := (mem_filter.mp hπ').2
  refine ⟨π, hfix, hm.trans_le (hmin _ h₀), ?_⟩
  intro a b ha hb hW
  have hab : a ≠ b := by
    rintro rfl
    simp at hW
  by_contra! hge
  have hlt : p (π b) < p (π a) :=
    lt_of_le_of_ne hge (fun he => hab (π.injective (hinj he.symm)))
  let σ := π * Equiv.swap a b
  have ha' : σ a = π b := by simp [σ]
  have hb' : σ b = π a := by simp [σ]
  have hf (i : Fin n) (hia : i ≠ a) (hib : i ≠ b) : σ i = π i :=
    congrArg π (Equiv.swap_apply_of_ne_of_ne hia hib)
  have hσ : σ ∈ admissible := by
    refine mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩
    exact (hf i (fun h => hi (h.symm ▸ ha)) (fun h => hi (h.symm ▸ hb))).trans (hfix i hi)
  have hprod : objective σ =
      p (π b) ^ W a * p (π a) ^ W b *
        ∏ i ∈ (univ.erase a).erase b, p (π i) ^ W i := by
    unfold objective
    rw [pair_prod_split _ hab, ha', hb']
    congr 1
    refine prod_congr rfl ?_
    intro i hi
    rw [hf i (mem_erase.mp (mem_erase.mp hi).2).1 (mem_erase.mp hi).1]
  rcases hW with hW | ⟨he, hab'⟩
  · have hsmaller : objective σ < objective π := by
      rw [hprod]
      unfold objective
      rw [pair_prod_split _ hab]
      exact Nat.mul_lt_mul_of_pos_right (crossed_powers (hp _) hlt hW)
        (prod_pos (fun i _ => Nat.pow_pos (hp _)))
    exact hsmaller.not_ge (hm.trans_le (hmin σ hσ))
  · have hsame : objective σ = objective π := by
      rw [hprod]
      unfold objective
      rw [pair_prod_split _ hab, he, mul_comm (p (π b) ^ W b)]
    have hlarger : score π < score σ := by
      unfold score
      rw [pair_sum_split (fun i => i.val * p (π i)) hab,
        pair_sum_split (fun i => i.val * p (σ i)) hab, ha', hb']
      have hsum : (∑ i ∈ (univ.erase a).erase b, i.val * p (σ i)) =
          ∑ i ∈ (univ.erase a).erase b, i.val * p (π i) := by
        refine sum_congr rfl ?_
        intro i hi
        rw [hf i (mem_erase.mp (mem_erase.mp hi).2).1 (mem_erase.mp hi).1]
      rw [hsum]
      apply Nat.add_lt_add_right
      have hval : a.val < b.val := hab'
      nlinarith
    exact hlarger.not_ge (hmax σ (mem_filter.mpr ⟨hσ, hsame.trans hm⟩))

/-- Complete any successful assignment while keeping every exponent
position fixed. On the remaining positions the descending aggregate
exponents, with ties broken by index, determine the order of the labels. -/
theorem sorted_completion_fixed (s : Input) (π₀ : Equiv.Perm (Fin s.n))
    (h : ((s.triples.map (fun (i,j,k) => (s.primes (π₀ i)) ^
      (s.primes (π₀ j) * s.primes (π₀ k)))).prod : ℕ) < s.bound) :
    ∃ π : Equiv.Perm (Fin s.n),
      (∀ e ∈ s.triples, π e.2.1 = π₀ e.2.1 ∧ π e.2.2 = π₀ e.2.2) ∧
      ((s.triples.map (fun (i,j,k) => (s.primes (π i)) ^
        (s.primes (π j) * s.primes (π k)))).prod : ℕ) < s.bound ∧
      ∀ a b : Fin s.n,
        (∀ e ∈ s.triples, a ≠ e.2.1 ∧ a ≠ e.2.2) →
        (∀ e ∈ s.triples, b ≠ e.2.1 ∧ b ≠ e.2.2) →
        let W (i : Fin s.n) := (s.triples.map (fun e =>
          if e.1 = i then s.primes (π e.2.1) * s.primes (π e.2.2) else 0)).sum
        (W b < W a ∨ (W a = W b ∧ a < b)) → s.primes (π a) < s.primes (π b) := by
  let free (i : Fin s.n) := ∀ e ∈ s.triples, i ≠ e.2.1 ∧ i ≠ e.2.2
  let wt (ρ : Equiv.Perm (Fin s.n)) (i : Fin s.n) := (s.triples.map (fun e =>
    if e.1 = i then s.primes (ρ e.2.1) * s.primes (ρ e.2.2) else 0)).sum
  obtain ⟨π, hfix, hle, horder⟩ := weighted_completion s.primes (wt π₀)
    (fun i => (s.prime i).pos) s.distinct free π₀
  have hsame (e) (he : e ∈ s.triples) :
      π e.2.1 = π₀ e.2.1 ∧ π e.2.2 = π₀ e.2.2 :=
    ⟨hfix _ (fun hf => (hf e he).1 rfl), hfix _ (fun hf => (hf e he).2 rfl)⟩
  have hw : wt π = wt π₀ := by
    funext i
    unfold wt
    congr 1
    refine List.map_congr_left ?_
    intro e he
    rw [(hsame e he).1, (hsame e he).2]
  have hprod (ρ : Equiv.Perm (Fin s.n)) :
      (s.triples.map (fun (i,j,k) => (s.primes (ρ i)) ^
        (s.primes (ρ j) * s.primes (ρ k)))).prod =
      ∏ i, s.primes (ρ i) ^ wt ρ i :=
    group_prime_factors s.triples s.nodup (fun i => s.primes (ρ i))
  refine ⟨π, hsame, ?_, ?_⟩
  · rw [hprod] at h
    rw [hprod, hw]
    exact lt_of_le_of_lt (Int.ofNat_le.mpr hle) h
  · intro a b ha hb
    change (wt π b < wt π a ∨ (wt π a = wt π b ∧ a < b)) → _
    rw [hw]
    exact horder a b ha hb

/-- Two reorderings of the same distinct labels are equal when they agree
outside the free positions and impose the same strict order on free positions. -/
private theorem same_free_order {n : ℕ} (p : Fin n → ℕ) (hp : Function.Injective p)
    (π ρ : Equiv.Perm (Fin n)) (free : Fin n → Prop)
    (hfree : ∀ i, π i ≠ ρ i → free i)
    (hord : ∀ a b, free a → free b → p (π a) < p (π b) → p (ρ a) < p (ρ b)) :
    π = ρ := by
  classical
  apply Equiv.ext
  intro i
  by_contra hi
  let D := univ.filter (fun i => π i ≠ ρ i)
  obtain ⟨a, ha, hmin⟩ := exists_min_image D (fun j => p (π j))
    ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  have ha' := (mem_filter.mp ha).2
  have h₁ : p (π a) < p (ρ a) := by
    have hne : π (π.symm (ρ a)) ≠ ρ (π.symm (ρ a)) := by
      rw [π.apply_symm_apply]
      intro he
      have h := ρ.injective he
      exact ha' ((congrArg π h).trans (π.apply_symm_apply _))
    have hle := hmin _ (mem_filter.mpr ⟨mem_univ _, hne⟩)
    simp only [Equiv.apply_symm_apply] at hle
    exact lt_of_le_of_ne hle (fun h => ha' (hp h))
  let b := ρ.symm (π a)
  have he : ρ b = π a := ρ.apply_symm_apply _
  have hab : a ≠ b := fun h => ha' (he.symm.trans (congrArg ρ h.symm))
  have hb : π b ≠ ρ b := fun h => hab (π.injective (he.symm.trans h.symm))
  have h₂ : p (π a) < p (π b) := lt_of_le_of_ne
    (hmin _ (mem_filter.mpr ⟨mem_univ _, hb⟩)) (fun h => hab (π.injective (hp h)))
  have h₃ := hord a b (hfree a ha') (hfree b hb) h₂
  rw [he] at h₃
  exact h₁.not_ge h₃.le

/-- Agreement on the exponent coordinates fixes the sorted completion uniquely. -/
theorem sorted_completion_unique (s : Input) (π ρ : Equiv.Perm (Fin s.n))
    (hfix : ∀ i ∈ s.triples.toFinset.biUnion (fun e => {e.2.1, e.2.2}), π i = ρ i)
    (hπ : ∀ a b : Fin s.n,
        (∀ e ∈ s.triples, a ≠ e.2.1 ∧ a ≠ e.2.2) →
        (∀ e ∈ s.triples, b ≠ e.2.1 ∧ b ≠ e.2.2) →
        let W (i : Fin s.n) := (s.triples.map (fun e =>
          if e.1 = i then s.primes (π e.2.1) * s.primes (π e.2.2) else 0)).sum
        (W b < W a ∨ (W a = W b ∧ a < b)) → s.primes (π a) < s.primes (π b))
    (hρ : ∀ a b : Fin s.n,
        (∀ e ∈ s.triples, a ≠ e.2.1 ∧ a ≠ e.2.2) →
        (∀ e ∈ s.triples, b ≠ e.2.1 ∧ b ≠ e.2.2) →
        let W (i : Fin s.n) := (s.triples.map (fun e =>
          if e.1 = i then s.primes (ρ e.2.1) * s.primes (ρ e.2.2) else 0)).sum
        (W b < W a ∨ (W a = W b ∧ a < b)) → s.primes (ρ a) < s.primes (ρ b)) :
    π = ρ := by
  have hpos (e) (he : e ∈ s.triples) : π e.2.1 = ρ e.2.1 ∧ π e.2.2 = ρ e.2.2 :=
    ⟨hfix _ (mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr he, by simp⟩),
      hfix _ (mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr he, by simp⟩)⟩
  let wt (σ : Equiv.Perm (Fin s.n)) (i : Fin s.n) := (s.triples.map (fun e =>
    if e.1 = i then s.primes (σ e.2.1) * s.primes (σ e.2.2) else 0)).sum
  have hw : wt π = wt ρ := by
    funext i
    unfold wt
    congr 1
    refine List.map_congr_left ?_
    intro e he
    rw [(hpos e he).1, (hpos e he).2]
  apply same_free_order s.primes s.distinct π ρ (fun i =>
    ∀ e ∈ s.triples, i ≠ e.2.1 ∧ i ≠ e.2.2)
  · intro i hne e he
    exact ⟨fun h => hne (h.symm ▸ (hpos e he).1), fun h => hne (h.symm ▸ (hpos e he).2)⟩
  · intro a b ha hb hlt
    have hab : a ≠ b := fun h => hlt.ne (by rw [h])
    apply hρ a b ha hb
    change wt ρ b < wt ρ a ∨ (wt ρ a = wt ρ b ∧ a < b)
    rw [← hw]
    by_contra h
    apply hlt.not_ge
    apply le_of_lt
    apply hπ b a hb ha
    change wt π a < wt π b ∨ (wt π b = wt π a ∧ b < a)
    rcases lt_or_eq_of_le (le_of_not_gt (not_or.mp h).1) with hl | he
    · exact .inl hl
    · exact .inr ⟨he.symm, lt_of_le_of_ne
        (le_of_not_gt (fun hl => h (.inr ⟨he, hl⟩))) hab.symm⟩

/-- At most r^m sorted candidates survive on m exponent positions. This is an
upper bound on the search space, not a polynomial bound on the running time. -/
theorem candidate_count (s : Input) (r : ℕ) (T : Finset (Equiv.Perm (Fin s.n)))
    (hsmall : ∀ π ∈ T, ∀ i ∈ s.triples.toFinset.biUnion (fun e => {e.2.1, e.2.2}),
      s.primes (π i) ≤ r)
    (horder : ∀ π ∈ T, ∀ a b : Fin s.n,
        (∀ e ∈ s.triples, a ≠ e.2.1 ∧ a ≠ e.2.2) →
        (∀ e ∈ s.triples, b ≠ e.2.1 ∧ b ≠ e.2.2) →
        let W (i : Fin s.n) := (s.triples.map (fun e =>
          if e.1 = i then s.primes (π e.2.1) * s.primes (π e.2.2) else 0)).sum
        (W b < W a ∨ (W a = W b ∧ a < b)) → s.primes (π a) < s.primes (π b)) :
    T.card ≤ r ^ (s.triples.toFinset.biUnion (fun e => {e.2.1, e.2.2})).card := by
  let A := s.triples.toFinset.biUnion (fun e => {e.2.1, e.2.2})
  let key (π : ↥T) (i : ↥A) : Fin r :=
    ⟨s.primes (π.val i.val) - 1, by
      have := hsmall π.val π.property i.val i.property
      have := (s.prime (π.val i.val)).two_le
      omega⟩
  have hkey : Function.Injective key := by
    intro π ρ heq
    apply Subtype.ext
    refine sorted_completion_unique s π.val ρ.val ?_ (horder _ π.property) (horder _ ρ.property)
    intro i hi
    have h := congrArg Fin.val (congrFun heq (⟨i,hi⟩ : ↥A))
    change s.primes (π.val i) - 1 = s.primes (ρ.val i) - 1 at h
    apply s.distinct
    have := (s.prime (π.val i)).two_le
    have := (s.prime (ρ.val i)).two_le
    omega
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, A] using Fintype.card_le_of_injective key hkey

/-- At fixed total exponent budget, even the full product fits in N² + 1 bits. -/
theorem restricted_cost_bound (s : Input) (π : Equiv.Perm (Fin s.n))
    (h : (∑ e ∈ s.triples.toFinset, s.primes (π e.2.1) * s.primes (π e.2.2)) ≤
      Nat.log 2 s.bound.natAbs + 1) :
    (s.triples.map (fun (i,j,k) =>
      (s.primes (π i)) ^ (s.primes (π j) * s.primes (π k)))).prod ≤
      2 ^ ((encode s).length ^ 2) := by
  obtain ⟨_, _, hp, hr⟩ := encode_lower s
  rw [← List.prod_toFinset _ s.nodup]
  calc
    _ ≤ ∏ e ∈ s.triples.toFinset, (2 ^ (encode s).length) ^
        (s.primes (π e.2.1) * s.primes (π e.2.2)) :=
      prod_le_prod' fun e _ => Nat.pow_le_pow_left (hp (π e.1)) _
    _ ≤ _ := by
      rw [prod_pow_eq_pow_sum, ← pow_mul, sq (encode s).length]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (h.trans hr))

/-- Optimize using only the list, triples and precision r. The last input field
is the positive power 2^r, so the optimizer cannot see the signed threshold.
Return the capped minimum, or the cap if there is no admissible assignment.
This is the unresolved combinatorial step. -/
def H1 : Prop :=
  ∃ best : Input → ℕ,
    (∀ s : Input,
      let r := Nat.log 2 s.bound.natAbs + 1
      let A := s.triples.toFinset.biUnion (fun e => {e.2.1, e.2.2})
      let ok (π : Equiv.Perm (Fin s.n)) :=
        let q := fun i => s.primes (π i)
        let W (i : Fin s.n) := (s.triples.map (fun e =>
          if e.1 = i then q e.2.1 * q e.2.2 else 0)).sum
        A.card ^ 2 + 3 * A.card ≤ 2 * r ∧
        (∀ i ∈ A, q i ≤ r) ∧
        (∑ e ∈ s.triples.toFinset, q e.2.1 * q e.2.2) ≤ r ∧
        ∀ a b : Fin s.n, a ∉ A → b ∉ A →
          (W b < W a ∨ (W a = W b ∧ a < b)) → q a < q b
      let cost (π : Equiv.Perm (Fin s.n)) :=
        (s.triples.map (fun (i,j,k) =>
          (s.primes (π i)) ^ (s.primes (π j) * s.primes (π k)))).prod
      best s ≤ 2^r ∧ (∀ π, ok π → best s ≤ cost π) ∧
        (best s = 2^r ∨ ∃ π, ok π ∧ cost π = best s)) ∧
    ∃ M : Turing.TM2ComputableInPolyTime
      (fun s => encode {s with bound := ↑(2 ^ (Nat.log 2 s.bound.natAbs + 1) : ℕ)})
      number best, ∀ k, Finite (M.tm.Γ k)

/-- Binary comparison of a natural number and a signed integer. -/
def H2 : Prop :=
  ∃ M : Turing.TM2ComputableInPolyTime
    (fun u : ℕ × ℤ => number u.1 ++ [if u.2 < 0 then 4 else 0] ++ number u.2.natAbs)
    (fun b : Bool => [b]) (fun u => decide ((u.1 : ℤ) < u.2)), ∀ k, Finite (M.tm.Γ k)

/-- Finite-alphabet composition with a saved suffix. Split at the last 3,
replace the signed integer by a positive binary power of the corresponding
width, run f, append the saved sign and magnitude, and run g. This closure
property concerns word encodings alone and involves no permutations. -/
def H3 : Prop :=
  ∀ (X : Type) (front : X → List (Fin 5)) (z : X → ℤ) (f : X → ℕ) (g : ℕ × ℤ → Bool),
    (∃ M : Turing.TM2ComputableInPolyTime
      (fun x => front x ++ [3] ++ [0] ++ number (2 ^ (Nat.log 2 (z x).natAbs + 1)))
      number f, ∀ k, Finite (M.tm.Γ k)) →
    (∃ M : Turing.TM2ComputableInPolyTime
      (fun u : ℕ × ℤ => number u.1 ++ [if u.2 < 0 then 4 else 0] ++ number u.2.natAbs)
      (fun b : Bool => [b]) g, ∀ k, Finite (M.tm.Γ k)) →
    ∃ M : Turing.TM2ComputableInPolyTime
      (fun x => front x ++ [3] ++ [if z x < 0 then 4 else 0] ++ number (z x).natAbs)
      (fun b : Bool => [b]) (fun x => g (f x, z x)), ∀ k, Finite (M.tm.Γ k)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_206815.main := by
  rintro ⟨best, hbest, hmachine⟩ hcompare hcompose
  let cmp (u : ℕ × ℤ) := decide ((u.1 : ℤ) < u.2)
  refine ⟨fun s => cmp (best s, s.bound), ?_, ?_⟩
  · intro s
    change decide ((best s : ℤ) < s.bound) = true ↔ Accepts s
    rw [decide_eq_true_eq]
    obtain ⟨_, hleast, hattain⟩ := hbest s
    constructor
    · intro hlt
      rcases hattain with hcap | ⟨π, _, heq⟩
      · have hpow := Nat.lt_pow_succ_log_self (by decide : 1 < 2) s.bound.natAbs
        have hle : s.bound ≤ ↑s.bound.natAbs := Int.le_natAbs
        omega
      · refine ⟨π, ?_⟩
        rw [← heq] at hlt
        exact hlt
    · rintro ⟨π₀, h₀⟩
      obtain ⟨π, _, hπ, hs⟩ := sorted_completion_fixed s π₀ h₀
      obtain ⟨he, hc, hp⟩ := exponent_budget s π hπ
      apply lt_of_le_of_lt _ hπ
      apply Int.ofNat_le.mpr
      apply hleast π
      refine ⟨hc, hp, he, ?_⟩
      intro a b ha hb
      apply hs a b
      · intro e hem
        exact ⟨fun h => ha (mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr hem, by simp [h]⟩),
          fun h => ha (mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr hem, by simp [h]⟩)⟩
      · intro e hem
        exact ⟨fun h => hb (mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr hem, by simp [h]⟩),
          fun h => hb (mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr hem, by simp [h]⟩)⟩
  · let pre (s : Input) := (List.ofFn s.primes).flatMap number ++ [3] ++
      s.triples.flatMap (fun (i,j,k) =>
        number (s.primes i) ++ number (s.primes j) ++ number (s.primes k))
    refine hcompose Input pre Input.bound best cmp ?_ hcompare
    have henc : (fun s : Input => encode {s with
          bound := ↑(2 ^ (Nat.log 2 s.bound.natAbs + 1) : ℕ)}) =
        fun s => pre s ++ [3] ++ [0] ++ number (2 ^ (Nat.log 2 s.bound.natAbs + 1)) := by
      funext s
      simp [encode, pre]
    rw [henc] at hmachine
    exact hmachine

end OMA.R_mo_206815_R1
