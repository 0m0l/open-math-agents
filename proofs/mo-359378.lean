import OMAStatements.S_mo_359378
import Mathlib

namespace OMA.S_mo_359378
noncomputable section
open Finset Matrix
open scoped Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos165.erdos_165.variants.conjecture.R1.H1.lean#L4481-L4503 (via LTS Wiki)
private theorem tests_card (I V : Type) [Fintype I] [Fintype V] :
    (tests I V).card ≤ (Fintype.card V + 1)^Fintype.card I := by
  let m := Fintype.card I
  have hcov : tests I V ⊆
      (Finset.range (m+1)).biUnion (fun q => (univ : Finset V).powersetCard q) := by
    intro S hS
    exact mem_biUnion.mpr ⟨S.card, mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hS).2),
      mem_powersetCard.mpr ⟨subset_univ _, rfl⟩⟩
  apply (card_le_card hcov).trans
  apply card_biUnion_le.trans
  rw [add_pow]
  apply sum_le_sum
  intro q hq
  have hpos := Nat.choose_pos (Nat.lt_succ_iff.mp (mem_range.mp hq))
  rw [card_powersetCard, card_univ, one_pow, mul_one, Nat.cast_id]
  exact (Nat.choose_le_pow _ _).trans (Nat.le_mul_of_pos_right _ hpos)

private theorem sparse_span {I V : Type} [Fintype V] (A : Matrix I V ℝ)
    (y : I → ℝ) (S : Finset V) :
    y ∈ Submodule.span ℝ (A.col '' (S : Set V)) ↔
      ∃ x, A *ᵥ x = y ∧ support x ⊆ S := by
  have hs (x : V → ℝ) : A *ᵥ x = ∑ j, x j • A.col j := by
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [Submodule.mem_span_image_finset_iff_exists_fun' ℝ]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨fun i => if i ∈ S then c i else 0, ?_, ?_⟩
    · rw [hs, ← sum_subset (subset_univ S) (by
        intro i _ hi
        simp [hi])]
      exact sum_congr rfl (fun i hi => by simp [hi])
    · intro i hi
      by_contra h
      exact (mem_filter.mp hi).2 (if_neg h)
  · rintro ⟨x, hx, hsub⟩
    refine ⟨x, ?_⟩
    rw [← hx, hs]
    refine sum_subset (subset_univ S) ?_
    intro i _ hi
    have h : x i = 0 := by
      by_contra h
      exact hi (hsub (mem_filter.mpr ⟨mem_univ _, h⟩))
    rw [h, zero_smul]

-- Source: https://github.com/open-goat/pequalnp-proofs/blob/4db4bf951404b36631eab8311508cfb712268273/lean/PEqualNP/Outside/L_lib_908.lean#L83-L88 (via LTS Wiki)
private theorem sparse_restrict {I V : Type} [Fintype I] [Fintype V]
    {A : Matrix I V ℝ} {y : I → ℝ} {x : V → ℝ} (hx : A *ᵥ x = y) :
    ∃ S ∈ tests I V, passes A y S ∧ S ⊆ support x := by
  obtain ⟨T, hsub, _, hsp, hli⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty ℝ A.col)
      (Set.empty_subset (support x : Set V))
  have hspan : y ∈ Submodule.span ℝ (A.col '' T) := by
    apply (Submodule.span_le.mpr hsp)
    exact (sparse_span A y _).mpr ⟨x, hx, Finset.Subset.refl _⟩
  have hcard : T.toFinset.card ≤ Fintype.card I := by
    unfold LinearIndepOn at hli
    simpa only [Module.finrank_pi, Set.toFinset_card] using hli.fintype_card_le_finrank
  refine ⟨T.toFinset, mem_filter.mpr ⟨mem_univ _, hcard⟩, ?_, ?_⟩
  · unfold passes
    rw [Set.coe_toFinset]
    exact ⟨hli, hspan⟩
  · intro i hi
    exact hsub (Set.mem_toFinset.mp hi)

theorem upper {I V : Type} [Fintype I] [Fintype V] (A : Matrix I V ℝ) (y : I → ℝ) :
    (tests I V).card ≤ (Fintype.card V + 1)^Fintype.card I ∧
    (∀ s : ℕ, (∃ x, A *ᵥ x = y ∧ (support x).card ≤ s) ↔
      ∃ S ∈ tests I V, passes A y S ∧ S.card ≤ s) ∧
    (∀ s : ℕ, Best A y s → s ≤ Fintype.card I ∧
      ∀ x, A *ᵥ x = y → (support x).card = s → LinearIndepOn ℝ A.col (support x : Set V)) ∧
    (∀ x, A *ᵥ x = y → ∃ s, Best A y s) := by
  refine ⟨tests_card I V, ?_, ?_, ?_⟩
  · intro s
    constructor
    · rintro ⟨x, hx, hxs⟩
      obtain ⟨S, hS, hp, hsub⟩ := sparse_restrict hx
      exact ⟨S, hS, hp, (card_le_card hsub).trans hxs⟩
    · rintro ⟨S, _, hp, hSs⟩
      obtain ⟨x, hx, hsub⟩ := (sparse_span A y S).mp hp.2
      exact ⟨x, hx, (card_le_card hsub).trans hSs⟩
  · rintro s ⟨⟨x, hx, hxs⟩, hmin⟩
    have hopt (z : V → ℝ) (hz : A *ᵥ z = y) (hc : (support z).card = s) :
        support z ∈ tests I V ∧ passes A y (support z) := by
      obtain ⟨S, hS, hp, hsub⟩ := sparse_restrict hz
      obtain ⟨u, hu, huS⟩ := (sparse_span A y S).mp hp.2
      have he : S = support z := eq_of_subset_of_card_le hsub
        (hc.le.trans ((hmin u hu).trans (card_le_card huS)))
      exact he ▸ And.intro hS hp
    exact ⟨hxs.ge.trans (mem_filter.mp (hopt x hx hxs).1).2,
      fun z hz hc => (hopt z hz hc).2.1⟩
  · intro x hx
    have h : ∃ n : ℕ, ∃ z, A *ᵥ z = y ∧ (support z).card = n :=
      ⟨_, x, hx, rfl⟩
    exact ⟨_, Nat.find_spec h, fun z hz => Nat.find_min' h ⟨z, hz, rfl⟩⟩

namespace Adversary
variable {k n : ℕ}

/-- First k columns are distinct. The remaining n are identical. -/
def hard (k n : ℕ) : Matrix (Option (Fin k)) (Fin k ⊕ Fin n) ℝ :=
  Matrix.of fun r c => match r,c with
  | none, .inl _ => 1
  | none, .inr _ => 3
  | some i, .inl j => 2 - (if i = j then 1 else 0)
  | some _, .inr _ => 2

theorem bounded (r : Option (Fin k)) (c : Fin k ⊕ Fin n) :
    1 ≤ hard k n r c ∧ hard k n r c ≤ 3 := by
  cases r <;> cases c <;> norm_num [hard]
  split <;> norm_num

theorem equations (x : Fin k ⊕ Fin n → ℝ) :
    hard k n *ᵥ x = (fun _ => 4) ↔
      (∑ i, x (.inl i)) + 3 * (∑ j, x (.inr j)) = 4 ∧
      ∀ i : Fin k, 2 * (∑ i, x (.inl i)) - x (.inl i) + 2 * (∑ j, x (.inr j)) = 4 := by
  have h0 : (hard k n *ᵥ x) none = (∑ i, x (.inl i)) + 3 * (∑ j, x (.inr j)) := by
    simp [hard, mulVec, dotProduct, Fintype.sum_sum_type, ← mul_sum]
  have h1 (i : Fin k) : (hard k n *ᵥ x) (some i) =
      2 * (∑ i, x (.inl i)) - x (.inl i) + 2 * (∑ j, x (.inr j)) := by
    simp [hard, mulVec, dotProduct, Fintype.sum_sum_type, sub_mul, ite_mul, sum_sub_distrib, ← mul_sum]
  constructor
  · intro h
    exact ⟨h0.symm.trans (congrFun h none), fun i => (h1 i).symm.trans (congrFun h (some i))⟩
  · rintro ⟨a,b⟩
    funext r
    cases r with
    | none => exact h0.trans a
    | some i => exact (h1 i).trans (b i)

def cols (j : Fin n) (k : ℕ) : Finset (Fin k ⊕ Fin n) :=
  insert (.inr j) (univ.image Sum.inl)

theorem cols_size (j : Fin n) : (cols j k).card = k+1 := by
  rw [cols, card_insert_of_notMem (by simp), card_image_of_injective _ Sum.inl_injective]
  simp

theorem lower (hk : 2 ≤ k) (x : Fin k ⊕ Fin n → ℝ) (hx : hard k n *ᵥ x = fun _ => 4) :
    k + 1 ≤ (support x).card := by
  obtain ⟨a,b⟩ := (equations x).mp hx
  have hleft (i : Fin k) : x (.inl i) ≠ 0 := by
    intro h
    have hall (j : Fin k) : x (.inl j) = 0 := by linarith [b i,b j]
    have ht : (∑ j, x (.inl j)) = 0 := sum_eq_zero (fun j _ => hall j)
    linarith [b i]
  have hright : (∑ j, x (.inr j)) ≠ 0 := by
    intro h
    have hall (i : Fin k) : x (.inl i) = 4 := by linarith [b i]
    have ht : (∑ i, x (.inl i)) = k * (4:ℝ) := by simp [hall]
    have ht' : (2:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero hright
  rw [← cols_size (k := k) j]
  apply card_le_card
  rintro (i|l) h
  · exact mem_filter.mpr ⟨mem_univ _, hleft i⟩
  · have hl : l = j := by simpa [cols] using h
    subst l
    exact mem_filter.mpr ⟨mem_univ _, hj⟩

theorem best_hard (hk : 2 ≤ k) (j : Fin n) : Best (hard k n) (fun _ => 4) (k+1) := by
  let x : Fin k ⊕ Fin n → ℝ :=
    Sum.elim (fun _ => 4/(4*k-3)) (fun l => if l = j then (4*k-4)/(4*k-3) else 0)
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hd : 4 * (k:ℝ) - 3 ≠ 0 := by linarith
  have hx : hard k n *ᵥ x = (fun _ => 4) := by
    rw [equations]
    simp [x,div_eq_mul_inv]
    constructor
    · linarith [mul_inv_cancel₀ hd]
    · intro i
      linarith [mul_inv_cancel₀ hd]
  refine ⟨⟨x, hx, le_antisymm ?_ (lower hk x hx)⟩, lower hk⟩
  rw [← cols_size (k := k) j]
  apply card_le_card
  rintro (i|l) h
  · simp [cols]
  · by_cases hl : l = j
    · simp [cols,hl]
    · simp [support,x,hl] at h

end Adversary

namespace Adversary
variable {k n : ℕ}

-- Adapted to an injectively indexed family of cells.
-- Source: https://github.com/open-goat/pequalnp-proofs/blob/4db4bf951404b36631eab8311508cfb712268273/lean/PEqualNP/CircuitLowerBounds/Helpers/Switching/Basic.lean#L33-L39 (via LTS Wiki)
theorem misses {α β : Type} [Fintype α] (Q : Finset β) (g : α → β)
    (hg : Function.Injective g) (h : Q.card < Fintype.card α) : ∃ i, g i ∉ Q := by
  by_contra! hc
  have hsub : univ.image g ⊆ Q := image_subset_iff.mpr (fun i _ => hc i)
  have hle := card_le_card hsub
  rw [card_image_of_injective _ hg, card_univ] at hle
  exact h.not_ge hle

def tweak (r : Option (Fin k)) (j : Fin n) (a : ℝ) : Matrix (Option (Fin k)) (Fin k ⊕ Fin n) ℝ :=
  Matrix.of fun i c => if i = r ∧ c = .inr j then a else hard k n i c

theorem tweak_ok {Q : Finset (Option (Fin k) × (Fin k ⊕ Fin n))} {r : Option (Fin k)} {j : Fin n}
    (hr : (r, .inr j) ∉ Q) (a : ℝ) (ha : 1 ≤ a ∧ a ≤ 3) :
    (∀ i c, 1 ≤ tweak r j a i c ∧ tweak r j a i c ≤ 3) ∧
    ∀ p ∈ Q, tweak r j a p.1 p.2 = hard k n p.1 p.2 := by
  constructor
  · intro i c
    simp only [tweak, of_apply]
    split
    · exact ha
    · exact bounded i c
  · rintro ⟨i,c⟩ hp
    exact if_neg (by rintro ⟨rfl,rfl⟩; exact hr hp)

theorem two (k n : ℕ) : Needs (hard k n) (fun _ => 4) 2 (k*n) := by
  intro Q h
  let g : Fin k × Fin n → Option (Fin k) × (Fin k ⊕ Fin n) := fun p => (some p.1, .inr p.2)
  have hg : Function.Injective g := by
    rintro ⟨i,j⟩ ⟨i',j'⟩
    simp [g]
  obtain ⟨⟨i,j⟩,hm⟩ := misses Q g hg (by simpa using h)
  have hmiss : (some i, Sum.inr j) ∉ Q := hm
  obtain ⟨ha,hb⟩ := tweak_ok hmiss 3 (by norm_num)
  refine ⟨tweak (some i) j 3, Pi.single (.inl i) 1 + Pi.single (.inr j) 1, ha,hb,?_,?_⟩
  · funext r
    simp [mulVec, dotProduct, Pi.single_apply, mul_add, mul_ite, sum_add_distrib]
    have hleft : tweak (some i) j 3 r (.inl i) = hard k n r (.inl i) :=
      if_neg (by rintro ⟨_,h⟩; cases h)
    rw [hleft]
    cases r with
    | none => norm_num [tweak,hard]
    | some t => by_cases ht : t = i <;> norm_num [tweak,hard,ht]
  · rw [← card_pair (show (Sum.inl i : Fin k ⊕ Fin n) ≠ .inr j by simp)]
    apply card_le_card
    rintro (t|l) hp
    · by_cases h : t = i
      · simp [h]
      · simp [support,Pi.single_apply,h] at hp
    · by_cases h : l = j
      · simp [h]
      · simp [support,Pi.single_apply,h] at hp

theorem one (k n : ℕ) : Needs (hard k n) (fun _ => 4) 1 n := by
  intro Q h
  let g : Fin n → Option (Fin k) × (Fin k ⊕ Fin n) := fun j => (none, .inr j)
  have hg : Function.Injective g := by intro i j; simp [g]
  obtain ⟨j,hm⟩ := misses Q g hg (by simpa using h)
  have hmiss : (none, Sum.inr j) ∉ Q := hm
  obtain ⟨ha,hb⟩ := tweak_ok hmiss 2 (by norm_num)
  refine ⟨tweak none j 2, Pi.single (.inr j) 2, ha,hb,?_,?_⟩
  · funext r
    simp [mulVec, dotProduct, Pi.single_apply, mul_ite]
    cases r <;> norm_num [tweak,hard]
  · refine le_trans ?_ (card_singleton (Sum.inr j : Fin k ⊕ Fin n)).le
    apply card_le_card
    intro c hc
    by_cases h : c = .inr j
    · simp [h]
    · simp [support,Pi.single_apply,h] at hc

end Adversary

theorem probe (k : ℕ) (hk : 2 ≤ k) :
    ∃ (A : Matrix (Option (Fin k)) (ProbeCols k) ℝ) (y : Option (Fin k) → ℝ),
      Fintype.card (ProbeCols k) = 2^(k+1) ∧
      (∀ i j, 1 ≤ A i j ∧ A i j ≤ 3) ∧ Best A y (k+1) ∧
      Needs A y 2 (k*(2^(k+1)-k)) ∧ Needs A y 1 (2^(k+1)-k) := by
  have hpow : k+1 < 2^(k+1) := Nat.lt_two_pow_self
  let j : Fin (2^(k+1)-k) := ⟨0, by omega⟩
  refine ⟨Adversary.hard k (2^(k+1)-k), fun _ => 4, ?_, Adversary.bounded,
    Adversary.best_hard hk j, Adversary.two _ _, Adversary.one _ _⟩
  simp only [ProbeCols, Fintype.card_sum, Fintype.card_fin]
  omega

namespace Blocks

variable {k : ℕ} {a : Items k} {T M : ℕ} {o : Fin (2*k)}

private theorem padding (k : ℕ) : 2*k*2^k < 2^(2*k+1) := by
  rw [show 2*k+1 = 1+k+k by omega, pow_add, pow_add, pow_one]
  exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self
    (by decide)) (by positivity)

/-- The common translation drops out. Summing the block equations determines the
total mass even for coefficients of mixed sign. -/
private theorem rows {x : Col k → ℝ} (hx : encoded a T M o *ᵥ x = target k T M) :
    (∑ c, x c) = 2*(k:ℝ) ∧
    (∀ i, (∑ c, (if group o c = i then (1:ℝ) else 0) * x c) = 1) ∧
    (∑ c, (payload a T c : ℝ) * x c) = T := by
  have block (i : Fin (2*k)) :
      ((M:ℝ)+1) * (∑ c, x c) + (∑ c, (if group o c = i then (1:ℝ) else 0) * x c)
        = 2*(k:ℝ)*((M:ℝ)+1)+1 := by
    simpa only [mulVec, dotProduct, encoded, Matrix.of_apply, target, add_mul, sum_add_distrib,
      ← mul_sum] using congrFun hx (some i)
  have hmass : (∑ c, x c) = 2*(k:ℝ) := by
    have h := sum_congr (s₁ := univ) rfl (fun i _ => block i)
    rw [sum_add_distrib, sum_comm (f := fun i c =>
      (if group o c = i then (1:ℝ) else 0) * x c)] at h
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat] at h
    apply mul_left_cancel₀ (show 2*(k:ℝ)*((M:ℝ)+1)+1 ≠ 0 by positivity)
    linear_combination h
  refine ⟨hmass, fun i => ?_, ?_⟩
  · have h := block i
    rw [hmass] at h
    linarith
  · have h := congrFun hx none
    simp only [mulVec, dotProduct, encoded, Matrix.of_apply, target, add_mul, sum_add_distrib,
      ← mul_sum, hmass] at h
    linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H2.R1.H3.lean#L1648-L1680 (via LTS Wiki)
private theorem lower {x : Col k → ℝ} (hx : encoded a T M o *ᵥ x = target k T M) :
    2*k ≤ (support x).card ∧ ((support x).card ≤ 2*k → SubsetYes a T) := by
  obtain ⟨_, hb, hp⟩ := rows hx
  have hex (i : Fin (2*k)) : ∃ c ∈ support x, group o c = i := by
    by_contra! h
    have hi := hb i
    rw [sum_eq_zero] at hi
    · exact zero_ne_one hi
    · intro c _
      by_cases hc : x c = 0
      · rw [hc, mul_zero]
      · rw [if_neg (h c (mem_filter.mpr ⟨mem_univ c, hc⟩)), zero_mul]
  choose g hg hg' using hex
  have inj : Function.Injective g := Function.LeftInverse.injective (g := group o) hg'
  have hsub : univ.image g ⊆ support x := by
    intro c hc
    obtain ⟨i, _, rfl⟩ := mem_image.mp hc
    exact hg i
  have hcard : (univ.image g).card = 2*k := by rw [card_image_of_injective _ inj]; simp
  refine ⟨hcard.ge.trans (card_le_card hsub), fun hs => ?_⟩
  have heq := eq_of_subset_of_card_le hsub (hs.trans hcard.ge)
  have restrict (f : Col k → ℝ) :
      (∑ c, f c * x c) = ∑ i, f (g i) * x (g i) := by
    rw [← sum_subset (subset_univ (univ.image g)) (by
      intro c _ hc
      rw [heq] at hc
      have : x c = 0 := by simpa [support] using hc
      rw [this, mul_zero]), sum_image inj.injOn]
  have h1 (i : Fin (2*k)) : x (g i) = 1 := by
    have hi := hb i
    rw [restrict (fun c => if group o c = i then 1 else 0)] at hi
    simpa [hg', ite_mul] using hi
  have ht : (∑ i, payload a T (g i)) = T := by
    rw [restrict (fun c => (payload a T c:ℝ))] at hp
    simp only [h1, mul_one, ← Nat.cast_sum] at hp
    exact_mod_cast hp
  have hreal (i : Fin (2*k)) : ∃ S : Finset (Fin k), payload a T (g i) = ∑ j ∈ S, a i j := by
    have hi := hg' i
    have hle : payload a T (g i) ≤ T := le_trans (single_le_sum
      (f := fun j => payload a T (g j)) (fun _ _ => Nat.zero_le _) (mem_univ i)) ht.le
    cases hg0 : g i with
    | inl p =>
      rw [hg0] at hi
      change p.1 = i at hi
      exact ⟨p.2, by rw [← hi]; rfl⟩
    | inr j =>
      rw [hg0] at hle
      exact False.elim (Nat.not_succ_le_self _ hle)
  choose S hS using hreal
  exact ⟨S, (sum_congr rfl (fun i _ => (hS i).symm)).trans ht⟩

private def pick (g : Fin (2*k) → Col k) (c : Col k) : ℝ :=
  if c ∈ univ.image g then 1 else 0

private theorem selector (a : Items k) (T M : ℕ) (g : Fin (2*k) → Col k)
    (hg : ∀ i, group o (g i) = i) :
    (∀ c, 0 ≤ pick g c) ∧ (support (pick g)).card = 2*k ∧
    encoded a T M o *ᵥ pick g = target k (∑ i, payload a T (g i)) M := by
  have inj : Function.Injective g := Function.LeftInverse.injective (g := group o) hg
  refine ⟨fun c => by unfold pick; split <;> norm_num, ?_, ?_⟩
  · have : support (pick g) = univ.image g := by ext c; simp [support, pick]
    rw [this, card_image_of_injective _ inj]
    simp
  · funext r
    change (∑ c, encoded a T M o r c * pick g c) = _
    rw [← sum_subset (subset_univ (univ.image g)) (by
      intro c _ hc
      simp [pick, hc]), sum_image inj.injOn]
    have h1 (i : Fin (2*k)) : pick g (g i) = 1 :=
      if_pos (mem_image.mpr ⟨i, mem_univ i, rfl⟩)
    cases r <;> simp [h1, encoded, target, sum_add_distrib, hg, mul_add]

private theorem interpolate (a : Items k) (T M : ℕ) (o : Fin (2*k)) :
    ∃ x, (∀ j, 0 ≤ x j) ∧ encoded a T M o *ᵥ x = target k T M ∧
      (support x).card ≤ 2*k+1 := by
  let b : Col k := Sum.inr ⟨0, Nat.sub_pos_of_lt (padding k)⟩
  let g : Fin (2*k) → Col k := fun i => Sum.inl (i, ∅)
  let f : Fin (2*k) → Col k := fun i => if i = o then b else g i
  have hf (i : Fin (2*k)) : group o (f i) = i := by
    by_cases hi : i = o
    · subst i; simp [f, b, group]
    · simp [f, hi, g, group]
  obtain ⟨hg0, hgc, hg⟩ := selector a T M g (o := o) (fun i => rfl)
  obtain ⟨hf0, _, h⟩ := selector a T M f hf
  have hs : (∑ i, payload a T (f i)) = T+1 := by
    rw [sum_eq_single o]
    · simp [payload, f, b]
    · intro i _ hi
      simp [payload, f, hi, g]
    · simp
  rw [hs] at h
  simp only [payload, g, Sum.elim_inl, sum_empty, sum_const_zero] at hg
  let t := (T:ℝ)/((T:ℝ)+1)
  have ht : (1-t) ≥ 0 := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
  have ht0 : 0 ≤ t := by unfold t; positivity
  refine ⟨(1-t) • pick g + t • pick f, fun j =>
    add_nonneg (mul_nonneg ht (hg0 j)) (mul_nonneg ht0 (hf0 j)), ?_, ?_⟩
  · rw [mulVec_add, mulVec_smul, mulVec_smul, hg, h]
    funext r
    cases r <;> simp [target, t] <;> field_simp <;> ring
  · refine le_trans (card_le_card (t := insert b (support (pick g))) ?_) ?_
    · intro c hc
      by_contra! hnot
      simp only [mem_insert, support, mem_filter, mem_univ, true_and, not_or, not_not] at hnot
      have hn : c ∉ univ.image f := by
        intro hmem
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hmem
        by_cases hi' : i = o
        · exact hnot.1 (if_pos hi')
        · have h1 : pick g (f i) = 1 := by
            rw [show f i = g i from if_neg hi']
            exact if_pos (mem_image.mpr ⟨i, hi, rfl⟩)
          exact one_ne_zero (h1.symm.trans hnot.2)
      have hz : pick f c = 0 := if_neg hn
      exact (mem_filter.mp hc).2 (by simp [hz, hnot.2])
    · refine (card_insert_le _ _).trans ?_
      exact Nat.add_le_add_right hgc.le _

theorem reduction {k : ℕ} (a : Items k) (T M : ℕ) (o : Fin (2*k)) :
    let A := encoded a T M o
    let y := target k T M
    let s := if SubsetYes a T then 2*k else 2*k+1
    Fintype.card (Col k) = 2^(2*k+1) ∧
    (∀ i j, (M:ℝ)+1 ≤ A i j) ∧ (∀ i, 0 < y i) ∧
    (∀ x, A *ᵥ x = y → ∑ j, x j = 2*(k:ℝ)) ∧ Best A y s ∧
    (∃ x, (∀ j, 0 ≤ x j) ∧ A *ᵥ x = y ∧ (support x).card = s) := by
  dsimp only
  refine ⟨?_, ?_, ?_, fun _ hx => (rows hx).1, ?_⟩
  · have hh := padding k
    simp only [Col, Fintype.card_sum, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
    omega
  · rintro (_|i) j
    · exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    · change _ ≤ _ + (if group o j = i then (1:ℝ) else 0)
      split <;> linarith
  · rintro (_|i)
    · have hk : 0 < k := by have := o.isLt; omega
      simp only [target]
      positivity
    · simp only [target]
      positivity
  · by_cases hy : SubsetYes a T
    · rw [if_pos hy]
      obtain ⟨S, hS⟩ := hy
      let g : Fin (2*k) → Col k := fun i => Sum.inl (i, S i)
      obtain ⟨hn, hc, he⟩ := selector a T M g (o := o) (fun i => rfl)
      have ht : (∑ i, payload a T (g i)) = T := hS
      rw [ht] at he
      exact ⟨⟨⟨_, he, hc⟩, fun _ hx => (lower hx).1⟩, _, hn, he, hc⟩
    · rw [if_neg hy]
      have hm (x) (hx : encoded a T M o *ᵥ x = target k T M) : 2*k+1 ≤ (support x).card :=
        Nat.lt_of_not_ge (fun hc => hy ((lower hx).2 hc))
      obtain ⟨x, hn, he, hc⟩ := interpolate a T M o
      have heq := hc.antisymm (hm x he)
      exact ⟨⟨⟨x, he, heq⟩, hm⟩, x, hn, he, heq⟩

end Blocks

end
end OMA.S_mo_359378

open OMA.S_mo_359378

theorem OMA.solution : type_of% @OMA.S_mo_359378.main := by
  exact ⟨@upper, probe, @Blocks.reduction⟩
