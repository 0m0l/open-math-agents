import FormalConjectures.ErdosProblems.«1194»
import Mathlib

/-!
The answer is given by an arithmetic tree test. From a finite list of cutoff
indices and the values of the input function up to that length, a finite
sum of products determines whether one may extend the list. The admissible
inputs are the monotone functions for which all these trees are well-founded.
The proof uses compactness to turn the nonvanishing of the finite tests
along a branch into a single infinite witness.
-/

open Filter
open scoped BigOperators

namespace OMA

def active (T : ℕ → ℕ) (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun k => k = 0 ∨ T k ≤ n

lemma active_zero (T : ℕ → ℕ) (n : ℕ) : 0 ∈ active T n := by
  simp [active]

def stepIndex (T : ℕ → ℕ) (n : ℕ) : ℕ :=
  (active T n).max' ⟨0, active_zero T n⟩

noncomputable def budget (G : ℕ → ℝ) (T : ℕ → ℕ) (M n : ℕ) : ℕ :=
  max M ⌊G n * n / ((stepIndex T n : ℝ) + 1)⌋₊

def cap (B : ℕ → ℕ) (m : ℕ) : ℕ := m + ∑ n ∈ Finset.range (m+1), B n

def coincidences (s : Finset ℕ) (n L : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (L-n)).filter fun b => b ∈ s ∧ b+n ∈ s

def score (s : Finset ℕ) (B : ℕ → ℕ) (m : ℕ) : ℕ :=
  (∏ n ∈ Finset.Icc 1 (cap B m), (1 - ((coincidences s n (cap B m)).card - 1))) *
  (∏ n ∈ Finset.Icc 1 m, min 1 (coincidences s n (B n)).card)

def testSum (B : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ s ∈ (Finset.Icc 1 (cap B m)).powerset, score s B m

noncomputable def below (G : ℕ → ℝ) (M : ℕ) (t s : List ℕ) : Prop :=
  t.length = s.length + 1 ∧ (∀ i < s.length, t[i]? = s[i]?) ∧
    ∀ m < s.length, testSum (budget G (fun i => s[i]?.getD 0) M) m ≠ 0

lemma sum_budget_congr (G : ℕ → ℝ) {T U : ℕ → ℕ} (M m : ℕ)
    (h : ∀ i ≤ m, T i = U i) : testSum (budget G T M) m = testSum (budget G U M) m := by
  have hb (n : ℕ) (hn : n ≤ m) : budget G T M n = budget G U M n := by
    have he : active T n = active U n := by
      ext k
      simp only [active, Finset.mem_filter, Finset.mem_range]
      by_cases hk : k < n+1
      · rw [h k (by omega)]
      · simp [hk]
    have he' : stepIndex T n = stepIndex U n := by
      unfold stepIndex
      congr
    simp [budget, he']
  have hc : cap (budget G T M) m = cap (budget G U M) m := by
    unfold cap
    congr 1
    apply Finset.sum_congr rfl
    intro n hn
    exact hb n (by have := Finset.mem_range.1 hn; omega)
  unfold testSum
  rw [hc]
  apply Finset.sum_congr rfl
  intro s _
  unfold score
  rw [hc]
  congr 1
  apply Finset.prod_congr rfl
  intro n hn
  rw [hb n (Finset.mem_Icc.1 hn).2]

lemma wf_iff (G : ℕ → ℝ) (M : ℕ) : WellFounded (below G M) ↔
    ∀ T : ℕ → ℕ, ∃ m, testSum (budget G T M) m = 0 := by
  classical
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor
  · intro h T
    by_contra! hb
    let f (k : ℕ) := List.ofFn fun i : Fin k => T i
    have hl (j : ℕ) : (f j).length = j := List.length_ofFn
    have hv (k i : ℕ) (hi : i < k) : (f k)[i]? = some (T i) := by
      have ht : i < (f k).length := by simpa only [hl] using hi
      rw [List.getElem?_eq_getElem ht]
      simp [f]
    apply h.false
    refine ⟨f, fun k => ⟨by simp [hl], ?_, ?_⟩⟩
    · intro i hi
      rw [hl] at hi
      rw [hv _ _ (by omega), hv _ _ hi]
    · intro m hm
      rw [hl] at hm
      rw [sum_budget_congr G M m (U := T) (fun i hi => by rw [hv _ _ (by omega)]; rfl)]
      exact hb m
  · intro h
    constructor
    intro ⟨f, hf⟩
    have hl (k : ℕ) : k ≤ (f k).length := by
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih => rw [(hf k).1]; omega
    have hs (j k i : ℕ) (hjk : j ≤ k) (hi : i < j) : (f k)[i]? = (f j)[i]? := by
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases he : j = k+1
        · subst j; rfl
        · have h' := (hf k).2.1 i (by have := hl k; omega)
          exact h'.trans (ih (by omega))
    let T (i : ℕ) := (f (i+1))[i]?.getD 0
    obtain ⟨m, hm⟩ := h T
    apply (hf (m+1)).2.2 m (by have := hl (m+1); omega)
    rw [sum_budget_congr G M m (U := T) (fun i hi =>
      congrArg (fun o : Option ℕ => o.getD 0) (hs (i+1) (m+1) i (by omega) (by omega)))]
    exact hm

lemma score_iff (s : Finset ℕ) (B : ℕ → ℕ) (m : ℕ) :
    score s B m ≠ 0 ↔
      (∀ n ∈ Finset.Icc 1 (cap B m), (coincidences s n (cap B m)).card ≤ 1) ∧
      (∀ n ∈ Finset.Icc 1 m, (coincidences s n (B n)).Nonempty) := by
  simp only [score, mul_ne_zero_iff, Finset.prod_ne_zero_iff]
  have h (c : ℕ) : 1 - (c - 1) ≠ 0 ↔ c ≤ 1 := by omega
  have h' (c : ℕ) : min 1 c ≠ 0 ↔ 0 < c := by omega
  simp only [h, h', Finset.card_pos]

lemma count_iff (B : ℕ → ℕ) (m : ℕ) : testSum B m ≠ 0 ↔
    ∃ s ⊆ Finset.Icc 1 (cap B m), score s B m ≠ 0 := by
  simp [testSum, Finset.sum_eq_zero_iff]

lemma budget_le_cap (B : ℕ → ℕ) {m n : ℕ} (h : n ≤ m) : B n ≤ cap B m := by
  unfold cap
  have e : B n ≤ ∑ i ∈ Finset.range (m+1), B i :=
    Finset.single_le_sum (fun i _ => Nat.zero_le (B i)) (Finset.mem_range.2 (by omega))
  omega

def bitPair (b a : ℕ) : Set (ℕ → Bool) := {f | f b = true ∧ f a = true}

lemma closed_pair (b a : ℕ) : IsClosed (bitPair b a) :=
  (isClosed_eq (continuous_apply b) continuous_const).inter
    (isClosed_eq (continuous_apply a) continuous_const)

lemma open_pair (b a : ℕ) : IsOpen (bitPair b a) := by
  have aux (i : ℕ) : IsOpen {f : ℕ → Bool | f i = true} :=
    (isOpen_discrete ({true} : Set Bool)).preimage
      (show Continuous (fun f : ℕ → Bool => f i) from continuous_apply i)
  exact (aux b).inter (aux a)

def clean : Set (ℕ → Bool) := (bitPair 0 0)ᶜ ∩
  ⋂ n : ℕ, ⋂ _ : 0 < n, ⋂ b : ℕ, ⋂ c : ℕ, ⋂ _ : b ≠ c,
    (bitPair b (b+n) ∩ bitPair c (c+n))ᶜ

def covered (B : ℕ → ℕ) (n : ℕ) : Set (ℕ → Bool) :=
  ⋃ b ∈ Finset.Icc 1 (B n - n), bitPair b (b+n)

lemma closed_clean : IsClosed clean := by
  unfold clean
  refine (open_pair 0 0).isClosed_compl.inter ?_
  exact isClosed_iInter fun n => isClosed_iInter fun _ => isClosed_iInter fun b =>
    isClosed_iInter fun c => isClosed_iInter fun _ => ((open_pair b (b+n)).inter
      (open_pair c (c+n))).isClosed_compl

lemma closed_covered (B : ℕ → ℕ) (n : ℕ) : IsClosed (covered B n) := by
  unfold covered
  exact isClosed_biUnion_finset fun b _ => closed_pair b (b+n)

lemma finite_bits (B : ℕ → ℕ) (m : ℕ) (h : testSum B m ≠ 0) :
    ∃ f ∈ clean, ∀ n, 0 < n → n ≤ m → f ∈ covered B n := by
  obtain ⟨s, hs, hscore⟩ := (count_iff B m).1 h
  obtain ⟨hu, hc⟩ := (score_iff s B m).1 hscore
  refine ⟨fun b => decide (b ∈ s), ?_, ?_⟩
  · constructor
    · simp [bitPair, show 0 ∉ s from fun h => by simpa using hs h]
    · simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_inter_iff, bitPair,
        Set.mem_ofPred_eq, decide_eq_true_eq]
      intro n hn b c hbc ⟨⟨hb, hbn⟩, hc', hcn⟩
      have hb0 := Finset.mem_Icc.1 (hs hb)
      have hbn' := Finset.mem_Icc.1 (hs hbn)
      have hc0 := Finset.mem_Icc.1 (hs hc')
      have hcn' := Finset.mem_Icc.1 (hs hcn)
      have hle := hu n (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
      apply hbc
      exact Finset.card_le_one.1 hle b
        (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, hb, hbn⟩) c
        (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, hc', hcn⟩)
  · intro n hn hnm
    obtain ⟨b, hb⟩ := hc n (Finset.mem_Icc.2 ⟨by omega, hnm⟩)
    obtain ⟨hb', hbs, hbns⟩ := Finset.mem_filter.1 hb
    exact Set.mem_iUnion.2 ⟨b, Set.mem_iUnion.2 ⟨hb', by simp [bitPair, hbs, hbns]⟩⟩

lemma infinite_bits (B : ℕ → ℕ) (h : ∀ m, testSum B m ≠ 0) :
    ∃ f ∈ clean, ∀ n, 0 < n → f ∈ covered B n := by
  let U : ℕ → Set (ℕ → Bool) := fun n => if n = 0 then Set.univ else covered B n
  have hC : IsCompact clean := closed_clean.isCompact
  have hU (n : ℕ) : IsClosed (U n) := by
    by_cases hz : n = 0 <;> simp [U, hz, closed_covered]
  have hfin (s : Finset ℕ) : (clean ∩ ⋂ n ∈ s, U n).Nonempty := by
    obtain ⟨f, hf, ht⟩ := finite_bits B (s.sup id) (h (s.sup id))
    refine ⟨f, hf, Set.mem_iInter.2 fun n => Set.mem_iInter.2 fun hn => ?_⟩
    by_cases hz : n = 0
    · simp [U, hz]
    · simpa [U, hz] using ht n (Nat.pos_of_ne_zero hz) (Finset.le_sup (f := id) hn)
  obtain ⟨f, hf, hall⟩ := hC.inter_iInter_nonempty U hU hfin
  refine ⟨f, hf, fun n hn => ?_⟩
  simpa [U, hn.ne'] using Set.mem_iInter.1 hall n

lemma bits_to_perfect (B : ℕ → ℕ) (f : ℕ → Bool) (hf : f ∈ clean)
    (hc : ∀ n, 0 < n → f ∈ covered B n) :
    ∃ A : Set ℕ, Erdos1194.IsPerfectDifferenceSetInt A ∧
      ∀ n, 0 < n → ∃ a, Erdos1194.IsLargerElement A n a ∧ a ≤ B n := by
  let A : Set ℕ := {a | f a = true}
  obtain ⟨hz, hu⟩ := hf
  have hzero : 0 ∉ A := fun h => hz ⟨h, h⟩
  have hun (n b c : ℕ) (hn : 0 < n) (hb : b ∈ A) (hbn : b+n ∈ A)
      (hc' : c ∈ A) (hcn : c+n ∈ A) : b = c := by
    by_contra hne
    simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_inter_iff] at hu
    exact hu n hn b c hne ⟨⟨hb, hbn⟩, hc', hcn⟩
  have hex (n : ℕ) (hn : 0 < n) : ∃ b ∈ A, b+n ∈ A ∧ b+n ≤ B n := by
    obtain ⟨b, hb', hp⟩ := Set.mem_iUnion.1 (hc n hn) |>.imp fun b hb => Set.mem_iUnion.1 hb
    have hi := Finset.mem_Icc.1 hb'
    exact ⟨b, hp.1, hp.2, by omega⟩
  refine ⟨A, ⟨hzero, ?_⟩, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro ⟨a,b⟩ hp
      obtain ⟨_, _, hne⟩ := Set.mem_offDiag.1 hp
      change (a : ℤ) - b ≠ 0
      omega
    · intro p hp q hq he
      rcases p with ⟨a,b⟩
      rcases q with ⟨c,d⟩
      obtain ⟨ha, hb, hab⟩ := Set.mem_offDiag.1 hp
      obtain ⟨hc', hd, hcd⟩ := Set.mem_offDiag.1 hq
      change (a : ℤ) - b = (c : ℤ) - d at he
      by_cases hlt : b < a
      · let n := a-b
        have ha' : a = b+n := by dsimp [n]; omega
        have hc'' : c = d+n := by dsimp [n]; omega
        have e := hun n b d (by dsimp [n]; omega) hb (ha' ▸ ha) hd (hc'' ▸ hc')
        apply Prod.ext _ e
        change a = c
        omega
      · let n := b-a
        have hb' : b = a+n := by dsimp [n]; omega
        have hd' : d = c+n := by dsimp [n]; omega
        have e := hun n a c (by dsimp [n]; omega) ha (hb' ▸ hb) hc' (hd' ▸ hd)
        apply Prod.ext e
        change b = d
        omega
    · intro z hz'
      let w : ℤ := z
      change w ≠ 0 at hz'
      have hn : 0 < w.natAbs := Int.natAbs_pos.2 hz'
      obtain ⟨b, hb, hbn, -⟩ := hex w.natAbs hn
      by_cases hpos : 0 ≤ w
      · refine ⟨(b+w.natAbs,b), Set.mem_offDiag.2 ⟨hbn,hb,by omega⟩, ?_⟩
        change ((b+w.natAbs : ℕ) : ℤ) - b = w
        rw [Nat.cast_add, Int.natAbs_of_nonneg hpos]
        ring
      · refine ⟨(b,b+w.natAbs), Set.mem_offDiag.2 ⟨hb,hbn,by omega⟩, ?_⟩
        change (b : ℤ) - ((b+w.natAbs : ℕ) : ℤ) = w
        rw [Nat.cast_add, Int.ofNat_natAbs_of_nonpos (le_of_not_ge hpos)]
        ring
  · intro n hn
    obtain ⟨b, hb, hbn, hle⟩ := hex n hn
    exact ⟨b+n, ⟨hbn, b, hb, rfl⟩, hle⟩

lemma tests_of_perfect (B : ℕ → ℕ) (A : Set ℕ) (hA : Erdos1194.IsPerfectDifferenceSetInt A)
    (hB : ∀ n, 0 < n → ∃ a, Erdos1194.IsLargerElement A n a ∧ a ≤ B n) (m : ℕ) :
    testSum B m ≠ 0 := by
  classical
  let s := (Finset.Icc 1 (cap B m)).filter fun a => a ∈ A
  refine (count_iff B m).2 ⟨s, Finset.filter_subset _ _, (score_iff s B m).2 ⟨?_, ?_⟩⟩
  · intro n hn
    apply Finset.card_le_one.2
    intro b hb c hc
    have hbA : b ∈ A := (Finset.mem_filter.1 (Finset.mem_filter.1 hb).2.1).2
    have hcA : c ∈ A := (Finset.mem_filter.1 (Finset.mem_filter.1 hc).2.1).2
    have hbn : b+n ∈ A := (Finset.mem_filter.1 (Finset.mem_filter.1 hb).2.2).2
    have hcn : c+n ∈ A := (Finset.mem_filter.1 (Finset.mem_filter.1 hc).2.2).2
    have e := Erdos1194.IsLargerElement.unique hA (show 0 < n from by have := Finset.mem_Icc.1 hn; omega)
      ⟨hbn, b, hbA, rfl⟩ ⟨hcn, c, hcA, rfl⟩
    omega
  · intro n hn
    have hn' := Finset.mem_Icc.1 hn
    obtain ⟨_, ⟨ha, b, hb, rfl⟩, hle⟩ := hB n (by omega)
    have hb0 : b ≠ 0 := fun e => hA.1 (e ▸ hb)
    have hnc := budget_le_cap B hn'.2
    have hbs : b ∈ s := Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, hb⟩
    have hbas : b+n ∈ s := Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, ha⟩
    exact ⟨b, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, hbs, hbas⟩⟩

lemma bad_to_budget (G : ℕ → ℝ) (A : Set ℕ) (hA : Erdos1194.IsPerfectDifferenceSetInt A)
    (hbad : ¬ ∃ c > (0 : ℝ), Erdos1194.HasLargeElement A (fun n => c * G n * n)) :
    ∃ M T, ∀ n, 0 < n → ∃ a, Erdos1194.IsLargerElement A n a ∧ a ≤ budget G T M n := by
  classical
  have hcut (k : ℕ) : ∃ t : ℕ, ∀ n ≥ t, ∀ a, Erdos1194.IsLargerElement A n a →
      (a : ℝ) < 1 / ((k : ℝ) + 1) * G n * n := by
    have nh := fun H => hbad ⟨1 / ((k : ℝ) + 1), by positivity, H⟩
    have ne := not_frequently.1 nh
    obtain ⟨t, ht⟩ := eventually_atTop.1 ne
    exact ⟨t, fun n hn a ha => lt_of_not_ge fun hh => ht n hn ⟨a, ha, hh⟩⟩
  choose T hT using hcut
  have hex : ∀ n : ℕ, ∃ a, n = 0 ∨ Erdos1194.IsLargerElement A n a := by
    intro n
    by_cases hn : n = 0
    · exact ⟨0, Or.inl hn⟩
    · obtain ⟨a, ha⟩ := hA.exists_isLargerElement (Nat.pos_of_ne_zero hn)
      exact ⟨a, Or.inr ha⟩
  choose a ha' using hex
  have ha (n : ℕ) (hn : 0 < n) := (ha' n).resolve_left hn.ne'
  let M := ∑ n ∈ Finset.range (T 0), a n
  refine ⟨M, T, fun n hn => ⟨a n, ha n hn, ?_⟩⟩
  unfold budget
  by_cases ht : T 0 ≤ n
  · have hm : stepIndex T n ∈ active T n := Finset.max'_mem _ _
    have hm' := (Finset.mem_filter.1 hm).2
    have hk : T (stepIndex T n) ≤ n := by
      rcases hm' with h | h
      · rwa [h]
      · exact h
    have hlt := hT (stepIndex T n) n hk (a n) (ha n hn)
    apply le_max_of_le_right
    apply Nat.le_floor
    convert hlt.le using 1
    ring
  · apply le_max_of_le_left
    exact Finset.single_le_sum (fun i _ => Nat.zero_le (a i)) (Finset.mem_range.2 (by omega))

lemma budget_to_bad (G : ℕ → ℝ) (hG : Monotone G) (A : Set ℕ)
    (hA : Erdos1194.IsPerfectDifferenceSetInt A) (M : ℕ) (T : ℕ → ℕ)
    (hB : ∀ n, 0 < n → ∃ a, Erdos1194.IsLargerElement A n a ∧ a ≤ budget G T M n) :
    ¬ ∃ c > (0 : ℝ), Erdos1194.HasLargeElement A (fun n => c * G n * n) := by
  have hpos : 0 < G (M+1) := by
    obtain ⟨a, ha, hle⟩ := hB (M+1) (by omega)
    have hna := ha.le_self
    have hl : 0 < ⌊G (M+1) * ((M+1 : ℕ) : ℝ) / ((stepIndex T (M+1) : ℝ) + 1)⌋₊ := by
      unfold budget at hle
      omega
    by_contra! hle'
    have hz : G (M+1) * ((M+1 : ℕ) : ℝ) / ((stepIndex T (M+1) : ℝ) + 1) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hle' (by positivity)) (by positivity)
    rw [Nat.floor_of_nonpos hz] at hl
    omega
  rintro ⟨c, hc, hL⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / c)
  have hck : 1 / ((k : ℝ) + 1) < c := by
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).2
    have h := (div_lt_iff₀ hc).1 hk
    nlinarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((M : ℝ) / (c * G (M+1)))
  have hN' : (M : ℝ) < c * G (M+1) * N := by
    have h := (div_lt_iff₀ (mul_pos hc hpos)).1 hN
    simpa [mul_comm, mul_left_comm] using h
  have hnot : ∀ᶠ n : ℕ in atTop, ¬ ∃ a, Erdos1194.IsLargerElement A n a ∧ c * G n * n ≤ a := by
    refine eventually_atTop.2 ⟨max (M+1) (max N (max k (T k))), fun n hn => ?_⟩
    have hmn : M+1 ≤ n := by omega
    have hkn : k ∈ active T n := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), Or.inr (by omega)⟩
    have hki : k ≤ stepIndex T n := Finset.le_max' _ _ hkn
    have hgn := hG hmn
    have hgp : 0 < G n := lt_of_lt_of_le hpos hgn
    have hnpos : 0 < n := by omega
    have hp : 0 < G n * (n : ℝ) := mul_pos hgp (by exact_mod_cast hnpos)
    have hM : (M : ℝ) < c * G n * n := hN'.trans_le
      (mul_le_mul (mul_le_mul_of_nonneg_left hgn hc.le) (by exact_mod_cast (show N ≤ n by omega))
        (by positivity) (mul_nonneg hc.le hgp.le))
    have hk' : (k : ℝ) + 1 ≤ (stepIndex T n : ℝ) + 1 := by exact_mod_cast (Nat.succ_le_succ hki)
    have hv : G n * n / ((stepIndex T n : ℝ) + 1) < c * G n * n := by
      rw [div_eq_mul_inv, show c * G n * n = (G n * n) * c by ring]
      apply mul_lt_mul_of_pos_left _ hp
      rw [← one_div]
      exact (one_div_le_one_div_of_le (by positivity) hk').trans_lt hck
    rintro ⟨a, ha, hca⟩
    obtain ⟨b, hb, hle⟩ := hB n hnpos
    have hle' : a ≤ budget G T M n := (ha.unique hA hnpos hb).symm ▸ hle
    have he : (budget G T M n : ℝ) < c * G n * n := by
      unfold budget
      push_cast
      exact max_lt hM ((Nat.floor_le (by positivity)).trans_lt hv)
    exact (not_lt_of_ge hca) ((show (a : ℝ) ≤ budget G T M n by exact_mod_cast hle').trans_lt he)
  exact (not_frequently.2 hnot) hL

end OMA

noncomputable def OMA.answer : Set (ℕ → ℝ) :=
  {G | Monotone G ∧ ∀ M : ℕ, WellFounded (OMA.below G M)}

theorem OMA.solution : Erdos1194.erdos_1194.answer = OMA.answer → type_of% @Erdos1194.erdos_1194 := by
  intro h
  rw [h]
  ext G
  change (Monotone G ∧ ∀ A : Set ℕ, Erdos1194.IsPerfectDifferenceSetInt A →
      ∃ c > (0 : ℝ), Erdos1194.HasLargeElement A (fun n => c * G n * n)) ↔
    (Monotone G ∧ ∀ M : ℕ, WellFounded (OMA.below G M))
  constructor
  · rintro ⟨hg, hall⟩
    refine ⟨hg, fun M => (OMA.wf_iff G M).2 ?_⟩
    intro T
    by_contra! htests
    obtain ⟨f, hf, hc⟩ := OMA.infinite_bits _ htests
    obtain ⟨A, hA, hB⟩ := OMA.bits_to_perfect _ f hf hc
    exact OMA.budget_to_bad G hg A hA M T hB (hall A hA)
  · rintro ⟨hg, hw⟩
    refine ⟨hg, fun A hA => ?_⟩
    by_contra hb
    obtain ⟨M, T, hB⟩ := OMA.bad_to_budget G A hA hb
    obtain ⟨m, hm⟩ := (OMA.wf_iff G M).1 (hw M) T
    exact OMA.tests_of_perfect _ A hA hB m hm
