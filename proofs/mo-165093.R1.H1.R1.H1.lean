import OMAReductions.R_mo_165093_R1_H1_R1

/-!
# Step H1 of reduction mo-165093.R1.H1.R1 (Gilbert packing gives a nonadaptive win)

Give every candidate of class `i` a word in `{0,1}^k`, so that two candidates with remaining lie
allowances `r, r'` get words at Hamming distance more than `r + r'`. Asking the bits one at a time
then wins: candidates whose bit agrees with the answer keep their class, the others move up a class
(or drop out), the tails of the words still satisfy the distance condition, and after `k` questions
at most one candidate is left (`win_code`). Such words exist by the greedy Gilbert argument:
place the candidates class by class; the forbidden balls around the words already placed have total
size at most the left side of the hypothesis, which is less than `2^k` (`gilbert`).
-/

namespace OMA.P_mo_165093_R1_H1_R1_H1
open OMA.S_mo_165093

section W7
variable {e : ℕ}

lemma sum_cnt {α : Type} (L : List (Fin (e + 1) × α)) :
    ∑ i, L.countP (fun c => decide (c.1 = i)) = L.length := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons, Finset.sum_add_distrib, ih, List.length_cons]
    simp

lemma list_sum_cnt {α : Type} (L : List (Fin (e + 1) × α)) (F : Fin (e + 1) → ℕ) :
    (L.map (fun d => F d.1)).sum = ∑ j, L.countP (fun c => decide (c.1 = j)) * F j := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.countP_cons, add_mul,
      Finset.sum_add_distrib]
    simp [add_comm]

lemma hd_succ {k : ℕ} (x y : Fin (k + 1) → Bool) :
    hammingDist x y = hammingDist (Fin.tail x) (Fin.tail y) + if x 0 = y 0 then 0 else 1 := by
  have h1 : ∀ {n : ℕ} (u v : Fin n → Bool), hammingDist u v = ∑ i, if u i ≠ v i then 1 else 0 :=
    fun u v => by simp [hammingDist, Finset.card_filter]
  rw [h1, h1, Fin.sum_univ_succ]
  simp only [Fin.tail]
  split_ifs <;> simp_all [add_comm] <;> exact Finset.sum_congr rfl (fun i _ => by split_ifs <;> simp_all)

def good {k : ℕ} (c d : Fin (e + 1) × (Fin k → Bool)) : Prop :=
  (e - c.1.val) + (e - d.1.val) < hammingDist c.2 d.2

def step {k : ℕ} (b : Bool) (c : Fin (e + 1) × (Fin (k + 1) → Bool)) :
    Option (Fin (e + 1) × (Fin k → Bool)) :=
  if c.2 0 = b then some (c.1, Fin.tail c.2)
  else if h : c.1.val + 1 < e + 1 then some (⟨c.1.val + 1, h⟩, Fin.tail c.2) else none

lemma good_step {k : ℕ} (b : Bool) (c d : Fin (e + 1) × (Fin (k + 1) → Bool)) (h : good c d) :
    ∀ c' ∈ step b c, ∀ d' ∈ step b d, good c' d' := by
  intro c' hc d' hd
  unfold good at h ⊢
  rw [hd_succ] at h
  unfold step at hc hd
  split_ifs at hc hd <;>
    simp only [Option.mem_def, Option.some.injEq, reduceCtorEq] at hc hd <;>
    (try subst hc) <;> (try subst hd) <;> split_ifs at h <;> simp_all <;> omega

end W7

section W7b
variable {e : ℕ}

lemma split_cnt {k : ℕ} (L : List (Fin (e + 1) × (Fin (k + 1) → Bool))) (i : Fin (e + 1)) :
    L.countP (fun c => decide (c.1 = i)) =
      L.countP (fun c => decide (c.1 = i ∧ c.2 0 = true)) +
        L.countP (fun c => decide (c.1 = i ∧ c.2 0 = false)) := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons, ih]
    by_cases h1 : a.1 = i <;> cases h2 : a.2 0 <;> simp [h1, h2] <;> omega

lemma fm_cnt {k : ℕ} (b : Bool) (L : List (Fin (e + 1) × (Fin (k + 1) → Bool))) (i : Fin (e + 1)) :
    (L.filterMap (step b)).countP (fun c => decide (c.1 = i)) =
      L.countP (fun c => decide (c.1 = i ∧ c.2 0 = b)) +
        L.countP (fun c => decide (c.1.val + 1 = i.val ∧ c.2 0 = !b)) := by
  induction L with
  | nil => simp
  | cons a l ih =>
    rw [List.filterMap_cons, List.countP_cons, List.countP_cons]
    by_cases h1 : a.2 0 = b
    · rw [show step b a = some (a.1, Fin.tail a.2) by simp [step, h1]]
      simp only
      rw [List.countP_cons, ih]
      cases b <;> by_cases h3 : a.1 = i <;> simp_all [Fin.ext_iff] <;> omega
    · by_cases h2 : a.1.val + 1 < e + 1
      · rw [show step b a = some (⟨a.1.val + 1, h2⟩, Fin.tail a.2) by simp [step, h1, h2]]
        simp only
        rw [List.countP_cons, ih]
        have h1' : a.2 0 = !b := by cases b <;> cases h : a.2 0 <;> simp_all
        by_cases h3 : a.1.val + 1 = i.val <;> simp_all [Fin.ext_iff] <;> omega
      · rw [show step b a = none by simp [step, h1, h2]]
        simp only
        rw [ih]
        have : a.1.val + 1 ≠ i.val := by have := i.isLt; omega
        simp_all [Fin.ext_iff]

lemma prev_shift {k : ℕ} (b : Bool) (L : List (Fin (e + 1) × (Fin (k + 1) → Bool))) (i : Fin (e + 1)) :
    prev (fun j => L.countP (fun c => decide (c.1 = j ∧ c.2 0 = b))) i =
      L.countP (fun c => decide (c.1.val + 1 = i.val ∧ c.2 0 = b)) := by
  unfold prev
  split_ifs with h
  · symm; rw [List.countP_eq_zero]; intro c _; simp; omega
  · apply List.countP_congr; intro c _; simp [Fin.ext_iff]; omega

lemma yes_eq {k : ℕ} (L : List (Fin (e + 1) × (Fin (k + 1) → Bool))) :
    yesState (fun i => L.countP (fun c => decide (c.1 = i)))
      (fun i => L.countP (fun c => decide (c.1 = i ∧ c.2 0 = true))) =
      fun i => (L.filterMap (step true)).countP (fun c => decide (c.1 = i)) := by
  funext i
  unfold yesState
  have hs : (fun j => L.countP (fun c => decide (c.1 = j))) =
      fun j => L.countP (fun c => decide (c.1 = j ∧ c.2 0 = true)) +
        L.countP (fun c => decide (c.1 = j ∧ c.2 0 = false)) := funext (split_cnt L)
  have hp : prev (fun j => L.countP (fun c => decide (c.1 = j))) i =
      prev (fun j => L.countP (fun c => decide (c.1 = j ∧ c.2 0 = true))) i +
      prev (fun j => L.countP (fun c => decide (c.1 = j ∧ c.2 0 = false))) i := by
    rw [hs]; unfold prev; split_ifs <;> simp
  rw [hp, fm_cnt, prev_shift, prev_shift]
  simp

lemma no_eq {k : ℕ} (L : List (Fin (e + 1) × (Fin (k + 1) → Bool))) :
    noState (fun i => L.countP (fun c => decide (c.1 = i)))
      (fun i => L.countP (fun c => decide (c.1 = i ∧ c.2 0 = true))) =
      fun i => (L.filterMap (step false)).countP (fun c => decide (c.1 = i)) := by
  funext i
  unfold noState
  beta_reduce
  rw [split_cnt L i, fm_cnt, prev_shift]
  simp

theorem win_code : ∀ (k : ℕ) (L : List (Fin (e + 1) × (Fin k → Bool))), L.Pairwise good →
    Win k (fun i => L.countP (fun c => decide (c.1 = i)))
  | 0, L, hL => by
    show ∑ i, _ ≤ 1
    rw [sum_cnt]
    match L, hL with
    | [], _ => simp
    | [_], _ => simp
    | a :: b :: t, hL =>
      exfalso
      have hab := (List.pairwise_cons.mp hL).1 b (by simp)
      unfold good at hab
      have : a.2 = b.2 := funext (fun i => i.elim0)
      rw [this, hammingDist_self] at hab
      omega
  | k + 1, L, hL => by
    by_cases hlen : L.length ≤ 1
    · left; rw [sum_cnt]; exact hlen
    right
    refine ⟨fun i => L.countP (fun c => decide (c.1 = i ∧ c.2 0 = true)), ?_, ?_, ?_⟩
    · intro i
      exact List.countP_mono_left (fun c _ h => by simp_all)
    · rw [yes_eq]
      exact win_code k _ (List.Pairwise.filterMap (step true)
        (fun a a' h b hb b' hb' => good_step true a a' h b hb b' hb') hL)
    · rw [no_eq]
      exact win_code k _ (List.Pairwise.filterMap (step false)
        (fun a a' h b hb b' hb' => good_step false a a' h b hb b' hb') hL)

end W7b

section W7c
variable {e : ℕ}

lemma ball_card {k : ℕ} (w0 : Fin k → Bool) (ρ : ℕ) :
    (Finset.univ.filter (fun w => hammingDist w0 w ≤ ρ)).card ≤
      ∑ t ∈ Finset.range (ρ + 1), k.choose t := by
  calc _ ≤ ((Finset.range (ρ + 1)).biUnion
        (fun t => Finset.powersetCard t (Finset.univ : Finset (Fin k)))).card := by
        apply Finset.card_le_card_of_injOn (fun w => Finset.univ.filter (fun i => w0 i ≠ w i))
        · intro w hw
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw
          simp only [Finset.coe_biUnion, Finset.coe_range, Set.mem_iUnion, Set.mem_Iio,
            Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ, true_and, exists_prop]
          exact ⟨_, Nat.lt_succ_of_le hw, rfl⟩
        · intro w _ w' _ h
          funext i
          have := congrArg (fun S => i ∈ S) h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at this
          cases hw0 : w0 i <;> cases hw : w i <;> cases hw' : w' i <;> simp_all
    _ ≤ ∑ t ∈ Finset.range (ρ + 1), (Finset.powersetCard t (Finset.univ : Finset (Fin k))).card :=
        Finset.card_biUnion_le
    _ = _ := by simp [Finset.card_powersetCard]

lemma exists_far {k : ℕ} (ws : List ((Fin k → Bool) × ℕ))
    (h : (ws.map (fun p => ∑ t ∈ Finset.range (p.2 + 1), k.choose t)).sum < 2 ^ k) :
    ∃ w : Fin k → Bool, ∀ p ∈ ws, p.2 < hammingDist p.1 w := by
  have key : ∀ ws : List ((Fin k → Bool) × ℕ),
      (ws.foldr (fun p acc => Finset.univ.filter (fun w => hammingDist p.1 w ≤ p.2) ∪ acc) ∅).card ≤
        (ws.map (fun p => ∑ t ∈ Finset.range (p.2 + 1), k.choose t)).sum := by
    intro ws
    induction ws with
    | nil => simp
    | cons p l ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add (ball_card p.1 p.2) ih)
  have mem : ∀ ws : List ((Fin k → Bool) × ℕ), ∀ w, ∀ p ∈ ws, hammingDist p.1 w ≤ p.2 →
      w ∈ ws.foldr (fun p acc => Finset.univ.filter (fun w => hammingDist p.1 w ≤ p.2) ∪ acc) ∅ := by
    intro ws w
    induction ws with
    | nil => simp
    | cons a l ih =>
      intro p hp hd
      simp only [List.foldr_cons, Finset.mem_union]
      rcases List.mem_cons.mp hp with rfl | hp
      · left; simp [hd]
      · right; exact ih p hp hd
  have hlt : (ws.foldr (fun p acc => Finset.univ.filter (fun w => hammingDist p.1 w ≤ p.2) ∪ acc) ∅).card <
      (Finset.univ : Finset (Fin k → Bool)).card := by
    rw [Finset.card_univ]
    simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt (key ws) h
  obtain ⟨w, -, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨w, fun p hp => ?_⟩
  by_contra hc
  exact hw (mem ws w p hp (not_lt.mp hc))

theorem gilbert (k : ℕ) (s : Fin (e + 1) → ℕ)
    (hs : ∀ i : Fin (e + 1), 0 < s i →
      (∑ j ∈ Finset.univ.filter (fun j : Fin (e + 1) => j < i),
        s j * (∑ t ∈ Finset.range ((e - j.val) + (e - i.val) + 1), Nat.choose k t)) +
      (s i - 1) * (∑ t ∈ Finset.range ((e - i.val) + (e - i.val) + 1), Nat.choose k t) < 2 ^ k) :
    ∃ L : List (Fin (e + 1) × (Fin k → Bool)), L.Pairwise good ∧
      ∀ j, L.countP (fun c => decide (c.1 = j)) = s j := by
  have outer : ∀ n : ℕ, n ≤ e + 1 → ∃ L : List (Fin (e + 1) × (Fin k → Bool)), L.Pairwise good ∧
      ∀ j, L.countP (fun c => decide (c.1 = j)) = if j.val < n then s j else 0 := by
    intro n
    induction n with
    | zero => intro _; exact ⟨[], by simp, by simp⟩
    | succ n ih =>
      intro hn
      obtain ⟨L0, hL0, hc0⟩ := ih (by omega)
      let I : Fin (e + 1) := ⟨n, by omega⟩
      have inner : ∀ m : ℕ, m ≤ s I → ∃ L : List (Fin (e + 1) × (Fin k → Bool)), L.Pairwise good ∧
          ∀ j, L.countP (fun c => decide (c.1 = j)) =
            if j.val < n then s j else if j = I then m else 0 := by
        intro m
        induction m with
        | zero =>
          intro _
          refine ⟨L0, hL0, fun j => ?_⟩
          rw [hc0]
          split_ifs <;> rfl
        | succ m ihm =>
          intro hm
          obtain ⟨L, hL, hc⟩ := ihm (by omega)
          have hsI : 0 < s I := by omega
          have hbound := hs I hsI
          obtain ⟨w, hw⟩ := exists_far (L.map (fun d => (d.2, (e - d.1.val) + (e - I.val)))) (by
            rw [List.map_map]
            have hsum := list_sum_cnt L
              (fun j => ∑ t ∈ Finset.range ((e - j.val) + (e - I.val) + 1), k.choose t)
            refine lt_of_le_of_lt (le_of_eq hsum) (lt_of_le_of_lt ?_ hbound)
            rw [Finset.sum_congr rfl (fun j _ => by rw [hc j])]
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (e + 1) => j < I)]
            apply Nat.add_le_add
            · apply le_of_eq
              apply Finset.sum_congr rfl
              intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              rw [if_pos (by simpa [Fin.lt_def, I] using hj)]
            · calc _ = m * (∑ t ∈ Finset.range ((e - I.val) + (e - I.val) + 1), k.choose t) := by
                    rw [Finset.sum_eq_single I]
                    · simp [I]
                    · intro j hj hne
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
                      rw [if_neg (by simp [Fin.le_def, I] at hj ⊢; omega), if_neg hne]
                      simp
                    · intro h; simp at h
                _ ≤ _ := Nat.mul_le_mul_right _ (by omega))
          refine ⟨(I, w) :: L, ?_, fun j => ?_⟩
          · refine List.Pairwise.cons (fun d hd => ?_) hL
            have := hw _ (List.mem_map.mpr ⟨d, hd, rfl⟩)
            unfold good
            simp only at this ⊢
            rw [hammingDist_comm]
            omega
          · rw [List.countP_cons, hc]
            by_cases h1 : j.val < n <;> by_cases h2 : j = I <;> simp_all [Fin.ext_iff, I] <;> omega
      obtain ⟨L, hL, hc⟩ := inner (s I) le_rfl
      refine ⟨L, hL, fun j => ?_⟩
      rw [hc]
      by_cases h1 : j.val < n
      · rw [if_pos h1, if_pos (by omega)]
      · by_cases h2 : j = I
        · rw [if_neg h1, if_pos h2, if_pos (by rw [h2]; simp [I]), h2]
        · rw [if_neg h1, if_neg h2, if_neg]
          intro h
          apply h2
          ext
          simp only [I]
          omega
  obtain ⟨L, hL, hc⟩ := outer (e + 1) le_rfl
  exact ⟨L, hL, fun j => by rw [hc]; simp [j.isLt]⟩

theorem final : ∀ (e k : ℕ) (s : Fin (e + 1) → ℕ),
    (∀ i : Fin (e + 1), 0 < s i →
      (∑ j ∈ Finset.univ.filter (fun j : Fin (e + 1) => j < i),
        s j * (∑ t ∈ Finset.range ((e - j.val) + (e - i.val) + 1), Nat.choose k t)) +
      (s i - 1) * (∑ t ∈ Finset.range ((e - i.val) + (e - i.val) + 1), Nat.choose k t) < 2 ^ k) →
    Win k s := by
  intro e k s hs
  obtain ⟨L, hL, hc⟩ := gilbert k s hs
  have : s = fun i => L.countP (fun c => decide (c.1 = i)) := funext fun j => (hc j).symm
  rw [this]
  exact win_code k L hL

end W7c

end OMA.P_mo_165093_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_165093_R1_H1_R1.H1 := by
  intro e k s hs
  exact OMA.P_mo_165093_R1_H1_R1_H1.final e k s hs
