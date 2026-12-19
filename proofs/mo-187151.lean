import OMAStatements.S_mo_187151
import Mathlib

-- Credit: @dzako

/-!
Disproof of mo-187151: Topological pressure for subshifts on a countable alphabet
Source: https://mathoverflow.net/questions/187151

On the countably infinite discrete alphabet `A = ℕ`, consider the closed shift-invariant subshift
`X0 ⊆ ℕ^ℤ` in which `0` and `1` may follow any symbol (`[a] → 0`, `[a] → 1`, history length `1`),
while each symbol `m ≥ 2` is allowed at position `j` if and only if it is immediately preceded by
`1` followed by `m` zeros (`1 0^m → m`, history length `m + 1`).

1. `X0` is characterized by avoiding the countable list `F0` of nonempty forbidden words `pref ++ [m]`
   (`m ≥ 2`, `|pref| = m + 1`, `pref ≠ 1 0^m`).
2. `X0` is characterized by matching the countable transition list `T0`, with finite per-symbol
   history bound `N(a₁) = a₁`.
3. `X0` satisfies the history-free mixing condition via bridges `1 0^{d-1}` (or `[]`).

For the locally Hölder zero potential `φ ≡ 0` (Gurevich / topological entropy):
* Every finite upper approximation `upperShift F0 (n + 1)` leaves all symbols `≥ symBound n`
  completely unconstrained, giving infinitely many `L`-periodic loops at `symBound n` for every
  `L ≥ 2`, hence `gurevichPressure 0 (upperShift F0 (n + 1)) = ⊤` for all `n`.
* Every finite lower approximation `lowerShift T0 (n + 1)` lies inside `X0` and uses only symbols
  `≤ n + 2`. Recording the first `n + 3` symbols together with the ternary mask `{0, 1, ≥ 2}^L`
  uniquely determines every admissible word of length `L` (since any entry `x_j ≥ 2` at `j ≥ n + 3`
  equals the number of consecutive zeros separating `j` from the preceding `1`), giving at most
  `(n + 3)^(n + 3) * 3^L` admissible words of length `L`, so
  `topPressure 0 (lowerShift T0 (n + 1)) ≤ log 6 < ⊤` for all `n`.

Hence `lim_{n → ∞} P_0(X^n, σ) = ⊤` cannot equal `lim_{n → ∞} P_0(X_n, σ) ≤ log 6`.
-/

namespace DisproofMo187151

open OMA.S_mo_187151
open scoped ENNReal Topology

/-! ### Section 1: Basic API for `wordAt` and `shift` -/

@[simp] lemma wordAt_length {A : Type} (x : ℤ → A) (j : ℤ) (len : ℕ) :
    (wordAt x j len).length = len := by
  simp [wordAt]

lemma wordAt_getElem? {A : Type} (x : ℤ → A) (j : ℤ) (len k : ℕ) (hk : k < len) :
    (wordAt x j len)[k]? = some (x (j + (k : ℤ))) := by
  rw [wordAt, List.getElem?_map (f := fun m : ℕ => x (j + (m : ℤ))), List.getElem?_range hk]
  rfl

@[simp] lemma wordAt_getElem {A : Type} (x : ℤ → A) (j : ℤ) (len k : ℕ)
    (hk : k < (wordAt x j len).length) :
    (wordAt x j len)[k] = x (j + (k : ℤ)) := by
  have hk' : k < len := by simpa using hk
  have h := wordAt_getElem? x j len k hk'
  rw [List.getElem?_eq_getElem hk] at h
  injection h

lemma wordAt_one {A : Type} (x : ℤ → A) (j : ℤ) :
    wordAt x j 1 = [x j] := by
  apply List.ext_getElem
  · simp
  · intro i h1 _
    have hi : i = 0 := by simp at h1; omega
    subst hi
    simp

lemma wordAt_append {A : Type} (x : ℤ → A) (j : ℤ) (a b : ℕ) :
    wordAt x j (a + b) = wordAt x j a ++ wordAt x (j + (a : ℤ)) b := by
  apply List.ext_getElem
  · simp
  · intro i h1 _
    rw [wordAt_getElem]
    by_cases hi : i < a
    · rw [List.getElem_append_left (by simpa using hi), wordAt_getElem]
    · rw [List.getElem_append_right (by simp; omega)]
      have hsub : i - (wordAt x j a).length = i - a := by simp
      simp only [wordAt_getElem, hsub]
      congr 1
      omega

lemma shift_iterate_apply {A : Type} (k : ℕ) (x : ℤ → A) (i : ℤ) :
    ((shift^[k]) x) i = x (i + (k : ℤ)) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [shift]
    congr 1
    omega

/-! ### Section 2: The locally Markov subshift `X0 ⊆ (ℤ → ℕ)` -/

def X0 : Set (ℤ → ℕ) :=
  {x : ℤ → ℕ | ∀ j : ℤ, 2 ≤ x j →
    x (j - (x j : ℤ) - 1) = 1 ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ x j → x (j - (k : ℤ)) = 0}

def T0 (idx : ℕ) : List ℕ × ℕ :=
  if idx % 3 = 0 then ([idx / 3], 0)
  else if idx % 3 = 1 then ([idx / 3], 1)
  else (1 :: List.replicate (idx / 3 + 2) 0, idx / 3 + 2)

def BadPair (p : ℕ × List ℕ) : Prop :=
  2 ≤ p.1 ∧ p.2.length = p.1 + 1 ∧ p.2 ≠ 1 :: List.replicate p.1 0

lemma badPair_nonempty : Nonempty {p : ℕ × List ℕ // BadPair p} :=
  ⟨⟨(2, [0, 0, 0]), ⟨by omega, by simp, by decide⟩⟩⟩

noncomputable def enumBad : ℕ → {p : ℕ × List ℕ // BadPair p} :=
  have : Nonempty {p : ℕ × List ℕ // BadPair p} := badPair_nonempty
  Classical.choose (exists_surjective_nat {p : ℕ × List ℕ // BadPair p})

lemma enumBad_surj : Function.Surjective enumBad := by
  have : Nonempty {p : ℕ × List ℕ // BadPair p} := badPair_nonempty
  exact Classical.choose_spec (exists_surjective_nat {p : ℕ × List ℕ // BadPair p})

noncomputable def F0 (i : ℕ) : List ℕ :=
  (enumBad i).1.2 ++ [(enumBad i).1.1]

lemma x0_nonempty : X0.Nonempty :=
  ⟨fun _ => 0, fun _ hj => by simp at hj⟩

lemma x0_isClosed [TopologicalSpace ℕ] [DiscreteTopology ℕ] : IsClosed X0 := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  have hx' : ∃ j : ℤ, 2 ≤ x j ∧
      ¬ (x (j - (x j : ℤ) - 1) = 1 ∧ ∀ k : ℕ, 1 ≤ k → k ≤ x j → x (j - (k : ℤ)) = 0) := by
    by_contra hall
    apply hx
    intro j hj2
    by_contra hnot
    exact hall ⟨j, hj2, hnot⟩
  rcases hx' with ⟨j, hj2, hnot⟩
  let S : Finset ℤ := Finset.Icc (j - (x j : ℤ) - 1) j
  refine ⟨{y : ℤ → ℕ | ∀ i ∈ S, y i = x i}, ?_, ?_, fun _ _ => rfl⟩
  · intro y hy hyX
    have hj_mem : j ∈ S := by simp only [S, Finset.mem_Icc]; omega
    have hyj : y j = x j := hy j hj_mem
    rcases hyX j (by omega) with ⟨h1, h0⟩
    rw [hyj] at h1 h0
    apply hnot
    refine ⟨?_, ?_⟩
    · have hm : j - (x j : ℤ) - 1 ∈ S := by simp only [S, Finset.mem_Icc]; omega
      rw [← hy _ hm]; exact h1
    · intro k hk1 hk2
      have hkm : j - (k : ℤ) ∈ S := by simp only [S, Finset.mem_Icc]; omega
      rw [← hy _ hkm]; exact h0 k hk1 hk2
  · have h_eq : {y : ℤ → ℕ | ∀ i ∈ S, y i = x i} = ⋂ i ∈ S, (fun y : ℤ → ℕ => y i) ⁻¹' {x i} := by
      ext y; simp
    rw [h_eq]
    exact isOpen_biInter_finset fun i _ => (isOpen_discrete {x i}).preimage (continuous_apply i)

lemma x0_shift_inv (x : ℤ → ℕ) : x ∈ X0 ↔ shift x ∈ X0 := by
  constructor
  · intro hx j hj
    have hx' := hx (j + 1) hj
    simp only [shift] at hj ⊢
    refine ⟨?_, ?_⟩
    · have heq : j + 1 - (x (j + 1) : ℤ) - 1 = j - (x (j + 1) : ℤ) - 1 + 1 := by omega
      rw [← heq]; exact hx'.1
    · intro k hk1 hk2
      have heq : j + 1 - (k : ℤ) = j - (k : ℤ) + 1 := by omega
      rw [← heq]; exact hx'.2 k hk1 hk2
  · intro hx j hj
    have hj' : 2 ≤ shift x (j - 1) := by simpa [shift] using hj
    have hx' := hx (j - 1) hj'
    simp only [shift] at hx'
    have hsub : j - 1 + 1 = j := by omega
    rw [hsub] at hx'
    refine ⟨?_, ?_⟩
    · have heq : j - 1 - (x j : ℤ) - 1 + 1 = j - (x j : ℤ) - 1 := by omega
      rw [← heq]; exact hx'.1
    · intro k hk1 hk2
      have heq : j - 1 - (k : ℤ) + 1 = j - (k : ℤ) := by omega
      rw [← heq]; exact hx'.2 k hk1 hk2

lemma prefix_eq_of_mem_x0 {x : ℤ → ℕ} (hx : x ∈ X0) {j : ℤ} {m : ℕ}
    (hm2 : 2 ≤ m) (hxm : x j = m) :
    wordAt x (j - (m : ℤ) - 1) (m + 1) = 1 :: List.replicate m 0 := by
  rcases hx j (by omega) with ⟨h1, h0⟩
  rw [hxm] at h1 h0
  apply List.ext_getElem
  · simp
  · intro i hi1 _
    have hi_lt : i < m + 1 := by simpa using hi1
    rw [wordAt_getElem]
    cases i with
    | zero =>
      simp [h1]
    | succ i' =>
      have hi' : i' < m := by omega
      simp only [List.getElem_cons_succ, List.getElem_replicate]
      have hk1 : 1 ≤ m - i' := by omega
      have hk2 : m - i' ≤ m := by omega
      have heq : j - (m : ℤ) - 1 + ((i' + 1 : ℕ) : ℤ) = j - ((m - i' : ℕ) : ℤ) := by omega
      rw [heq]
      exact h0 (m - i') hk1 hk2

lemma cond_of_prefix_eq {x : ℤ → ℕ} {j : ℤ} {m : ℕ}
    (hw : wordAt x (j - (m : ℤ) - 1) (m + 1) = 1 :: List.replicate m 0) :
    x (j - (m : ℤ) - 1) = 1 ∧ ∀ k : ℕ, 1 ≤ k → k ≤ m → x (j - (k : ℤ)) = 0 := by
  constructor
  · have h0 := congrArg (fun l => l[0]?) hw
    rw [wordAt_getElem? _ _ _ _ (by omega)] at h0
    simpa using h0
  · intro k hk1 hk2
    have hidx : m + 1 - k < m + 1 := by omega
    have hk_eq := congrArg (fun l => l[m + 1 - k]?) hw
    rw [wordAt_getElem? _ _ _ _ hidx] at hk_eq
    have hpos : m + 1 - k = (m - k) + 1 := by omega
    have hlt : m - k < m := by omega
    have hrhs : (1 :: List.replicate m 0)[m + 1 - k]? = some 0 := by
      rw [hpos]; simp [hlt]
    rw [hrhs] at hk_eq
    injection hk_eq with hval
    have hij : j - (m : ℤ) - 1 + ((m + 1 - k : ℕ) : ℤ) = j - (k : ℤ) := by omega
    rw [hij] at hval
    exact hval

lemma F0_ne_nil (i : ℕ) : F0 i ≠ [] := by
  simp [F0]

lemma x0_iff_F0 (x : ℤ → ℕ) : x ∈ X0 ↔ ∀ i : ℕ, ¬ OccursIn (F0 i) x := by
  constructor
  · intro hx i ⟨p, hp⟩
    let m := (enumBad i).1.1
    let pref := (enumBad i).1.2
    rcases (enumBad i).2 with ⟨hm2, hlen, hne⟩
    have htot_len : (F0 i).length = (m + 1) + 1 := by simp [F0, m, hlen]
    rw [htot_len, wordAt_append] at hp
    have hlen_eq : (wordAt x p (m + 1)).length = pref.length := by
      rw [wordAt_length]; exact hlen.symm
    have h1 : wordAt x p (m + 1) = pref ∧ wordAt x (p + ((m + 1 : ℕ) : ℤ)) 1 = [m] :=
      List.append_inj hp hlen_eq
    have hxm : x (p + ((m + 1 : ℕ) : ℤ)) = m := by
      rw [wordAt_one] at h1
      simpa using h1.2
    have hp_eq : p = (p + ((m + 1 : ℕ) : ℤ)) - (m : ℤ) - 1 := by omega
    have hgood := prefix_eq_of_mem_x0 hx hm2 hxm
    rw [← hp_eq, h1.1] at hgood
    exact hne hgood
  · intro hno j hj2
    let m := x j
    let pref := wordAt x (j - (m : ℤ) - 1) (m + 1)
    by_cases hpref : pref = 1 :: List.replicate m 0
    · exact cond_of_prefix_eq hpref
    · exfalso
      have hbad : BadPair (m, pref) := ⟨hj2, wordAt_length _ _ _, hpref⟩
      rcases enumBad_surj ⟨(m, pref), hbad⟩ with ⟨i, hi⟩
      apply hno i
      refine ⟨j - (m : ℤ) - 1, ?_⟩
      have hF : F0 i = pref ++ [m] := by simp [F0, hi]
      rw [hF]
      have hlen : (pref ++ [m]).length = (m + 1) + 1 := by simp [pref]
      rw [hlen, wordAt_append]
      congr 1
      have heq : j - (m : ℤ) - 1 + ((m + 1 : ℕ) : ℤ) = j := by omega
      rw [heq, wordAt_one]

lemma T0_fst_ne_nil (m : ℕ) : (T0 m).1 ≠ [] := by
  unfold T0; split_ifs <;> simp

lemma x0_iff_T0 (x : ℤ → ℕ) : x ∈ X0 ↔ ∀ j : ℤ, ∃ m : ℕ, MatchesTransAt (T0 m) x j := by
  constructor
  · intro hx j
    by_cases h0 : x j = 0
    · refine ⟨3 * x (j - 1), ?_⟩
      have hm1 : (3 * x (j - 1)) % 3 = 0 := by omega
      have hm2 : (3 * x (j - 1)) / 3 = x (j - 1) := by omega
      simp [MatchesTransAt, T0, hm1, hm2, wordAt_one, h0]
    · by_cases h1 : x j = 1
      · refine ⟨3 * x (j - 1) + 1, ?_⟩
        have hm1 : (3 * x (j - 1) + 1) % 3 = 1 := by omega
        have hm2 : (3 * x (j - 1) + 1) / 3 = x (j - 1) := by omega
        simp [MatchesTransAt, T0, hm1, hm2, wordAt_one, h1]
      · have hj2 : 2 ≤ x j := by omega
        refine ⟨3 * (x j - 2) + 2, ?_⟩
        have hm0 : (3 * (x j - 2) + 2) % 3 ≠ 0 := by omega
        have hm1 : (3 * (x j - 2) + 2) % 3 ≠ 1 := by omega
        have hm2 : (3 * (x j - 2) + 2) / 3 + 2 = x j := by omega
        have hT : T0 (3 * (x j - 2) + 2) = (1 :: List.replicate (x j) 0, x j) := by
          unfold T0; rw [if_neg hm0, if_neg hm1]; simp [hm2]
        rw [hT]
        refine ⟨by simp, ?_, rfl⟩
        have hij : j - ((1 :: List.replicate (x j) 0).length : ℤ) = j - (x j : ℤ) - 1 := by
          simp; omega
        rw [hij]
        simpa using prefix_eq_of_mem_x0 hx hj2 rfl
  · intro hT j hj2
    rcases hT j with ⟨idx, _, hpref, hval⟩
    unfold T0 at hpref hval
    split_ifs at hpref hval with c0 c1
    · simp at hval; omega
    · simp at hval; omega
    · simp only at hval hpref
      have hm_eq : idx / 3 + 2 = x j := hval.symm
      rw [hm_eq] at hpref
      have hlen : (1 :: List.replicate (x j) 0).length = x j + 1 := by simp
      rw [hlen] at hpref
      have hij : j - ((x j + 1 : ℕ) : ℤ) = j - (x j : ℤ) - 1 := by omega
      rw [hij] at hpref
      exact cond_of_prefix_eq hpref

lemma T0_history_bound (a₁ : ℕ) :
    ∃ N : ℕ, ∀ m : ℕ, (T0 m).2 = a₁ → (T0 m).1.length ≤ N + 1 := by
  refine ⟨a₁, fun m hm => ?_⟩
  unfold T0 at hm ⊢
  split_ifs at hm ⊢
  · simp
  · simp
  · simp only at hm ⊢; simp [hm]

/-! ### Section 3: Mixing property (3) for `X0` -/

lemma drop_take_singleton {A : Type} (tot : List A) (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ tot.length) :
    (tot.drop (r - 1)).take 1 = [tot[r - 1]'(by omega)] := by
  apply List.ext_getElem
  · simp; omega
  · intro i _ hi2
    have hi0 : i = 0 := by simp at hi2; omega
    subst hi0
    simp

lemma x0_mixing (u v : List ℕ) (hu : u ≠ []) (_ : v ≠ [])
    (_ : IsAdmissibleWord X0 u) (hv_adm : IsAdmissibleWord X0 v) :
    ∃ w : List ℕ, IsHistoryFreeAllowed T0 u w v := by
  rcases hv_adm with ⟨y, hyX, hyv⟩
  have hu_pos : 1 ≤ u.length := List.length_pos_iff.mpr hu
  by_cases hex : ∃ s : ℕ, s < v.length ∧ 2 ≤ y (s : ℤ) ∧ s < y (s : ℤ) + 1
  · rcases hex with ⟨s₀, hs₀_lt, hys₀_ge, hs₀_small⟩
    let d : ℕ := y (s₀ : ℤ) + 1 - s₀
    have hd_pos : 1 ≤ d := by omega
    let w : List ℕ := 1 :: List.replicate (d - 1) 0
    have hw_len : w.length = d := by simp [w]; omega
    have hy_neg : wordAt y (-(d : ℤ)) d = w := by
      rcases hyX (s₀ : ℤ) hys₀_ge with ⟨h1, h0⟩
      apply List.ext_getElem
      · simp [hw_len]
      · intro i hi1 _
        have hi_d : i < d := by simpa using hi1
        rw [wordAt_getElem]
        cases i with
        | zero =>
          simp only [w, List.getElem_cons_zero]
          have heq : -(d : ℤ) + ((0 : ℕ) : ℤ) = (s₀ : ℤ) - (y (s₀ : ℤ) : ℤ) - 1 := by omega
          rw [heq]; exact h1
        | succ i' =>
          simp only [w, List.getElem_cons_succ, List.getElem_replicate]
          have hk1 : 1 ≤ s₀ + d - 1 - i' := by omega
          have hk2 : s₀ + d - 1 - i' ≤ y (s₀ : ℤ) := by omega
          have heq : -(d : ℤ) + ((i' + 1 : ℕ) : ℤ) = (s₀ : ℤ) - ((s₀ + d - 1 - i' : ℕ) : ℤ) := by
            omega
          rw [heq]; exact h0 _ hk1 hk2
    refine ⟨w, ?_⟩
    intro r hru hrtot
    have htot_len : (u ++ w ++ v).length = u.length + d + v.length := by
      simp [hw_len]; omega
    have hr_lt_tot : r < u.length + d + v.length := by omega
    have hr1 : 1 ≤ r := by omega
    by_cases hrv : r < u.length + d
    · let prev := (u ++ w ++ v)[r - 1]'(by omega)
      by_cases hfirst : r = u.length
      · refine ⟨3 * prev + 1, ?_⟩
        have hm0 : (3 * prev + 1) % 3 ≠ 0 := by omega
        have hm1 : (3 * prev + 1) % 3 = 1 := by omega
        have hm2 : (3 * prev + 1) / 3 = prev := by omega
        have hT : T0 (3 * prev + 1) = ([prev], 1) := by
          unfold T0; rw [if_neg hm0, if_pos hm1]; simp [hm2]
        rw [hT]
        refine ⟨by simp, hr1, drop_take_singleton (u ++ w ++ v) r hr1 (by omega), ?_⟩
        subst hfirst
        rw [List.append_assoc, List.getElem?_append_right (le_refl _)]
        simp [w]
      · refine ⟨3 * prev, ?_⟩
        have hm1 : (3 * prev) % 3 = 0 := by omega
        have hm2 : (3 * prev) / 3 = prev := by omega
        have hT : T0 (3 * prev) = ([prev], 0) := by
          unfold T0; rw [if_pos hm1]; simp [hm2]
        rw [hT]
        refine ⟨by simp, hr1, drop_take_singleton (u ++ w ++ v) r hr1 (by omega), ?_⟩
        have hlt_w : r - u.length < w.length := by omega
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : r - u.length ≠ 0) with ⟨k, hk⟩
        have hk_lt : k < (List.replicate (d - 1) 0).length := by simp [w] at hlt_w ⊢; omega
        rw [List.append_assoc, List.getElem?_append_right hru, List.getElem?_append_left hlt_w, hk]
        simp only [w, List.getElem?_cons_succ, List.getElem?_eq_getElem hk_lt, List.getElem_replicate]
    · let s := r - (u.length + d)
      have hs_lt : s < v.length := by omega
      have hr_eq : r = u.length + d + s := by omega
      have hwv_eq : w ++ v = wordAt y (-(d : ℤ)) (d + v.length) := by
        rw [wordAt_append, hy_neg]
        have heq : -(d : ℤ) + (d : ℤ) = 0 := by omega
        rw [heq, hyv]
      have htot_r : (u ++ w ++ v)[r]'hrtot = y (s : ℤ) := by
        have h1 : (u ++ w ++ v)[r]'hrtot = (w ++ v)[d + s]'(by simp [hw_len, hs_lt]) := by
          simp only [List.append_assoc, hr_eq]
          rw [List.getElem_append_right (by omega)]
          congr 1; omega
        rw [h1]
        have h2 : (w ++ v)[d + s]'(by simp [hw_len, hs_lt]) =
            (wordAt y (-(d : ℤ)) (d + v.length))[d + s]'(by simp [hs_lt]) := by
          congr 1
        rw [h2, wordAt_getElem]
        congr 1; omega
      let prev := (u ++ w ++ v)[r - 1]'(by omega)
      by_cases hy0 : y (s : ℤ) = 0
      · refine ⟨3 * prev, ?_⟩
        have hm1 : (3 * prev) % 3 = 0 := by omega
        have hm2 : (3 * prev) / 3 = prev := by omega
        have hT : T0 (3 * prev) = ([prev], 0) := by
          unfold T0; rw [if_pos hm1]; simp [hm2]
        rw [hT]
        refine ⟨by simp, hr1, drop_take_singleton (u ++ w ++ v) r hr1 (by omega), ?_⟩
        rw [List.getElem?_eq_getElem hrtot, htot_r, hy0]
      · by_cases hy1 : y (s : ℤ) = 1
        · refine ⟨3 * prev + 1, ?_⟩
          have hm0 : (3 * prev + 1) % 3 ≠ 0 := by omega
          have hm1 : (3 * prev + 1) % 3 = 1 := by omega
          have hm2 : (3 * prev + 1) / 3 = prev := by omega
          have hT : T0 (3 * prev + 1) = ([prev], 1) := by
            unfold T0; rw [if_neg hm0, if_pos hm1]; simp [hm2]
          rw [hT]
          refine ⟨by simp, hr1, drop_take_singleton (u ++ w ++ v) r hr1 (by omega), ?_⟩
          rw [List.getElem?_eq_getElem hrtot, htot_r, hy1]
        · have hys2 : 2 ≤ y (s : ℤ) := by omega
          let b := y (s : ℤ)
          have hb_le : b + 1 ≤ d + s := by
            by_contra hgt
            rcases hyX (s₀ : ℤ) hys₀_ge with ⟨h1_s0, _⟩
            rcases hyX (s : ℤ) hys2 with ⟨_, h0_s⟩
            have hk1 : 1 ≤ s + d := by omega
            have hk2 : s + d ≤ b := by omega
            have hz0 : y ((s : ℤ) - ((s + d : ℕ) : ℤ)) = 0 := h0_s (s + d) hk1 hk2
            have heq1 : (s : ℤ) - ((s + d : ℕ) : ℤ) = -(d : ℤ) := by omega
            have heq2 : (s₀ : ℤ) - (y (s₀ : ℤ) : ℤ) - 1 = -(d : ℤ) := by omega
            rw [heq1] at hz0
            rw [heq2] at h1_s0
            omega
          refine ⟨3 * (b - 2) + 2, ?_⟩
          have hm0 : (3 * (b - 2) + 2) % 3 ≠ 0 := by omega
          have hm1 : (3 * (b - 2) + 2) % 3 ≠ 1 := by omega
          have hm2 : (3 * (b - 2) + 2) / 3 + 2 = b := by omega
          have hT : T0 (3 * (b - 2) + 2) = (1 :: List.replicate b 0, b) := by
            unfold T0; rw [if_neg hm0, if_neg hm1]; simp [hm2]
          rw [hT]
          have hlen_b : (1 :: List.replicate b 0).length = b + 1 := by simp
          rw [hlen_b]
          refine ⟨by simp, by omega, ?_, ?_⟩
          · have hpref_y := prefix_eq_of_mem_x0 hyX hys2 (rfl : y (s : ℤ) = b)
            rw [← hpref_y]
            apply List.ext_getElem
            · simp; omega
            · intro i _ hi2
              have hi_lt : i < b + 1 := by simpa using hi2
              rw [List.getElem_take, List.getElem_drop, wordAt_getElem]
              have hpos_wv : r - (b + 1) + i = u.length + (d + s - (b + 1) + i) := by omega
              have h1 : (u ++ w ++ v)[r - (b + 1) + i]'(by omega) =
                  (w ++ v)[d + s - (b + 1) + i]'(by simp [hw_len]; omega) := by
                simp only [List.append_assoc, hpos_wv]
                rw [List.getElem_append_right (by omega)]
                congr 1; omega
              rw [h1]
              have h2 : (w ++ v)[d + s - (b + 1) + i]'(by simp [hw_len]; omega) =
                  (wordAt y (-(d : ℤ)) (d + v.length))[d + s - (b + 1) + i]'(by simp; omega) := by
                congr 1
              rw [h2, wordAt_getElem]
              congr 1; omega
          · rw [List.getElem?_eq_getElem hrtot, htot_r]
  · refine ⟨[], ?_⟩
    intro r hru hrtot
    have htot_len : (u ++ [] ++ v).length = u.length + v.length := by simp
    have hr1 : 1 ≤ r := by omega
    let s := r - u.length
    have hs_lt : s < v.length := by omega
    have hr_eq : r = u.length + s := by omega
    have htot_r : (u ++ [] ++ v)[r]'hrtot = y (s : ℤ) := by
      have h1 : (u ++ [] ++ v)[r]'hrtot = v[s]'hs_lt := by
        simp only [List.append_nil, hr_eq]
        rw [List.getElem_append_right (by omega)]
        congr 1; omega
      rw [h1]
      have h2 : v[s]'hs_lt = (wordAt y 0 v.length)[s]'(by simp [hs_lt]) := by
        congr 1; exact hyv.symm
      rw [h2, wordAt_getElem]
      simp
    let prev := (u ++ [] ++ v)[r - 1]'(by omega)
    by_cases hy0 : y (s : ℤ) = 0
    · refine ⟨3 * prev, ?_⟩
      have hm1 : (3 * prev) % 3 = 0 := by omega
      have hm2 : (3 * prev) / 3 = prev := by omega
      have hT : T0 (3 * prev) = ([prev], 0) := by
        unfold T0; rw [if_pos hm1]; simp [hm2]
      rw [hT]
      refine ⟨by simp, hr1, drop_take_singleton (u ++ [] ++ v) r hr1 (by omega), ?_⟩
      rw [List.getElem?_eq_getElem hrtot, htot_r, hy0]
    · by_cases hy1 : y (s : ℤ) = 1
      · refine ⟨3 * prev + 1, ?_⟩
        have hm0 : (3 * prev + 1) % 3 ≠ 0 := by omega
        have hm1 : (3 * prev + 1) % 3 = 1 := by omega
        have hm2 : (3 * prev + 1) / 3 = prev := by omega
        have hT : T0 (3 * prev + 1) = ([prev], 1) := by
          unfold T0; rw [if_neg hm0, if_pos hm1]; simp [hm2]
        rw [hT]
        refine ⟨by simp, hr1, drop_take_singleton (u ++ [] ++ v) r hr1 (by omega), ?_⟩
        rw [List.getElem?_eq_getElem hrtot, htot_r, hy1]
      · have hys2 : 2 ≤ y (s : ℤ) := by omega
        let b := y (s : ℤ)
        have hb_le : b + 1 ≤ s := by
          by_contra hlt
          exact hex ⟨s, hs_lt, hys2, by omega⟩
        refine ⟨3 * (b - 2) + 2, ?_⟩
        have hm0 : (3 * (b - 2) + 2) % 3 ≠ 0 := by omega
        have hm1 : (3 * (b - 2) + 2) % 3 ≠ 1 := by omega
        have hm2 : (3 * (b - 2) + 2) / 3 + 2 = b := by omega
        have hT : T0 (3 * (b - 2) + 2) = (1 :: List.replicate b 0, b) := by
          unfold T0; rw [if_neg hm0, if_neg hm1]; simp [hm2]
        rw [hT]
        have hlen_b : (1 :: List.replicate b 0).length = b + 1 := by simp
        rw [hlen_b]
        refine ⟨by simp, by omega, ?_, ?_⟩
        · have hpref_y := prefix_eq_of_mem_x0 hyX hys2 (rfl : y (s : ℤ) = b)
          rw [← hpref_y]
          apply List.ext_getElem
          · simp; omega
          · intro i _ hi2
            have hi_lt : i < b + 1 := by simpa using hi2
            rw [List.getElem_take, List.getElem_drop, wordAt_getElem]
            have hpos_v : r - (b + 1) + i = u.length + (s - (b + 1) + i) := by omega
            have h1 : (u ++ [] ++ v)[r - (b + 1) + i]'(by omega) = v[s - (b + 1) + i]'(by omega) := by
              simp only [List.append_nil, hpos_v]
              rw [List.getElem_append_right (by omega)]
              congr 1; omega
            rw [h1]
            have h2 : v[s - (b + 1) + i]'(by omega) =
                (wordAt y 0 v.length)[s - (b + 1) + i]'(by simp; omega) := by
              congr 1; exact hyv.symm
            rw [h2, wordAt_getElem]
            congr 1; omega
        · rw [List.getElem?_eq_getElem hrtot, htot_r]

lemma isLocallyMarkov_X0 [TopologicalSpace ℕ] [DiscreteTopology ℕ] :
    IsLocallyMarkovSubshift X0 F0 T0 :=
  ⟨x0_nonempty, x0_isClosed, x0_shift_inv, ⟨F0_ne_nil, x0_iff_F0⟩,
    ⟨T0_fst_ne_nil, x0_iff_T0, T0_history_bound⟩, x0_mixing⟩

/-! ### Section 4: `gurevichPressure 0 (upperShift F0 (n + 1)) = ⊤` -/

def zeroPot : (ℤ → ℕ) → ℝ := fun _ => 0

lemma isLocallyHolder_zeroPot : IsLocallyHolder zeroPot :=
  ⟨0, 1 / 2, le_rfl, by norm_num, by norm_num, fun _ _ _ _ _ => by simp [zeroPot]⟩

@[simp] lemma birkhoffSum_zeroPot (L : ℕ) (x : ℤ → ℕ) :
    OMA.S_mo_187151.birkhoffSum zeroPot L x = 0 := by
  simp [OMA.S_mo_187151.birkhoffSum, zeroPot]

lemma list_head_le_foldr_max (l : List ℕ) (hne : l ≠ []) :
    l[0]'(List.length_pos_iff.mpr hne) ≤ l.foldr max 0 := by
  cases l with
  | nil => contradiction
  | cons a tl => simp

noncomputable def symBound (n : ℕ) : ℕ :=
  (Finset.range (n + 1)).sup (fun i => (F0 i).foldr max 0) + 2

lemma f0_head_lt_symBound {n i : ℕ} (hi : i < n + 1) :
    (F0 i)[0]'(List.length_pos_iff.mpr (F0_ne_nil i)) < symBound n := by
  have h1 := list_head_le_foldr_max (F0 i) (F0_ne_nil i)
  have h2 : (F0 i).foldr max 0 ≤ (Finset.range (n + 1)).sup (fun k => (F0 k).foldr max 0) :=
    Finset.le_sup (f := fun k => (F0 k).foldr max 0) (Finset.mem_range.mpr hi)
  unfold symBound
  omega

lemma mem_upperShift_of_ge_symBound {n : ℕ} {x : ℤ → ℕ} (hx : ∀ j : ℤ, symBound n ≤ x j) :
    x ∈ upperShift F0 (n + 1) := by
  intro i hi ⟨p, hp⟩
  have hlen : 0 < (F0 i).length := List.length_pos_iff.mpr (F0_ne_nil i)
  have h0 := congrArg (fun l => l[0]?) hp
  rw [wordAt_getElem? _ _ _ _ hlen, List.getElem?_eq_getElem hlen] at h0
  injection h0 with hval
  have hlt := f0_head_lt_symBound hi
  have hge := hx (p + ((0 : ℕ) : ℤ))
  omega

def loopWitness (B L k : ℕ) : ℤ → ℕ :=
  fun j => if j % (L : ℤ) = 0 then B else B + 1 + k

lemma loopWitness_mem_upper (n L k : ℕ) :
    loopWitness (symBound n) L k ∈ upperShift F0 (n + 1) := by
  apply mem_upperShift_of_ge_symBound
  intro j
  unfold loopWitness
  split_ifs <;> omega

lemma loopWitness_periodic (B L k : ℕ) :
    (shift^[L]) (loopWitness B L k) = loopWitness B L k := by
  ext j
  rw [shift_iterate_apply]
  unfold loopWitness
  have hmod : (j + (L : ℤ)) % (L : ℤ) = j % (L : ℤ) := Int.add_emod_right j (L : ℤ)
  rw [hmod]

lemma loopWitness_zero (B L k : ℕ) :
    loopWitness B L k 0 = B := by
  simp [loopWitness]

lemma loopWitness_inj (B L : ℕ) (hL : 2 ≤ L) :
    Function.Injective (fun k : ℕ => loopWitness B L k) := by
  intro k₁ k₂ heq
  have h1 := congrFun heq 1
  have hmod : (1 : ℤ) % (L : ℤ) ≠ 0 := by
    have hlt : (1 : ℤ) < (L : ℤ) := by omega
    rw [Int.emod_eq_of_lt (by omega) hlt]
    omega
  simp only [loopWitness, hmod, ↓reduceIte] at h1
  omega

lemma loopPartSum_eq_top (n L : ℕ) (hL : 2 ≤ L) :
    loopPartSum zeroPot (upperShift F0 (n + 1)) (symBound n) L = ⊤ := by
  let Sub := {x : ℤ → ℕ // x ∈ upperShift F0 (n + 1) ∧ (shift^[L]) x = x ∧ x 0 = symBound n}
  let emb : ℕ → Sub := fun k =>
    ⟨loopWitness (symBound n) L k,
      loopWitness_mem_upper n L k,
      loopWitness_periodic _ L k,
      loopWitness_zero _ L k⟩
  have hemb_inj : Function.Injective emb := by
    intro k₁ k₂ h
    exact loopWitness_inj (symBound n) L hL (congrArg Subtype.val h)
  have : Infinite Sub := Infinite.of_injective emb hemb_inj
  unfold loopPartSum
  simp only [birkhoffSum_zeroPot, Real.exp_zero, ENNReal.ofReal_one]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

lemma gurevichPressure_upper_eq_top (n : ℕ) :
    gurevichPressure zeroPot (upperShift F0 (n + 1)) = ⊤ := by
  apply eq_top_iff.mpr
  let a0 : {a : ℕ // ∃ x ∈ upperShift F0 (n + 1), x 0 = a} :=
    ⟨symBound n, ⟨loopWitness (symBound n) 2 0, loopWitness_mem_upper n 2 0, rfl⟩⟩
  refine le_trans ?_ (le_ciSup (f := fun a : {a : ℕ // ∃ x ∈ upperShift F0 (n + 1), x 0 = a} =>
    Filter.limsup
      (fun L : ℕ => erealLog (loopPartSum zeroPot (upperShift F0 (n + 1)) a.1 (L + 1)) /
        (((L + 1 : ℕ) : ℝ) : EReal)) Filter.atTop) (OrderTop.bddAbove _) a0)
  have hev : ∀ᶠ L : ℕ in Filter.atTop,
      erealLog (loopPartSum zeroPot (upperShift F0 (n + 1)) a0.1 (L + 1)) /
        (((L + 1 : ℕ) : ℝ) : EReal) = ⊤ := by
    filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    have htop := loopPartSum_eq_top n (L + 1) (by omega)
    simp only [a0, htop, erealLog, ENNReal.top_ne_zero, ↓reduceIte]
    have hpos : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by positivity
    exact EReal.top_div_of_pos_ne_top (by exact_mod_cast hpos) (EReal.coe_ne_top _)
  rw [Filter.limsup_congr hev, Filter.limsup_const]

/-! ### Section 5: `topPressure 0 (lowerShift T0 (n + 1)) ≤ Real.log 6` -/

lemma lowerShift_sub_X0 (n : ℕ) : lowerShift T0 (n + 1) ⊆ X0 := by
  intro x hx
  rw [x0_iff_T0]
  intro j
  rcases hx j with ⟨m, _, hm⟩
  exact ⟨m, hm⟩

lemma zeroSeq_mem_lowerShift (n : ℕ) : (fun _ : ℤ => (0 : ℕ)) ∈ lowerShift T0 (n + 1) := by
  intro j
  refine ⟨0, by omega, ?_⟩
  simp [MatchesTransAt, T0, wordAt_one]

lemma lowerShift_sym_bound (n : ℕ) {x : ℤ → ℕ} (hx : x ∈ lowerShift T0 (n + 1)) (j : ℤ) :
    x j ≤ n + 2 := by
  rcases hx j with ⟨m, hm_lt, _, _, hval⟩
  rw [hval]
  unfold T0
  split_ifs <;> simp
  omega

lemma word_eq_at_of_eq_wordAt {w : List ℕ} {x : ℤ → ℕ} (hw : wordAt x 0 w.length = w)
    {k : ℕ} (hk : k < w.length) :
    w[k]'hk = x (k : ℤ) := by
  have h := congrArg (fun l => l[k]?) hw
  rw [wordAt_getElem? _ _ _ _ hk, List.getElem?_eq_getElem hk] at h
  injection h with hv
  simpa using hv.symm

def encodeWord (n L : ℕ)
    (w : {w : List ℕ // w.length = L ∧ IsAdmissibleWord (lowerShift T0 (n + 1)) w}) :
    (Fin (n + 3) → Fin (n + 3)) × (Fin L → Fin 3) :=
  (fun i =>
      if h : (i : ℕ) < L then
        ⟨min (w.1[i.1]'(by rw [w.2.1]; exact h)) (n + 2), by omega⟩
      else ⟨0, by omega⟩,
    fun j =>
      let v := w.1[j.1]'(by rw [w.2.1]; exact j.2)
      if v = 0 then 0 else if v = 1 then 1 else 2)

lemma encodeWord_injective (n L : ℕ) : Function.Injective (encodeWord n L) := by
  intro w₁ w₂ heq
  rcases w₁.2.2 with ⟨x₁, hx₁, hw₁⟩
  rcases w₂.2.2 with ⟨x₂, hx₂, hw₂⟩
  have hx₁X : x₁ ∈ X0 := lowerShift_sub_X0 n hx₁
  have hx₂X : x₂ ∈ X0 := lowerShift_sub_X0 n hx₂
  have hfst := fun i => congrFun (congrArg Prod.fst heq) i
  have hsnd := fun j => congrFun (congrArg Prod.snd heq) j
  apply Subtype.ext
  apply List.ext_getElem
  · rw [w₁.2.1, w₂.2.1]
  · intro j hj1 hj2
    have hjL : j < L := by rwa [w₁.2.1] at hj1
    have hv1 : w₁.1[j]'hj1 = x₁ (j : ℤ) := word_eq_at_of_eq_wordAt hw₁ hj1
    have hv2 : w₂.1[j]'hj2 = x₂ (j : ℤ) := word_eq_at_of_eq_wordAt hw₂ hj2
    rw [hv1, hv2]
    by_cases hj_small : j < n + 3
    · have hf := congrArg Fin.val (hfst ⟨j, hj_small⟩)
      simp only [encodeWord, hjL, ↓reduceDIte] at hf
      have hb1 : x₁ (j : ℤ) ≤ n + 2 := lowerShift_sym_bound n hx₁ (j : ℤ)
      have hb2 : x₂ (j : ℤ) ≤ n + 2 := lowerShift_sym_bound n hx₂ (j : ℤ)
      have hf' : min (x₁ (j : ℤ)) (n + 2) = min (x₂ (j : ℤ)) (n + 2) := by
        simpa [hv1, hv2] using hf
      omega
    · have hm := hsnd ⟨j, hjL⟩
      simp only [encodeWord] at hm
      have hm' : (if x₁ (j : ℤ) = 0 then (0 : Fin 3) else if x₁ (j : ℤ) = 1 then 1 else 2) =
          (if x₂ (j : ℤ) = 0 then 0 else if x₂ (j : ℤ) = 1 then 1 else 2) := by
        simpa [hv1, hv2] using hm
      by_cases h10 : x₁ (j : ℤ) = 0
      · rw [if_pos h10] at hm'
        split_ifs at hm' with h20 h21
        · omega
        · exfalso; revert hm'; decide
        · exfalso; revert hm'; decide
      · by_cases h11 : x₁ (j : ℤ) = 1
        · rw [if_neg h10, if_pos h11] at hm'
          split_ifs at hm' with h20 h21
          · exfalso; revert hm'; decide
          · omega
          · exfalso; revert hm'; decide
        · rw [if_neg h10, if_neg h11] at hm'
          have hx1_ge2 : 2 ≤ x₁ (j : ℤ) := by omega
          have hx2_ge2 : 2 ≤ x₂ (j : ℤ) := by
            split_ifs at hm' with h20 h21
            · exfalso; revert hm'; decide
            · exfalso; revert hm'; decide
            · omega
          have hb1 : x₁ (j : ℤ) ≤ n + 2 := lowerShift_sym_bound n hx₁ (j : ℤ)
          have hb2 : x₂ (j : ℤ) ≤ n + 2 := lowerShift_sym_bound n hx₂ (j : ℤ)
          rcases hx₁X (j : ℤ) hx1_ge2 with ⟨h1_one, h1_zero⟩
          rcases hx₂X (j : ℤ) hx2_ge2 with ⟨h2_one, h2_zero⟩
          by_contra hneq
          rcases lt_or_gt_of_ne hneq with hlt | hgt
          · let idx : ℕ := j - x₁ (j : ℤ) - 1
            have hidx_lt : idx < L := by omega
            have hidx_eq : ((idx : ℕ) : ℤ) = (j : ℤ) - (x₁ (j : ℤ) : ℤ) - 1 := by omega
            have hmask_idx := hsnd ⟨idx, hidx_lt⟩
            have hv1_idx := word_eq_at_of_eq_wordAt hw₁ (by rw [w₁.2.1]; exact hidx_lt : idx < w₁.1.length)
            have hv2_idx := word_eq_at_of_eq_wordAt hw₂ (by rw [w₂.2.1]; exact hidx_lt : idx < w₂.1.length)
            simp only [encodeWord, hv1_idx, hv2_idx] at hmask_idx
            have hx1_idx : x₁ (idx : ℤ) = 1 := by rwa [hidx_eq]
            have hk1 : 1 ≤ x₁ (j : ℤ) + 1 := by omega
            have hk2 : x₁ (j : ℤ) + 1 ≤ x₂ (j : ℤ) := by omega
            have hx2_idx : x₂ (idx : ℤ) = 0 := by
              have := h2_zero (x₁ (j : ℤ) + 1) hk1 hk2
              have heq_z : (j : ℤ) - ((x₁ (j : ℤ) + 1 : ℕ) : ℤ) = (idx : ℤ) := by omega
              rwa [heq_z] at this
            rw [hx1_idx, hx2_idx] at hmask_idx
            revert hmask_idx; decide
          · let idx : ℕ := j - x₂ (j : ℤ) - 1
            have hidx_lt : idx < L := by omega
            have hidx_eq : ((idx : ℕ) : ℤ) = (j : ℤ) - (x₂ (j : ℤ) : ℤ) - 1 := by omega
            have hmask_idx := hsnd ⟨idx, hidx_lt⟩
            have hv1_idx := word_eq_at_of_eq_wordAt hw₁ (by rw [w₁.2.1]; exact hidx_lt : idx < w₁.1.length)
            have hv2_idx := word_eq_at_of_eq_wordAt hw₂ (by rw [w₂.2.1]; exact hidx_lt : idx < w₂.1.length)
            simp only [encodeWord, hv1_idx, hv2_idx] at hmask_idx
            have hx2_idx : x₂ (idx : ℤ) = 1 := by rwa [hidx_eq]
            have hk1 : 1 ≤ x₂ (j : ℤ) + 1 := by omega
            have hk2 : x₂ (j : ℤ) + 1 ≤ x₁ (j : ℤ) := by omega
            have hx1_idx : x₁ (idx : ℤ) = 0 := by
              have := h1_zero (x₂ (j : ℤ) + 1) hk1 hk2
              have heq_z : (j : ℤ) - ((x₂ (j : ℤ) + 1 : ℕ) : ℤ) = (idx : ℤ) := by omega
              rwa [heq_z] at this
            rw [hx1_idx, hx2_idx] at hmask_idx
            revert hmask_idx; decide

lemma partSum_lower_ne_zero (n L : ℕ) :
    partSum zeroPot (lowerShift T0 (n + 1)) L ≠ 0 := by
  let z0 : ℤ → ℕ := fun _ => 0
  have hz0 : z0 ∈ lowerShift T0 (n + 1) := zeroSeq_mem_lowerShift n
  let w0 : {w : List ℕ // w.length = L ∧ IsAdmissibleWord (lowerShift T0 (n + 1)) w} :=
    ⟨wordAt z0 0 L, wordAt_length z0 0 L, ⟨z0, hz0, by simp⟩⟩
  let x0 : {x : ℤ → ℕ // x ∈ lowerShift T0 (n + 1) ∧ wordAt x 0 L = w0.1} := ⟨z0, hz0, rfl⟩
  have h1 : (1 : ℝ≥0∞) ≤
      ⨆ x : {x : ℤ → ℕ // x ∈ lowerShift T0 (n + 1) ∧ wordAt x 0 L = w0.1},
        ENNReal.ofReal (Real.exp (birkhoffSum zeroPot L x.1)) := by
    refine le_trans ?_ (le_ciSup (OrderTop.bddAbove _) x0)
    simp
  have h2 : (1 : ℝ≥0∞) ≤ partSum zeroPot (lowerShift T0 (n + 1)) L :=
    le_trans h1 (ENNReal.le_tsum w0)
  exact ne_of_gt (lt_of_lt_of_le zero_lt_one h2)

lemma partSum_lower_le (n L : ℕ) :
    partSum zeroPot (lowerShift T0 (n + 1)) L ≤ (((n + 3) ^ (n + 3) * 3 ^ L : ℕ) : ℝ≥0∞) := by
  classical
  let W := {w : List ℕ // w.length = L ∧ IsAdmissibleWord (lowerShift T0 (n + 1)) w}
  let _ : Fintype W := Fintype.ofInjective (encodeWord n L) (encodeWord_injective n L)
  have hcard : Fintype.card W ≤ (n + 3) ^ (n + 3) * 3 ^ L := by
    have hle := Fintype.card_le_of_injective (encodeWord n L) (encodeWord_injective n L)
    simpa [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using hle
  unfold partSum
  rw [tsum_fintype]
  have hterm : ∀ w : W,
      (⨆ x : {x : ℤ → ℕ // x ∈ lowerShift T0 (n + 1) ∧ wordAt x 0 L = w.1},
        ENNReal.ofReal (Real.exp (birkhoffSum zeroPot L x.1))) ≤ 1 := by
    intro w
    exact ciSup_le' fun _ => by simp
  calc
    (∑ w : W, ⨆ x : {x : ℤ → ℕ // x ∈ lowerShift T0 (n + 1) ∧ wordAt x 0 L = w.1},
        ENNReal.ofReal (Real.exp (birkhoffSum zeroPot L x.1)))
      ≤ ∑ _ : W, (1 : ℝ≥0∞) := Finset.sum_le_sum fun w _ => hterm w
    _ = (Fintype.card W : ℝ≥0∞) := by simp
    _ ≤ (((n + 3) ^ (n + 3) * 3 ^ L : ℕ) : ℝ≥0∞) := by exact_mod_cast hcard

lemma topPressure_lower_le_log6 (n : ℕ) :
    topPressure zeroPot (lowerShift T0 (n + 1)) ≤ (Real.log 6 : EReal) := by
  unfold topPressure
  apply Filter.limsup_le_of_le ⟨⊥, fun _ _ => bot_le⟩
  filter_upwards [Filter.eventually_ge_atTop ((n + 3) ^ (n + 3))] with L hL
  have h6 : (n + 3) ^ (n + 3) * 3 ^ (L + 1) ≤ 6 ^ (L + 1) := by
    have hpow2 : (n + 3) ^ (n + 3) ≤ 2 ^ (L + 1) := by
      calc
        (n + 3) ^ (n + 3) ≤ 2 ^ ((n + 3) ^ (n + 3)) := Nat.lt_two_pow_self.le
        _ ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    calc
      (n + 3) ^ (n + 3) * 3 ^ (L + 1) ≤ 2 ^ (L + 1) * 3 ^ (L + 1) :=
        Nat.mul_le_mul_right _ hpow2
      _ = 6 ^ (L + 1) := by rw [← Nat.mul_pow]
  have hps : partSum zeroPot (lowerShift T0 (n + 1)) (L + 1) ≤ ((6 ^ (L + 1) : ℕ) : ℝ≥0∞) :=
    le_trans (partSum_lower_le n (L + 1)) (by exact_mod_cast h6)
  set z := partSum zeroPot (lowerShift T0 (n + 1)) (L + 1)
  have hz0 : z ≠ 0 := partSum_lower_ne_zero n (L + 1)
  have hz_top : z ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) hps
  simp only [erealLog, hz0, hz_top, ↓reduceIte]
  have hz_pos : 0 < z.toReal := ENNReal.toReal_pos hz0 hz_top
  have hz_le : z.toReal ≤ (6 : ℝ) ^ (L + 1) := by
    have h := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hps
    simpa using h
  have hlog_le : Real.log z.toReal ≤ ((L + 1 : ℕ) : ℝ) * Real.log 6 := by
    calc
      Real.log z.toReal ≤ Real.log ((6 : ℝ) ^ (L + 1)) := Real.log_le_log hz_pos hz_le
      _ = ((L + 1 : ℕ) : ℝ) * Real.log 6 := Real.log_pow 6 (L + 1)
  have hL_pos : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by positivity
  rw [← EReal.coe_div]
  exact EReal.coe_le_coe_iff.mpr ((div_le_iff₀ hL_pos).mpr (by linarith))

end DisproofMo187151

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_187151.main) := by
  intro hmain
  let _ : TopologicalSpace ℕ := ⊥
  have _ : DiscreteTopology ℕ := ⟨rfl⟩
  rcases hmain ℕ DisproofMo187151.X0 DisproofMo187151.F0 DisproofMo187151.T0
      DisproofMo187151.zeroPot DisproofMo187151.isLocallyMarkov_X0
      DisproofMo187151.isLocallyHolder_zeroPot with ⟨L, hlow, hupp⟩
  have hupp_top : (fun n : ℕ => OMA.S_mo_187151.gurevichPressure DisproofMo187151.zeroPot
      (OMA.S_mo_187151.upperShift DisproofMo187151.F0 (n + 1))) = fun _ => (⊤ : EReal) := by
    ext n
    exact DisproofMo187151.gurevichPressure_upper_eq_top n
  rw [hupp_top] at hupp
  have hL_top : L = ⊤ := tendsto_nhds_unique hupp tendsto_const_nhds
  have hL_le : L ≤ (Real.log 6 : EReal) :=
    le_of_tendsto hlow (Filter.Eventually.of_forall DisproofMo187151.topPressure_lower_le_log6)
  rw [hL_top] at hL_le
  exact (EReal.coe_ne_top (Real.log 6)) (top_unique hL_le)
