import OMAStatements.S_oeis_a210445

/-!
Zhi-Wei Sun's practical multiplier bounds (OEIS A210445). The first proof, #14193,
used quotient and remainder and four starting multipliers. Here a single radix
lemma also handles the doubling step. A greedy divisor scan checks whole seed
intervals, including seeds for the stronger one-third bound.
-/

open Finset OMA.S_oeis_a210445

private abbrev Covers (k b : ℕ) := ∀ t < b, t ∈ k.divisors.subsetSum

/-- The small divisors supply the remainder and the scaled divisors supply the quotient. -/
private theorem radix {a k n u : ℕ} (ha : a ∣ k * n) (hk : 0 < k) (han : a < n)
    (low : Covers a n) (high : Covers k u) : Covers (k * n) (u * n) := by
  intro t ht
  have hn : 0 < n := by omega
  have hp := Nat.mul_pos hk hn
  obtain ⟨s, hs, hr⟩ := mem_subsetSum_iff.mp (low _ (Nat.mod_lt t hn))
  obtain ⟨v, hv, hq⟩ := mem_subsetSum_iff.mp
    (high _ ((Nat.div_lt_iff_lt_mul hn).mpr ht))
  let w := v.image (· * n)
  have dis : Disjoint s w := by
    apply disjoint_left.mpr
    intro d hd h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    have h₁ := Nat.divisor_le (hs hd)
    have h₂ := Nat.mul_le_mul_right n (Nat.pos_of_mem_divisors (hv hx))
    omega
  apply mem_subsetSum_iff.mpr
  refine ⟨s ∪ w, union_subset (hs.trans (Nat.divisors_subset_of_dvd hp.ne' ha)) ?_, ?_⟩
  · intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul_right (Nat.dvd_of_mem_divisors (hv hx)) n, hp.ne'⟩
  · rw [sum_union dis, hr]
    dsimp [w]
    rw [sum_image (fun _ _ _ _ => Nat.eq_of_mul_eq_mul_right hn), ← sum_mul,
      hq, Nat.mul_comm, Nat.mod_add_div]

/-- Exclusive upper bound on the interval obtainable from a descending list of coins. -/
private def width : List ℕ → ℕ
  | [] => 1
  | a :: l => let b := width l; if a ≤ b then b + a else b

private theorem reach {l : List ℕ} (hl : l.Nodup) {t : ℕ} (ht : t < width l) :
    t ∈ l.toFinset.subsetSum := by
  induction l generalizing t with
  | nil => have : t = 0 := by simpa [width] using ht
           simp [this]
  | cons a l ih =>
    have h := List.nodup_cons.mp hl
    simp only [List.toFinset_cons]
    by_cases small : t < width l
    · exact subsetSum_mono (subset_insert _ _) (ih h.2 small)
    · simp only [width] at ht
      split at ht <;> rename_i hc
      · obtain ⟨s,hs,he⟩ := mem_subsetSum_iff.mp (ih h.2 (t := t - a) (by omega))
        refine mem_subsetSum_iff.mpr ⟨insert a s, insert_subset_insert _ hs, ?_⟩
        rw [sum_insert (fun hm => h.1 (List.mem_toFinset.mp (hs hm))), he]
        omega
      · omega

private def bound (k : ℕ) := width (k.divisorsAntidiagonalList.map Prod.snd)

private theorem certified (k : ℕ) : Covers k (bound k) := by
  intro t ht
  have eqn (l : List (ℕ × ℕ)) : (l.map Prod.snd).toFinset = l.toFinset.image Prod.snd := by ext; simp
  simpa [eqn] using reach (Nat.sortedGT_map_snd_divisorsAntidiagonalList.pairwise.nodup) (ht : t < bound k)

/-- One interval of seed multipliers propagates to every larger input by doubling. -/
private theorem extend {q start : ℕ} (hq : 0 < q) (hs : 2 ≤ start) (ks : List ℕ)
    (base : ∀ m ∈ Ico start (2 * start - 1), ∃ k ∈ ks, 0 < k ∧ q * k < m ∧ m ≤ bound k) (n : ℕ) (hn : start ≤ n) :
    ∃ k, 1 ≤ k ∧ q * k < n ∧ IsPractical (k * n) := by
  have seed (m : ℕ) (hm : start ≤ m) : ∃ k, 0 < k ∧ q * k < m ∧ Covers k m := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases small : m < 2 * start - 1
      · obtain ⟨k,_,hk,hkm,hb⟩ := base m (mem_Ico.mpr ⟨hm,small⟩)
        exact ⟨k,hk,hkm,fun t ht => certified k t (ht.trans_le hb)⟩
      obtain ⟨k,hk,hkm,hc⟩ := ih ((m + 1) / 2) (by omega) (by omega)
      have grow := radix (a := 1) (n := 2) (one_dvd _) hk (by decide) (by decide +kernel) hc
      refine ⟨k * 2, by omega, ?_, fun t ht => grow t (by omega)⟩
      rw [← Nat.mul_assoc]
      omega
  obtain ⟨k,hk,hkn,hc⟩ := seed n hn
  have hlt : k < n := lt_of_le_of_lt (Nat.le_mul_of_pos_left k hq) hkn
  have all := radix (dvd_mul_right k n) hk hlt hc hc
  refine ⟨k,hk,hkn,Nat.mul_pos hk (by omega),fun t _ ht => mem_subsetSum_iff.mp (all t ?_)⟩
  exact ht.trans_lt (Nat.mul_lt_mul_of_pos_right hlt (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem PracticalMultipliers.third_bound (n : ℕ) (hn : 3241 ≤ n) :
    ∃ k, 0 < k ∧ 3 * k < n ∧ IsPractical (k * n) :=
  extend (by decide) (by decide) [1080,1200,1260,1440,1620,1680,1980] (by decide +kernel) n hn

theorem OMA.solution : type_of% @OMA.S_oeis_a210445.main := by
  constructor
  · intro n hn
    simpa only [one_mul] using extend (q := 1) (by decide) (by decide) [1] (by decide +kernel) n (show 2 ≤ n by omega)
  · intro n hn
    by_cases h : n = 48
    · subst n
      exact ⟨1,by decide,by decide,by decide,fun t _ ht => mem_subsetSum_iff.mp
        (certified 48 t (lt_of_le_of_lt ht (by decide +kernel)))⟩
    exact extend (by decide) (by decide) [24,30,36,42] (by decide +kernel) n (show 49 ≤ n by omega)
