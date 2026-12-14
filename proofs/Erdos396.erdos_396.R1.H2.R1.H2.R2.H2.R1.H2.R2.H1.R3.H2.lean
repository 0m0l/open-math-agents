import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R2_H1_R3
import Mathlib.Data.List.Induction

/-! Pack a bounded list product into four bounded factors. -/

private def factorWeight (Y p : ℕ) : ℕ :=
  if 2 * p ^ 3 ≤ Y then 0 else if p ^ 2 ≤ Y then 1 else 2

private theorem splitFactors (Y : ℕ) (l : List ℕ)
    (h : ∀ p ∈ l, 0 < p ∧ p ≤ Y) :
    ∃ small medium large : List ℕ,
      (∀ p ∈ small, 0 < p ∧ 2 * p ^ 3 ≤ Y) ∧
      (∀ p ∈ medium, p ≤ Y ∧ p ^ 2 ≤ Y) ∧
      (∀ p ∈ large, p ≤ Y) ∧
      medium.length + 2 * large.length = (l.map (factorWeight Y)).sum ∧
      small.prod * (medium.prod * large.prod) = l.prod := by
  induction l with
  | nil =>
      exact ⟨[], [], [], by simp⟩
  | cons p l ih =>
      have hp := h p (by simp)
      obtain ⟨small, medium, large, hs, hm, hl, hweight, hprod⟩ :=
        ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
      by_cases hsmall : 2 * p ^ 3 ≤ Y
      · refine ⟨p :: small, medium, large, ?_, hm, hl, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨hp.1, hsmall⟩
          · exact hs q hq
        · simpa [factorWeight, hsmall] using hweight
        · simpa [List.prod_cons, mul_assoc] using congrArg (p * ·) hprod
      by_cases hmedium : p ^ 2 ≤ Y
      · refine ⟨small, p :: medium, large, hs, ?_, hl, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨hp.2, hmedium⟩
          · exact hm q hq
        · simp only [List.length_cons, List.map_cons, List.sum_cons,
            factorWeight, if_neg hsmall, if_pos hmedium]
          omega
        · simpa [List.prod_cons, mul_assoc, mul_left_comm] using congrArg (p * ·) hprod
      · refine ⟨small, medium, p :: large, hs, hm, ?_, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact hp.2
          · exact hl q hq
        · simp only [List.length_cons, List.map_cons, List.sum_cons,
            factorWeight, if_neg hsmall, if_neg hmedium]
          omega
        · simpa [List.prod_cons, mul_assoc, mul_left_comm] using congrArg (p * ·) hprod

private theorem pairFactors (Y : ℕ) (l : List ℕ)
    (h : ∀ p ∈ l, p ≤ Y ∧ p ^ 2 ≤ Y) :
    ∃ paired : List ℕ, (∀ p ∈ paired, p ≤ Y) ∧
      2 * paired.length ≤ l.length + 1 ∧ paired.prod = l.prod := by
  induction l using List.twoStepInduction with
  | nil =>
      exact ⟨[], by simp⟩
  | singleton p =>
      exact ⟨[p], by simpa using (h p (by simp)).1, by simp, rfl⟩
  | cons_cons p q l ih =>
      obtain ⟨paired, hpaired, hlen, hprod⟩ :=
        ih (fun r hr => h r (by simp [hr]))
      have hp := (h p (by simp)).2
      have hq := (h q (by simp)).2
      have hpq : p * q ≤ Y := by
        rcases le_total p q with hpq | hqp
        · exact (Nat.mul_le_mul_right q hpq).trans (by simpa [pow_two] using hq)
        · exact (Nat.mul_le_mul_left p hqp).trans (by simpa [pow_two] using hp)
      refine ⟨p * q :: paired, ?_, ?_, ?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact hpq
        · exact hpaired r hr
      · simp only [List.length_cons]
        omega
      · simp only [List.prod_cons, hprod, mul_assoc]

private theorem padFour {Y : ℕ} (hY : 1 ≤ Y) (l : List ℕ)
    (h : ∀ p ∈ l, p ≤ Y) (hlen : l.length ≤ 4) :
    ∃ a b c d : ℕ, a ≤ Y ∧ b ≤ Y ∧ c ≤ Y ∧ d ≤ Y ∧ a * b * c * d = l.prod := by
  let padded := l ++ List.replicate (4 - l.length) 1
  have hlen' : padded.length = 4 := by
    simp only [padded, List.length_append, List.length_replicate]
    omega
  have hprod : padded.prod = l.prod := by
    simp [padded, List.prod_append, List.prod_replicate]
  have hb : ∀ p ∈ padded, p ≤ Y := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact h p hp
    · simpa [List.eq_of_mem_replicate hp] using hY
  have hexact : ∃ a b c d : ℕ, padded = [a, b, c, d] := by
    match padded, hlen' with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
    | [], e | [_], e | [_, _], e | [_, _, _], e | _ :: _ :: _ :: _ :: _ :: _, e =>
      simp only [List.length_nil, List.length_cons] at e
      omega
  obtain ⟨a, b, c, d, heq⟩ := hexact
  rw [heq] at hprod hb
  exact ⟨a, b, c, d, hb a (by simp), hb b (by simp), hb c (by simp), hb d (by simp),
    by simpa [mul_assoc] using hprod⟩

private theorem insertSmallFactors {Y : ℕ} (hY : 1 ≤ Y) (l : List ℕ)
    (h : ∀ p ∈ l, 0 < p ∧ 2 * p ^ 3 ≤ Y)
    {a b c d : ℕ} (ha : a ≤ Y) (hb : b ≤ Y) (hc : c ≤ Y) (hd : d ≤ Y)
    (hprod : l.prod * (a * b * c * d) ≤ 2 * Y ^ 3) :
    ∃ w x y z : ℕ, w ≤ Y ∧ x ≤ Y ∧ y ≤ Y ∧ z ≤ Y ∧
      w * x * y * z = l.prod * (a * b * c * d) := by
  induction l generalizing a b c d with
  | nil => exact ⟨a, b, c, d, ha, hb, hc, hd, by simp⟩
  | cons p l ih =>
      have ⟨hp, hsmall⟩ := h p (by simp)
      have hpProd : p * (a * b * c * d) ≤ 2 * Y ^ 3 :=
        calc
          p * (a * b * c * d) ≤ l.prod * (p * (a * b * c * d)) := by
            have hpos : 0 < l.prod := by
              exact List.prod_pos (fun q hq => (h q (List.mem_cons_of_mem _ hq)).1)
            simpa using Nat.mul_le_mul_right (p * (a * b * c * d)) (show 1 ≤ l.prod from hpos)
          _ = (p :: l).prod * (a * b * c * d) := by simp only [List.prod_cons]; ac_rfl
          _ ≤ 2 * Y ^ 3 := hprod
      have hfit : p * a ≤ Y ∨ p * b ≤ Y ∨ p * c ≤ Y ∨ p * d ≤ Y := by
        -- Four overflows force their product above Y ^ 4, but p ^ 3 times
        -- the product after insertion is at most Y ^ 4.
        by_contra! hfull
        obtain ⟨ha', hb', hc', hd'⟩ := hfull
        have hg : Y ^ 4 < (p * a) * (p * b) * (p * c) * (p * d) := calc
          Y ^ 4 = Y * Y * Y * Y := by ring
          _ < (p * a) * (p * b) * (p * c) * (p * d) := by gcongr
        have hu : (p * a) * (p * b) * (p * c) * (p * d) ≤ Y ^ 4 := calc
          _ = (p * (a * b * c * d)) * p ^ 3 := by ring
          _ ≤ (2 * Y ^ 3) * p ^ 3 := Nat.mul_le_mul_right _ hpProd
          _ = Y ^ 3 * (2 * p ^ 3) := by ring
          _ ≤ Y ^ 3 * Y := Nat.mul_le_mul_left _ hsmall
          _ = Y ^ 4 := by ring
        exact (not_lt_of_ge hu) hg
      have pack (a' b' c' d' : ℕ) (ha' : a' ≤ Y) (hb' : b' ≤ Y)
          (hc' : c' ≤ Y) (hd' : d' ≤ Y)
          (heq : a' * b' * c' * d' = p * (a * b * c * d)) :
          ∃ w x y z : ℕ, w ≤ Y ∧ x ≤ Y ∧ y ≤ Y ∧ z ≤ Y ∧
            w * x * y * z = (p :: l).prod * (a * b * c * d) := by
        have hmul : l.prod * (a' * b' * c' * d') = (p :: l).prod * (a * b * c * d) := by
          rw [heq, List.prod_cons]
          ac_rfl
        exact hmul ▸ ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
          ha' hb' hc' hd' (hmul.symm ▸ hprod)
      rcases hfit with ha' | hb' | hc' | hd'
      · exact pack (p * a) b c d ha' hb hc hd (by ac_rfl)
      · exact pack a (p * b) c d ha hb' hc hd (by ac_rfl)
      · exact pack a b (p * c) d ha hb hc' hd (by ac_rfl)
      · exact pack a b c (p * d) ha hb hc hd' (by ac_rfl)

-- Step H2 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R1.H2.R2.H1.R3 (reductions/Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R1.H2.R2.H1.R3.lean)
-- Credit: @julianibarz

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R2_H1_R3.H2 := by
  intro Y l hY hFactors hWeight hProd
  obtain ⟨small, medium, large, hs, hm, hl, hWeightEq, hProdEq⟩ := splitFactors Y l hFactors
  change (l.map (factorWeight Y)).sum ≤ 8 at hWeight
  obtain ⟨paired, hp, hPairCount, hPairProd⟩ := pairFactors Y medium hm
  have hlen : (paired ++ large).length ≤ 4 := by
    -- The doubled count is at most nine, so the count is at most four.
    rw [List.length_append]
    omega
  have hbins : ∀ p ∈ paired ++ large, p ≤ Y :=
    fun p hmem => (List.mem_append.mp hmem).elim (hp p) (hl p)
  obtain ⟨a, b, c, d, ha, hb, hc, hd, heq⟩ := padFour hY _ hbins hlen
  rw [List.prod_append, hPairProd] at heq
  have hmul : small.prod * (a * b * c * d) = l.prod := by rw [heq, hProdEq]
  exact hmul ▸ insertSmallFactors hY small hs ha hb hc hd (hmul.symm ▸ hProd)
