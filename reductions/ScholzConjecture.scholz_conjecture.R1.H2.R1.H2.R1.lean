import OMAReductions.R_ScholzConjecture_scholz_conjecture_R1_H2_R1
import Mathlib

/-!
An optimal Hansen chain proves the Scholz–Brauer bound even when it has non-star steps.
The construction follows Hansen's underlined-entry method (J. Reine Angew. Math. 202,
1959, 129–136). While the anchor is fixed, the shifted Mersenne term can be extended
with only the additional doublings, and all previous Mersenne terms remain available.
The unresolved even cases split according to whether doubling preserves or strictly
decreases the optimal chain length.
-/
-- Credit: @joce

namespace OMA.R_ScholzConjecture_scholz_conjecture_R1_H2_R1_H2_R1
open Finset

/-- A sequence of additions in which an anchor stays fixed or becomes the new entry.
    The next addition uses that anchor and an earlier sequence entry. -/
private def HasHansenChain (n length : ℕ) : Prop :=
  ∃ value anchor : ℕ → ℕ,
    value 0 = 1 ∧ anchor 0 = 1 ∧ value length = n ∧
    ∀ i < length, value i < value (i + 1) ∧
      (∃ j ≤ i, value (i + 1) = anchor i + value j) ∧
      (anchor (i + 1) = anchor i ∨ anchor (i + 1) = value (i + 1))

private def mersenne (n : ℕ) : ℕ := 2 ^ n - 1

private theorem mersenne_pos {n : ℕ} (hn : 0 < n) : 0 < mersenne n := by
  have hp : (2 : ℕ) ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  unfold mersenne
  norm_num at hp
  omega

private theorem mersenne_add (a b : ℕ) :
    mersenne a * 2 ^ b + mersenne b = mersenne (a + b) := by
  have ha : 1 ≤ (2 : ℕ) ^ a := Nat.one_le_two_pow
  have hb : 1 ≤ (2 : ℕ) ^ b := Nat.one_le_two_pow
  have hd : 2 ^ b ≤ (2 : ℕ) ^ a * 2 ^ b := by simpa using Nat.mul_le_mul_right (2 ^ b) ha
  unfold mersenne
  rw [pow_add, Nat.sub_mul, one_mul]
  omega

private def Valid (s : Finset ℕ) : Prop :=
  ∀ x ∈ s, 0 < x ∧ (x = 1 ∨ ∃ a ∈ s, ∃ b ∈ s, a < x ∧ b < x ∧ x = a + b)

private theorem valid_insert {s : Finset ℕ} {a b : ℕ} (hs : Valid s)
    (ha : a ∈ s) (hb : b ∈ s) : Valid (insert (a + b) s) := by
  intro x hx
  rcases mem_insert.mp hx with rfl | hxs
  · have ap := (hs a ha).1
    have bp := (hs b hb).1
    exact ⟨by omega, Or.inr ⟨a, mem_insert_of_mem ha, b, mem_insert_of_mem hb, by omega,
      by omega, rfl⟩⟩
  · obtain ⟨hp, hsum⟩ := hs x hxs
    refine ⟨hp, hsum.imp_right ?_⟩
    rintro ⟨a, ha, b, hb, hal, hbl, h⟩
    exact ⟨a, mem_insert_of_mem ha, b, mem_insert_of_mem hb, hal, hbl, h⟩

/-- Build a chain of doublings from a value already available. -/
private theorem double_from {s : Finset ℕ} {base : ℕ} (hs : Valid s) (hb : base ∈ s)
    (count : ℕ) :
    ∃ t : Finset ℕ, Valid t ∧ s ⊆ t ∧ base * 2 ^ count ∈ t ∧
      t.card ≤ s.card + count ∧ (∀ x ∈ t, x ∈ s ∨ x ≤ base * 2 ^ count) := by
  induction count with
  | zero => exact ⟨s, hs, Subset.rfl, by simpa, by simp, fun x hx => Or.inl hx⟩
  | succ k ih =>
    obtain ⟨t, ht, hst, hp, hcard, hcap⟩ := ih
    let value := base * 2 ^ k
    have hnext : base * 2 ^ (k + 1) = value + value := by
      dsimp [value]
      rw [pow_succ, ← mul_assoc, mul_two]
    refine ⟨insert (value + value) t, valid_insert ht hp hp, ?_, ?_, ?_, ?_⟩
    · exact hst.trans (subset_insert _ _)
    · rw [hnext]
      exact mem_insert_self _ _
    · have := card_insert_le (s := t) (a := value + value)
      omega
    · intro x hx
      rw [hnext]
      rcases mem_insert.mp hx with rfl | hx
      · exact Or.inr le_rfl
      · exact (hcap x hx).imp_right (by dsimp [value]; omega)


-- The sorted finite set gives a genuine list addition chain, as in the
-- finite-set construction of the upstream Scholz R2 reduction by eskrishnaram-ai.
private theorem length_le_of_set {s : Finset ℕ} {n : ℕ} (hs : Valid s)
    (h1 : 1 ∈ s) (hn : n ∈ s) (hbound : ∀ x ∈ s, x ≤ n) :
    additionChainLength n ≤ s.card - 1 := by
  let c := s.sort
  have hc {x : ℕ} : x ∈ c ↔ x ∈ s := mem_sort _
  have hne : c ≠ [] := List.ne_nil_of_mem (hc.mpr h1)
  have hlt : c.Pairwise (· < ·) := (sortedLT_sort s).pairwise
  have hle := hlt.imp le_of_lt
  have hhead : c.head? = some 1 := by
    rw [List.head?_eq_some_head hne]
    congr 1
    exact le_antisymm (hle.rel_head (hc.mpr h1))
      (hs _ (hc.mp (List.head_mem hne))).1
  have hlast : c.getLast? = some n := by
    rw [List.getLast?_eq_some_getLast hne]
    congr 1
    exact le_antisymm (hbound _ (hc.mp (List.getLast_mem hne))) (hle.rel_getLast (hc.mpr hn))
  refine additionChainLength_le c ⟨hhead, hlt, ?_⟩ hlast ?_
  · intro x hx hx1
    obtain ⟨a, ha, b, hb, -, -, hab⟩ := (hs x (hc.mp hx)).2.resolve_left hx1
    exact ⟨a, hc.mpr ha, b, hc.mpr hb, hab⟩
  · change s.sort.length = s.card - 1 + 1
    rw [length_sort]
    have hpos := card_pos.mpr ⟨1, h1⟩
    omega

/-- Lifting a Hansen chain preserves its addition count apart from exactly the
    exponent increments spent on doubling. -/
private theorem mersenne_length_of_hansen {n length : ℕ} (h : HasHansenChain n length) :
    additionChainLength (2 ^ n - 1) ≤ n - 1 + length := by
  obtain ⟨v, a, hv, ha, hlast, hstep⟩ := h
  have state (i : ℕ) (hi : i ≤ length) :
      1 ≤ a i ∧ a i ≤ v i ∧
      ∃ s : Finset ℕ, Valid s ∧ 1 ∈ s ∧
        (∀ j ≤ i, mersenne (v j) ∈ s) ∧
        mersenne (a i) * 2 ^ (v i - a i) ∈ s ∧
        (∀ x ∈ s, x ≤ mersenne (v i)) ∧ s.card ≤ v i + i := by
    induction i with
    | zero =>
      simp only [ha, hv, Nat.sub_self, pow_zero, mul_one, le_refl, true_and]
      refine ⟨{1}, ?_, by simp, ?_, by simp [mersenne], ?_, by simp⟩
      · intro x hx
        have e : x = 1 := mem_singleton.mp hx
        subst x
        simp
      · intro j hj
        rw [Nat.eq_zero_of_le_zero hj, hv]
        simp [mersenne]
      · intro x hx
        simpa [mersenne] using (mem_singleton.mp hx).le
    | succ i ih =>
      obtain ⟨ha1, hav, s, hs, hs1, hmem, hshift, hcap, hcard⟩ := ih (by omega)
      obtain ⟨hinc, ⟨j, hji, hj⟩, hanchor⟩ := hstep i (by omega)
      let d := v (i + 1) - v i
      obtain ⟨t, ht, hst, hpow, hsize, htcap⟩ := double_from hs hshift d
      have hexp : v i - a i + d = v j := by dsimp [d]; omega
      have hp : mersenne (a i) * 2 ^ (v j) ∈ t := by
        rwa [mul_assoc, ← pow_add, hexp] at hpow
      have hsum := mersenne_add (a i) (v j)
      rw [← hj] at hsum
      let u := insert (mersenne (v (i + 1))) t
      have hu : Valid u := by
        change Valid (insert (mersenne (v (i+1))) t)
        rw [← hsum]
        exact valid_insert ht hp (hst (hmem j hji))
      have hus : s ⊆ u := hst.trans (subset_insert _ _)
      have hunew : mersenne (v (i + 1)) ∈ u := mem_insert_self _ _
      refine ⟨?_, ?_, u, hu, hus hs1, ?_, ?_, ?_, ?_⟩
      · rcases hanchor with h | h <;> omega
      · rcases hanchor with h | h <;> omega
      · intro k hk
        by_cases hki : k ≤ i
        · exact hus (hmem k hki)
        · have e : k = i + 1 := by omega
          simpa only [e] using hunew
      · rcases hanchor with h | h
        · rw [h, show v (i + 1) - a i = v j by omega]
          exact mem_insert_of_mem hp
        · simpa only [h, Nat.sub_self, pow_zero, mul_one] using hunew
      · intro x hx
        rcases mem_insert.mp hx with hx | hx
        · exact hx.le
        · rcases htcap x hx with hxs | hxp
          · exact (hcap x hxs).trans (Nat.sub_le_sub_right
              (Nat.pow_le_pow_right (by decide) hinc.le) 1)
          · rw [mul_assoc, ← pow_add, hexp] at hxp
            omega
      · have hu' : u.card ≤ t.card + 1 := card_insert_le _ _
        dsimp [d] at hsize
        omega
  obtain ⟨ha1, hav, s, hs, hs1, hmem, -, hcap, hcard⟩ := state length le_rfl
  have hn := (ha1.trans hav : 1 ≤ v length)
  have hlen := length_le_of_set hs hs1 (hmem length le_rfl) hcap
  rw [hlast] at hn hlen hcard
  change additionChainLength (mersenne n) ≤ n - 1 + length
  omega


/-- Doubling preserves the optimal length, with neither type of optimal chain available. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → additionChainLength (2 * m) = additionChainLength m →
    ¬ (∃ c : List ℕ, IsAdditionChain c ∧ c.getLast? = some (2 * m) ∧
      c.length = additionChainLength (2 * m) + 1 ∧
      ∀ (i : ℕ) (hi : i + 1 < c.length), ∃ j ∈ c, getElem c (i + 1) hi = getElem c i (by omega) + j) →
    ¬ (∃ value anchor : ℕ → ℕ,
      value 0 = 1 ∧ anchor 0 = 1 ∧ value (additionChainLength (2 * m)) = 2 * m ∧
      ∀ i < additionChainLength (2 * m), value i < value (i + 1) ∧
        (∃ j ≤ i, value (i + 1) = anchor i + value j) ∧
        (anchor (i + 1) = anchor i ∨ anchor (i + 1) = value (i + 1))) →
    additionChainLength (2 ^ (2 * m) - 1) ≤ 2 * m - 1 + additionChainLength (2 * m)

/-- Doubling strictly decreases the optimal length, with neither type of optimal chain available. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → additionChainLength (2 * m) < additionChainLength m →
    ¬ (∃ c : List ℕ, IsAdditionChain c ∧ c.getLast? = some (2 * m) ∧
      c.length = additionChainLength (2 * m) + 1 ∧
      ∀ (i : ℕ) (hi : i + 1 < c.length), ∃ j ∈ c, getElem c (i + 1) hi = getElem c i (by omega) + j) →
    ¬ (∃ value anchor : ℕ → ℕ,
      value 0 = 1 ∧ anchor 0 = 1 ∧ value (additionChainLength (2 * m)) = 2 * m ∧
      ∀ i < additionChainLength (2 * m), value i < value (i + 1) ∧
        (∃ j ≤ i, value (i + 1) = anchor i + value j) ∧
        (anchor (i + 1) = anchor i ∨ anchor (i + 1) = value (i + 1))) →
    additionChainLength (2 ^ (2 * m) - 1) ≤ 2 * m - 1 + additionChainLength (2 * m)

theorem main : H1 → H2 → OMA.R_ScholzConjecture_scholz_conjecture_R1_H2_R1.H2 := by
  intro hEq hLt m hm hle hStar
  by_cases hHansen : HasHansenChain (2 * m) (additionChainLength (2 * m))
  · exact mersenne_length_of_hansen hHansen
  rcases lt_or_eq_of_le hle with h | h
  · exact hLt m hm h hStar hHansen
  · exact hEq m hm h hStar hHansen

end OMA.R_ScholzConjecture_scholz_conjecture_R1_H2_R1_H2_R1

