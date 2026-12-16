import OMAReductions.R_oeis_a275386_R1

-- Reduction target: https://lefttosolve.com/p/oeis-a275386.R1.H3
-- Both hypotheses allow exceptional indices. The prime search must avoid those exceptions.

-- Credit: @TheBeems

/-!
OEIS A275386, surjectivity (R1.H3).
A single fixed residue class suffices, even with coverage only on short,
arbitrarily far blocks with up to k^2 exceptions. When the prime q obstructs a direct edge, use
intermediate heads q(10j+1). The same obstruction cannot block both.

The finite-predecessor observation is related to desk note #2453387.
The two-step argument below needs no density assumption on the full range.
-/

namespace OMA.R_oeis_a275386_R1_H3_R1

open OMA.S_oeis_a275386

/-- Primes in short intervals of fixed primitive progressions.
The index block has length on the scale of the three-quarter power.
Theorem 1.1 and Remark 1.2 in Thorner and Zaman, arXiv:2108.10878,
give this on paper, since k^3 / log k eventually dominates k^2
for each fixed modulus. A Lean proof remains to be supplied. -/
def H1 : Prop :=
  ∀ q c e : ℕ, q.Prime → c % 2 = 1 → c % 5 ≠ 0 → ¬ q ∣ c →
    ∃ K : ℕ, ∀ k ≥ K, ∀ E : Finset ℕ, E.card ≤ k^2 →
      ∃ i : ℕ, i ∉ E ∧ k^4 ≤ i ∧ i ≤ k^4 + k^3 ∧
      (10 * q * 10^e * i + c).Prime

/-- Intermittent coverage in just one class modulo 10q. There is no
upper bound on gaps between good scales or on times of occurrence. -/
def H2 : Prop :=
  ∃ q b : ℕ, q.Prime ∧ 7 ≤ q ∧ b % 2 = 1 ∧ b % 5 ≠ 0 ∧ ¬ q ∣ b ∧
    ∀ K : ℕ, ∃ k ≥ K, ∃ E : Finset ℕ, E.card ≤ k^2 ∧
      ∀ j : ℕ, j ∉ E → k^4 ≤ j → j ≤ k^4 + 2*k^3 →
      ∃ n : ℕ, 1 ≤ n ∧ a n = 10*q*j + b

section

private theorem greedy275_a_head (k : ℕ) : a (k + 1) = (terms k).headD 0 := by
  simp [a]

private theorem greedy275_a_next (k : ℕ) :
    a (k + 2) = OMA.S_oeis_a275386.next (terms k) := by
  rw [show k + 2 = (k + 1) + 1 by omega, greedy275_a_head] <;> rfl

private theorem greedy275_mem_terms {m : ℕ} (k : ℕ) :
    m ∈ terms k ↔ ∃ n : ℕ, 1 ≤ n ∧ n ≤ k + 1 ∧ a n = m := by
  induction k with
  | zero =>
      change m ∈ ([1] : List ℕ) ↔ _
      rw [List.mem_singleton]
      constructor
      · intro hm
        exact ⟨1, le_rfl, le_rfl, hm.symm⟩
      · rintro ⟨n, hn, hupper, heq⟩
        have hn1 : n = 1 := by omega
        subst n
        exact heq.symm
  | succ k ih =>
      change m ∈ (OMA.S_oeis_a275386.next (terms k) :: terms k) ↔ _
      rw [List.mem_cons]
      constructor
      · rintro (heq | hmem)
        · exact ⟨k + 2, by omega, by omega, (greedy275_a_next k).trans heq.symm⟩
        · obtain ⟨n, hn, hupper, heq⟩ := ih.mp hmem
          exact ⟨n, hn, by omega, heq⟩
      · rintro ⟨n, hn, hupper, heq⟩
        by_cases hearly : n ≤ k + 1
        · exact Or.inr (ih.mpr ⟨n, hn, hearly, heq⟩)
        · have hnlast : n = k + 2 := by omega
          subst n
          exact Or.inl (heq.symm.trans (greedy275_a_next k))

/-- Every value below a fixed bound that occurs has an occurrence by a common index. -/
private theorem greedy275_small_prefix (bound : ℕ) :
    ∃ K : ℕ, ∀ m < bound, (∃ i : ℕ, 1 ≤ i ∧ a i = m) →
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ K ∧ a i = m := by
  classical
  induction bound with
  | zero =>
      refine ⟨0, ?_⟩
      intro m hm _
      omega
  | succ b ih =>
      obtain ⟨K, hK⟩ := ih
      by_cases h : ∃ i : ℕ, 1 ≤ i ∧ a i = b
      · obtain ⟨i, hi, hie⟩ := h
        refine ⟨max K i, ?_⟩
        intro m hm hseen
        by_cases hmb : m = b
        · subst m
          exact ⟨i, hi, le_max_right _ _, hie⟩
        · obtain ⟨j, hj, hjK, hje⟩ := hK m (by omega) hseen
          exact ⟨j, hj, hjK.trans (le_max_left _ _), hje⟩
      · refine ⟨K, ?_⟩
        intro m hm hseen
        by_cases hmb : m < b
        · exact hK m hmb hseen
        · have heq : m = b := by omega
          subst m
          exact (h hseen).elim

private theorem hit_of_large_heads (t : ℕ) (ht : 0 < t)
    (h : ∀ B : ℕ, ∃ n : ℕ, 1 ≤ n ∧ B < a n ∧ (cat (a n - t) t).Prime) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = t := by
  classical
  by_contra hmissing
  obtain ⟨K, hK⟩ := greedy275_small_prefix t
  let B : ℕ := (Finset.range (K + 1)).sup a
  obtain ⟨n, hn, hlarge, hprime⟩ := h (max t B)
  have hnK : K < n := by
    by_contra hnK
    have hn_range : n ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by omega)
    have hle : a n ≤ B := Finset.le_sup (f := a) hn_range
    exact (not_lt_of_ge hle) ((le_max_right t B).trans_lt hlarge)
  have ht_head : t ≤ a n := (le_max_left t B).trans hlarge.le
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
  have habs : Int.natAbs (((terms k).headD 0 : ℤ) - t) = a (k + 1) - t := by
    simp only [← greedy275_a_head k, ← Int.ofNat_sub ht_head, Int.natAbs_ofNat']
  let S : Set ℕ := {m : ℕ | 0 < m ∧ m ∉ terms k ∧
    (cat (Int.natAbs (((terms k).headD 0 : ℤ) - m)) m).Prime}
  have ht_fresh : t ∉ terms k := by
    intro ht_mem
    obtain ⟨i, hi, _, hie⟩ := (greedy275_mem_terms k).mp ht_mem
    exact hmissing ⟨i, hi, hie⟩
  have htS : t ∈ S := ⟨ht, ht_fresh, by rwa [habs]⟩
  have hle : sInf S ≤ t := Nat.sInf_le htS
  have hspec : sInf S ∈ S := Nat.sInf_mem ⟨t, htS⟩
  have hfresh : sInf S ∉ terms k := hspec.2.1
  have hs : a (k + 2) = sInf S := greedy275_a_next k
  have hlt : sInf S < t := by
    apply lt_of_le_of_ne hle
    intro heq
    exact hmissing ⟨k + 2, by omega, hs.trans heq⟩
  obtain ⟨i, hi, hiK, hie⟩ := hK (sInf S) hlt ⟨k + 2, by omega, hs⟩
  exact hfresh ((greedy275_mem_terms k).mpr ⟨i, hi, by omega, hie⟩)

private theorem remove_left {q v w : ℕ} (h : q ∣ v + w) (hv : q ∣ v) : q ∣ w := by
  simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub h hv

private theorem offset_add (t q b : ℕ) :
    cat ((10*q-1)*t + b) t =
      cat ((10*q-1)*t) t + b * 10^(Nat.digits 10 t).length := by
  unfold cat
  ring

private theorem prime_block (hp : H1) (q b t : ℕ) (hq : q.Prime)
    (ht : t % 2 = 1) (hf : t % 5 ≠ 0) (good : ¬ q ∣ cat ((10*q-1)*t+b) t) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ E : Finset ℕ, E.card ≤ k^2 →
      ∃ j : ℕ, j ∉ E ∧ k^4 ≤ j ∧ j ≤ k^4 + 2*k^3 ∧
      (cat (10*q*j+b-t) t).Prime := by
  have hpos : 0 < t := by omega
  have hlen : 0 < (Nat.digits 10 t).length :=
    List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hpos.ne')
  have residue : ∀ w : ℕ, cat w t % 2 = 1 ∧ cat w t % 5 ≠ 0 := by
    intro w
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hlen.ne'
    rw [cat, hm, pow_succ, ← Nat.mul_assoc]
    omega
  obtain ⟨ho, h5⟩ := residue ((10*q-1)*t+b)
  obtain ⟨N, hN⟩ := hp q _ (Nat.digits 10 t).length hq ho h5 good
  refine ⟨N+t, ?_⟩
  intro k hk E hE
  have card : (E.image (fun z => z - t)).card ≤ k^2 :=
    Finset.card_image_le.trans hE
  obtain ⟨i, fresh, hi, hi', prime⟩ := hN k (by omega) _ card
  have clean : i+t ∉ E := by
    intro hin
    apply fresh
    exact Finset.mem_image.mpr ⟨i+t, hin, Nat.add_sub_cancel i t⟩
  have hkpos : 0 < k := by omega
  have hk3 : k ≤ k^3 := by
    rw [show (3:ℕ) = 2+1 by rfl, pow_succ]
    exact Nat.le_mul_of_pos_left k (by positivity)
  refine ⟨i+t, clean, by omega, by omega, ?_⟩
  have hqpos : 0 < 10*q := Nat.mul_pos (by decide) hq.pos
  have he : 10*q*(i+t)+b-t = 10*q*i + ((10*q-1)*t+b) := by
    rw [Nat.sub_mul, one_mul, Nat.mul_add]
    have := Nat.le_mul_of_pos_left t hqpos
    omega
  rw [he]
  have formula : cat (10*q*i + ((10*q-1)*t+b)) t =
      10 * q * 10^(Nat.digits 10 t).length * i + cat ((10*q-1)*t+b) t := by
    unfold cat
    ring
  rwa [formula]

private theorem lower_index_bound (q k j : ℕ) (hq : q.Prime) (hk : 0 < k) (hj : k^4 ≤ j) :
    k ≤ 10*q*j := by
  have h : k ≤ k^4 := by
    rw [show (4:ℕ) = 3+1 by rfl, pow_succ]
    exact Nat.le_mul_of_pos_left k (by positivity)
  exact (h.trans hj).trans (Nat.le_mul_of_pos_left j (Nat.mul_pos (by decide) hq.pos))

theorem main : H1 → H2 → OMA.R_oeis_a275386_R1.H3 := by
  intro hp blocks
  obtain ⟨q, b, hq, h7, _, _, hb, cover⟩ := blocks
  have hq2 : ¬ q ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have hq5 : ¬ q ∣ 5 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega
  have hq10 : ¬ q ∣ 10 := hq.not_dvd_mul hq2 hq5
  have unit (t : ℕ) : ¬ q ∣ b * 10^(Nat.digits 10 t).length :=
    hq.not_dvd_mul hb (fun h => hq10 (hq.dvd_of_dvd_pow h))
  have direct (t : ℕ) (ht : t % 2 = 1) (hf : t % 5 ≠ 0)
      (good : ¬ q ∣ cat ((10*q-1)*t+b) t) : ∃ n : ℕ, 1 ≤ n ∧ a n = t := by
    obtain ⟨K, hK⟩ := prime_block hp q b t hq ht hf good
    apply hit_of_large_heads t (by omega)
    intro B
    obtain ⟨k, hk, E, hE, fill⟩ := cover (K+B+1)
    obtain ⟨j, clean, hj, hj', pr⟩ := hK k (by omega) E hE
    obtain ⟨n, hn, hn'⟩ := fill j clean hj hj'
    have := lower_index_bound q k j hq (by omega) hj
    exact ⟨n, hn, by omega, by rw [hn']; exact pr⟩
  intro t ht
  change t % 2 = 1 ∧ t % 10 ≠ 5 at ht
  change ∃ n : ℕ, 1 ≤ n ∧ a n = t
  have hf : t % 5 ≠ 0 := by omega
  by_cases bad : q ∣ cat ((10*q-1)*t+b) t
  · have other : ¬ q ∣ cat ((10*q-1)*t+q) t := by
      intro hx
      rw [offset_add] at bad hx
      have base : q ∣ cat ((10*q-1)*t) t := by
        rw [Nat.add_comm] at hx
        exact remove_left hx (Nat.dvd_mul_right _ _)
      exact unit t (remove_left bad base)
    obtain ⟨K, hK⟩ := prime_block hp q q t hq ht.1 hf other
    apply hit_of_large_heads t (by omega)
    intro B
    let k := K+B+1
    obtain ⟨j, _, hj, _, pr⟩ := hK k (by dsimp [k]; omega) ∅ (by simp)
    let u := 10*q*j+q
    have hu : q ∣ u := ⟨10*j+1, by dsimp [u]; ring⟩
    have uo : u % 2 = 1 := by
      have odd : ¬ 2 ∣ q := by
        intro h
        rcases (Nat.dvd_prime hq).mp h with h | h <;> omega
      dsimp [u]
      rw [Nat.mul_assoc]
      omega
    have uf : u % 5 ≠ 0 := by
      have no : ¬ 5 ∣ q := by
        intro h
        rcases (Nat.dvd_prime hq).mp h with h | h <;> omega
      dsimp [u]
      rw [Nat.mul_assoc]
      omega
    have good : ¬ q ∣ cat ((10*q-1)*u+b) u := by
      rw [offset_add]
      intro h
      have base : q ∣ cat ((10*q-1)*u) u :=
        dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hu _) _) hu
      exact unit u (remove_left h base)
    obtain ⟨n, hn, he⟩ := direct u uo uf good
    have high := lower_index_bound q k j hq (by dsimp [k]; omega) hj
    refine ⟨n, hn, ?_, ?_⟩
    · rw [he]
      dsimp [u]
      dsimp [k] at high
      omega
    · rw [he]
      exact pr
  · exact direct t ht.1 hf bad

end

end OMA.R_oeis_a275386_R1_H3_R1
