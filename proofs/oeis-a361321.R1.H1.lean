import OMAReductions.R_oeis_a361321_R1
import Mathlib

-- Credit: @DTitovAI

/-!
# Extending recurrence in A361321

The counting lemmas below are adapted from my sibling step R1.H2
(Left to Solve receipt 62784). This keeps the argument self-contained.
The new argument shows that a missed composite would eventually meet
every term. Two large primes then give a second, coprime, missed
composite. A sufficiently late first occurrence of a new prime cannot
meet both supports, since it has just one other prime factor. We thus obtain the stronger
fact that every squarefree composite occurs, which implies H1 by
adjoining a prime larger than any term in the prescribed prefix.

We use the greedy sequence lemmas of @Brean0 in the parent reduction.

Suppose m is missed. A sufficiently late run of terms meeting the prime
support of m must begin with a multiple m*d, by greediness. For a fixed
nontrivial factorization m = p*q, both p*d and q*d must already have
occurred. These are distinct across all starts, but each run can contain
at most one term meeting the support only partially.
-/

open OMA.S_oeis_a361321 OMA.A361321 Finset

namespace A361321Cover

private theorem apart {m i : ℕ} (hi : 3 ≤ i) (hd : m ∣ a (i-2)) :
    m.Coprime (a i) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k+3 := ⟨i-3, by omega⟩
  have h : (a (k+3)).Coprime (a (k+1)) := (step k).2.2.2.1
  exact Nat.Coprime.of_dvd_left (by simpa using hd) h.symm

private theorem eventually_full {m B : ℕ} (hm : 2 ≤ m) (hp : P m)
    (miss : ∀ i ≥ 1, a i ≠ m) (hB : 3 ≤ B) (hbase : m ∣ a B)
    (big : ∀ i ≥ B, m < a i) :
    ∀ i ≥ B, ¬ m.Coprime (a i) → m ∣ a i ∨ m ∣ a (i-1) := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact fun _ => Or.inl hbase
  | succ i hi ih =>
    intro hit
    by_cases full : m ∣ a (i+1)
    · exact Or.inl full
    by_cases prev : m.Coprime (a i)
    · obtain ⟨k, rfl⟩ : ∃ k, i = k+1 := ⟨i-1, by omega⟩
      have unused : m ∉ build (k+2) := by
        intro used
        obtain ⟨j, _, hj⟩ := (memBuild _ _).mp used
        exact miss (j+1) (by omega) hj
      have high : 1 < m.gcd (a (k+2)) := by
        have hne : m.gcd (a (k+2)) ≠ 1 := hit
        have hpos := Nat.gcd_pos_of_pos_left (a (k+2)) (show 0 < m by omega)
        omega
      exact ((big (k+3) (by omega)).not_ge
        (greedyLe ⟨hp, unused, high, prev.gcd_eq_one, full⟩)).elim
    · rcases ih prev with h | h
      · exact Or.inr h
      · exact (hit (apart (by omega) (by simpa [show i+1-2 = i-1 by omega] using h))).elim

private theorem forced_earlier {m i w : ℕ} (hi : 3 ≤ i)
    (hd : m ∣ a i) (hprev : m.Coprime (a (i-1))) (hw : w ∣ m)
    (hw1 : 1 < w) (hwm : w < m) :
    ∃ j, 1 ≤ j ∧ j < i ∧ a j = w * (a i / m) ∧
      ¬m.Coprime (a j) ∧ ¬m ∣ a j := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k+3 := ⟨i-3, by omega⟩
  let d := a (k+3) / m
  have hx : a (k+3) = m*d := (Nat.mul_div_cancel' hd).symm
  have dp : 0 < d := Nat.pos_of_mul_pos_left (hx ▸ termPos (k+2) : 0 < m*d)
  have sq := (termP (k+2)).1
  have cop : m.Coprime d := Nat.coprime_of_squarefree_mul (hx ▸ sq)
  have hpr : m.Coprime (a (k+2)) := by simpa using hprev
  obtain ⟨r, hr, hrx, hry⟩ := commonPrime k
  have hrd : r ∣ d := (hr.dvd_mul.mp (hx ▸ hrx)).resolve_left
    (fun h => primeNotCommon hr h hpr.gcd_eq_one hry)
  have hdiv : w*d ∣ a (k+3) := by rw [hx]; exact mul_dvd_mul hw (dvd_refl d)
  have hgood : P (w*d) := ⟨Squarefree.squarefree_of_dvd hdiv sq,
    Nat.not_prime_mul (by omega) (fun h => hr.not_dvd_one (h ▸ hrd))⟩
  have used : w*d ∈ build (k+2) := by
    by_contra unused
    have hc : (a (k+3)).Coprime (a (k+1)) := (step k).2.2.2.1
    have hle := greedyLe (k := k) (m := w*d)
      ⟨hgood, unused, gcdGt hr (hrd.trans (dvd_mul_left d w)) hry (termPos _),
       (Nat.Coprime.of_dvd_left hdiv hc).gcd_eq_one,
       fun hh => (show w ≠ 1 by omega) ((Nat.Coprime.of_dvd_left hw hpr).eq_one_of_dvd
         ((dvd_mul_right w d).trans hh))⟩
    exact (Nat.mul_lt_mul_of_pos_right hwm dp).not_ge (hx ▸ hle)
  obtain ⟨j, hj, he⟩ := (memBuild _ _).mp used
  refine ⟨j+1, by omega, by omega, he, ?_, ?_⟩ <;> rw [he]
  · exact fun hc => (show w ≠ 1 by omega)
      ((Nat.Coprime.of_dvd_left hw hc).eq_one_of_dvd (dvd_mul_right w d))
  · exact fun h => hwm.not_ge (Nat.le_of_dvd (by omega) (cop.dvd_of_dvd_mul_right h))

private theorem start_after_gap {m B : ℕ} (hB : 3 ≤ B)
    (cover : ∀ i ≥ B, ¬ m.Coprime (a i) → m ∣ a i ∨ m ∣ a (i-1))
    {i : ℕ} (hi : B+1 ≤ i) (hd : m ∣ a i) (hn : ¬m ∣ a (i-1)) :
    m.Coprime (a (i-1)) := by
  by_contra hit
  have h := (cover (i-1) (by omega) hit).resolve_left hn
  rw [show i-1-1 = i-2 by omega] at h
  have he := (apart (by omega) h).eq_one_of_dvd hd
  exact hn (he.symm ▸ one_dvd _)

private noncomputable def starts (m B N : ℕ) : Finset ℕ :=
  (range N).filter fun i => B+1 ≤ i ∧ m ∣ a i ∧ m.Coprime (a (i-1))

private theorem at_start {m B N i : ℕ} :
    i ∈ starts m B N ↔ i < N ∧ B+1 ≤ i ∧ m ∣ a i ∧ m.Coprime (a (i-1)) := by
  simp only [starts, mem_filter, mem_range]

private theorem many {m B : ℕ} (hm : 2 ≤ m) (hB : 3 ≤ B)
    (cover : ∀ i ≥ B, ¬ m.Coprime (a i) → m ∣ a i ∨ m ∣ a (i-1))
    (recurs : ∀ N : ℕ, ∃ n ≥ N, m ∣ a n) :
    ∀ k : ℕ, ∃ N, k ≤ (starts m B N).card := by
  intro k
  induction k with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨j, hj, hd⟩ := recurs (N+B+3)
    obtain ⟨i, hi, hiB, hd', hn⟩ :
        ∃ i, N ≤ i ∧ B+1 ≤ i ∧ m ∣ a i ∧ ¬m ∣ a (i-1) := by
      by_cases prev : m ∣ a (j-1)
      · refine ⟨j-1, by omega, by omega, prev, ?_⟩
        rw [show j-1-1 = j-2 by omega]
        intro h
        have := (apart (by omega) h).eq_one_of_dvd hd
        omega
      · exact ⟨j, by omega, by omega, hd, prev⟩
    have hsub : insert i (starts m B N) ⊆ starts m B (i+1) := by
      intro l hl
      rw [at_start]
      rcases mem_insert.mp hl with rfl | hx
      · exact ⟨by omega, hiB, hd', start_after_gap hB cover hiB hd' hn⟩
      · obtain ⟨hlN, h⟩ := at_start.mp hx
        exact ⟨by omega, h⟩
    have ho : i ∉ starts m B N := fun h => hi.not_gt (at_start.mp h).1
    have hcard := card_le_card hsub
    rw [card_insert_of_notMem ho] at hcard
    exact ⟨i+1, by omega⟩

private theorem bound {m B : ℕ} (hm : 2 ≤ m) (hp : P m) (hB : 3 ≤ B)
    (cover : ∀ i ≥ B, ¬ m.Coprime (a i) → m ∣ a i ∨ m ∣ a (i-1))
    (N : ℕ) : (starts m B N).card ≤ B+2 := by
  obtain ⟨p, hpm, hp2, hplt⟩ := Nat.exists_dvd_of_not_prime2 hm hp.2
  obtain ⟨q, he⟩ := hpm
  have hq2 : 2 ≤ q := by
    by_contra! h
    interval_cases q <;> simp_all only [mul_zero, mul_one] <;> omega
  have hpm : p ∣ m := ⟨q, he⟩
  have hqm : q ∣ m := ⟨p, by rw [he, mul_comm]⟩
  have hqlt : q < m := he.symm ▸ (show q < p*q by nlinarith)
  have hpq : p.Coprime q := Nat.coprime_of_squarefree_mul (he ▸ hp.1)
  let S := starts m B N
  let f := fun w i : ℕ => w * (a i / m)
  let T := (range (B+2)).image a ∪ S.image (fun i => a (i+1))
  have subsetT : ∀ w : ℕ, w ∣ m → 1 < w → w < m → S.image (f w) ⊆ T := by
    intro w hw hw1 hwm x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨hiN, hiB, hdi, hc⟩ := at_start.mp hi
    obtain ⟨j, hj, hji, heq, hit, hpart⟩ :=
      forced_earlier (by omega) hdi hc hw hw1 hwm
    by_cases hsmall : j < B+2
    · exact mem_union_left _ (mem_image.mpr ⟨j, mem_range.mpr hsmall, heq⟩)
    have hfull := (cover j (by omega) hit).resolve_left hpart
    have hn : ¬m ∣ a (j-1-1) := by
      rw [show j-1-1 = j-2 by omega]
      exact fun h => hit (apart (by omega) h)
    refine mem_union_right _ (mem_image.mpr ⟨j-1, at_start.mpr
      ⟨by omega, by omega, hfull, start_after_gap hB cover (by omega) hfull hn⟩, ?_⟩)
    simpa only [show j-1+1 = j by omega] using heq
  have size (w : ℕ) (hw : 1 < w) : (S.image (f w)).card = S.card := by
    apply card_image_iff.mpr
    intro i hi j hj hij
    obtain ⟨_, hiB, hdi, _⟩ := at_start.mp hi
    obtain ⟨_, hjB, hdj, _⟩ := at_start.mp hj
    have eq : a i / m = a j / m := Nat.eq_of_mul_eq_mul_left (by omega : 0 < w) hij
    have eq' : a i = a j := by
      calc
        _ = m * (a i / m) := (Nat.mul_div_cancel' hdi).symm
        _ = m * (a j / m) := by rw [eq]
        _ = _ := Nat.mul_div_cancel' hdj
    exact injOn (show 1 ≤ i by omega) (show 1 ≤ j by omega) eq'
  have hdis : Disjoint (S.image (f p)) (S.image (f q)) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨i, _, hi⟩ := mem_image.mp hx
    obtain ⟨j, hj, hjx⟩ := mem_image.mp hy
    obtain ⟨_, hjB, hdj, _⟩ := at_start.mp hj
    have sq := (mapsTo (show 1 ≤ j by omega)).1
    have hcop : m.Coprime (a j / m) := by
      apply Nat.coprime_of_squarefree_mul
      rwa [Nat.mul_div_cancel' hdj]
    have hpx : p ∣ x := hi ▸ dvd_mul_right p (a i / m)
    have hpc : p.Coprime x := hjx ▸ hpq.mul_right (Nat.Coprime.of_dvd_left hpm hcop)
    have := hpc.eq_one_of_dvd hpx
    omega
  have hu := card_le_card (union_subset (subsetT p hpm hp2 hplt) (subsetT q hqm hq2 hqlt))
  rw [card_union_of_disjoint hdis, size p hp2, size q hq2] at hu
  have ht : T.card ≤ B+2+S.card := by
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ card_image_le)
    exact card_image_le.trans (le_of_eq (card_range _))
  change S.card ≤ _
  omega

/-- A missed squarefree composite can divide only finitely many terms. -/
private theorem eventually_not_dvd {m : ℕ} (hm : 2 ≤ m) (hp : P m)
    (miss : ∀ i ≥ 1, a i ≠ m) : ∃ N, ∀ i ≥ N, ¬ m ∣ a i := by
  by_contra! recurs
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.1
    ((Filter.tendsto_atTop.1 termInj.nat_tendsto_atTop) (m+1))
  obtain ⟨B, hB, hd⟩ := recurs (J+3)
  have hB3 : 3 ≤ B := by omega
  have big : ∀ i ≥ B, m < a i := by
    intro i hi
    obtain ⟨t, rfl⟩ : ∃ t, i = t+1 := ⟨i-1, by omega⟩
    exact hJ t (by omega)
  have c := eventually_full hm hp miss hB3 hd big
  obtain ⟨N, hN⟩ := many hm hB3 c recurs (B+3)
  have := bound hm hp hB3 c N
  omega

/-- Once the terms and all their future values are large enough, a transition
from coprimality to sharing a prime with a missed m would force m to be picked. -/
private theorem tail_hits {m : ℕ} (hm : 2 ≤ m) (hp : P m)
    (miss : ∀ i ≥ 1, a i ≠ m) : ∃ N, ∀ i ≥ N, ¬ m.Coprime (a i) := by
  obtain ⟨B, hB⟩ := eventually_not_dvd hm hp miss
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.1
    ((Filter.tendsto_atTop.1 termInj.nat_tendsto_atTop) (m+1))
  obtain ⟨p, hpr, hpm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  refine ⟨B+J+1, ?_⟩
  intro i hi hc
  have onward : ∀ j ≥ i, m.Coprime (a j) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact hc
    | succ j hj ih =>
      obtain ⟨k, rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by omega⟩
      by_contra hit
      have hu : m ∉ build (k+2) := by
        intro h
        obtain ⟨u, _, he⟩ := (memBuild _ _).mp h
        exact miss (u+1) (by omega) he
      have high : 1 < m.gcd (a (k+2)) := by
        have hne : m.gcd (a (k+2)) ≠ 1 := hit
        have hpos := Nat.gcd_pos_of_pos_left (a (k+2)) (show 0 < m by omega)
        omega
      have le : a (k+3) ≤ m :=
        greedyLe ⟨hp, hu, high, ih.gcd_eq_one, hB (k+2) (by omega)⟩
      exact (show m < a (k+3) from hJ (k+2) (by omega)).not_ge le
  obtain ⟨u, hu, hpu⟩ := primeRecurs p hpr i
  exact hpr.ne_one ((Nat.Coprime.of_dvd_left hpm (onward u hu)).eq_one_of_dvd hpu)

/-- Two coprime positive integers cannot each meet every term of a tail.
Apply the first-occurrence description far beyond both integers. -/
private theorem incompatible {m w : ℕ} (hm : 0 < m) (hw : 0 < w) (c : m.Coprime w)
    (hmh : ∃ N, ∀ i ≥ N, ¬ m.Coprime (a i))
    (hwh : ∃ N, ∀ i ≥ N, ¬ w.Coprime (a i)) : False := by
  obtain ⟨M, hM⟩ := hmh
  obtain ⟨W, hW⟩ := hwh
  obtain ⟨k, q, hk, hq, hqp, hqa, fresh⟩ := newPrime (max m w) (max M W)
  obtain ⟨r, hr, _, _, e⟩ := firstShape hqp hqa fresh
  have forces {z : ℕ} (hz : 0 < z) (hzq : z < q)
      (hit : ¬ z.Coprime (a (k+3))) : r ∣ z := by
    by_contra hn
    apply hit
    rw [e]
    exact (hr.coprime_iff_not_dvd.mpr hn).symm.mul_right
      (hqp.coprime_iff_not_dvd.mpr fun hd => hzq.not_ge (Nat.le_of_dvd hz hd)).symm
  have h1 := forces hm (by omega) (hM (k+3) (by omega))
  have h2 := forces hw (by omega) (hW (k+3) (by omega))
  exact hr.ne_one ((Nat.Coprime.of_dvd_left h1 c).eq_one_of_dvd h2)

/-- Every squarefree composite occurs. If m were missed, all late terms
would meet m. A product of two primes beyond m and the entire initial
segment would therefore be missed as well. -/
private theorem occurs {m : ℕ} (hm : 2 ≤ m) (hp : P m) : ∃ i ≥ 1, a i = m := by
  by_contra! miss
  obtain ⟨M, hM⟩ := tail_hits hm hp miss
  obtain ⟨r, hr, hrp⟩ :=
    Nat.exists_infinite_primes (m + (∑ i ∈ range M, a (i+1)) + 1)
  obtain ⟨s, hs, hsp⟩ := Nat.exists_infinite_primes (r+1)
  have pos : 0 < m := by omega
  have hc : m.Coprime (r*s) := by
    apply Nat.Coprime.mul_right
    · exact (hrp.coprime_iff_not_dvd.mpr fun hd => by have := Nat.le_of_dvd pos hd; omega).symm
    · exact (hsp.coprime_iff_not_dvd.mpr fun hd => by have := Nat.le_of_dvd pos hd; omega).symm
  have hle := Nat.le_mul_of_pos_right r hsp.pos
  have miss' : ∀ i ≥ 1, a i ≠ r*s := by
    intro i hi he
    by_cases late : M ≤ i
    · exact hM i late (he.symm ▸ hc)
    · obtain ⟨u, rfl⟩ : ∃ u, i = u+1 := ⟨i-1, by omega⟩
      have bound' := lePrefix (i:=u) (k:=M) (by omega)
      omega
  exact incompatible pos (Nat.mul_pos hrp.pos hsp.pos) hc ⟨M,hM⟩
    (tail_hits (by omega) (pairP hrp hsp (by omega)) miss')

end A361321Cover

open A361321Cover in
theorem OMA.solution : OMA.R_oeis_a361321_R1.H1 := by
  intro d p hd hp hsq _ N
  have hpd : 2 ≤ p*d := hd.trans (Nat.le_mul_of_pos_left d hp.pos)
  obtain ⟨q, hq, hqp⟩ :=
    Nat.exists_infinite_primes (p*d + (∑ i ∈ range N, a (i+1)) + 1)
  have hc : q.Coprime (p*d) :=
    hqp.coprime_iff_not_dvd.mpr fun h => by
      have := Nat.le_of_dvd (show 0 < p*d by omega) h
      omega
  have hle := Nat.le_mul_of_pos_right q (show 0 < p*d by omega)
  have hP : P (q*(p*d)) :=
    ⟨(Nat.squarefree_mul hc).2 ⟨hqp.squarefree, hsq⟩, Nat.not_prime_mul hqp.ne_one (by omega)⟩
  obtain ⟨i, hi, he⟩ := occurs (by omega) hP
  refine ⟨i, ?_, he.symm ▸ dvd_mul_left (p*d) q⟩
  by_contra! hl
  obtain ⟨u, rfl⟩ : ∃ u, i = u+1 := ⟨i-1, by omega⟩
  have := lePrefix (i:=u) (k:=N) (by omega)
  omega
