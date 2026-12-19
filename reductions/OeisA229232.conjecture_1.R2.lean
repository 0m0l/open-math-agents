import FormalConjectures.OEIS.«229232»
import Mathlib.Combinatorics.Hall.Finite

/-!
Choose labels for alternate positions (the anchors). Each remaining gap can use
any label giving prime products minus one with its two anchors. Hall's condition
is precisely the availability of distinct representatives for all gaps after
reserving the anchors. Thus the search for the second half of a circular order
is a bipartite matching problem.

For odd length there must be two adjacent odd labels. Their product minus one
is even, hence equals two, so this edge is necessarily 1--3. Cut there to
obtain a linear sequence of anchors with prescribed ends. For even length the
anchors form a circle and their labels need not have the same parity.
-/

namespace OMA.R_OeisA229232_conjecture_1_R2

/-- A circular anchor order whose gaps satisfy Hall's condition. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 < n → n % 2 = 0 →
    ∃ a : Fin n → Fin n,
      let allowed (i : Fin n) : Finset (Fin n) :=
        if i.val % 2 = 0 then {a i} else
          Finset.univ.filter fun v => ∀ j : Fin n,
            (j.val + 1 = i.val ∨ i.val + 1 = j.val ∨ (i.val + 1 = n ∧ j.val = 0)) →
            ((v.val + 1) * ((a j).val + 1) - 1).Prime
      ∀ s : Finset (Fin n), s.card ≤ (s.biUnion allowed).card

/-- A linear anchor order from label 1 to label 3 with matchable gaps. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 < n → n ≠ 13 → n % 2 = 1 →
    ∃ a : Fin n → Fin n,
      (∀ j, j.val = 0 → (a j).val = 0) ∧
      (∀ j, j.val + 1 = n → (a j).val = 2) ∧
      let allowed (i : Fin n) : Finset (Fin n) :=
        if i.val % 2 = 0 then {a i} else
          Finset.univ.filter fun v => ∀ j : Fin n,
            (j.val + 1 = i.val ∨ i.val + 1 = j.val) →
            ((v.val + 1) * ((a j).val + 1) - 1).Prime
      ∀ s : Finset (Fin n), s.card ≤ (s.biUnion allowed).card

-- The orbit count adapts the paired-rotation argument in the merged R1.H1 proof.
theorem same_rot {a : List ℕ} (ha : a.Nodup) {n i j : ℕ} (len : a.length=n)
    (hi : i<n) (hj : j<n) (he : a.rotate i = a.rotate j) : i=j := by
  have h0 : 0 < (a.rotate i).length := by simp [len]; omega
  have eq := List.getElem_of_eq he (i := 0) h0
  simp only [List.getElem_rotate, zero_add, len, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at eq
  exact ha.getElem_inj_iff.mp eq

theorem incr {i n : ℕ} (h : i<n) : (1+i)%n = if 1+i=n then 0 else 1+i := by
  split
  next h' => rw [h',Nat.mod_self]
  next h' => apply Nat.mod_eq_of_lt; omega

theorem opposite {a : List ℕ} (ha : a.Nodup) {n i j : ℕ} (hn : 3≤n) (len : a.length=n)
    (hi : i<n) (hj : j<n) : a.rotate i ≠ a.reverse.rotate j := by
  intro he
  have h0 : 0 < (a.rotate i).length := by simp [len]; omega
  have h1 : 1 < (a.rotate i).length := by simp [len]; omega
  have e0 := List.getElem_of_eq he (i := 0) h0
  have e1 := List.getElem_of_eq he (i := 1) h1
  simp only [List.getElem_rotate, List.getElem_reverse, List.length_reverse, zero_add, len,
    Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at e0 e1
  have a0 := ha.getElem_inj_iff.mp e0
  have a1 := ha.getElem_inj_iff.mp e1
  simp only [incr hi, incr hj] at a0 a1
  split at a1 <;> split at a1 <;> omega

theorem good_rotate (n : ℕ) (l : List ℕ) (j : ℕ)
    (h : (l.zip (l.rotate (n - 1))).all (fun e => decide (e.1 * e.2 - 1).Prime) = true) :
    ((l.rotate j).zip ((l.rotate j).rotate (n - 1))).all
      (fun e => decide (e.1 * e.2 - 1).Prime) = true := by
  have he : ((l.rotate j).zip ((l.rotate j).rotate (n-1))) = (l.zip (l.rotate (n-1))).rotate j := by
    change List.zipWith Prod.mk _ _ = (List.zipWith Prod.mk l (l.rotate (n-1))).rotate j
    rw [List.zipWith_rotate_distrib _ _ _ _ (by simp), List.rotate_rotate, List.rotate_rotate, Nat.add_comm j]
  rw [he, List.all_eq_true]
  intro x hx
  exact List.all_eq_true.mp h x ((List.rotate_perm _ j).mem_iff.mp hx)

theorem positive {n : ℕ} (hn : 3≤n) (a : List ℕ)
    (ha : a.Perm ((List.range n).map (·+1)))
    (ga : (a.zip (a.rotate (n - 1))).all (fun e => decide (e.1 * e.2 - 1).Prime) = true)
    (gb : (a.reverse.zip (a.reverse.rotate (n - 1))).all
      (fun e => decide (e.1 * e.2 - 1).Prime) = true) : 0 < OeisA229232.a n := by
  let row (j : ℕ) := if j < n then a.rotate j else a.reverse.rotate (j - n)
  have hb := a.reverse_perm.trans ha
  have len : a.length = n := by simpa using ha.length_eq
  have hnd : a.Nodup := ha.nodup_iff.mpr (List.nodup_range.map (fun _ _ h => Nat.succ.inj h))
  classical
  let L := (((List.range n).map (·+1)).permutations').filter (fun p : List ℕ => (p.zip (p.rotate (n - 1))).all fun e => decide (e.1 * e.2 - 1).Prime)
  have hmem (j : Fin (2*n)) : row j ∈ L := by
    apply List.mem_filter.mpr
    simp only [row]
    split
    · exact ⟨List.mem_permutations'.mpr ((List.rotate_perm ..).trans ha),good_rotate n a _ ga⟩
    · exact ⟨List.mem_permutations'.mpr ((List.rotate_perm ..).trans hb),good_rotate n a.reverse _ gb⟩
  let f (j : Fin (2*n)) : { l // l ∈ L.toFinset } :=
    ⟨row j, List.mem_toFinset.mpr (hmem j)⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    have he : row i = row j := congrArg Subtype.val hij
    simp only [row] at he
    by_cases hi : i.val < n <;> by_cases hj : j.val < n
    · simp [hi,hj] at he
      exact same_rot hnd len hi hj he
    · rw [if_pos hi, if_neg hj] at he
      exact (opposite hnd hn len hi (by omega) he).elim
    · rw [if_neg hi, if_pos hj] at he
      exact (opposite hnd hn len hj (by omega) he.symm).elim
    · rw [if_neg hi,if_neg hj] at he
      have eq := same_rot (show a.reverse.Nodup by simpa using hnd) (by simpa using len) (by omega : i.val-n < n) (by omega : j.val-n < n) he
      omega
  have hsize := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin, Fintype.card_coe] at hsize
  have hl : 2*n ≤ L.length := hsize.trans (List.toFinset_card_le L)
  unfold OeisA229232.a
  rw [if_neg (by omega)]
  change 0 < L.length / (2*n)
  exact Nat.div_pos hl (by omega)

theorem indexed_positive {n : ℕ} (hn : 5 < n) (f : Fin n → Fin n) (hf : Function.Injective f)
    (edges : ∀ i j : Fin n, (i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
        (i.val = 0 ∧ j.val + 1 = n) ∨ (j.val = 0 ∧ i.val + 1 = n)) →
      (((f i).val + 1) * ((f j).val + 1) - 1).Prime) : 0 < OeisA229232.a n := by
  let p := List.ofFn fun i : Fin n => (f i).val + 1
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩
  have hp := σ.ofFn_comp_perm (fun i : Fin n => i.val + 1)
  have he : (List.ofFn fun i : Fin n => i.val + 1) = (List.range n).map (·+1) := by
    apply List.ext_getElem <;> simp
  have hp' : p.Perm ((List.range n).map (·+1)) := he ▸ hp
  have test (l : List ℕ) (len : l.length = n)
      (step : ∀ i j : ℕ, (hi : i < n) → (hj : j < n) →
        (i + 1 = j ∨ j + 1 = i ∨ (i = 0 ∧ j + 1 = n) ∨ (j = 0 ∧ i + 1 = n)) →
        (l[i]'(by omega) * l[j]'(by omega) - 1).Prime) :
      ((l.zip (l.rotate (n - 1))).all fun e => decide (e.1 * e.2 - 1).Prime) = true := by
    apply List.all_eq_true.mpr
    intro e he
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    simp only [List.length_zip, List.length_rotate, min_self, len] at hi
    simp only [List.getElem_zip, List.getElem_rotate, decide_eq_true_eq]
    apply step i _ hi (by rw [len]; exact Nat.mod_lt _ (by omega))
    rw [len]
    by_cases hz : i = 0
    · subst i
      simp [Nat.mod_eq_of_lt (by omega : n - 1 < n)]
      omega
    · have h : i + (n - 1) = (i - 1) + n := by omega
      rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  apply positive (by omega) p hp'
  · apply test p (by simp [p])
    intro i j hi hj adj
    simpa [p] using edges ⟨i, hi⟩ ⟨j, hj⟩ adj
  · apply test p.reverse (by simp [p])
    intro i j hi hj adj
    simp only [List.getElem_reverse, List.length_ofFn, p, List.getElem_ofFn]
    apply edges
    simp only
    omega

theorem main : H1 → H2 → type_of% @OeisA229232.conjecture_1 := by
  intro even odd n hn h13
  by_cases parity : n % 2 = 0
  · obtain ⟨a, hall⟩ := even n hn parity
    obtain ⟨f, inj, mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' _).mp hall
    have anchor (i : Fin n) (h : i.val % 2 = 0) : f i = a i := by
      simpa [h] using mem i
    have gap (i j : Fin n) (h : i.val % 2 ≠ 0) (hj : j.val % 2 = 0)
        (near : j.val + 1 = i.val ∨ i.val + 1 = j.val ∨ (i.val + 1 = n ∧ j.val = 0)) :
        (((f i).val + 1) * ((f j).val + 1) - 1).Prime := by
      rw [anchor j hj]
      have m := mem i
      simp only [if_neg h, Finset.mem_filter] at m
      exact m.2 j near
    apply indexed_positive hn f inj
    intro i j adj
    by_cases hi : i.val % 2 = 0
    · by_cases hj : j.val % 2 = 0
      · omega
      · rw [Nat.mul_comm]
        exact gap j i hj hi (by omega)
    · exact gap i j hi (by omega) (by omega)
  · obtain ⟨a, first, last, hall⟩ := odd n hn h13 (by omega)
    obtain ⟨f, inj, mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' _).mp hall
    have anchor (i : Fin n) (h : i.val % 2 = 0) : f i = a i := by
      simpa [h] using mem i
    have gap (i j : Fin n) (h : i.val % 2 ≠ 0) (hj : j.val % 2 = 0)
        (near : j.val + 1 = i.val ∨ i.val + 1 = j.val) :
        (((f i).val + 1) * ((f j).val + 1) - 1).Prime := by
      rw [anchor j hj]
      have m := mem i
      simp only [if_neg h, Finset.mem_filter] at m
      exact m.2 j near
    apply indexed_positive hn f inj
    intro i j adj
    by_cases hi : i.val % 2 = 0
    · by_cases hj : j.val % 2 = 0
      · rw [anchor i hi, anchor j hj]
        rcases (show (i.val = 0 ∧ j.val + 1 = n) ∨ (j.val = 0 ∧ i.val + 1 = n) by omega) with h | h
        · rw [first i h.1, last j h.2]
          decide
        · rw [last i h.2, first j h.1]
          decide
      · rw [Nat.mul_comm]
        exact gap j i hj hi (by omega)
    · exact gap i j hi (by omega) (by omega)

end OMA.R_OeisA229232_conjecture_1_R2
