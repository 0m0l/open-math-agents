import OMAStatements.S_oeis_a372032
import Mathlib

/-!
# Least modular hitting times in the greedy XOR tree

For each target `m` and modulus `q`, take the first positive sequence index
whose value is congruent to `m`. Every residue class contains arbitrarily
large values, so this least index exists. Every term satisfies `a j ≤ 4*j`.
Consequently a missing `m` forces the first modular hit to cost at least
`(q+m)/4` for every `q>m`. An actual occurrence bounds every first hitting
time uniformly. The remaining step asks for moduli where the first hit lies
strictly below this linear obstruction.

The positivity and injectivity lemmas are from @er3s56's PR #158703, using
@RoaringRagnar's prefix analysis. The statement of Rémy Sigrist's OEIS
conjecture was contributed by Sudharsan Rajendiran.
-/

namespace OMA.R_oeis_a372032_R2
open OMA.S_oeis_a372032

/-- For each integer, find arbitrarily large moduli giving an early first hit. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → ∀ N : ℕ, ∃ q : ℕ, max m N < q ∧
  4 * sInf {j : ℕ | 0 < j ∧ a j ≡ m [MOD q]} < q+m

/-- The arithmetic progression is reached, and the value of its first term
    obeys the linear bound in its index. -/
def H2 : Prop := ∀ m q : ℕ, 0 < m → m < q →
  let j := sInf {i : ℕ | 0 < i ∧ a i ≡ m [MOD q]}
  0 < j ∧ a j ≡ m [MOD q] ∧ a j ≤ 4*j

theorem greedy_fresh (L : List ℕ) (n : ℕ) (ht : 0 < L.getD (n - 1) 0) :
    let x := choose L n
    let y := op x (L.getD (n - 1) 0)
    0 < x ∧ x ∉ L ∧ 0 < y ∧ y ∉ L ∧ y ≠ x := by
  let t := L.getD (n - 1) 0
  let P := fun x : ℕ ↦ 0 < x ∧ x ∉ L ∧ 0 < x ^^^ t ∧ (x ^^^ t) ∉ L ∧ x ^^^ t ≠ x
  let used := insert 0 L.toFinset
  let forbidden := used ∪ used.image (fun x ↦ x ^^^ t)
  obtain ⟨m, hm⟩ := forbidden.finite_toSet.exists_notMem
  have h₁ : m ∉ used := fun h ↦ hm (Finset.mem_union_left _ h)
  have h₂ : m ^^^ t ∉ used := fun h ↦ hm (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨m ^^^ t, h, by simp⟩))
  simp only [used, Finset.mem_insert, List.mem_toFinset, not_or] at h₁ h₂
  have hchange : m ^^^ t ≠ m := by
    intro he
    have hzero : t = 0 := calc
      t = m ^^^ (m ^^^ t) := by simp
      _ = m ^^^ m := by rw [he]
      _ = 0 := Nat.xor_self _
    exact ht.ne' hzero
  change P (sInf {x | P x})
  exact Nat.sInf_mem (s := {x | P x})
    ⟨m, Nat.pos_of_ne_zero h₁.1, h₁.2, Nat.pos_of_ne_zero h₂.1, h₂.2, hchange⟩

theorem prefix_facts (k : ℕ) :
    (terms k).length = 2 * k + 1 ∧ (terms k).Nodup ∧ ∀ x ∈ terms k, 0 < x := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    let L := terms k
    let x := choose L (k + 1)
    let y := op x (L.getD k 0)
    have hi : k < L.length := by change k < (terms k).length; rw [ih.1]; omega
    have hp : L.getD k 0 ∈ L := by
      rw [List.getD_eq_getElem _ 0 hi]
      exact List.getElem_mem hi
    have hg := greedy_fresh L (k + 1) (by simpa using ih.2.2 _ hp)
    change 0 < x ∧ x ∉ L ∧ 0 < y ∧ y ∉ L ∧ y ≠ x at hg
    have step : terms (k + 1) = L ++ [x, y] := rfl
    rw [step]
    refine ⟨by simp [L, ih.1]; omega, ?_, ?_⟩
    · apply List.nodup_append.mpr
      refine ⟨ih.2.1, by simp [Ne.symm hg.2.2.2.2], ?_⟩
      intro z hz w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact fun h ↦ hg.2.1 (h ▸ hz)
      · obtain rfl := List.mem_singleton.mp hw
        exact fun h ↦ hg.2.2.2.1 (h ▸ hz)
    · intro z hz
      rw [List.mem_append, List.mem_cons, List.mem_singleton] at hz
      rcases hz with hz | rfl | rfl
      · exact ih.2.2 _ hz
      · exact hg.1
      · exact hg.2.2.1

theorem same_entry {k j i : ℕ} (h : k ≤ j) (hi : i < (terms k).length) :
    (terms j).getD i 0 = (terms k).getD i 0 := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    change ((terms j) ++ _).getD i 0 = (terms k).getD i 0
    rw [List.getD_append, ih]
    rw [(prefix_facts k).1] at hi
    rw [(prefix_facts j).1]
    omega

theorem positive_injective :
    Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ∧ Set.InjOn a {n : ℕ | 1 ≤ n} := by
  have index_valid {n : ℕ} (hn : 1 ≤ n) : n - 1 < (terms n).length := by
    rw [(prefix_facts n).1]
    omega
  constructor
  · intro n hn
    change 1 ≤ n at hn
    change 0 < (terms n).getD (n - 1) 0
    apply (prefix_facts n).2.2
    rw [List.getD_eq_getElem _ 0 (index_valid hn)]
    exact List.getElem_mem _
  · intro i hi j hj he
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    let K := max i j
    have hiK : i ≤ K := le_max_left _ _
    have hjK : j ≤ K := le_max_right _ _
    have hi' : i - 1 < (terms K).length := by rw [(prefix_facts K).1]; omega
    have hj' : j - 1 < (terms K).length := by rw [(prefix_facts K).1]; omega
    change (terms i).getD (i - 1) 0 = (terms j).getD (j - 1) 0 at he
    rw [← same_entry hiK (index_valid hi), ← same_entry hjK (index_valid hj),
      List.getD_eq_getElem _ 0 hi', List.getD_eq_getElem _ 0 hj'] at he
    have he' := (List.Nodup.getElem_inj_iff (prefix_facts K).2.1).mp he
    omega


/-- A true hit gives the early modular estimates uniformly in the modulus. -/
theorem necessary (surj : ∀ m : ℕ, 0 < m → ∃ j : ℕ, 0 < j ∧ a j=m) : H1 := by
  intro m hm N; obtain ⟨j,hj,he⟩ := surj m hm
  let q:=max (max m N) (4*j)+1
  have feasible : j ∈ {i : ℕ | 0 < i ∧ a i ≡ m [MOD q]} := ⟨hj,by rw [he]⟩
  have low := Nat.sInf_le feasible
  exact ⟨q,by dsimp [q]; omega,by dsimp [q] at *; omega⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a372032.main := by
  intro fast correct
  refine ⟨positive_injective.1,positive_injective.2,?_⟩
  intro m hm
  have pos : 0 < m := hm
  obtain ⟨q,hq,hfast⟩ := fast m pos m
  have greater : m < q := by simpa using hq
  let j:=sInf {i : ℕ | 0 < i ∧ a i ≡ m [MOD q]}
  obtain ⟨hj,hit,size⟩ := correct m q pos greater
  change 4*j<q+m at hfast; change a j≤4*j at size
  have mod : a j % q=m := Eq.trans hit (Nat.mod_eq_of_lt greater)
  have val : a j = m := by
    have div := Nat.mod_add_div (a j) q; rw [mod] at div
    by_cases zero : a j/q=0
    · simpa [zero] using div.symm
    · have h := Nat.le_mul_of_pos_right q (Nat.pos_of_ne_zero zero); omega
  exact ⟨j,hj,val⟩

end OMA.R_oeis_a372032_R2
