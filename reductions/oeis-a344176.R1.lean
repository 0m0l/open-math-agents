import OMAStatements.S_oeis_a344176

/-!
# Initial prime order in the alternating Yellowstone sequence

Check 96 exact values against the minimum rule, including the positions
23 and 29 of primes 13 and 11. The prime values in this prefix comprise all
primes through 37. A later prime cannot create an additional inversion
with a prime in the checked prefix.
Source: https://oeis.org/A344176
Credit: @kimihiro64
-/

namespace OMA.R_oeis_a344176_R1

open OMA.S_oeis_a344176

private def tab : List ℕ := [0,1,2,3,4,9,8,15,14,5,6,25,12,35,16,7,10,21,20,27,22,39,28,13,18,65,24,55,26,11,30,77,32,33,34,45,38,51,40,17,36,85,42,95,44,19,46,57,50,63,52,49,48,91,54,119,58,105,62,69,56,23,60,161,64,115,66,125,68,75,74,81,70,87,76,29,72,145,78,155,82,31,80,93,86,99,92,111,88,37,84,185,94,135,98,117,100]

private def y (n : ℕ) : ℕ := tab[n]!

private def history (n : ℕ) : List ℕ := (tab.drop 1).take (n-1)

private theorem history_iff {n k : ℕ} (hn : n ≤ 96) :
    k ∈ history n ↔ ∃ i : ℕ, 1 ≤ i ∧ i < n ∧ y i = k := by
  change k ∈ (tab.drop 1).take (n-1) ↔ _
  rw [List.mem_iff_getElem]
  have len : tab.length = 97 := by decide
  constructor
  · rintro ⟨i,hi,he⟩
    have hlen : i < n-1 := by
      rw [List.length_take] at hi
      exact hi.trans_le (min_le_left _ _)
    refine ⟨1+i,by omega,by omega,?_⟩
    simpa only [List.getElem_take, List.getElem_drop, y, getElem!_pos tab (1+i) (by omega : 1+i < tab.length)] using he
  · rintro ⟨i,hi,hin,he⟩
    have bi : i-1 < ((tab.drop 1).take (n-1)).length := by
      rw [List.length_take,List.length_drop,len]
      omega
    refine ⟨i-1,bi,?_⟩
    simp only [List.getElem_take, List.getElem_drop, show 1+(i-1)=i by omega]
    simpa only [y, getElem!_pos tab i (by omega : i < tab.length)] using he

private def test (n k : ℕ) : Prop :=
  1 < Nat.gcd k (y (n-2)) ∧ Nat.Coprime k (y (n-1)) ∧
    k % 2 ≠ y (n-1) % 2 ∧ k ∉ history n

private instance (n k : ℕ) : Decidable (test n k) := by unfold test; infer_instance

private theorem test_iff {n k : ℕ} (hn : n ≤ 96) : test n k ↔ k ∈ Cand y n := by
  unfold test
  change _ ↔ (∀ i : ℕ, 1 ≤ i → i < n → y i ≠ k) ∧ 1 < Nat.gcd k (y (n-2)) ∧
    Nat.Coprime k (y (n-1)) ∧ k % 2 ≠ y (n-1) % 2
  rw [history_iff hn]
  constructor
  · rintro ⟨a,b,c,no⟩
    exact ⟨fun i h1 h2 he => no ⟨i,h1,h2,he⟩,a,b,c⟩
  · rintro ⟨no,a,b,c⟩
    exact ⟨a,b,c,fun ⟨i,h1,h2,he⟩ => no i h1 h2 he⟩

set_option maxRecDepth 3500 in
set_option maxHeartbeats 5000000 in
private theorem chosen :
    ∀ n : Fin 97, 4 ≤ n.val → test n.val (y n.val) := by decide +kernel

set_option maxRecDepth 3500 in
set_option maxHeartbeats 4000000 in
private theorem miss4 (n : ℕ) (h0 : 4 ≤ n) (h1 : n ≤ 11) :
    ∀ k : Fin (y n), ¬ test n k.val := by
  interval_cases n <;> decide +kernel

set_option maxRecDepth 3500 in
set_option maxHeartbeats 4000000 in
private theorem miss12 (n : ℕ) (h0 : 12 ≤ n) (h1 : n ≤ 19) :
    ∀ k : Fin (y n), ¬ test n k.val := by
  interval_cases n <;> decide +kernel

set_option maxRecDepth 3500 in
set_option maxHeartbeats 4000000 in
private theorem miss20 (n : ℕ) (h0 : 20 ≤ n) (h1 : n ≤ 27) :
    ∀ k : Fin (y n), ¬ test n k.val := by
  interval_cases n <;> decide +kernel

set_option maxRecDepth 3500 in
set_option maxHeartbeats 4000000 in
private theorem miss28 (n : ℕ) (h0 : 28 ≤ n) (h1 : n ≤ 35) :
    ∀ k : Fin (y n), ¬ test n k.val := by
  interval_cases n <;> decide +kernel

set_option maxRecDepth 3500 in
set_option maxHeartbeats 4000000 in
private theorem miss36 (n : ℕ) (h0 : 36 ≤ n) (h1 : n ≤ 43) :
    ∀ k : Fin (y n), ¬ test n k.val := by
  interval_cases n <;> decide +kernel

set_option maxRecDepth 3500 in
set_option maxHeartbeats 4000000 in
private theorem miss44 (n : ℕ) (h0 : 44 ≤ n) (h1 : n ≤ 51) :
    ∀ k : Fin (y n), ¬ test n k.val := by
  interval_cases n <;> decide +kernel

set_option maxRecDepth 3500 in
set_option maxHeartbeats 4000000 in
private theorem miss52 (n : ℕ) (h0 : 52 ≤ n) (h1 : n ≤ 59) :
    ∀ k : Fin (y n), ¬ test n k.val := by
  interval_cases n <;> decide +kernel

set_option maxRecDepth 3500 in
set_option maxHeartbeats 4000000 in
private theorem miss60 (n : ℕ) (h0 : 60 ≤ n) (h1 : n ≤ 67) :
    ∀ k : Fin (y n), ¬ test n k.val := by
  interval_cases n <;> decide +kernel

set_option maxRecDepth 3500 in
set_option maxHeartbeats 4000000 in
private theorem miss68 (n : ℕ) (h0 : 68 ≤ n) (h1 : n ≤ 75) :
    ∀ k : Fin (y n), ¬ test n k.val := by
  interval_cases n <;> decide +kernel

set_option maxRecDepth 3500 in
set_option maxHeartbeats 4000000 in
private theorem miss76 (n : ℕ) (h0 : 76 ≤ n) (h1 : n ≤ 83) :
    ∀ k : Fin (y n), ¬ test n k.val := by
  interval_cases n <;> decide +kernel

set_option maxRecDepth 3500 in
set_option maxHeartbeats 4000000 in
private theorem miss84 (n : ℕ) (h0 : 84 ≤ n) (h1 : n ≤ 91) :
    ∀ k : Fin (y n), ¬ test n k.val := by
  interval_cases n <;> decide +kernel

set_option maxRecDepth 3500 in
set_option maxHeartbeats 4000000 in
private theorem miss92 (n : ℕ) (h0 : 92 ≤ n) (h1 : n ≤ 96) :
    ∀ k : Fin (y n), ¬ test n k.val := by
  interval_cases n <;> decide +kernel

private theorem miss (n : ℕ) (h0 : 4 ≤ n) (h1 : n ≤ 96) :
    ∀ k : Fin (y n), ¬ test n k.val := by
  by_cases t4 : n ≤ 11
  · exact miss4 n (by omega) t4
  by_cases t12 : n ≤ 19
  · exact miss12 n (by omega) t12
  by_cases t20 : n ≤ 27
  · exact miss20 n (by omega) t20
  by_cases t28 : n ≤ 35
  · exact miss28 n (by omega) t28
  by_cases t36 : n ≤ 43
  · exact miss36 n (by omega) t36
  by_cases t44 : n ≤ 51
  · exact miss44 n (by omega) t44
  by_cases t52 : n ≤ 59
  · exact miss52 n (by omega) t52
  by_cases t60 : n ≤ 67
  · exact miss60 n (by omega) t60
  by_cases t68 : n ≤ 75
  · exact miss68 n (by omega) t68
  by_cases t76 : n ≤ 83
  · exact miss76 n (by omega) t76
  by_cases t84 : n ≤ 91
  · exact miss84 n (by omega) t84
  exact miss92 n (by omega) h1

private theorem prefix_exact (A : ℕ → ℕ) (hA : IsSeq A) (n : ℕ) (hp : 1 ≤ n) (hn : n ≤ 96) :
    A n = y n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h4 : 4 ≤ n
    · have eqCand : Cand A n = Cand y n := by
        ext k
        change ((∀ i : ℕ, 1 ≤ i → i < n → A i ≠ k) ∧ 1 < Nat.gcd k (A (n-2)) ∧
          Nat.Coprime k (A (n-1)) ∧ k%2 ≠ A (n-1)%2) ↔
          ((∀ i : ℕ, 1 ≤ i → i < n → y i ≠ k) ∧ 1 < Nat.gcd k (y (n-2)) ∧
          Nat.Coprime k (y (n-1)) ∧ k%2 ≠ y (n-1)%2)
        rw [ih (n-2) (by omega) (by omega) (by omega),ih (n-1) (by omega) (by omega) (by omega)]
        have unused : (∀ i : ℕ, 1 ≤ i → i < n → A i ≠ k) ↔
            (∀ i : ℕ, 1 ≤ i → i < n → y i ≠ k) := by
          constructor <;> intro hh i h0 h1
          · rw [← ih i h1 h0 (by omega)]
            exact hh i h0 h1
          · rw [ih i h1 h0 (by omega)]
            exact hh i h0 h1
        rw [unused]
      have ay : IsLeast (Cand y n) (A n) := eqCand ▸ hA.2.2.2 n h4
      have byy : IsLeast (Cand y n) (y n) := by
        refine ⟨(test_iff hn).mp (chosen ⟨n,by omega⟩ h4),?_⟩
        intro k hk
        by_contra! bad
        exact miss n h4 hn ⟨k,bad⟩ ((test_iff hn).mpr hk)
      exact le_antisymm (ay.2 byy.1) (byy.2 ay.1)
    · interval_cases n
      · exact hA.1
      · exact hA.2.1
      · exact hA.2.2.1

private theorem uniq (A : ℕ → ℕ) (hA : IsSeq A) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (e : A i = A j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · by_cases h4 : 4 ≤ j
    · exact ((hA.2.2.2 j h4).1.1 i hi h e).elim
    · have small : ∀ l : ℕ, 1 ≤ l → l ≤ 3 → A l = l := by
        intro l a b
        interval_cases l
        · exact hA.1
        · exact hA.2.1
        · exact hA.2.2.1
      rw [small i hi (by omega), small j hj (by omega)] at e
      omega
  · exact h
  · by_cases h4 : 4 ≤ i
    · exact ((hA.2.2.2 i h4).1.1 j hj h e.symm).elim
    · have small : ∀ l : ℕ, 1 ≤ l → l ≤ 3 → A l = l := by
        intro l a b
        interval_cases l
        · exact hA.1
        · exact hA.2.1
        · exact hA.2.2.1
      rw [small i hi (by omega), small j hj (by omega)] at e
      omega

set_option maxRecDepth 3500 in
set_option maxHeartbeats 4000000 in
private theorem ordCert :
    ∀ i j : Fin 97, (y i.val).Prime → (y j.val).Prime → y i.val < y j.val →
      ¬ (y i.val = 11 ∧ y j.val = 13) → i.val < j.val := by decide +kernel

private theorem limitCert :
    ∀ i : Fin 97, (y i.val).Prime → y i.val ≤ 37 := by decide +kernel

set_option maxRecDepth 3500 in
set_option maxHeartbeats 2000000 in
private theorem allCert :
    ∀ q : Fin 38, q.val.Prime → ∃ j : Fin 97, 1 ≤ j.val ∧ y j.val = q.val := by decide +kernel

def H1 : Prop := ∀ A : ℕ → ℕ, IsSeq A →
  ∀ p q i j : ℕ, p.Prime → q.Prime → p < q → q % 4 = 1 →
    96 < i → 96 < j → A i = p → A j = q → i < j

def H2 : Prop := ∀ A : ℕ → ℕ, IsSeq A →
  ∀ p q i j : ℕ, p.Prime → q.Prime → p < q → q % 4 ≠ 1 →
    96 < i → 96 < j → A i = p → A j = q → i < j

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a344176.main := by
  intro h1 h2 A ha
  constructor
  · intro p q i j hp hq hpq hne hi hj ei ej
    by_cases il : i ≤ 96
    · by_cases jl : j ≤ 96
      · rw [prefix_exact A ha i hi il] at ei
        rw [prefix_exact A ha j hj jl] at ej
        exact ordCert ⟨i,by omega⟩ ⟨j,by omega⟩ (ei ▸ hp) (ej ▸ hq)
          (by simpa only [ei,ej] using hpq) (by simpa only [ei,ej] using hne)
      · omega
    · by_cases jl : j ≤ 96
      · rw [prefix_exact A ha j hj jl] at ej
        have ql : q ≤ 37 := ej ▸ limitCert ⟨j,by omega⟩ (ej ▸ hq)
        obtain ⟨r,hr,er⟩ := allCert ⟨p,by omega⟩ hp
        have ec : A r.val = p := (prefix_exact A ha r.val hr (by omega)).trans er
        have eq := uniq A ha hi hr (ei.trans ec.symm)
        omega
      · by_cases hr : q%4=1
        · exact h1 A ha p q i j hp hq hpq hr (by omega) (by omega) ei ej
        · exact h2 A ha p q i j hp hq hpq hr (by omega) (by omega) ei ej
  · exact ⟨23,29,by decide,by decide,
      prefix_exact A ha 23 (by decide) (by decide),
      prefix_exact A ha 29 (by decide) (by decide)⟩

end OMA.R_oeis_a344176_R1
