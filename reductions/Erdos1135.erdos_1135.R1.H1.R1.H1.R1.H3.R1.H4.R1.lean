import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H3_R1
import Mathlib.Data.Nat.Log

/-! Continue the dyadic sieve through 4096 accelerated steps. At the first
crossing of slope one, bound the entire affine offset by the number of odd
steps. A small exact table handles inputs below the uniform cutoff. -/

namespace OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H3_R1_H4_R1

open Function CollatzConjecture

private theorem offset (T : ℕ → ℕ) (C : ℕ → ℕ → ℕ)
    (hT : ∀ x, T x = if x % 2 = 0 then x/2 else (3*x+1)/2)
    (h0 : ∀ n, C 0 n = 0)
    (hsucc : ∀ k n, C (k+1) n = C k n + T^[k] n % 2)
    (n k : ℕ) (hprev : ∀ j < k, 2^j ≤ 3^C j n) :
    3*(2^k*T^[k] n) ≤ 3^C k n * (3*n+C k n) := by
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    have h := ih (fun j hj => hprev j (by omega))
    have hs := hprev k (by omega)
    let x := T^[k] n
    let a := C k n
    change 3*(2^k*x) ≤ 3^a*(3*n+a) at h
    change 2^k ≤ 3^a at hs
    rw [iterate_succ_apply', hsucc]
    change 3*(2^(k+1)*T x) ≤ 3^(a+x%2)*(3*n+(a+x%2))
    have hTx : 2*T x = if x % 2 = 0 then x else 3*x+1 := by
      rw [hT]
      split <;> omega
    rw [pow_succ, Nat.mul_assoc, hTx]
    by_cases he : x % 2 = 0
    · simpa [he] using h
    · have h1 : x % 2 = 1 := by omega
      rw [if_neg he, h1, pow_succ]
      calc
        _ = 3*(3*(2^k*x))+3*2^k := by ring
        _ ≤ 3*(3^a*(3*n+a))+3*3^a :=
          Nat.add_le_add (Nat.mul_le_mul_left 3 h) (Nat.mul_le_mul_left 3 hs)
        _ = _ := by ring

private theorem all_halves {α : Type} (s : ℕ) {l : List α} {p : α → Bool}
    (ha : (l.take s).all p = true) (hb : (l.drop s).all p = true) :
    l.all p = true := by rw [← List.take_append_drop s l, List.all_append, ha, hb]; rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem cutoff_check :
    (List.range' 1 4096).all (fun j =>
      let a := Nat.log 3 (2^j-1)
      decide (3^a * (3*860180+a) < 3*(2^j*860180))) = true := by
  apply all_halves 2048
  all_goals apply all_halves 1024
  all_goals apply all_halves 512
  all_goals apply all_halves 256
  all_goals as_aux_lemma => decide +kernel

private theorem descent_of_crossing
    (T : ℕ → ℕ) (C : ℕ → ℕ → ℕ)
    (hT : ∀ x, T x = if x % 2 = 0 then x/2 else (3*x+1)/2)
    (h0 : ∀ n, C 0 n = 0)
    (hsucc : ∀ k n, C (k+1) n = C k n + T^[k] n % 2)
    {n : ℕ} (hn : 860180 ≤ n)
    (hc : ∃ k ≤ 4096, 3^C k n < 2^k) : ∃ t, collatzStep^[t] n < n := by
  let P := fun k => k ≤ 4096 ∧ 3^C k n < 2^k
  have hex : ∃ k, P k := hc
  let k := Nat.find hex
  obtain ⟨hk, hlt⟩ : P k := Nat.find_spec hex
  have hpos : 0 < k := by
    by_contra! hzero
    have he : k = 0 := by omega
    simp [he, h0] at hlt
  have hbefore (j : ℕ) (hj : j < k) : 2^j ≤ 3^C j n := by
    by_contra! hbad
    exact Nat.find_min hex hj ⟨by omega, hbad⟩
  have hmem : k ∈ List.range' 1 4096 := by
    rw [List.mem_range']
    exact ⟨k-1, by omega, by omega⟩
  let a := Nat.log 3 (2^k-1)
  have hcheck := List.all_eq_true.mp cutoff_check k hmem
  have hzero : 2^k-1 ≠ 0 := by
    have hpow : 1 < 2^k := Nat.one_lt_pow (by omega) (by decide)
    omega
  have ha : C k n ≤ a := Nat.le_log_of_pow_le (by decide) (by omega)
  have hp : 3^C k n ≤ 3^a := Nat.pow_le_pow_right (by decide) ha
  have hc2 : 3^a*(3*860180+a) < 3*(2^k*860180) := of_decide_eq_true hcheck
  have ha2 : 3^a ≤ 2^k := (Nat.pow_log_le_self 3 hzero).trans (Nat.sub_le _ _)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn
  have hcut : 3^C k n*(3*n+C k n) < 3*(2^k*n) := by
    calc
      _ ≤ 3^a*(3*n+a) := Nat.mul_le_mul hp (Nat.add_le_add_left ha _)
      _ = 3^a*(3*860180+a) + 3*(3^a*d) := by rw [hd]; ring
      _ < 3*(2^k*860180) + 3*(2^k*d) :=
        Nat.add_lt_add_of_lt_of_le hc2 (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right d ha2))
      _ = 3*(2^k*n) := by rw [hd]; ring
  obtain ⟨t, ht⟩ := OMA.R_Erdos1135_erdos_1135_R1.accelerated_iterate T hT n k
  refine ⟨t, ?_⟩
  rw [ht]
  by_contra! hn'
  exact (not_lt_of_ge (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left (2^k) hn')))
    (lt_of_le_of_lt (offset T C hT h0 hsucc n k hbefore) hcut)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
private theorem small_values (T : ℕ → ℕ)
    (hT : T = fun v : ℕ => if v % 2 = 0 then v / 2 else (3*v+1)/2) :
    ∀ q : Fin 4, ∀ r ∈ ([205083, 205119, 205127, 205359, 205595, 205631, 205639, 205851, 205855, 205895, 206107, 206143, 206383, 206619, 206911, 206919, 207175, 207647, 207679, 207899, 207903, 208155, 208191, 208199, 208411, 208667, 208923, 221211, 221215, 221231, 221467, 221503, 221743, 222015, 222235, 222239, 222527, 222767, 223003, 223295, 223303, 223551, 223559, 224063, 224071, 224287, 224575, 224795, 224815, 225051, 225307, 225327, 237595, 237599, 237615, 237887, 237895, 238127, 238363, 238399, 238407, 238619, 238623, 238875, 238919, 239151, 239387, 239687, 240411, 240415, 240447, 240667, 240671, 240923, 240959, 241179, 241199, 241435, 241695, 253979, 254235, 254271, 254511, 254747, 254791, 255003, 255007, 255047, 255259, 255295, 255303, 255535, 255771, 255815, 256063, 256319, 256327, 256795, 256799, 256831, 257051, 257055, 257307, 257327, 257343, 257567, 257583, 257819, 257823, 258075] : List ℕ),
      ∃ j : Fin 101, T^[j.val] (262144*q.val+r) < 262144*q.val+r := by
  subst T
  decide +kernel

/-- Remaining parity paths with input congruent to one modulo nine. -/
def H1 : Prop := ∀ n : ℕ, 860180 ≤ n →
    n % 27 ∈ ([1, 10, 19] : List ℕ) →
    n % 262144 ∈ ([205083, 205119, 205127, 205359, 205595, 205631, 205639, 205851, 205855, 205895, 206107, 206143, 206383, 206619, 206911, 206919, 207175, 207647, 207679, 207899, 207903, 208155, 208191, 208199, 208411, 208667, 208923, 221211, 221215, 221231, 221467, 221503, 221743, 222015, 222235, 222239, 222527, 222767, 223003, 223295, 223303, 223551, 223559, 224063, 224071, 224287, 224575, 224795, 224815, 225051, 225307, 225327, 237595, 237599, 237615, 237887, 237895, 238127, 238363, 238399, 238407, 238619, 238623, 238875, 238919, 239151, 239387, 239687, 240411, 240415, 240447, 240667, 240671, 240923, 240959, 241179, 241199, 241435, 241695, 253979, 254235, 254271, 254511, 254747, 254791, 255003, 255007, 255047, 255259, 255295, 255303, 255535, 255771, 255815, 256063, 256319, 256327, 256795, 256799, 256831, 257051, 257055, 257307, 257327, 257343, 257567, 257583, 257819, 257823, 258075] : List ℕ) →
    let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3*v+1) / 2
    (∀ j ≤ 4096, 2^j ≤ 3^(((List.range j).map (fun i => T^[i] n % 2)).sum)) →
    ∃ t : ℕ, collatzStep^[t] n < n

/-- Remaining parity paths with input congruent to four or seven modulo nine. -/
def H2 : Prop := ∀ n : ℕ, 860180 ≤ n →
    n % 27 ∈ ([4, 7, 16, 25] : List ℕ) →
    n % 262144 ∈ ([205083, 205119, 205127, 205359, 205595, 205631, 205639, 205851, 205855, 205895, 206107, 206143, 206383, 206619, 206911, 206919, 207175, 207647, 207679, 207899, 207903, 208155, 208191, 208199, 208411, 208667, 208923, 221211, 221215, 221231, 221467, 221503, 221743, 222015, 222235, 222239, 222527, 222767, 223003, 223295, 223303, 223551, 223559, 224063, 224071, 224287, 224575, 224795, 224815, 225051, 225307, 225327, 237595, 237599, 237615, 237887, 237895, 238127, 238363, 238399, 238407, 238619, 238623, 238875, 238919, 239151, 239387, 239687, 240411, 240415, 240447, 240667, 240671, 240923, 240959, 241179, 241199, 241435, 241695, 253979, 254235, 254271, 254511, 254747, 254791, 255003, 255007, 255047, 255259, 255295, 255303, 255535, 255771, 255815, 256063, 256319, 256327, 256795, 256799, 256831, 257051, 257055, 257307, 257327, 257343, 257567, 257583, 257819, 257823, 258075] : List ℕ) →
    let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3*v+1) / 2
    (∀ j ≤ 4096, 2^j ≤ 3^(((List.range j).map (fun i => T^[i] n % 2)).sum)) →
    ∃ t : ℕ, collatzStep^[t] n < n

theorem main : H1 → H2 → OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro h₁ h₂ n _ h27 hres
  let T := fun v : ℕ => if v % 2 = 0 then v/2 else (3*v+1)/2
  let C := fun j n => ((List.range j).map (fun i => T^[i] n % 2)).sum
  by_cases hsmall : n < 860180
  · let q : Fin 4 := ⟨n/262144, by omega⟩
    have hn : 262144*q.val + n%262144 = n := by dsimp [q]; omega
    obtain ⟨j, hj⟩ := small_values T rfl q (n%262144) hres
    rw [hn] at hj
    obtain ⟨t, ht⟩ := OMA.R_Erdos1135_erdos_1135_R1.accelerated_iterate T (fun _ => rfl) n j.val
    exact ⟨t, ht ▸ hj⟩
  have hn : 860180 ≤ n := by omega
  by_cases hbarrier : ∀ j ≤ 4096, 2^j ≤ 3^C j n
  · have hsplit : n % 27 ∈ ([1,10,19] ++ [4,7,16,25] : List ℕ) := by
      have hcover : ∀ x ∈ ([1,4,7,10,16,19,25] : List ℕ),
          x ∈ ([1,10,19] ++ [4,7,16,25] : List ℕ) := by decide +kernel
      exact hcover _ h27
    rcases List.mem_append.mp hsplit with h | h
    · exact h₁ n hn h hres hbarrier
    · exact h₂ n hn h hres hbarrier
  have hcross : ∃ j ≤ 4096, 3^C j n < 2^j := by
    by_contra! hnone
    exact hbarrier hnone
  apply descent_of_crossing T C (fun _ => rfl) (fun _ => rfl) ?_ hn hcross
  intro k n
  simp [C, List.range_succ]

end OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H3_R1_H4_R1
