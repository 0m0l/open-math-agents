import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H2_R1

namespace OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H2_R1_H3_R1

open CollatzConjecture Function

private theorem weighted_iterate (T : ℕ → ℕ)
    (hT : ∀ x, T x = if x % 2 = 0 then x / 2 else (3 * x + 1) / 2)
    (u v : ℕ) (huv : u ≤ v) (j : ℕ) :
    ∀ x d : ℕ, u * (x + 2 ^ j * d) ≤ v * x →
      u * (T^[j] (x + 2 ^ j * d)) ≤ v * (T^[j] x) := by
  have twice (z : ℕ) : 2 * T z = (1 + 2 * (z % 2)) * z + z % 2 := by
    rw [hT z]
    by_cases hz : z % 2 = 0
    · rw [if_pos hz, hz]
      omega
    · have hz' : z % 2 = 1 := by omega
      rw [if_neg hz, hz']
      change 2 * ((3 * z + 1) / 2) = 3 * z + 1
      have he : 3 * z + 1 = 2 * (3 * (z / 2) + 2) := by omega
      rw [he] <;> omega
  induction j with
  | zero =>
      intro x d h
      exact h
  | succ j ih =>
      intro x d h
      let m : ℕ := 2 ^ j * d
      have harg : x + 2 ^ (j + 1) * d = x + 2 * m := by
        rw [pow_succ]
        dsimp [m]
        ring
      rw [harg] at h ⊢
      have hpar : (x + 2 * m) % 2 = x % 2 := by omega
      let a : ℕ := 1 + 2 * (x % 2)
      let c : ℕ := x % 2
      have hx : 2 * T x = a * x + c := twice x
      have hy : 2 * T (x + 2 * m) = a * (x + 2 * m) + c := by
        simpa only [hpar] using twice (x + 2 * m)
      have hstep : T (x + 2 * m) = T x + 2 ^ j * (a * d) := by
        have he : a * (x + 2 * m) + c = (a * x + c) + 2 * (2 ^ j * (a * d)) := by
          dsimp [m]
          ring
        have hdbl : 2 * T (x + 2 * m) = 2 * T x + 2 * (2 ^ j * (a * d)) := by
          rw [hy, he, hx]
        omega
      have hu : 2 * (u * T (x + 2 * m)) = a * (u * (x + 2 * m)) + u * c := by
        calc
          _ = u * (2 * T (x + 2 * m)) := by ring
          _ = u * (a * (x + 2 * m) + c) := by rw [hy]
          _ = _ := by ring
      have hv : 2 * (v * T x) = a * (v * x) + v * c := by
        calc
          _ = v * (2 * T x) := by ring
          _ = v * (a * x + c) := by rw [hx]
          _ = _ := by ring
      have hnext : u * T (x + 2 * m) ≤ v * T x := by
        have hdouble : 2 * (u * T (x + 2 * m)) ≤ 2 * (v * T x) := by
          rw [hu, hv]
          exact Nat.add_le_add (Nat.mul_le_mul_left a h) (Nat.mul_le_mul_right c huv)
        omega
      rw [hstep] at hnext
      simpa only [Function.iterate_succ_apply, hstep] using
        ih (T x) (a * d) hnext

private theorem descent_of_lift (n b j d : ℕ) (hn : b + 2 ^ j * d = n)
    (h : (fun x : ℕ => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2)^[j] b < b) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  let T := fun x : ℕ => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
  change T^[j] b < b at h
  have hb : b ≤ n := by omega
  have hw : b * (T^[j] n) ≤ n * (T^[j] b) := by
    have hstart : b * (b + 2 ^ j * d) ≤ n * b :=
      le_of_eq ((congrArg (fun z => b * z) hn).trans (Nat.mul_comm b n))
    simpa only [hn] using weighted_iterate T (fun _ => rfl) b n hb j b d hstart
  have hd : T^[j] n < n := by
    apply lt_of_not_ge
    intro hge
    have hnpos : 0 < n := by omega
    have hlt : n * (T^[j] b) < b * n := by
      rw [Nat.mul_comm b n]
      exact mul_lt_mul_of_pos_left h hnpos
    exact (not_lt_of_ge (le_trans (Nat.mul_le_mul_left b hge) hw)) hlt
  obtain ⟨k, hk⟩ :=
    OMA.R_Erdos1135_erdos_1135_R1.accelerated_iterate T (fun _ => rfl) n j
  exact ⟨k, by rw [hk]; exact hd⟩

def H1 : Prop :=
  ∀ n : ℕ, 1 < n →
    n % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ) →
    n % 262144 ∈
      ([135963, 136007, 136219, 136223, 136239, 136475, 136519, 136751, 136987,
        137243, 137263, 137535, 137543, 138011, 138015, 138267, 138779, 138799,
        139035, 139071, 151623, 151835, 151871, 152091, 152347, 152351, 152391,
        152603, 152623, 152859, 152903, 153115, 153135, 153371, 153631, 153663,
        153919, 153927, 154395, 154399, 154651, 154943, 155163, 155183, 155419] : List ℕ) →
    (let b := n % (2 ^ 512)
     let T := fun x : ℕ => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
     ∀ j : ℕ, j ≤ 512 → b ≤ T^[j] b) →
    ∃ k : ℕ, collatzStep^[k] n < n

def H2 : Prop :=
  ∀ n : ℕ, 1 < n →
    n % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ) →
    n % 262144 ∈
      ([168007, 168219, 168255, 168475, 168731, 168987, 168991, 169007, 169287,
        169519, 169755, 170011, 170031, 170047, 170303, 170311, 170543, 170779,
        170783, 170815, 171035, 171071, 171291, 171311, 171547, 171551, 171803,
        171839, 184603, 184639, 184647, 184859, 184879, 185119, 185159, 185371,
        185627, 185671, 185903, 186139, 186415, 186431, 186687, 186695, 186927,
        187163, 187167, 187423, 187695, 187931, 187935, 187951, 188187, 188223,
        200775, 201007, 201023] : List ℕ) →
    (let b := n % (2 ^ 512)
     let T := fun x : ℕ => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
     ∀ j : ℕ, j ≤ 512 → b ≤ T^[j] b) →
    ∃ k : ℕ, collatzStep^[k] n < n

theorem main : H1 → H2 → OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 n hn h27 hr
  classical
  let b := n % (2 ^ 512)
  let T := fun x : ℕ => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
  by_cases hdrop : ∃ j : ℕ, j ≤ 512 ∧ T^[j] b < b
  · obtain ⟨j, hj, h⟩ := hdrop
    refine descent_of_lift n b j (2 ^ (512 - j) * (n / 2 ^ 512)) ?_ h
    rw [← Nat.mul_assoc, ← pow_add, show j + (512 - j) = 512 by omega]
    exact Nat.mod_add_div n (2 ^ 512)
  · have hstay (j : ℕ) (hj : j ≤ 512) : b ≤ T^[j] b :=
      le_of_not_gt (fun h => hdrop ⟨j, hj, h⟩)
    change n % 262144 ∈
      ([135963, 136007, 136219, 136223, 136239, 136475, 136519, 136751, 136987,
        137243, 137263, 137535, 137543, 138011, 138015, 138267, 138779, 138799,
        139035, 139071, 151623, 151835, 151871, 152091, 152347, 152351, 152391,
        152603, 152623, 152859, 152903, 153115, 153135, 153371, 153631, 153663,
        153919, 153927, 154395, 154399, 154651, 154943, 155163, 155183, 155419] : List ℕ) ++
      [168007, 168219, 168255, 168475, 168731, 168987, 168991, 169007, 169287,
        169519, 169755, 170011, 170031, 170047, 170303, 170311, 170543, 170779,
        170783, 170815, 171035, 171071, 171291, 171311, 171547, 171551, 171803,
        171839, 184603, 184639, 184647, 184859, 184879, 185119, 185159, 185371,
        185627, 185671, 185903, 186139, 186415, 186431, 186687, 186695, 186927,
        187163, 187167, 187423, 187695, 187931, 187935, 187951, 188187, 188223,
        200775, 201007, 201023] at hr
    rcases List.mem_append.mp hr with ha | hb
    · exact h1 n hn h27 ha hstay
    · exact h2 n hn h27 hb hstay

end OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H2_R1_H3_R1
