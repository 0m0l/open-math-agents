import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1

namespace OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1_H2_R2

open Function

def H1 : Prop :=
  let T := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
  ∀ n : ℕ, 2048 < n → n % 1024 = 91 →
    (n / 1024) % 256 ∈
      ([0, 1, 2, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 20, 22, 24, 26,
        28, 29, 30, 33, 38, 40, 42, 44, 45, 46, 48, 50, 53, 54, 56, 58, 59, 61,
        62, 64, 65, 66, 69, 70, 72, 73, 74, 75, 76, 77, 78, 80, 81, 84, 86, 88,
        90, 93, 94, 97, 98, 101, 102, 104, 106, 107, 108, 109, 110, 112, 114, 115, 117, 118,
        120, 122, 123, 125, 126, 128, 129, 130, 133, 137, 138, 139, 141, 142, 144, 150, 152, 154,
        156, 157, 158, 161, 162, 165, 166, 168, 170, 171, 172, 173, 174, 176, 178, 179, 181, 182,
        184, 187, 190, 194, 197, 198, 200, 202, 203, 204, 205, 206, 208, 209, 212, 214, 216, 218,
        220, 221, 222, 225, 226, 229, 230, 232, 234, 235, 236, 237, 238, 243, 246, 248, 250, 253,
        254] : List ℕ) →
    ∃ k : ℕ, T^[k] n < n

def H2 : Prop :=
  let T := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
  ∀ n : ℕ, 2048 < n → n % 1024 = 603 →
    (n / 1024) % 256 ∈
      ([4, 10, 12, 16, 20, 24, 25, 26, 28, 32, 33, 41, 44, 48, 52, 57, 58, 60,
        66, 68, 74, 76, 80, 84, 88, 89, 90, 92, 97, 108, 112, 116, 121, 122, 124, 130,
        132, 138, 148, 154, 156, 160, 169, 172, 176, 180, 185, 186, 188, 194, 204, 208, 212, 216,
        217, 218, 220, 224, 225, 233, 236, 240, 249, 252] : List ℕ) →
    ∃ k : ℕ, T^[k] n < n

def H3 : Prop :=
  let T := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
  ∀ n : ℕ, 2048 < n → n % 1024 = 859 →
    (n / 1024) % 256 ∈
      ([3, 7, 11, 15, 16, 17, 19, 23, 24, 32, 35, 39, 48, 51, 59, 65, 67, 71,
        75, 79, 80, 81, 83, 87, 88, 96, 99, 103, 107, 112, 113, 115, 121, 123, 129, 131,
        135, 139, 143, 144, 145, 147, 152, 163, 167, 171, 176, 177, 179, 185, 187, 193, 203, 209,
        211, 215, 224, 227, 231, 235, 240, 241, 243, 249] : List ℕ) →
    ∃ k : ℕ, T^[k] n < n

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem main :
    H1 → H2 → H3 → OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1.H2 := by
  intro hA hB hC n hn _hmod hres
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  change ∃ k : ℕ, T^[k] n < n

  have lift (b x : ℕ) (j : Fin 19) (hdrop : T^[j.val] b < b)
      (hslope : T^[j.val] (262144 + b) ≤ 262144 + T^[j.val] b) :
      T^[j.val] (262144 * x + b) < 262144 * x + b := by
    let d : ℕ := 2 ^ (18 - j.val)
    have hj : j.val ≤ 18 := Nat.le_of_lt_succ j.isLt
    have hd : 2 ^ j.val * d = 262144 := by
      dsimp [d]
      rw [← pow_add, show j.val + (18 - j.val) = 18 by omega] <;> decide
    obtain ⟨a, ha⟩ :=
      OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1.residue_affine
        T (fun _ => rfl) j.val b
    have hs := ha d
    rw [hd] at hs
    have had : a * d ≤ 262144 := by omega
    have hcalc : T^[j.val] (262144 * x + b) = a * d * x + T^[j.val] b := by
      calc
        T^[j.val] (262144 * x + b) =
            T^[j.val] (2 ^ j.val * (d * x) + b) := by rw [← Nat.mul_assoc, hd]
        _ = _ := by rw [ha, Nat.mul_assoc]
    rw [hcalc]
    have hmul := Nat.mul_le_mul_right x had
    omega

  have finish (r : ℕ) (hr : n % 1024 = r) {survivors : List ℕ}
      (hcore : (n / 1024) % 256 ∈ survivors → ∃ k : ℕ, T^[k] n < n)
      (hcert : ∀ q : Fin 256, q.val ∉ survivors →
        let b := 1024 * q.val + r
        ∃ j : Fin 19, T^[j.val] b < b ∧
          T^[j.val] (262144 + b) ≤ 262144 + T^[j.val] b) :
      ∃ k : ℕ, T^[k] n < n := by
    let q : Fin 256 := ⟨(n / 1024) % 256, Nat.mod_lt _ (by decide)⟩
    let x : ℕ := (n / 1024) / 256
    let b := 1024 * q.val + r
    by_cases hm : q.val ∈ survivors
    · exact hcore hm
    · obtain ⟨j, hdrop, hslope⟩ := hcert q hm
      have hnq : n = 262144 * x + b := by
        have hq := Nat.mod_add_div (n / 1024) 256
        have hn' := Nat.mod_add_div n 1024
        dsimp [x, b, q]
        omega
      refine ⟨j.val, ?_⟩
      rw [hnq]
      exact lift b x j hdrop hslope

  simp only [List.mem_cons, List.not_mem_nil, or_false] at hres
  rcases hres with hr | hr | hr
  · refine finish 91 hr (hA n hn hr) ?_
    dsimp only [T]
    decide +kernel
  · refine finish 603 hr (hB n hn hr) ?_
    dsimp only [T]
    decide +kernel
  · refine finish 859 hr (hC n hn hr) ?_
    dsimp only [T]
    decide +kernel

end OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1_H2_R2
