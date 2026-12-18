import OMAReductions.R_oeis_a217157_R1_H2_R1_H1_R1

-- Credit: @RGerhardt-Pressmind
-- Lift the given seven decimal digits by two places. At each lift one of
-- the exponents 2, 4 and 12 repeats a pair at digit positions 6 or 7.
open OMA.S_oeis_a217157
open OMA.R_oeis_a217157_R1_H2_R1

private def residues : List ℕ := [3151305,5151305,7151305,9151305,351305,2351305,4351305,6351305,8351305,751305,2751305,4751305,6751305,8751305,1951305,3951305,5951305,7951305,271305,4271305,6271305,8271305,1471305,3471305,5471305,7471305,9471305,671305,2671305,4671305,8671305,1871305,3871305,5871305,7871305,9871305,3105305,5105305,7105305,9105305,1505305,3505305,7505305,9505305,705305,2705305,4705305,6705305,8705305,1905305,3905305,5905305,7905305,1025305,3025305,5025305,7025305,9025305,1425305,3425305,5425305,7425305,9425305,625305,2625305,4625305,8625305,1825305,3825305,5825305,7825305,9825305,145305,2145305,4145305,6145305,8145305,545305,2545305,4545305,6545305,8545305,1745305,3745305,5745305,9745305,945305,2945305,4945305,6945305,8945305,65305,2065305,4065305,6065305,8065305,1265305,3265305,5265305,7265305,9265305,465305,2465305,6465305,8465305,865305,2865305,4865305,6865305,3185305,5185305,7185305,9185305,1585305,3585305,7585305,9585305,785305,2785305,4785305,6785305,8785305,1985305,3985305,5985305,7985305,207305,4207305,6207305,8207305,1407305,3407305,5407305,7407305,9407305,607305,2607305,4607305,8607305,1807305,3807305,5807305,7807305,9807305,17305,2017305,4017305,6017305,8017305,1217305,3217305,5217305,7217305,9217305,417305,2417305,6417305,8417305,1617305,3617305,5617305,7617305,9617305,817305,2817305,4817305,6817305,127305,2127305,4127305,6127305,8127305,1327305,5327305,7327305,9327305,527305,2527305,4527305,6527305,8527305,1727305,3727305,5727305,9727305,927305,2927305,4927305,6927305,8927305,1247305,3247305,5247305,7247305,9247305,1647305,3647305,5647305,7647305,9647305,847305,2847305,4847305,6847305,1057305,3057305,5057305,7057305,9057305]

private def hits (x : ℕ) : Bool :=
  ([2, 4, 12] : List ℕ).any fun k =>
    ([6, 7] : List ℕ).any fun j =>
      decide (10 ^ (j + 1) ≤ x ^ k ∧
        x ^ k / 10 ^ j % 10 = x ^ k / 10 ^ (j + 1) % 10)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem table :
    residues.all (fun r => (List.range 100).all fun s => hits (r + 10000000 * s)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a217157_R1_H2_R1_H1_R1.H2 := by
  intro n _ hn
  change n % 10000000 ∈ residues at hn
  let s := n / 10000000 % 100
  have hs : s ∈ List.range 100 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have okay := List.all_eq_true.mp (List.all_eq_true.mp table _ hn) _ hs
  have he : n % 1000000000 = n % 10000000 + 10000000 * s := by
    dsimp [s]
    omega
  rw [← he] at okay
  let x := n % 1000000000
  change hits x = true at okay
  unfold hits at okay
  obtain ⟨k, hk, h⟩ := List.any_eq_true.mp okay
  obtain ⟨j, hj, hw⟩ := List.any_eq_true.mp h
  have hk' : k = 2 ∨ k = 4 ∨ k = 12 := by simpa using hk
  have hj' : j = 6 ∨ j = 7 := by simpa using hj
  obtain ⟨hlen, hdigit⟩ := of_decide_eq_true hw
  have hxn : x ≤ n := Nat.mod_le _ _
  have hlen' : j + 1 < (Nat.digits 10 (n ^ k)).length := by
    rw [Nat.lt_digits_length_iff (by decide)]
    exact hlen.trans (Nat.pow_le_pow_left hxn k)
  have hm : n % 10 ^ 9 = x % 10 ^ 9 := by
    change n % 1000000000 = n % 1000000000 % 1000000000
    rw [Nat.mod_mod]
  have hp : n ^ k % 10 ^ 9 = x ^ k % 10 ^ 9 := Nat.ModEq.pow k hm
  refine ⟨k, by omega, by omega, j, hlen', ?_⟩
  rw [digit_eq _ _ (by omega), digit_eq _ _ hlen',
      low_digit _ _ 9 j hp (by omega), low_digit _ _ 9 (j + 1) hp (by omega)]
  exact hdigit
