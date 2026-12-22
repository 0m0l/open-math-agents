import OMAReductions.R_oeis_a217157_R1_H2_R1_H1_R1

-- Credit: @RGerhardt-Pressmind
-- Lift the given seven decimal digits by two places. At each lift one of
-- the exponents 2, 4 and 12 repeats a pair at digit positions 6 or 7.
open OMA.S_oeis_a217157
open OMA.R_oeis_a217157_R1_H2_R1

private def residues : List ℕ := [257305,4257305,6257305,8257305,1457305,3457305,5457305,7457305,9457305,657305,2657305,4657305,8657305,1857305,3857305,5857305,7857305,9857305,3167305,5167305,7167305,9167305,367305,2367305,4367305,6367305,8367305,1567305,3567305,7567305,9567305,767305,2767305,4767305,6767305,8767305,1967305,3967305,5967305,7967305,1087305,3087305,5087305,7087305,9087305,287305,4287305,6287305,8287305,1487305,3487305,5487305,7487305,9487305,687305,2687305,4687305,8687305,97305,2097305,4097305,6097305,8097305,1297305,3297305,5297305,7297305,9297305,1697305,3697305,5697305,7697305,9697305,897305,2897305,4897305,6897305,319305,2319305,4319305,6319305,8319305,1519305,3519305,7519305,9519305,719305,2719305,4719305,6719305,8719305,1919305,3919305,5919305,7919305,129305,2129305,4129305,6129305,8129305,1329305,5329305,7329305,9329305,529305,2529305,4529305,6529305,8529305,1729305,3729305,5729305,9729305,49305,2049305,4049305,6049305,8049305,1249305,3249305,5249305,7249305,9249305,1649305,3649305,5649305,7649305,9649305,849305,2849305,4849305,6849305,159305,2159305,4159305,6159305,8159305,1759305,3759305,5759305,9759305,959305,2959305,4959305,6959305,8959305,3169305,5169305,7169305,9169305,369305,2369305,4369305,6369305,8369305,1569305,3569305,7569305,9569305,769305,2769305,4769305,6769305,8769305,1969305,3969305,5969305,7969305,79305,2079305,4079305,6079305,8079305,1279305,3279305,5279305,7279305,9279305,479305,2479305,6479305,8479305,1679305,3679305,5679305,7679305,9679305,879305,2879305,4879305,6879305,1089305,3089305,5089305,7089305,9089305,289305,4289305,6289305,8289305,1489305,3489305,5489305,7489305,9489305,689305,2689305,4689305,8689305]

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

theorem OMA.solution : OMA.R_oeis_a217157_R1_H2_R1_H1_R1.H3 := by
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
