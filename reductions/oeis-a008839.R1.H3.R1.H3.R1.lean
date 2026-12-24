import OMAReductions.R_oeis_a008839_R1_H3_R1

/-!
# A008839, third branch, third group of residues
Credit: @Deldor14

For k = r + 16384*t and 16 <= d <= r, the suffix of length d
is computable using just d-16 bits of t and any m with d <= 16*m
binomial terms. The precision need not be a multiple of 16.
First remove 5^d, then evaluate the remaining factor modulo 2^d.
The powers of D = 5^16384 - 1 vanish from degree m onwards.
Repeated squaring gives a period 2^(d-16) in the lift parameter t.
We use d = 512 and m = 32 on this branch. This generalizes my
disjoint #299880. See A008839.R2 for a related doubling argument.

A separate calculation using 152 places covers all 417792 exponents
in the group below 2^25 in eight finite kernel certificates.
The parent reduction is by @mushfique-dgist and zero_digit in R1
is by @loopstudioapp. See also @detochenko's alternative #272084.
Source: https://oeis.org/A008839 (the numerical search is not assumed).
-/

namespace OMA.R_oeis_a008839_R1_H3_R1_H3_R1

private lemma digit (x i m : ℕ) (h : i < m) :
    x / 10^i % 10 = x % 10^m / 10^i % 10 := by
  have hd : 10^i * 10 ∣ 10^m := by
    rw [← pow_succ]
    exact Nat.pow_dvd_pow 10 h
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (x % 10^m),
    Nat.mod_mod_of_dvd x hd]


private lemma extract (r t d a : ℕ) (hr : d ≤ r)
    (h : (5:ℕ)^(16384*t) ≡ a [MOD 2^d]) :
    5^(r+16384*t) % 10^d = 5^d * ((5^(r-d) * a) % 2^d) := by
  calc
    _ = (5^d * (5^(r-d) * 5^(16384*t))) % (5^d * 2^d) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hr, ← pow_add, ← mul_pow]
      rfl
    _ = _ := by
      rw [Nat.mul_mod_mul_left]
      exact congrArg (fun z : ℕ => 5^d * z) (h.mul_left (5^(r-d)))

private lemma stride (r t : ℕ) (hr : 152 ≤ r) :
    5^(r + 16384*t) % 10^152 =
      5^152 * ((5^(r-152) * (560037586747467627586948668329037892669079553^(t%32) * 1015782997435266884789897073948719786684841985^(t/32))) % 2^152) := by
  have h : (5 : ℕ)^16384 ≡ 560037586747467627586948668329037892669079553 [MOD 2^152] := by decide +kernel
  have h32 : (560037586747467627586948668329037892669079553 : ℕ)^32 ≡ 1015782997435266884789897073948719786684841985 [MOD 2^152] := by decide +kernel
  apply extract r t 152 _ hr
  rw [pow_mul]
  apply (h.pow t).trans
  conv_lhs => rw [← Nat.mod_add_div t 32, pow_add, pow_mul]
  exact (Nat.ModEq.refl _).mul (h32.pow _)

/-- Each squaring gains at least one binary digit of agreement with 1. -/
private lemma double (D n : ℕ) (hd : 2^16 ∣ D) :
    ∃ a : ℕ, (D+1)^(2^n) = 1 + 2^(16+n)*a := by
  induction n with
  | zero =>
    obtain ⟨a, ha⟩ := hd
    exact ⟨a, by simp [ha, Nat.add_comm]⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨a + 2^(15+n)*a^2, ?_⟩
    rw [pow_succ 2 n, pow_mul, ha, ← Nat.add_assoc, pow_succ 2 (16+n),
        show 16+n = (15+n)+1 by omega, pow_succ 2 (15+n)]
    ring

private lemma expansion (t D d m : ℕ) (hd : 2^16 ∣ D) (hm : d ≤ 16*m) :
    (D+1)^t ≡ ∑ i ∈ Finset.range m,
       D^i * (t.descFactorial i / i.factorial) [MOD 2^d] := by
  have vanish : 2^d ∣ D^m := by
    apply dvd_trans (Nat.pow_dvd_pow 2 hm)
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd hd m
  let f := fun i : ℕ => D^i * t.choose i
  have tail : (∑ i ∈ Finset.range (t+1), f (m+i)) ≡ 0 [MOD 2^d] := by
    apply Nat.ModEq.sum_zero
    intro i _
    apply Nat.modEq_zero_iff_dvd.mpr
    dsimp only [f]
    rw [pow_add]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left vanish _) _
  have pad : (∑ i ∈ Finset.range m, f (t+1+i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp only [f, Nat.choose_eq_zero_of_lt (show t < t+1+i by omega), mul_zero]
  have cut : (∑ i ∈ Finset.range (t+1), f i) ≡
      ∑ i ∈ Finset.range m, f i [MOD 2^d] := by
    have eq := Finset.sum_range_add f (t+1) m
    rw [pad, add_zero, Nat.add_comm (t+1) m, Finset.sum_range_add] at eq
    rw [← eq]
    simpa only [add_zero] using tail.add_left (∑ i ∈ Finset.range m, f i)
  rw [add_pow D 1 t]
  simp only [one_pow, mul_one, ← Nat.choose_eq_descFactorial_div_factorial]
  exact cut


/-- The digit precision and the truncation length may be chosen separately. -/
lemma variableSuffix (r t d m D : ℕ) (lo : 16 ≤ d) (hr : d ≤ r) (hm : d ≤ 16*m)
    (step : (5:ℕ)^16384 ≡ D + 1 [MOD 2^d]) (hd : 2^16 ∣ D) :
    5^(r + 16384*t) % 10^d =
    5^d * ((5^(r-d) * (∑ i ∈ Finset.range m,
       D^i * ((t % 2^(d-16)).descFactorial i / i.factorial))) % 2^d) := by
  have period : (D+1)^((2:ℕ)^(d-16)) ≡ 1 [MOD 2^d] := by
    obtain ⟨a, ha⟩ := double D (d-16) hd
    rw [Nat.add_sub_of_le lo] at ha
    rw [ha]
    exact Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)
  apply extract r t d _ hr
  rw [pow_mul 5 16384 t]
  refine (step.pow t).trans ?_
  have reduce : (D+1)^t ≡ (D+1)^(t % 2^(d-16)) [MOD 2^d] := by
    conv_lhs => rw [← Nat.mod_add_div t (2^(d-16)), pow_add, pow_mul]
    simpa only [one_pow, mul_one] using
      (period.pow (t / 2^(d-16))).mul_left ((D+1)^(t % 2^(d-16)))
  exact reduce.trans (expansion _ D d m hd hm)

lemma suffix (r t : ℕ) (hr : 512 ≤ r) :
    5^(r + 16384*t) % 10^512 =
    5^512 * ((5^(r-512) * (∑ i ∈ Finset.range 32,
       5610020167510668782264256277790161207089436460179611942276707397743442060211401232047231452937571393440334556602281687088247707308264208625082776883757056^i * ((t % 2^(512-16)).descFactorial i / i.factorial))) % 2^512) :=
  variableSuffix r t 512 32 5610020167510668782264256277790161207089436460179611942276707397743442060211401232047231452937571393440334556602281687088247707308264208625082776883757056 (by decide) hr (by decide) (by decide +kernel)
    (by decide +kernel)

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block1 : (([8737, 8745, 8746, 8747, 8750, 8762, 8766, 8767, 8769, 8770, 8771, 8786, 8793, 8795, 8799, 8801, 8819, 8825, 8826, 8827, 8830, 8831, 8835, 8849, 8850] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^152 * ((5^(r-152) * (560037586747467627586948668329037892669079553^(t%32) * 1015782997435266884789897073948719786684841985^(t/32))) % 2^152)
        (List.range 136).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block2 : (([8859, 8863, 8867, 8874, 8875, 8878, 8879, 8881, 8883, 8889, 8890, 8921, 8922, 8923, 8930, 8931, 8937, 8938, 9726, 9746, 9747, 9753, 9754, 9758, 9759, 9761] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^152 * ((5^(r-152) * (560037586747467627586948668329037892669079553^(t%32) * 1015782997435266884789897073948719786684841985^(t/32))) % 2^152)
        (List.range 136).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block3 : (([9769, 9770, 9774, 9775, 9779, 9790, 9793, 9794, 9795, 9803, 9810, 9822, 9823, 9834, 9838, 9839, 9841, 9843, 9849, 9850, 9851, 9855, 9873, 9874, 9882] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^152 * ((5^(r-152) * (560037586747467627586948668329037892669079553^(t%32) * 1015782997435266884789897073948719786684841985^(t/32))) % 2^152)
        (List.range 136).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block4 : (([9883, 9887, 9898, 9899, 9903, 9905, 9907, 9913, 9914, 9921, 9931, 9937, 9938, 9939, 9945, 9946, 9947, 9950, 9951, 9961, 9962, 10738, 10739, 10750, 10751, 10754] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^152 * ((5^(r-152) * (560037586747467627586948668329037892669079553^(t%32) * 1015782997435266884789897073948719786684841985^(t/32))) % 2^152)
        (List.range 136).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block5 : (([10755, 10769, 10770, 10782, 10793, 10794, 10795, 10798, 10810, 10814, 10815, 10827, 10834, 10841, 10843, 10849, 10850, 10873, 10878, 10879, 10883, 10897, 10898, 10931, 10937] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^152 * ((5^(r-152) * (560037586747467627586948668329037892669079553^(t%32) * 1015782997435266884789897073948719786684841985^(t/32))) % 2^152)
        (List.range 136).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block6 : (([10938, 10945, 10946, 10947, 10961, 10962, 10969, 10971, 10974, 10975, 10977, 10978, 10979, 11762, 11763, 11774, 11775, 11795, 11806, 11807, 11809, 11818, 11819, 11822, 11823, 11838] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^152 * ((5^(r-152) * (560037586747467627586948668329037892669079553^(t%32) * 1015782997435266884789897073948719786684841985^(t/32))) % 2^152)
        (List.range 136).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block7 : (([11839, 11841, 11842, 11843, 11851, 11873, 11882, 11886, 11887, 11889, 11891, 11897, 11898, 11899, 11902, 11903, 11907, 11921, 11923, 11930, 11931, 11950, 11951, 11953, 11955] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^152 * ((5^(r-152) * (560037586747467627586948668329037892669079553^(t%32) * 1015782997435266884789897073948719786684841985^(t/32))) % 2^152)
        (List.range 136).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block8 : (([11961, 11962, 11985, 11986, 11987, 11993, 11994, 11995, 11998, 11999, 12001, 12002, 12003, 12009, 12010, 12787, 12798, 12799, 12802, 12803, 12818, 12819, 12830, 12833, 12841, 12842] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^152 * ((5^(r-152) * (560037586747467627586948668329037892669079553^(t%32) * 1015782997435266884789897073948719786684841985^(t/32))) % 2^152)
        (List.range 136).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

/-- Rows 1 to 51 after the 32-term sieve. -/
def H1 : Prop := ∀ k : ℕ, 33554432 ≤ k →
    k % 16384 ∈ ([8737, 8745, 8746, 8747, 8750, 8762, 8766, 8767, 8769, 8770, 8771, 8786, 8793, 8795, 8799, 8801, 8819, 8825, 8826, 8827, 8830, 8831, 8835, 8849, 8850, 8859, 8863, 8867, 8874, 8875, 8878, 8879, 8881, 8883, 8889, 8890, 8921, 8922, 8923, 8930, 8931, 8937, 8938, 9726, 9746, 9747, 9753, 9754, 9758, 9759, 9761] : List ℕ) →
    (∀ j : ℕ, j < 496 →
      5^512 * ((5^(k % 16384 - 512) * (∑ i ∈ Finset.range 32, 5610020167510668782264256277790161207089436460179611942276707397743442060211401232047231452937571393440334556602281687088247707308264208625082776883757056^i * ((k / 16384 % 2^(512-16)).descFactorial i / i.factorial))) % 2^512) /
        10^(16+j) % 10 ≠ 0) → 0 ∈ Nat.digits 10 (5^k)

/-- Rows 52 to 102 after the 32-term sieve. -/
def H2 : Prop := ∀ k : ℕ, 33554432 ≤ k →
    k % 16384 ∈ ([9769, 9770, 9774, 9775, 9779, 9790, 9793, 9794, 9795, 9803, 9810, 9822, 9823, 9834, 9838, 9839, 9841, 9843, 9849, 9850, 9851, 9855, 9873, 9874, 9882, 9883, 9887, 9898, 9899, 9903, 9905, 9907, 9913, 9914, 9921, 9931, 9937, 9938, 9939, 9945, 9946, 9947, 9950, 9951, 9961, 9962, 10738, 10739, 10750, 10751, 10754] : List ℕ) →
    (∀ j : ℕ, j < 496 →
      5^512 * ((5^(k % 16384 - 512) * (∑ i ∈ Finset.range 32, 5610020167510668782264256277790161207089436460179611942276707397743442060211401232047231452937571393440334556602281687088247707308264208625082776883757056^i * ((k / 16384 % 2^(512-16)).descFactorial i / i.factorial))) % 2^512) /
        10^(16+j) % 10 ≠ 0) → 0 ∈ Nat.digits 10 (5^k)

/-- Rows 103 to 153 after the 32-term sieve. -/
def H3 : Prop := ∀ k : ℕ, 33554432 ≤ k →
    k % 16384 ∈ ([10755, 10769, 10770, 10782, 10793, 10794, 10795, 10798, 10810, 10814, 10815, 10827, 10834, 10841, 10843, 10849, 10850, 10873, 10878, 10879, 10883, 10897, 10898, 10931, 10937, 10938, 10945, 10946, 10947, 10961, 10962, 10969, 10971, 10974, 10975, 10977, 10978, 10979, 11762, 11763, 11774, 11775, 11795, 11806, 11807, 11809, 11818, 11819, 11822, 11823, 11838] : List ℕ) →
    (∀ j : ℕ, j < 496 →
      5^512 * ((5^(k % 16384 - 512) * (∑ i ∈ Finset.range 32, 5610020167510668782264256277790161207089436460179611942276707397743442060211401232047231452937571393440334556602281687088247707308264208625082776883757056^i * ((k / 16384 % 2^(512-16)).descFactorial i / i.factorial))) % 2^512) /
        10^(16+j) % 10 ≠ 0) → 0 ∈ Nat.digits 10 (5^k)

/-- Rows 154 to 204 after the 32-term sieve. -/
def H4 : Prop := ∀ k : ℕ, 33554432 ≤ k →
    k % 16384 ∈ ([11839, 11841, 11842, 11843, 11851, 11873, 11882, 11886, 11887, 11889, 11891, 11897, 11898, 11899, 11902, 11903, 11907, 11921, 11923, 11930, 11931, 11950, 11951, 11953, 11955, 11961, 11962, 11985, 11986, 11987, 11993, 11994, 11995, 11998, 11999, 12001, 12002, 12003, 12009, 12010, 12787, 12798, 12799, 12802, 12803, 12818, 12819, 12830, 12833, 12841, 12842] : List ℕ) →
    (∀ j : ℕ, j < 496 →
      5^512 * ((5^(k % 16384 - 512) * (∑ i ∈ Finset.range 32, 5610020167510668782264256277790161207089436460179611942276707397743442060211401232047231452937571393440334556602281687088247707308264208625082776883757056^i * ((k / 16384 % 2^(512-16)).descFactorial i / i.factorial))) % 2^512) /
        10^(16+j) % 10 ≠ 0) → 0 ∈ Nat.digits 10 (5^k)


set_option maxHeartbeats 44000000 in
set_option maxRecDepth 8192 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a008839_R1_H3_R1.H3 := by
  intro p1 p2 p3 p4 k _ hk
  let rows : List ℕ := (([8737, 8745, 8746, 8747, 8750, 8762, 8766, 8767, 8769, 8770, 8771, 8786, 8793, 8795, 8799, 8801, 8819, 8825, 8826, 8827, 8830, 8831, 8835, 8849, 8850, 8859, 8863, 8867, 8874, 8875, 8878, 8879, 8881, 8883, 8889, 8890, 8921, 8922, 8923, 8930, 8931, 8937, 8938, 9726, 9746, 9747, 9753, 9754, 9758, 9759, 9761] ++ [9769, 9770, 9774, 9775, 9779, 9790, 9793, 9794, 9795, 9803, 9810, 9822, 9823, 9834, 9838, 9839, 9841, 9843, 9849, 9850, 9851, 9855, 9873, 9874, 9882, 9883, 9887, 9898, 9899, 9903, 9905, 9907, 9913, 9914, 9921, 9931, 9937, 9938, 9939, 9945, 9946, 9947, 9950, 9951, 9961, 9962, 10738, 10739, 10750, 10751, 10754]) ++ ([10755, 10769, 10770, 10782, 10793, 10794, 10795, 10798, 10810, 10814, 10815, 10827, 10834, 10841, 10843, 10849, 10850, 10873, 10878, 10879, 10883, 10897, 10898, 10931, 10937, 10938, 10945, 10946, 10947, 10961, 10962, 10969, 10971, 10974, 10975, 10977, 10978, 10979, 11762, 11763, 11774, 11775, 11795, 11806, 11807, 11809, 11818, 11819, 11822, 11823, 11838] ++ [11839, 11841, 11842, 11843, 11851, 11873, 11882, 11886, 11887, 11889, 11891, 11897, 11898, 11899, 11902, 11903, 11907, 11921, 11923, 11930, 11931, 11950, 11951, 11953, 11955, 11961, 11962, 11985, 11986, 11987, 11993, 11994, 11995, 11998, 11999, 12001, 12002, 12003, 12009, 12010, 12787, 12798, 12799, 12802, 12803, 12818, 12819, 12830, 12833, 12841, 12842]))
  have proj : ([8737, 8745, 8746, 8747, 8750, 8762, 8766, 8767, 8769, 8770, 8771, 8786, 8793, 8795, 8799, 8801, 8819, 8825, 8826, 8827, 8830, 8831, 8835, 8849, 8850, 8859, 8863, 8867, 8874, 8875, 8878, 8879, 8881, 8883, 8889, 8890, 8921, 8922, 8923, 8930, 8931, 8937, 8938, 9726, 9746, 9747, 9753, 9754, 9758, 9759, 9761, 9769, 9770, 9774, 9775, 9779, 9790, 9793, 9794, 9795, 9803, 9810, 9822, 9823, 9834, 9838, 9839, 9841, 9843, 9849, 9850, 9851, 9855, 9873, 9874, 9882, 9883, 9887, 9898, 9899, 9903, 9905, 9907, 9913, 9914, 9921, 9931, 9937, 9938, 9939, 9945, 9946, 9947, 9950, 9951, 9961, 9962, 10738, 10739, 10750, 10751, 10754, 10755, 10769, 10770, 10782, 10793, 10794, 10795, 10798, 10810, 10814, 10815, 10827, 10834, 10841, 10843, 10849, 10850, 10873, 10878, 10879, 10883, 10897, 10898, 10931, 10937, 10938, 10945, 10946, 10947, 10961, 10962, 10969, 10971, 10974, 10975, 10977, 10978, 10979, 11762, 11763, 11774, 11775, 11795, 11806, 11807, 11809, 11818, 11819, 11822, 11823, 11838, 11839, 11841, 11842, 11843, 11851, 11873, 11882, 11886, 11887, 11889, 11891, 11897, 11898, 11899, 11902, 11903, 11907, 11921, 11923, 11930, 11931, 11950, 11951, 11953, 11955, 11961, 11962, 11985, 11986, 11987, 11993, 11994, 11995, 11998, 11999, 12001, 12002, 12003, 12009, 12010, 12787, 12798, 12799, 12802, 12803, 12818, 12819, 12830, 12833, 12841, 12842] : List ℕ) = rows := by decide +kernel
  rw [proj] at hk
  have low : 8737 ≤ k % 16384 := by
    have chk : (rows.all fun r => decide (8737 ≤ r)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp chk _ hk)
  have size (i : ℕ) (hi : i < 512) : 10^(i+1) ≤ 5^k := by
    calc
      _ ≤ (5^2)^(i+1) := Nat.pow_le_pow_left (by decide) _
      _ = 5^(2*(i+1)) := (pow_mul _ _ _).symm
      _ ≤ 5^k := Nat.pow_le_pow_right (by decide) (by omega)
  by_cases hl : 33554432 ≤ k
  · by_cases zero : 0 ∈ Nat.digits 10 (5^k)
    · exact zero
    have sieve : ∀ j : ℕ, j < 496 →
        5^512 * ((5^(k % 16384 - 512) * (∑ i ∈ Finset.range 32, 5610020167510668782264256277790161207089436460179611942276707397743442060211401232047231452937571393440334556602281687088247707308264208625082776883757056^i * ((k / 16384 % 2^(512-16)).descFactorial i / i.factorial))) % 2^512) /
          10^(16+j) % 10 ≠ 0 := by
      intro j hj bad
      apply zero
      apply OMA.R_oeis_a008839_R1.zero_digit (16+j) _ (size _ (by omega))
      have ha := suffix (k % 16384) (k / 16384) (by omega)
      rw [Nat.mod_add_div] at ha
      rw [digit _ _ 512 (by omega), ha]
      exact bad
    dsimp only [rows] at hk
    simp only [List.mem_append] at hk
    rcases hk with (h|h)|(h|h)
    · exact p1 k hl h sieve
    · exact p2 k hl h sieve
    · exact p3 k hl h sieve
    · exact p4 k hl h sieve
  · have cert : (rows.all fun r => (List.range 2048).all fun t =>
        let x := 5^152 * ((5^(r-152) * (560037586747467627586948668329037892669079553^(t%32) * 1015782997435266884789897073948719786684841985^(t/32))) % 2^152)
        (List.range 136).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
      rw [show rows = (((([8737, 8745, 8746, 8747, 8750, 8762, 8766, 8767, 8769, 8770, 8771, 8786, 8793, 8795, 8799, 8801, 8819, 8825, 8826, 8827, 8830, 8831, 8835, 8849, 8850] : List ℕ) ++ [8859, 8863, 8867, 8874, 8875, 8878, 8879, 8881, 8883, 8889, 8890, 8921, 8922, 8923, 8930, 8931, 8937, 8938, 9726, 9746, 9747, 9753, 9754, 9758, 9759, 9761]) ++ ([9769, 9770, 9774, 9775, 9779, 9790, 9793, 9794, 9795, 9803, 9810, 9822, 9823, 9834, 9838, 9839, 9841, 9843, 9849, 9850, 9851, 9855, 9873, 9874, 9882] ++ [9883, 9887, 9898, 9899, 9903, 9905, 9907, 9913, 9914, 9921, 9931, 9937, 9938, 9939, 9945, 9946, 9947, 9950, 9951, 9961, 9962, 10738, 10739, 10750, 10751, 10754])) ++ (([10755, 10769, 10770, 10782, 10793, 10794, 10795, 10798, 10810, 10814, 10815, 10827, 10834, 10841, 10843, 10849, 10850, 10873, 10878, 10879, 10883, 10897, 10898, 10931, 10937] ++ [10938, 10945, 10946, 10947, 10961, 10962, 10969, 10971, 10974, 10975, 10977, 10978, 10979, 11762, 11763, 11774, 11775, 11795, 11806, 11807, 11809, 11818, 11819, 11822, 11823, 11838]) ++ ([11839, 11841, 11842, 11843, 11851, 11873, 11882, 11886, 11887, 11889, 11891, 11897, 11898, 11899, 11902, 11903, 11907, 11921, 11923, 11930, 11931, 11950, 11951, 11953, 11955] ++ [11961, 11962, 11985, 11986, 11987, 11993, 11994, 11995, 11998, 11999, 12001, 12002, 12003, 12009, 12010, 12787, 12798, 12799, 12802, 12803, 12818, 12819, 12830, 12833, 12841, 12842]))) by decide +kernel]
      simp only [List.all_append, Bool.and_eq_true]
      exact ⟨⟨⟨block1,block2⟩,⟨block3,block4⟩⟩,⟨⟨block5,block6⟩,⟨block7,block8⟩⟩⟩
    have checks := List.all_eq_true.mp cert _ hk
    have hc := List.all_eq_true.mp checks (k / 16384)
      (List.mem_range.mpr (by omega))
    simp only [List.any_eq_true, List.mem_range, beq_iff_eq] at hc
    obtain ⟨j,hj,hz⟩ := hc
    apply OMA.R_oeis_a008839_R1.zero_digit (16+j) _ (size _ (by omega))
    have he := stride (k % 16384) (k / 16384) (by omega)
    rw [Nat.mod_add_div] at he
    rw [digit _ _ 152 (by omega), he]
    exact hz

end OMA.R_oeis_a008839_R1_H3_R1_H3_R1
