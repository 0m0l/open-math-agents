import OMAReductions.R_oeis_a099154_R1_H1_R1_H2_R1

-- Credit: @vavo

open OMA.S_oeis_a099154

private def witnesses : List ℕ :=
  [ 15581, 15641, 15887, 16139, 16451, 16649, 16901, 17189, 17489, 17747, 17957,
    18251, 18521, 18911, 19079, 19379, 19697, 19889, 20231, 20477, 20747, 21059,
    21317, 21611, 22037, 22271, 22541, 22859, 23201, 23537, 23741, 24107, 24371,
    24917, 24977, 25301, 25601, 25931, 26249, 26681, 26951, 27239, 27581, 27917,
    28277, 28571, 29021, 29387, 29669, 30011, 30389, 30839, 31079, 31391, 31721,
    32057, 32411, 32801, 33149, 33587, 34031, 34259, 34649, 35051, 35447, 35729,
    36107, 36527, 36899, 37307, 37691, 38237, 38447, 38921, 39227, 39827, 40037,
    40427, 40847, 41231, 41759, 42071, 42461, 42899, 43319, 43781, 44129, 44531,
    45119, 45587, 45821, 46271, 46679, 47147, 47657, 48119, 48407, 48857, 49331,
    49739, 50261, 50891, 51131, 51719, 52067, 52541, 52901, 53549, 53897, 54401,
    54917, 55331, 55817, 56207, 56711, 57191, 57791, 58109, 58601, 59051, 59627,
    60089, 60647, 61151, 61559, 62129, 62927, 63029, 63587, 64151, 64577, 65027,
    65537, 66107, 66569, 67139, 67757, 68207, 68711, 69191, 69737, 70379, 70841,
    71327, 71879, 72467, 73037, 73607, 74099, 74609, 75167, 75707, 76259, 76829,
    77417, 78137, 78437, 78977, 79559, 80147, 80669, 81281, 81899, 82469, 83219,
    83561, 84179, 84809, 85331, 85931, 86531, 87119, 87629, 88259, 88811, 89519,
    90017, 90617, 91367, 91811, 92459, 93131, 93701, 94307, 94949, 95789, 96179,
    96737, 97367, 98009, 98639, 99257, 99989, 100517, 101159, 101837, 102407, 103067,
    103811, 104381, 105227, 105767, 106277, 106961, 107717, 108287, 108947, 109619, 110321,
    110921, 111731, 112247, 112919, 113621, 114599, 115019, 115601, 116531, 117041, 117671,
    118409, 119087, 119771, 120689, 121169, 121949, 122501, 123377, 124121, 124769, 125507,
    126227, 126857, 127607, 128201, 128939, 129629, 130367, 131111, 131777, 132527, 133277,
    133979, 134837, 135431, 136397, 136949, 137867, 138401, 139199, 139967, 140627, 141497,
    142157, 142979, 143651, 144407, 145511, 145931, 146891, 147671, 148301, 149057, 149837,
    150587, 151337, 152417, 152897, 153887, 154571, 155381, 156059, 156899, 157637, 158747,
    159347, 160031 ]

private def primeCheck (v : ℕ) : Bool :=
  decide (2 ≤ v ∧ v < 401^2 ∧ Nat.gcd v (Nat.factorial 401) = 1)

private theorem sound {v : ℕ} (h : primeCheck v = true) : v.Prime := by
  unfold primeCheck at h
  obtain ⟨hl,hu,hg⟩ := of_decide_eq_true h
  by_contra bad
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < v) bad
  have hb : v.minFac ≤ 401 := by
    by_contra hgt
    have := Nat.pow_le_pow_left (show 401 ≤ v.minFac by omega) 2
    omega
  have hp := Nat.minFac_prime (show v ≠ 1 by omega)
  have hd := Nat.dvd_gcd (Nat.minFac_dvd v) (Nat.dvd_factorial hp.pos hb)
  rw [hg, Nat.dvd_one] at hd
  exact hp.ne_one hd

private def valid (i : ℕ) : Bool :=
  let k := 124+i
  let p := witnesses.getD i 0
  decide (k^2 ≤ p ∧ p+2 ≤ (k+1)^2) && primeCheck p && primeCheck (p+2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem checked : (List.range 277).all valid = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a099154_R1_H1_R1_H2_R1.H1 := by
  intro k lo hi ne
  obtain ⟨i,hi',rfl⟩ : ∃ i : ℕ, i < 277 ∧ k = 124+i :=
    ⟨k-124,by omega,by omega⟩
  have h := List.all_eq_true.mp checked i (List.mem_range.mpr hi')
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨a,b⟩,hp⟩,hq⟩ := h
  unfold twinPrimesInSquareInterval
  apply Finset.card_pos.mpr
  exact ⟨_, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨a,by omega⟩,b,sound hp,sound hq⟩⟩
