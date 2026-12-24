import OMAReductions.R_oeis_a073411_R2_H1_R1_H2_R1_H2_R1

-- Credit: @vavo

private def witnesses : List (ℕ × ℕ) :=
  [ (61,853), (43,877), (43,883), (73,859), (61,877), (61,883), (43,907), (73,883),
    (43,919), (61,907), (67,907), (43,937), (67,919), (73,919), (61,937), (67,937),
    (43,967), (79,937), (103,919), (61,967), (43,991), (43,997), (79,967), (43,1009),
    (61,997), (43,1021), (61,1009), (43,1033), (43,1039), (67,1021), (43,1051), (61,1039),
    (43,1063), (43,1069), (67,1051), (61,1063), (43,1087), (43,1093), (73,1069), (61,1087),
    (61,1093), (43,1117), (43,1123), (43,1129), (61,1117), (61,1123), (61,1129), (43,1153),
    (73,1129), (79,1129), (43,1171), (67,1153), (73,1153), (61,1171), (67,1171), (43,1201),
    (79,1171), (43,1213), (61,1201), (67,1201), (43,1231), (43,1237), (73,1213), (43,1249),
    (61,1237), (67,1237), (61,1249), (67,1249), (43,1279), (79,1249), (43,1291), (43,1297),
    (43,1303), (61,1291), (61,1297), (43,1321), (43,1327), (73,1303), (61,1321), (61,1327),
    (67,1327), (73,1327), (79,1327), (109,1303), (97,1321), (43,1381), (103,1327), (109,1327),
    (43,1399), (67,1381), (73,1381), (61,1399), (43,1423), (43,1429), (79,1399), (61,1423),
    (43,1447), (43,1453), (43,1459), (61,1447) ]

private def primeCheck (v : ℕ) : Bool :=
  decide (2 ≤ v ∧ v < 40^2 ∧ Nat.gcd v (Nat.factorial 40) = 1)

private theorem sound {v : ℕ} (h : primeCheck v = true) : v.Prime := by
  unfold primeCheck at h
  obtain ⟨hl,hu,hg⟩ := of_decide_eq_true h
  by_contra bad
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < v) bad
  have hb : v.minFac ≤ 40 := by
    by_contra hgt
    have := Nat.pow_le_pow_left (show 40 ≤ v.minFac by omega) 2
    omega
  have hp := Nat.minFac_prime (show v ≠ 1 by omega)
  have hd := Nat.dvd_gcd (Nat.minFac_dvd v) (Nat.dvd_factorial hp.pos hb)
  rw [hg, Nat.dvd_one] at hd
  exact hp.ne_one hd

private def valid (i : ℕ) : Bool :=
  let (a,b) := witnesses.getD i (0,0)
  primeCheck a && primeCheck b &&
    decide (a % 2 = 1 ∧ b % 2 = 1 ∧ a ≠ b ∧ a + b = 2 * (457 + 3*i))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem checked : (List.range 100).all valid = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a073411_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro r lo hi _ hr _ _
  obtain ⟨i,hi',rfl⟩ : ∃ i : ℕ, i < 100 ∧ r = 457 + 3*i :=
    ⟨(r-457)/3, by omega, by omega⟩
  have h := List.all_eq_true.mp checked i (List.mem_range.mpr hi')
  unfold valid at h
  generalize witnesses.getD i (0,0) = p at h
  obtain ⟨a,b⟩ := p
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨ha,hb⟩,ao,bo,ne,eq⟩ := h
  exact ⟨a,b,sound ha,sound hb,⟨a/2,by omega⟩,⟨b/2,by omega⟩,ne,eq⟩
