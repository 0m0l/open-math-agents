import OMAReductions.R_oeis_a344058_R1_H1_R1_H2_R1

-- Credit: @vavo

private def witnesses : List (ℕ × ℕ × ℕ) :=
  [ (1,1,193), (0,1,433), (2,1,601), (3,1,577), (1,1,1489), (0,1,2017),
    (0,1,2593), (1,1,3217), (3,1,3457), (1,1,4729), (3,1,5113), (0,1,6553),
    (0,1,7561), (0,1,8641), (1,1,9769), (1,1,10993), (1,1,12289), (0,1,13681),
    (0,1,15121), (0,1,16633), (0,1,18217), (2,1,19753), (0,1,21601), (5,1,15217),
    (2,1,25153), (3,1,26713), (1,1,29209), (0,1,31321), (1,1,33457), (2,1,35593),
    (1,1,37993), (0,31,1303), (0,1,42841), (0,1,45361), (5,1,39769), (1,1,50593),
    (0,1,53353), (2,1,56041), (2,1,58921), (1,31,1999), (3,1,64513), (0,1,68113),
    (1,1,71257), (0,1,74521), (2,1,77713), (2,1,81097), (0,1,84673), (1,1,88177),
    (0,1,91801), (1,31,3079), (3,1,98713), (2,1,102913), (0,1,106921), (0,1,110881),
    (0,1,114913), (2,1,118897), (1,1,123169), (2,1,127321), (2,1,131641), (2,1,136033),
    (0,1,140617), (4,1,143113), (3,1,149257), (1,1,154417), (0,1,159193), (1,1,163993),
    (0,1,168913), (6,1,141121), (0,1,178921), (6,1,151273), (4,1,187177), (2,1,194353),
    (1,1,199777), (0,1,205201), (3,1,210169), (0,1,216217), (2,1,221713), (1,1,227497),
    (2,1,233161), (4,1,237073), (2,1,244897), (0,1,250993), (1,1,257017), (3,1,262657),
    (5,1,261169), (1,1,275593), (2,1,281833), (0,1,288361), (3,1,294337), (3,1,300889),
    (0,1,308017), (4,1,312673), (4,1,319441), (7,1,197257), (2,1,335113), (6,1,309457),
    (3,1,348769), (5,1,348217), (1,1,363577), (0,1,370873), (1,1,378193), (3,1,385129),
    (0,1,393121), (0,1,400681), (6,1,375553), (1,1,415993), (1,1,423769), (1,1,431617),
    (2,1,439441), (6,1,414793), (6,1,422857), (0,1,463753), (2,1,471841), (5,1,472057),
    (2,1,488473), (0,1,497017), (0,1,505513), (0,1,514081), (2,1,522601), (4,1,529393),
    (0,1,540217), (2,1,548953), (5,1,549817), (1,1,566977), (1,1,576049), (0,1,585217),
    (2,1,594313), (3,1,603217), (7,1,482017), (0,1,622513), (1,1,631993), (3,1,641089),
    (8,1,126961), (3,7,94351), (1,1,670729), (4,1,678577), (0,1,690553), (0,1,700561),
    (0,1,710641), (0,1,720793), (1,1,730993), (2,1,741193), (4,1,749641), (0,1,762121),
    (2,7,110359), (1,1,783193), (6,1,761113), (1,1,804577) ]

private def primeCheck (v : ℕ) : Bool :=
  decide (2 ≤ v ∧ v < 900^2 ∧ Nat.gcd v (Nat.factorial 900) = 1)

private theorem sound {v : ℕ} (h : primeCheck v = true) : v.Prime := by
  unfold primeCheck at h
  obtain ⟨hl,hu,hg⟩ := of_decide_eq_true h
  by_contra bad
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < v) bad
  have hb : v.minFac ≤ 900 := by
    by_contra hgt
    have := Nat.pow_le_pow_left (show 900 ≤ v.minFac by omega) 2
    omega
  have hp := Nat.minFac_prime (show v ≠ 1 by omega)
  have hd := Nat.dvd_gcd (Nat.minFac_dvd v) (Nat.dvd_factorial hp.pos hb)
  rw [hg, Nat.dvd_one] at hd
  exact hp.ne_one hd

private def good (a : ℕ) : Bool :=
  decide (a % 3 = 1) && (if a ≤ 900 then decide (a = 1 ∨ a.Prime) else primeCheck a)

private theorem exclude {p a : ℕ} (hp : p.Prime) (hr : p % 3 = 2)
    (ha : good a = true) : ¬ p ∣ a := by
  unfold good at ha
  simp only [Bool.and_eq_true] at ha
  obtain ⟨hm,h⟩ := ha
  have hm' := of_decide_eq_true hm
  have : a = 1 ∨ a.Prime := by
    split at h
    · exact of_decide_eq_true h
    · exact Or.inr (sound h)
  intro hd
  rcases this with rfl | hq
  · exact hp.ne_one (Nat.dvd_one.mp hd)
  · have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hd
    omega

private def valid (i : ℕ) : Bool :=
  let (k,a,b) := witnesses.getD i (0,0,0)
  let n := 5+2*i
  good a && good b && decide (8*(2^k)^2 < 9*n^2 ∧ 9*n^2 - 8*(2^k)^2 = a*b)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem checked : (List.range 148).all valid = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a344058_R1_H1_R1_H2_R1.H1 := by
  rintro n lo hi ⟨j,hj⟩
  obtain ⟨i,hi',rfl⟩ : ∃ i : ℕ, i < 148 ∧ n = 5+2*i :=
    ⟨j-2,by omega,by omega⟩
  have h := List.all_eq_true.mp checked i (List.mem_range.mpr hi')
  unfold valid at h
  generalize witnesses.getD i (0,0,0) = z at h
  obtain ⟨k,a,b⟩ := z
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨k,h.2.1,?_⟩
  intro p hp hr
  have nd : ¬ p ∣ a*b := fun hd => (hp.dvd_mul.mp hd).elim
    (exclude hp hr h.1.1) (exclude hp hr h.1.2)
  rw [h.2.2, padicValNat.eq_zero_of_not_dvd nd]
  exact ⟨0,rfl⟩
