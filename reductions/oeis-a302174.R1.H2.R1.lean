import OMAReductions.R_oeis_a302174_R1

-- Reduction oeis-a302174.R1.H2.R1 of step oeis-a302174.R1.H2
-- Credit: @para1lel

namespace OMA.R_oeis_a302174_R1_H2_R1

private theorem weighted_power_factors {d b x y k h : ℕ} (hh : h ≤ k)
    (hd : d = 1 ∨ d.Prime) (hxy : x.Coprime y) (hdx : d ∣ x)
    (hk : k ≠ 0) (hpos : 0 < d^h * b^k) (hprod : x * y = d^h * b^k) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ x = d^h * u^k ∧ y = v^k := by
  have hdpos : 0 < d := by
    rcases hd with h1 | hp
    · simp [h1]
    · exact hp.pos
  have hdy : d.Coprime y := hxy.coprime_dvd_left hdx
  have hcop : (d^(k-h) * x).Coprime y := (hdy.pow_left _).mul_left hxy
  have hscaled : (d^(k-h) * x) * y = (d * b)^k := by
    rw [mul_assoc, hprod, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hh, mul_pow]
  have hunit : IsUnit (gcd (d^(k-h) * x) y) := by
    rw [gcd_eq_nat_gcd, hcop.gcd_eq_one]
    exact isUnit_one
  have hunit' : IsUnit (gcd y (d^(k-h) * x)) := by rw [gcd_comm]; exact hunit
  obtain ⟨w, hw⟩ := exists_eq_pow_of_mul_eq_pow hunit hscaled
  obtain ⟨v, hv⟩ := exists_eq_pow_of_mul_eq_pow hunit' ((Nat.mul_comm _ _).trans hscaled)
  have hwdiv : d ∣ w := by
    rcases hd with h1 | hp
    · simp [h1]
    · exact hp.dvd_of_dvd_pow (hw ▸ dvd_mul_of_dvd_right hdx _)
  obtain ⟨u, rfl⟩ := hwdiv
  have hx : x = d^h * u^k := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hdpos (k-h))
    calc
      d^(k-h) * x = (d * u)^k := hw
      _ = d^(k-h) * (d^h * u^k) := by
        rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hh]
  have hpowers : 0 < (d^h * u^k) * v^k := by rw [← hx, ← hv, hprod]; exact hpos
  refine ⟨u, v, ?_, ?_, hx, hv⟩
  · by_contra! hu
    simp [show u = 0 by omega, hk] at hpowers
  · by_contra! hv
    simp [show v = 0 by omega, hk] at hpowers

/-- A coprime normalized equation at even index gives two powers of exponent `n+1`.
The coefficient `d^((n+2)/2)` attaches to one of the two factors. -/
theorem marked_powers {n a b c d : ℕ} (hn : n % 2 = 0) (hd : d = 1 ∨ d.Prime)
    (hb : 0 < b) (hab : (a^n).Coprime (d^((n+2)/2) * b^(n+1)))
    (heq : a^n + d^((n+2)/2) * b^(n+1) = 4 * c^(n+2)) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ (d^((n+2)/2) * u^(n+1)).Coprime (v^(n+1)) ∧
      d^((n+2)/2) * u^(n+1) + v^(n+1) = 4 * c^((n+2)/2) ∧
      (d^((n+2)/2) * u^(n+1) + 2 * a^(n/2) = v^(n+1) ∨
        v^(n+1) + 2 * a^(n/2) = d^((n+2)/2) * u^(n+1)) := by
  let k := n + 1
  let h := (n + 2) / 2
  let t := 2 * c^h
  let s := a^(n/2)
  change (a^n).Coprime (d^h * b^k) at hab
  change a^n + d^h * b^k = 4 * c^(n+2) at heq
  change ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ (d^h * u^k).Coprime (v^k) ∧ d^h * u^k + v^k = 4 * c^h ∧
    (d^h * u^k + 2 * s = v^k ∨ v^k + 2 * s = d^h * u^k)
  have hh : h ≤ k := by dsimp [h, k]; omega
  have hne : h ≠ 0 := by dsimp [h]; omega
  have hdpos : 0 < d := by
    rcases hd with h1 | hp
    · simp [h1]
    · exact hp.pos
  have hs_sq : s^2 = a^n := by
    dsimp only [s]
    rw [← pow_mul, show n / 2 * 2 = n by omega]
  have ht_sq : t^2 = 4 * c^(n+2) := by
    dsimp only [t]
    rw [mul_pow, ← pow_mul, show h * 2 = n + 2 by dsimp [h]; omega]
    rfl
  have hsq : s^2 + d^h * b^k = t^2 := by simpa only [hs_sq, ht_sq] using heq
  have hprodpos : 0 < d^h * b^k := Nat.mul_pos (pow_pos hdpos _) (pow_pos hb _)
  have hst : s < t := by
    by_contra! hts
    have := Nat.pow_le_pow_left hts 2
    omega
  let l := t - s
  let r := t + s
  have hls : l + s = t := Nat.sub_add_cancel hst.le
  have hdiff : r = l + 2 * s := by dsimp only [r]; omega
  have hkne : k ≠ 0 := by dsimp [k]; omega
  have hsum : l + r = 4 * c^h := by
    change l + s = 2 * c^h at hls
    dsimp only [r, t]
    omega
  have hprod : l * r = d^h * b^k := by
    rw [hdiff]
    nlinarith only [hsq, congrArg (· ^ 2) hls]
  have no_two : ¬2 ∣ d^h * b^k := by
    intro ht
    have htotal : 2 ∣ a^n + d^h * b^k := heq ▸ ⟨2 * c^(n+2), by ring⟩
    exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2)
      ((Nat.dvd_add_iff_left ht).mpr htotal) ht hab
  have hcop : l.Coprime r := by
    apply Nat.coprime_of_dvd
    intro p hp hpl hpr
    have hpb : p ∣ d^h * b^k := hpl.trans ⟨r, hprod.symm⟩
    have hptwo : ¬p ∣ 2 := by
      intro hp2
      rcases (Nat.dvd_prime Nat.prime_two).mp hp2 with h1 | h2
      · exact hp.ne_one h1
      · exact no_two (h2 ▸ hpb)
    have hpdiff := (Nat.dvd_add_iff_right hpl).mpr (hdiff ▸ hpr)
    have hps := (hp.dvd_mul.mp hpdiff).resolve_left hptwo
    have hpa : p ∣ a^n := hs_sq ▸ hps.trans (dvd_pow_self s (by decide : 2 ≠ 0))
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpa hpb hab
  have hmarked : d ∣ l ∨ d ∣ r := by
    rcases hd with h1 | hp
    · simp [h1]
    · apply hp.dvd_mul.mp
      rw [hprod]
      exact dvd_mul_of_dvd_left (dvd_pow_self d hne) _
  rcases hmarked with hdl | hdr
  · obtain ⟨u, v, hu, hv, hlu, hrv⟩ := weighted_power_factors hh hd hcop hdl hkne hprodpos hprod
    refine ⟨u, v, hu, hv, (hlu ▸ hrv ▸ hcop), ?_, Or.inl ?_⟩
    · simpa only [hlu, hrv] using hsum
    · simpa only [hlu, hrv] using hdiff.symm
  · obtain ⟨u, v, hu, hv, hru, hlv⟩ :=
      weighted_power_factors hh hd hcop.symm hdr hkne hprodpos ((Nat.mul_comm _ _).trans hprod)
    refine ⟨u, v, hu, hv, (hru ▸ hlv ▸ hcop.symm), ?_, Or.inr ?_⟩
    · rw [Nat.add_comm] at hsum
      simpa only [hru, hlv] using hsum
    · simpa only [hru, hlv] using hdiff.symm

lemma coefficient_parity {a b c d n h : ℕ} (hn : 0 < n) (hh : 0 < h)
    (hab : (a^n).Coprime (d^h*b^(n+1))) (heq : a^n + d^h*b^(n+1) = 4*c^(n+2)) :
    Odd a ∧ a.Coprime d := by
  have hsum : 2 ∣ a^n + d^h*b^(n+1) := ⟨2*c^(n+2),by rw [heq]; ring⟩
  have ha : a ∣ a^n := dvd_pow_self _ hn.ne'
  have hd : d ∣ d^h*b^(n+1) := dvd_mul_of_dvd_left (dvd_pow_self _ hh.ne') _
  refine ⟨?_, (hab.of_dvd_left ha).of_dvd_right hd⟩
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  intro hp
  have hdA := hp.trans ha
  exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) hdA
    ((Nat.dvd_add_iff_right hdA).mpr hsum) hab

private theorem square_of_even_valuations {m : ℕ} (hm : 0 < m)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → m.factorization p % 2 = 0) :
    ∃ a : ℕ, 0 < a ∧ m = a^2 := by
  let f := m.factorization.mapRange (· / 2) (by decide : 0 / 2 = 0)
  let a := f.prod (· ^ ·)
  have hp (q : ℕ) (hq : q ∈ f.support) : q.Prime :=
    Nat.prime_of_mem_primeFactors (Finsupp.support_mapRange hq)
  have ha : 0 < a := Finset.prod_pos fun q hq => pow_pos (hp q hq).pos _
  refine ⟨a, ha, Nat.eq_of_factorization_eq hm.ne' (pow_ne_zero _ ha.ne') ?_⟩
  intro p
  have he : m.factorization p % 2 = 0 := by
    by_cases hpm : p.Prime
    · by_cases hd : p ∣ m
      · exact h p hpm hd
      · simp [Nat.factorization_eq_zero_of_not_dvd hd]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hpm]
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  dsimp only [a]
  rw [Nat.prod_pow_factorization_eq_self hp]
  simp only [f, Finsupp.mapRange_apply]
  omega

private theorem moduli_power_mem (m k e n : ℕ) (hm : 0 < m) :
    (k * n ^ e) % m ∈ ((List.range m).map (fun x => (k * x ^ e) % m)).dedup := by
  apply List.mem_dedup.mpr
  apply List.mem_map.mpr
  exact ⟨n % m, List.mem_range.mpr (Nat.mod_lt n hm),
    ((Nat.mod_modEq n m).pow e).mul_left k⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem moduli_exclusion (d a u v c : ℕ)
    (ha : (d = 3 ∧ 0 < a ∧ Odd a ∧ a.Coprime 3 ∧ a * 3 ^ 4 < 3 ^ 8) ∨
      (d = 5 ∧ (a = 3 ∨ a = 7)))
    (hs : d ^ 4 * u ^ 7 + v ^ 7 = 4 * c ^ 4)
    (hd : d ^ 4 * u ^ 7 + 2 * a ^ 3 = v ^ 7 ∨ v ^ 7 + 2 * a ^ 3 = d ^ 4 * u ^ 7) :
    False := by
  obtain ⟨reverse, hd⟩ : ∃ reverse : Bool,
      if reverse then v ^ 7 + 2 * a ^ 3 = d ^ 4 * u ^ 7
      else d ^ 4 * u ^ 7 + 2 * a ^ 3 = v ^ 7 := by
    exact hd.elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
  -- At each modulus, enumerate distinct power residues and recover the sum from the two seventh powers.
  let moments (m k e : ℕ) := ((List.range m).map (fun x => (k * x ^ e) % m)).dedup
  let check (d a : ℕ) (reverse : Bool) (m : ℕ) :=
    let us := moments m (d ^ 4) 7
    let vs := moments m 1 7
    let cs := moments m 4 4
    let t := (2 * a ^ 3) % m
    us.any fun x => vs.any fun y => decide (
      (x + y) % m ∈ cs ∧ (if reverse then (y + t) % m = x else (x + t) % m = y))
  have valid (m : ℕ) (hm : 0 < m) : check d a reverse m = true := by
    let x := (d ^ 4 * u ^ 7) % m
    let y := v ^ 7 % m
    let t := (2 * a ^ 3) % m
    have hx : x ≡ d ^ 4 * u ^ 7 [MOD m] := Nat.mod_modEq _ _
    have hy : y ≡ v ^ 7 [MOD m] := Nat.mod_modEq _ _
    have ht : t ≡ 2 * a ^ 3 [MOD m] := Nat.mod_modEq _ _
    have hsum : (x + y) % m = (4 * c ^ 4) % m := hs ▸ hx.add hy
    change (moments m (d ^ 4) 7).any _ = true
    refine List.any_eq_true.mpr ⟨x, moduli_power_mem m (d ^ 4) 7 u hm, ?_⟩
    refine List.any_eq_true.mpr ⟨y, ?_, ?_⟩
    · simpa only [moments, y, one_mul] using moduli_power_mem m 1 7 v hm
    · apply decide_eq_true
      refine ⟨hsum ▸ moduli_power_mem m 4 4 c hm, ?_⟩
      change if reverse then (y + t) % m = x else (x + t) % m = y
      cases reverse
      · change d ^ 4 * u ^ 7 + 2 * a ^ 3 = v ^ 7 at hd
        change (x + t) % m = v ^ 7 % m
        exact hd ▸ hx.add ht
      · change v ^ 7 + 2 * a ^ 3 = d ^ 4 * u ^ 7 at hd
        change (y + t) % m = (d ^ 4 * u ^ 7) % m
        exact hd ▸ hy.add ht
  rcases ha with ⟨rfl, ha0, haodd, hacop, habound⟩ | ⟨rfl, rfl | rfl⟩
  · have hlt : a < 81 := by norm_num at habound; omega
    have hodd : a % 2 = 1 := Nat.odd_iff.mp haodd
    have hthree : a % 3 ≠ 0 := by
      intro hz
      have h : 3 ∣ a.gcd 3 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hz) dvd_rfl
      change a.gcd 3 = 1 at hacop
      rw [hacop] at h
      norm_num at h
    have table : ∀ (i : Fin 81) (s : Bool),
        0 < (i : ℕ) → (i : ℕ) % 2 = 1 → (i : ℕ) % 3 ≠ 0 →
        ¬ (check 3 i s 9 = true ∧ check 3 i s 49 = true ∧
          check 3 i s 113 = true ∧ check 3 i s 29 = true) := by decide +kernel
    exact table ⟨a, hlt⟩ reverse ha0 hodd hthree
      ⟨valid 9 (by decide), valid 49 (by decide), valid 113 (by decide), valid 29 (by decide)⟩
  · have table : ∀ s : Bool, ¬ (check 5 3 s 49 = true ∧ check 5 3 s 25 = true) := by
      decide +kernel
    exact table reverse ⟨valid 49 (by decide), valid 25 (by decide)⟩
  · have table : ∀ s : Bool, check 5 7 s 25 = true → s = true := by decide +kernel
    have hreverse := table reverse (valid 25 (by decide))
    subst reverse
    change v ^ 7 + 2 * 7 ^ 3 = 5 ^ 4 * u ^ 7 at hd
    -- The shift vanishes modulo 49, where the two seventh-power images intersect only at zero.
    have heq : (5 ^ 4 * u ^ 7) % 49 = v ^ 7 % 49 := by
      calc
        _ = (v ^ 7 + 2 * 7 ^ 3) % 49 := congrArg (· % 49) hd.symm
        _ = _ := by rw [Nat.add_mod]; norm_num
    have common : (5 ^ 4 * u ^ 7) % 49 = 0 := by
      have intersection : ∀ i : Fin 49,
          (i : ℕ) ∈ moments 49 (5 ^ 4) 7 → (i : ℕ) ∈ moments 49 1 7 → (i : ℕ) = 0 := by
        decide +kernel
      apply intersection ⟨(5 ^ 4 * u ^ 7) % 49, Nat.mod_lt _ (by decide)⟩
      · exact moduli_power_mem 49 (5 ^ 4) 7 u (by decide)
      · change (5 ^ 4 * u ^ 7) % 49 ∈ moments 49 1 7
        rw [heq]
        simpa only [moments, one_mul] using moduli_power_mem 49 1 7 v (by decide)
    have roots : ∀ (i : Fin 49) (k : Bool),
        ((if k then 5 ^ 4 else 1) * (i : ℕ) ^ 7) % 49 = 0 → (i : ℕ) % 7 = 0 := by
      decide +kernel
    have root (n : ℕ) (k : Bool)
        (h : ((if k then 5 ^ 4 else 1) * n ^ 7) % 49 = 0) : 7 ∣ n := by
      have hres := ((Nat.mod_modEq n 49).pow 7).mul_left (if k then 5 ^ 4 else 1)
      change ((if k then 5 ^ 4 else 1) * (n % 49) ^ 7) % 49 =
        ((if k then 5 ^ 4 else 1) * n ^ 7) % 49 at hres
      have hn := roots ⟨n % 49, Nat.mod_lt _ (by decide)⟩ k (hres.trans h)
      exact Nat.dvd_of_mod_eq_zero ((Nat.mod_mod_of_dvd n (by decide : 7 ∣ 49)).symm ▸ hn)
    have hu : 7 ∣ u := root u true common
    have hv : 7 ∣ v := root v false (by
      simpa only [Bool.false_eq_true, if_false, one_mul] using heq.symm.trans common)
    -- Both seventh powers are divisible by 7⁴, but their prescribed difference is not.
    have high (n : ℕ) (hn : 7 ∣ n) : 2401 ∣ n ^ 7 :=
      (by decide : 2401 ∣ 7 ^ 7).trans (pow_dvd_pow_of_dvd hn 7)
    have hsum : 2401 ∣ v ^ 7 + 2 * 7 ^ 3 := hd ▸ dvd_mul_of_dvd_right (high u hu) _
    have hshift := (Nat.dvd_add_iff_right (high v hv)).mpr hsum
    exact (by decide : ¬ 2401 ∣ 2 * 7 ^ 3) hshift

private theorem marked_8_10_power_residue (m w e z : ℕ) (hm : 0 < m) :
    (w * z ^ e) % m ∈ ((List.range m).map (fun i => (w * i ^ e) % m)).dedup := by
  exact List.mem_dedup.mpr (List.mem_map.mpr
    ⟨z % m, List.mem_range.mpr (Nat.mod_lt z hm), ((Nat.mod_modEq z m).pow e).mul_left w⟩)

private theorem marked_8_10_modulus {d h k s a u v c m sums diffs : ℕ} {reverse : Bool}
    (hm : 0 < m)
    (hsums : ((List.range m).all fun z => sums.testBit ((4 * z ^ h) % m)) = true)
    (hdiffs : (((List.range m).map (fun i => (d ^ h * i ^ k) % m)).dedup.all fun x =>
      ((List.range m).map (fun j => j ^ k % m)).dedup.all fun y =>
        !(sums.testBit ((x + y) % m)) || diffs.testBit ((m + x - y) % m)) = true)
    (hs : d ^ h * u ^ k + v ^ k = 4 * c ^ h)
    (ht : if reverse then v ^ k + 2 * a ^ s = d ^ h * u ^ k
      else d ^ h * u ^ k + 2 * a ^ s = v ^ k) :
    diffs.testBit (if reverse then (2 * a ^ s) % m else (m - (2 * a ^ s) % m) % m) = true := by
  let x := (d ^ h * u ^ k) % m
  let y := v ^ k % m
  let t := (2 * a ^ s) % m
  have hx : x ≡ d ^ h * u ^ k [MOD m] := Nat.mod_modEq _ _
  have hy : y ≡ v ^ k [MOD m] := Nat.mod_modEq _ _
  have ht' : t ≡ 2 * a ^ s [MOD m] := Nat.mod_modEq _ _
  have hsum : (x + y) % m = (4 * c ^ h) % m := hs ▸ hx.add hy
  have hsumBit : sums.testBit ((x + y) % m) = true := by
    rw [hsum, ← show (4 * (c % m) ^ h) % m = (4 * c ^ h) % m from
      ((Nat.mod_modEq c m).pow h).mul_left 4]
    exact List.all_eq_true.mp hsums _ (List.mem_range.mpr (Nat.mod_lt c hm))
  have hxm := marked_8_10_power_residue m (d ^ h) k u hm
  have hym : y ∈ ((List.range m).map (fun j => j ^ k % m)).dedup := by
    simpa only [y, one_mul] using marked_8_10_power_residue m 1 k v hm
  have hbit := List.all_eq_true.mp (List.all_eq_true.mp hdiffs x hxm) y hym
  simp only [hsumBit, Bool.not_true, Bool.false_or] at hbit
  have hylt : y < m := Nat.mod_lt _ hm
  have htlt : t < m := Nat.mod_lt _ hm
  have hcancel : m + x - y + y = m + x := Nat.sub_add_cancel (by omega)
  have hmx : m + x ≡ x [MOD m] := by simp [Nat.ModEq]
  change diffs.testBit (if reverse then t else (m - t) % m) = true
  cases reverse
  · change d ^ h * u ^ k + 2 * a ^ s = v ^ k at ht
    change diffs.testBit ((m - t) % m) = true
    have hxt : x + t ≡ y [MOD m] := (ht ▸ hx.add ht').trans hy.symm
    have heq : m + x - y ≡ m - t [MOD m] := by
      apply Nat.ModEq.add_right_cancel' y
      rw [hcancel]
      have heq' := (Nat.ModEq.refl (m - t)).add hxt
      rw [show m - t + (x + t) = m + x by omega] at heq'
      exact heq'
    exact heq ▸ hbit
  · change v ^ k + 2 * a ^ s = d ^ h * u ^ k at ht
    change diffs.testBit t = true
    have hyt : y + t ≡ x [MOD m] := (ht ▸ hy.add ht').trans hx.symm
    have heq : m + x - y ≡ t [MOD m] := by
      apply Nat.ModEq.add_right_cancel' y
      rw [hcancel, Nat.add_comm t y]
      exact hmx.trans hyt.symm
    have heq' : (m + x - y) % m = t := by
      change (m + x - y) % m = t % m at heq
      simpa only [Nat.mod_eq_of_lt htlt] using heq
    exact heq' ▸ hbit

set_option maxRecDepth 4096 in
private theorem marked_8_10_exclude {d h k s a u v c bound : ℕ}
    (certs : List (ℕ × ℕ × ℕ))
    (hcert : (certs.all fun (m, sums, diffs) =>
      decide (0 < m) &&
      ((List.range m).all fun z => sums.testBit ((4 * z ^ h) % m)) &&
      (((List.range m).map (fun i => (d ^ h * i ^ k) % m)).dedup.all fun x =>
        ((List.range m).map (fun j => j ^ k % m)).dedup.all fun y =>
          !(sums.testBit ((x + y) % m)) || diffs.testBit ((m + x - y) % m))) = true)
    (hcover : ((List.range bound).all fun i =>
      !decide (0 < i ∧ i % 2 = 1 ∧ i.Coprime d) ||
      ([false, true].all fun reverse => !(certs.all fun (m, _, diffs) =>
        diffs.testBit (if reverse then (2 * i ^ s) % m else (m - (2 * i ^ s) % m) % m)))) = true)
    (ha : 0 < a) (hao : Odd a) (hac : a.Coprime d) (hab : a < bound)
    (hs : d ^ h * u ^ k + v ^ k = 4 * c ^ h)
    (ht : d ^ h * u ^ k + 2 * a ^ s = v ^ k ∨ v ^ k + 2 * a ^ s = d ^ h * u ^ k) :
    False := by
  obtain ⟨reverse, hreverse⟩ : ∃ reverse : Bool,
      if reverse then v ^ k + 2 * a ^ s = d ^ h * u ^ k
      else d ^ h * u ^ k + 2 * a ^ s = v ^ k :=
    ht.elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
  have hvalid : (certs.all fun (m, _, diffs) =>
      diffs.testBit (if reverse then (2 * a ^ s) % m else (m - (2 * a ^ s) % m) % m)) = true := by
    apply List.all_eq_true.mpr
    intro entry he
    obtain ⟨m, sums, diffs⟩ := entry
    have hh := List.all_eq_true.mp hcert _ he
    obtain ⟨hp, hdiffs⟩ := Bool.and_eq_true_iff.mp hh
    obtain ⟨hm, hsums⟩ := Bool.and_eq_true_iff.mp hp
    exact marked_8_10_modulus (of_decide_eq_true hm) hsums hdiffs hs hreverse
  have hcovered := List.all_eq_true.mp hcover a (List.mem_range.mpr hab)
  have hgood : decide (0 < a ∧ a % 2 = 1 ∧ a.Coprime d) = true :=
    decide_eq_true ⟨ha, Nat.odd_iff.mp hao, hac⟩
  simp only [hgood, Bool.not_true, Bool.false_or] at hcovered
  have hbad := List.all_eq_true.mp hcovered reverse (by cases reverse <;> simp)
  simp [hvalid] at hbad

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem marked_eight_ten {n d a u v c : ℕ}
    (hn : n = 8 ∨ n = 10) (hd : d = 3 ∨ d = 5 ∨ d = 7)
    (ha : 0 < a) (hao : Odd a) (hac : a.Coprime d)
    (hb : a * d ^ ((n + 2) / 2) < 3 ^ (n + 2))
    (hs : d ^ ((n + 2) / 2) * u ^ (n + 1) + v ^ (n + 1) = 4 * c ^ ((n + 2) / 2))
    (ht : d ^ ((n + 2) / 2) * u ^ (n + 1) + 2 * a ^ (n / 2) = v ^ (n + 1) ∨
      v ^ (n + 1) + 2 * a ^ (n / 2) = d ^ ((n + 2) / 2) * u ^ (n + 1)) : False := by
  -- Each triple stores the modulus, the power-sum residue bitset and the signed difference bitset.
  rcases hn with rfl | rfl <;> rcases hd with rfl | rfl | rfl
  · refine marked_8_10_exclude (d := 3) (h := 5) (k := 9) (s := 4) (bound := 243)
      [(27, 115043767, 67108867),
       (271, 239012966729754531689025576460080746385866053089137221989007943601007848873789457,
         3390446784763300474366354605670836429579273109301404195906975154258975133846603343),
       (19, 524287, 376891)] (by decide +kernel) (by decide +kernel) ha hao hac ?_ hs ht
    norm_num at hb
    omega
  · refine marked_8_10_exclude (d := 5) (h := 5) (k := 9) (s := 4) (bound := 19)
      [(19, 524287, 265987),
       (241, 2886824755836974112698920959002055420074494729043785157169289940177619223,
         3423264503008239065563753768239415212575508648334989016580083746925969375)]
      (by decide +kernel) (by decide +kernel) ha hao hac ?_ hs ht
    norm_num at hb
    omega
  · refine marked_8_10_exclude (d := 7) (h := 5) (k := 9) (s := 4) (bound := 4)
      [(181, 250022110864003337788158316446264311289305259439066705,
         275792698656174507914259061271072023246923868728795601)]
      (by decide +kernel) (by decide +kernel) ha hao hac ?_ hs ht
    norm_num at hb
    omega
  · refine marked_8_10_exclude (d := 3) (h := 6) (k := 11) (s := 5) (bound := 729)
      [(69, 18794436659499053659, 299777641330962858305),
       (67, 1261148745427320849, 288230858400202757),
       (199, 12554587353591829609592904948100184915857906474219987812881,
         50231075152015647506545480208098426103389267820569704809569),
       (121, 740263759254911624382188592437514811, 2552997834397230253297145717572515679)]
      (by decide +kernel) (by decide +kernel) ha hao hac ?_ hs ht
    norm_num at hb
    omega
  · refine marked_8_10_exclude (d := 5) (h := 6) (k := 11) (s := 5) (bound := 35)
      [(67, 1261148745427320849, 72484488084455441),
       (23, 340831, 4211073)] (by decide +kernel) (by decide +kernel) ha hao hac ?_ hs ht
    norm_num at hb
    omega
  · refine marked_8_10_exclude (d := 7) (h := 6) (k := 11) (s := 5) (bound := 5)
      [(89, 526807005835216593886842679, 410839427922907066524872491)]
      (by decide +kernel) (by decide +kernel) ha hao hac ?_ hs ht
    norm_num at hb
    omega

private theorem unit_gap_mono (k : ℕ) {x y : ℕ} (hxy : x ≤ y) :
    (x + 1)^k - x^k ≤ (y + 1)^k - y^k := by
  have gap (z : ℕ) : (z + 1)^k - z^k =
      ∑ i ∈ Finset.range k, (z + 1)^i * z^(k - 1 - i) := by
    simpa using (geom_sum₂_mul_of_ge (show z ≤ z + 1 by omega) k).symm
  rw [gap x, gap y]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul
    (Nat.pow_le_pow_left (by omega) i) (Nat.pow_le_pow_left hxy (k - 1 - i))

private theorem unit_larger_root_bound {a u v A B k s : ℕ} (ha : a ≤ A) (huv : u < v)
    (hd : u^k + 2*a^s = v^k) (hgap : 2*A^s < (B + 1)^k - B^k) : v ≤ B := by
  by_contra! hv
  cases v with
  | zero => omega
  | succ v =>
    have h₁ := unit_gap_mono k (show B ≤ v by omega)
    have h₂ := Nat.pow_le_pow_left (show u ≤ v by omega) k
    have h₃ := Nat.pow_le_pow_left ha s
    change u^k + 2*a^s = (v + 1)^k at hd
    omega

-- Each mask contains the residues of a scaled power, with bit i encoding residue i.
private theorem unit_mask_valid {m k e mask x : ℕ} (hm : 0 < m)
    (hmask : ((List.range m).all fun t => mask.testBit ((k * t^e) % m)) = true) :
    mask.testBit ((k * x^e) % m) = true := by
  have hx := ((Nat.mod_modEq x m).pow e).mul_left k
  change (k * (x % m)^e) % m = (k * x^e) % m at hx
  rw [← hx]
  exact List.all_eq_true.mp hmask _ (List.mem_range.mpr (Nat.mod_lt _ hm))

private theorem unit_residue_valid (m k s h dm sm : ℕ) {a u v c : ℕ} (hm : 0 < m)
    (hdm : ((List.range m).all fun t => dm.testBit ((2 * t^s) % m)) = true)
    (hsm : ((List.range m).all fun t => sm.testBit ((4 * t^h) % m)) = true)
    (hd : u^k + 2*a^s = v^k) (hs : u^k + v^k = 4*c^h) :
    let x := u^k % m
    let y := v^k % m
    (dm.testBit ((y + m - x) % m) && sm.testBit ((x + y) % m)) = true := by
  let x := u^k % m
  let y := v^k % m
  have hxm : x < m := Nat.mod_lt _ hm
  have hym : y < m := Nat.mod_lt _ hm
  have hdiff : (x + (2*a^s) % m) % m = y := by
    rw [← Nat.add_mod, hd]
  have hsum : (x + y) % m = (4*c^h) % m := by
    rw [← Nat.add_mod, hs]
  have heq : (y + m - x) % m = (2*a^s) % m := by
    rw [Nat.add_mod_eq_sub, Nat.mod_eq_of_lt hxm, Nat.mod_mod] at hdiff
    have ht : (2*a^s) % m < m := Nat.mod_lt _ hm
    split at hdiff
    · have heq : y + m - x = (2*a^s) % m + m := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_mod]
    · have heq : y + m - x = (2*a^s) % m := by omega
      rw [heq, Nat.mod_mod]
  change (dm.testBit ((y + m - x) % m) && sm.testBit ((x + y) % m)) = true
  rw [heq, hsum, unit_mask_valid (x := a) hm hdm, unit_mask_valid (x := c) hm hsm]
  rfl

-- Check residue pairs first, then enumerate the bounded roots in the surviving classes.
private theorem unit_grouped_certificate {m B u v : ℕ} (hm : 0 < m)
    (primary final : ℕ → ℕ → Bool)
    (hcert : ((List.range m).all fun r => (List.range m).all fun t =>
      !primary r t || (List.range (B/m + 1)).all fun i => (List.range (B/m + 1)).all fun j =>
        let x := r + m*i
        let y := t + m*j
        !(decide (0 < x ∧ x < y ∧ y ≤ B) && final x y)) = true)
    (hu : 0 < u) (huv : u < v) (hB : v ≤ B)
    (hp : primary (u % m) (v % m) = true) (hf : final u v = true) : False := by
  have hr := List.all_eq_true.mp hcert (u % m) (List.mem_range.mpr (Nat.mod_lt _ hm))
  have ht := List.all_eq_true.mp hr (v % m) (List.mem_range.mpr (Nat.mod_lt _ hm))
  simp only [hp, Bool.not_true, Bool.false_or] at ht
  have hi := List.all_eq_true.mp ht (u / m) (List.mem_range.mpr
    (Nat.lt_succ_of_le (Nat.div_le_div_right (show u ≤ B by omega))))
  have hj := List.all_eq_true.mp hi (v / m) (List.mem_range.mpr
    (Nat.lt_succ_of_le (Nat.div_le_div_right hB)))
  simp [Nat.mod_add_div, hu, huv, hB, hf] at hj

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem unit_eight_certificate {a u v c : ℕ} (hu : 0 < u) (huv : u < v)
    (hv : v ≤ 201) (hd : u^9 + 2*a^4 = v^9) (hs : u^9 + v^9 = 4*c^5) : False := by
  let pass (m dm sm x y : ℕ) :=
    dm.testBit ((y^9 % m + m - x^9 % m) % m) && sm.testBit ((x^9 % m + y^9 % m) % m)
  let primary := pass 22 0x40545 0x40011
  let final (x y : ℕ) :=
    pass 205 0x120020010040800001020080040048520004004000100100025
      0x302400903118120048188c0900240c460480120623024009031 x y &&
    pass 281 0x1a2020112405180c608051880b0142c4a00300148d0a034046280418c06280922010117
      0x204012c04310000094400410800a441b13032360894004208008a4000023080d200811 x y
  apply unit_grouped_certificate (m := 22) (by decide) primary final (by decide +kernel) hu huv hv
  · simpa only [primary, pass, ← Nat.pow_mod] using
      (unit_residue_valid 22 9 4 5 0x40545 0x40011 (by decide) (by decide +kernel) (by decide +kernel) hd hs)
  · exact Bool.and_eq_true_iff.mpr
      ⟨unit_residue_valid 205 9 4 5 _ _ (by decide) (by decide +kernel) (by decide +kernel) hd hs,
       unit_residue_valid 281 9 4 5 _ _ (by decide) (by decide +kernel) (by decide +kernel) hd hs⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem unit_ten_certificate {a u v c : ℕ} (hu : 0 < u) (huv : u < v)
    (hv : v ≤ 615) (hd : u^11 + 2*a^5 = v^11) (hs : u^11 + v^11 = 4*c^6) : False := by
  let pass (m dm sm x y : ℕ) :=
    dm.testBit ((y^11 % m + m - x^11 % m) % m) && sm.testBit ((x^11 % m + y^11 % m) % m)
  let primary := pass 31 0x20281405 0x10117
  let final (x y : ℕ) :=
    pass 244 0x4000045000400041000100051000015000011400100010400040014400005
      0x1010000010000000000100000010000001000000100000000001000001011 x y &&
    pass 181 0xd0081000d800614200085806840010a18006c0020402d
      0x60542000904004010141040820a02008008240010a819 x y &&
    pass 3 0x7 0x3 x y
  apply unit_grouped_certificate (m := 31) (by decide) primary final (by decide +kernel) hu huv hv
  · simpa only [primary, pass, ← Nat.pow_mod] using
      (unit_residue_valid 31 11 5 6 0x20281405 0x10117 (by decide) (by decide +kernel) (by decide +kernel) hd hs)
  · exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨unit_residue_valid 244 11 5 6 _ _ (by decide) (by decide +kernel) (by decide +kernel) hd hs,
       unit_residue_valid 181 11 5 6 _ _ (by decide) (by decide +kernel) (by decide +kernel) hd hs⟩,
      unit_residue_valid 3 11 5 6 _ _ (by decide) (by decide +kernel) (by decide +kernel) hd hs⟩

/-- With unit coefficient, the normalized equations have no positive roots at indices eight and ten. -/
theorem unit_eight_ten (n a u v c : ℕ) (hn : n = 8 ∨ n = 10) (ha : 0 < a)
    (hu : 0 < u) (hv : 0 < v) (haBound : a < 3^(n+2))
    (hs : u^(n+1) + v^(n+1) = 4*c^((n+2)/2))
    (hd : u^(n+1) + 2*a^(n/2) = v^(n+1) ∨ v^(n+1) + 2*a^(n/2) = u^(n+1)) : False := by
  suffices sorted : ∀ x y : ℕ, 0 < x →
      x^(n+1) + y^(n+1) = 4*c^((n+2)/2) →
      x^(n+1) + 2*a^(n/2) = y^(n+1) → False by
    exact hd.elim (sorted u v hu hs) (sorted v u hv ((Nat.add_comm _ _).trans hs))
  intro x y hx hsum hdiff
  have hxy : x < y := by
    by_contra! hyx
    have hp := Nat.pow_le_pow_left hyx (n+1)
    have haPow := pow_pos ha (n/2)
    omega
  rcases hn with rfl | rfl
  · have ha' : a ≤ 59048 := by change a < 59049 at haBound; omega
    have hy := unit_larger_root_bound ha' hxy hdiff
      (by decide : 2 * 59048^4 < (201 + 1)^9 - 201^9)
    exact unit_eight_certificate hx hxy hy hdiff hsum
  · have ha' : a ≤ 531440 := by change a < 531441 at haBound; omega
    have hy := unit_larger_root_bound ha' hxy hdiff
      (by decide : 2 * 531440^5 < (615 + 1)^11 - 615^11)
    exact unit_ten_certificate hx hxy hy hdiff hsum

/-- The normalized denominator has a square root with no prime of multiplicity one. -/
def H1 : Prop := ∀ n x y z g a w : ℕ, 4 < n → n % 2 = 0 →
    0 < x → 0 < y → 0 < z → 0 < g → 0 < a → a < w → a.Coprime w →
    (∀ p : ℕ, p.Prime → p ∣ w → 2 ≤ w.factorization p) →
    x^n = a^2*g → y^(n+1) = (w^2-a^2)*g → z^(n+2) = w^2*g →
    2^(n*(n+1)/2)*3^(n+2) ≤ x

/-- Two coprime powers of exponent `n+1` with prescribed sum and small signed difference. -/
def H2 : Prop := ∀ n a c d u v : ℕ, 12 ≤ n → n % 2 = 0 →
    0 < a → Odd a → a.Coprime d → 0 < c → 0 < u → 0 < v →
    (d = 3 ∨ d = 5 ∨ d = 7) → a*d^((n+2)/2) < 3^(n+2) →
    (d^((n+2)/2)*u^(n+1)).Coprime (v^(n+1)) →
    d^((n+2)/2)*u^(n+1) + v^(n+1) = 4*c^((n+2)/2) →
    ¬ (d^((n+2)/2)*u^(n+1) + 2*a^(n/2) = v^(n+1) ∨
       v^(n+1) + 2*a^(n/2) = d^((n+2)/2)*u^(n+1))

/-- Positive even-square case of Darmon–Merel, Main Theorem (2),
https://doi.org/10.1515/crll.1997.490.81. -/
def H3 : Prop := ∀ k u v t : ℕ, 4 ≤ k → 0 < u → 0 < v → u.Coprime v → 0 < t →
    u^k + v^k ≠ (2*t)^2

/-- The opposite-sign, coefficient-two case of Bennett–Skinner, Theorem 1.1,
https://doi.org/10.4153/CJM-2004-002-2. The exponent-five exception is outside this range. -/
def H4 : Prop := ∀ k u v t : ℕ, 7 ≤ k → Odd k → 0 < u → 0 < v → u.Coprime v → 0 < t →
    u^k + 2*t^2 ≠ v^k

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a302174_R1.H2 := by
  intro denom tail dm bs n x y z g A B hn he hx hy hz hg hA hB hab h₁ h₂ h₃ hvalA hvalC shape
  by_cases ht : (A+B).factorization 2 = 2
  · obtain ⟨a,b,c,d,hd,hAa,hBb,hCc,hsize,hone,hs⟩ := shape ht
    have ha : 0 < a := by by_contra! h; simp [hAa,show a=0 by omega,show n≠0 by omega] at hA
    have hb : 0 < b := by by_contra! h; simp [hBb,show b=0 by omega] at hB
    have hc : 0 < c := by by_contra! h; simp [show c=0 by omega] at hCc; omega
    rw [hAa,hBb] at hab hCc
    obtain ⟨hao,hac⟩ := coefficient_parity (by omega) (by omega) hab hCc
    have hd' : d = 1 ∨ d.Prime := by rcases hd with h|h|h|h <;> subst d <;> decide
    obtain ⟨u,v,hu,hv,hcop,hsum,hdiff⟩ := marked_powers he hd' hb hab hCc
    exfalso
    by_cases h6 : n=6
    · subst n
      apply moduli_exclusion d a u v c _ hsum hdiff
      rcases hs rfl with h|h
      · subst d; exact Or.inl ⟨rfl,ha,hao,hac,hsize⟩
      · exact Or.inr h
    by_cases hsmall : n=8 ∨ n=10
    · rcases hd with h|h
      · subst d; simp only [one_pow,one_mul,mul_one] at hsum hdiff hsize
        exact unit_eight_ten n a u v c hsmall ha hu hv hsize hsum hdiff
      · exact marked_eight_ten hsmall h ha hao hac hsize hsum hdiff
    rcases hd with hunit|hmarked
    · subst d
      simp only [one_pow,one_mul] at hcop hsum hdiff
      have hcop' : u.Coprime v := (hcop.of_dvd_left (dvd_pow_self _ (by omega))).of_dvd_right (dvd_pow_self _ (by omega))
      by_cases h4 : n%4=0
      · have hpow : (a^(n/4))^2 = a^(n/2) := by rw [← pow_mul, show n/4*2=n/2 by omega]
        rw [←hpow] at hdiff
        have hk : Odd (n+1) := ⟨n/2,by omega⟩
        exact hdiff.elim (bs _ _ _ _ (by omega) hk hu hv hcop' (pow_pos ha _))
          (bs _ _ _ _ (by omega) hk hv hu hcop'.symm (pow_pos ha _))
      · have hpow : (2*c^((n+2)/4))^2 = 4*c^((n+2)/2) := by
          rw [mul_pow,← pow_mul, show (n+2)/4*2=(n+2)/2 by omega]; rfl
        exact dm (n+1) u v (c^((n+2)/4)) (by omega) hu hv hcop' (pow_pos hc _) (hsum.trans hpow.symm)
    · exact tail n a c d u v (by omega) he ha hao hac hc hu hv hmarked hsize hcop hsum hdiff
  · obtain ⟨a,ha,hAa⟩ := square_of_even_valuations hA hvalA
    obtain ⟨w,hw,hCw⟩ := square_of_even_valuations (by omega : 0<A+B) (fun p hp hd => (hvalC p hp hd).1)
    have haw : a < w := by by_contra! h; have := Nat.pow_le_pow_left h 2; omega
    have hac : A.Coprime (A+B) := Nat.coprime_self_add_right.mpr hab
    rw [hCw,hAa] at hac
    have hawc : a.Coprime w := (hac.of_dvd_left (dvd_pow_self _ (by decide))).of_dvd_right (dvd_pow_self _ (by decide))
    have hB' : w^2-a^2 = B := by omega
    apply denom n x y z g a w hn he hx hy hz hg ha haw hawc _ (hAa ▸ h₁) (hB'.symm ▸ h₂) (hCw ▸ h₃)
    intro p hp hd
    have hdC : p ∣ A+B := hCw ▸ hd.trans (dvd_pow_self _ (by decide : 2≠0))
    have hne : (A+B).factorization p ≠ 2 := by
      by_cases hp2 : p=2
      · simpa [hp2] using ht
      · exact (hvalC p hp hdC).2 (by have := hp.two_le; omega)
    rw [hCw,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at hne
    have := hp.factorization_pos_of_dvd hw.ne' hd
    omega

end OMA.R_oeis_a302174_R1_H2_R1
