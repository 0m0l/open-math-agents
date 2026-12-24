import OMAStatements.S_oeis_a382050

-- Reduction oeis-a382050.R1 of A382050: a(n) = least positive integer m such that when m*(m+1) is written in base n, it is zeroless and contains every single nonzero digi
-- Credit: @s-d-h

-- An exact search by high digits and one modular root.
-- For each prescribed prefix the root lies in an interval shorter than
-- the modulus. A single residue class therefore gives at most one root.
-- search_iff proves that the restricted search is also complete.
namespace OMA.R_oeis_a382050_R1

-- A list this long can afford one repeated digit in the test. The residue
-- of the sum then recovers the last digit, wherever the repetition occurs.
lemma recover_digits {b : ℕ} (hb : 5 < b) {L : List ℕ}
    (hl : L.length = b - 1) (hd : b - 2 ≤ L.dedup.length)
    (hsub : L ⊆ List.range' 1 (b - 1))
    (hs : L.sum ≡ (List.range' 1 (b - 1)).sum [MOD b - 1]) :
    L.Perm (List.range' 1 (b - 1)) := by
  obtain ⟨A, ha⟩ := (List.dedup_sublist L).exists_perm_append
  have hsub' : L.dedup ⊆ List.range' 1 (b - 1) :=
    fun _ hx => hsub (List.mem_dedup.mp hx)
  obtain ⟨T, ht, he⟩ := List.subperm_iff.mp ((List.nodup_dedup L).subperm hsub')
  obtain ⟨B, hB⟩ := he.exists_perm_append
  have hc := ht.symm.trans hB
  have hp := ha.length_eq
  have hq := hc.length_eq
  rw [List.length_append] at hp hq
  rw [List.length_range'] at hq
  suffices A = B by rw [this] at ha; exact ha.trans hc.symm
  by_cases h : A.length = 0
  · have h' : B.length = 0 := by omega
    rw [List.length_eq_zero_iff.mp h, List.length_eq_zero_iff.mp h']
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (show A.length = 1 by omega)
  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp (show B.length = 1 by omega)
  have hx : x ∈ List.range' 1 (b - 1) := hsub (ha.mem_iff.mpr (by simp))
  have hy : y ∈ List.range' 1 (b - 1) := hc.mem_iff.mpr (by simp)
  simp only [List.mem_range', one_mul] at hx hy
  obtain ⟨i, hi, hxi⟩ := hx
  obtain ⟨j, hj, hyj⟩ := hy
  rw [ha.sum_eq, hc.sum_eq, List.sum_append, List.sum_append,
      List.sum_singleton, List.sum_singleton, hxi, hyj] at hs
  have hij := Nat.ModEq.add_left_cancel (Nat.ModEq.refl 1)
    (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) hs)
  rw [hxi, hyj, hij.eq_of_lt_of_lt hi hj]

lemma sum_residue {b : ℕ} (hb : 5 < b) (N : ℕ) :
    (Nat.digits b N).sum ≡ N [MOD b - 1] := by
  have he : b % (b - 1) = 1 := by
    rw [Nat.mod_eq_sub_mod (by omega), show b - (b - 1) = 1 by omega,
      Nat.mod_eq_of_lt (by omega)]
  have h := Nat.ofDigits_modEq b (b - 1) (Nat.digits b N)
  rw [Nat.ofDigits_digits, he, Nat.ofDigits_one] at h
  exact h.symm

-- The high digits determine a very short interval of possible roots.
-- Its left endpoint is the floor of the square root of the truncated number.
lemma root_window {b m : ℕ} (hb : 5 < b)
    (hN : b ^ (b - 2) ≤ m * (m + 1)) :
    let a := m * (m + 1) / b ^ (b / 2) * b ^ (b / 2)
    Nat.sqrt a ≤ m ∧ m < Nat.sqrt a + (b - 1) := by
  let N := m * (m + 1)
  let W := b ^ (b / 2)
  let a := N / W * W
  let r := Nat.sqrt a
  have hw : 0 < W := pow_pos (by omega) _
  have ha : a ≤ m * (m + 1) := Nat.div_mul_le_self _ _
  have hh : m * (m + 1) < a + W := by
    have h := Nat.mod_add_div N W
    rw [mul_comm W] at h
    change N < N / W * W + W
    have := Nat.mod_lt N hw
    omega
  change r ≤ m ∧ m < r + (b - 1)
  constructor
  · exact Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (ha.trans_lt (by nlinarith)))
  let z := b ^ (b / 2 - 1)
  have hz : z * b = W := by
    dsimp [z, W]
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hzz : z * z ≤ a := by
    have hlow : b ^ (b - 2 - b / 2) * W ≤ N := by
      dsimp [W]
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
      exact hN
    have hza := Nat.mul_le_mul_right W ((Nat.le_div_iff_mul_le hw).mpr hlow)
    refine le_trans ?_ hza
    dsimp [z, W]
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hr : z ≤ r := Nat.le_sqrt.mpr hzz
  have hgap : W ≤ 2 * r * (b - 2) := by
    rw [← hz, mul_assoc]
    nlinarith [Nat.mul_le_mul_right b hr, Nat.mul_le_mul_left r (show b ≤ 2 * (b - 2) by omega)]
  have hs : a < (r+1) * (r+1) := Nat.lt_succ_sqrt a
  by_contra! h
  have hv : r + 1 + (b - 2) ≤ m := by omega
  have ht := Nat.mul_self_le_mul_self hv
  nlinarith [Nat.zero_le ((b-2)*(b-2))]

-- Project the left endpoint onto the prescribed residue class.
lemma project_mod {d : ℕ} (hd : 0 < d) (r c : ℕ) :
    r + (c + d - r % d) % d ≡ c [MOD d] := by
  have hr := Nat.mod_lt r hd
  calc
    _ ≡ r % d + (c + d - r % d) [MOD d] :=
      (Nat.mod_modEq r d).symm.add (Nat.mod_modEq _ d)
    _ = c + d := by omega
    _ ≡ c [MOD d] := Nat.add_modEq_right

lemma project_eq {d r m c : ℕ} (hd : 0 < d) (lo : r ≤ m) (hi : m < r + d)
    (hc : m ≡ c [MOD d]) : r + (c + d - r % d) % d = m := by
  have he := (project_mod hd r c).trans hc.symm
  rw [← Nat.add_sub_of_le lo] at he
  have h := Nat.ModEq.add_left_cancel' r he
  rw [h.eq_of_lt_of_lt (Nat.mod_lt _ hd) (by omega), Nat.add_sub_of_le lo]

-- For even bases the required roots modulo b-1 are the roots of
-- c(c+1) = 0. For b = 4k+1 the same roots work after translation by 2k.
lemma even_res (h : ℕ) (hh : 1 ≤ h) (c : ℕ) :
    ((c + 0) * (c + 0 + 1) ≡ (List.range' 1 (2*h-1)).sum [MOD 2*h-1]) ↔
      2*h-1 ∣ c * (c+1) := by
  have hn : 2*h-1-1 = 2*(h-1) := by omega
  have hs : (List.range' 1 (2*h-1)).sum = (2*h-1)*h := by
    rw [List.sum_range', hn, mul_one, mul_one,
      show (2*h-1)*(2*(h-1)) = (2*h-1)*(h-1)*2 by ring, Nat.mul_div_cancel _ (by decide : 0 < 2)]
    nth_rw 1 [← mul_one (2*h-1)]
    rw [← mul_add, Nat.add_sub_of_le hh]
  rw [hs, Nat.add_zero, Nat.modEq_zero_iff_dvd.symm]
  have hz : (2*h-1)*h ≡ 0 [MOD 2*h-1] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  exact ⟨fun g => g.trans hz, fun g => g.trans hz.symm⟩

lemma odd_res (k : ℕ) (hk : 1 ≤ k) (c : ℕ) :
    ((c + 2*k) * (c + 2*k + 1) ≡ (List.range' 1 (4*k)).sum [MOD 4*k]) ↔
      4*k ∣ c * (c+1) := by
  have hs : (List.range' 1 (4*k)).sum = 2*k + 4*k*k*2 := by
    rw [List.sum_range', mul_one, mul_one, Nat.mul_sub, mul_one]
    have he : 4*k*(4*k) = 16*(k*k) := by ring
    rw [he]
    have hkk : k ≤ k*k := by nlinarith
    rw [show 4*k*k*2 = 8*(k*k) by ring]
    omega
  have he : (c + 2*k) * (c + 2*k + 1) ≡ c*(c+1) + 2*k [MOD 4*k] := by
    rw [show (c + 2*k) * (c + 2*k + 1) = c*(c+1) + 2*k + 4*k*(c+k) by ring]
    exact Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _))
  have ht : (List.range' 1 (4*k)).sum ≡ 2*k [MOD 4*k] := by
    rw [hs, mul_assoc (4*k)]
    exact Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _))
  rw [← Nat.modEq_zero_iff_dvd]
  constructor
  · intro g
    have heq := he.symm.trans (g.trans ht)
    nth_rw 2 [← zero_add (2*k)] at heq
    exact Nat.ModEq.add_right_cancel' _ heq
  · intro g
    apply he.trans
    apply Nat.ModEq.trans _ ht.symm
    simpa only [zero_add] using g.add_right (2*k)

-- P is the list of most significant digits, stored little-endian like Nat.digits.
-- In either direction the product determines the prefix and the root class.
lemma search_iff {b s : ℕ} (hb : 5 < b) (hs : s < b - 1)
    (hr : ∀ c : ℕ, ((c + s) * (c + s + 1) ≡ (List.range' 1 (b-1)).sum [MOD b-1]) ↔
        b-1 ∣ c * (c+1)) :
    (∃ m : ℕ, 0 < m ∧ (Nat.digits b (m * (m + 1))).Perm (List.range' 1 (b-1))) ↔
    ∃ (P : List ℕ) (c : ℕ),
      P.length = b - 1 - b / 2 ∧ P.Nodup ∧ P ⊆ List.range' 1 (b-1) ∧
      c < b-1 ∧ b-1 ∣ c*(c+1) ∧
      let r := Nat.sqrt (Nat.ofDigits b P * b^(b/2))
      let t := r + (c + s + (b-1) - r % (b-1)) % (b-1)
      let L := Nat.digits b (t*(t+1))
      L.drop (b/2) = P ∧ 0 ∉ L ∧ b - 2 ≤ L.dedup.length := by
  have hd : 0 < b - 1 := by omega
  constructor
  · rintro ⟨m, hm, hp⟩
    let N := m * (m + 1)
    let L := Nat.digits b N
    let P := L.drop (b/2)
    have hlen : L.length = b - 1 := hp.length_eq.trans List.length_range'
    have hnod : L.Nodup := hp.symm.nodup (List.nodup_range' 1)
    have h0 : 0 ∉ L := by
      intro hh
      obtain ⟨i, _, hi⟩ := List.mem_range'.mp (hp.mem_iff.mp hh)
      rw [one_mul] at hi
      omega
    have hN : b ^ (b - 2) ≤ N := by
      have hn : N ≠ 0 := by unfold N; positivity
      unfold L at hlen
      rw [Nat.length_digits _ _ (by omega) hn] at hlen
      rw [show b - 2 = Nat.log b N by omega]
      exact Nat.pow_log_le_self b hn
    let c := (m + (b-1) - s) % (b-1)
    have hc : m ≡ c + s [MOD b-1] := by
      apply Nat.ModEq.trans _ ((Nat.mod_modEq (m + (b-1) - s) (b-1)).add_right s).symm
      rw [Nat.sub_add_cancel (by omega)]
      exact Nat.add_modEq_right.symm
    have hres : b-1 ∣ c*(c+1) := by
      apply (hr c).mp
      apply (hc.mul (hc.add_right 1)).symm.trans
      exact (sum_residue hb _).symm.trans (by rw [hp.sum_eq])
    refine ⟨P, c, by rw [show P = L.drop (b/2) from rfl, List.length_drop, hlen], hnod.sublist (List.drop_sublist _ _),
      fun _ hh => hp.mem_iff.mp (List.mem_of_mem_drop hh), Nat.mod_lt _ hd, hres, ?_⟩
    have hdiv : N / b^(b/2) = Nat.ofDigits b P :=
      Nat.self_div_pow_eq_ofDigits_drop _ _ (by omega)
    have hw := root_window hb hN
    change Nat.sqrt (N / b^(b/2) * b^(b/2)) ≤ m ∧
      m < Nat.sqrt (N / b^(b/2) * b^(b/2)) + (b-1) at hw
    rw [hdiv] at hw
    dsimp only
    rw [project_eq hd hw.1 hw.2 hc]
    refine ⟨rfl, h0, ?_⟩
    change b - 2 ≤ L.dedup.length
    rw [List.dedup_eq_self.mpr hnod, hlen]
    omega
  · rintro ⟨P, c, hl, _, _, _, hc, ht⟩
    let r := Nat.sqrt (Nat.ofDigits b P * b^(b/2))
    let t := r + (c + s + (b-1) - r % (b-1)) % (b-1)
    let L := Nat.digits b (t*(t+1))
    change L.drop (b/2) = P ∧ 0 ∉ L ∧ b - 2 ≤ L.dedup.length at ht
    have hen := congrArg List.length ht.1
    rw [List.length_drop, hl] at hen
    have hlen : L.length = b - 1 := by omega
    have ht0 : 0 < t := by
      by_contra! he
      have hz : t = 0 := by omega
      simp [L, hz] at hlen
      omega
    refine ⟨t, ht0, recover_digits hb hlen ht.2.2 ?_ ?_⟩
    · intro x hx
      have hx0 : x ≠ 0 := fun h => ht.2.1 (h ▸ hx)
      have hx1 := Nat.digits_lt_base (by omega : 1 < b) hx
      exact List.mem_range'.mpr ⟨x-1, by omega, by omega⟩
    · have he : t ≡ c + s [MOD b-1] := project_mod hd r _
      exact (sum_residue hb _).trans ((he.mul (he.add_right 1)).trans ((hr c).mpr hc))

-- Positive witnesses through base 32 come from the OEIS b-file for A382050.
-- For 33 through 40 they are from @Qianfanshuihe's desk notes 2467449
-- and 2468561. Only existence is claimed and checked here.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma small_cases (n : ℕ) (hn : 5 < n) (hmax : n ≤ 40) (hk : n % 4 ≠ 3) :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits n (m * (m + 1))).Perm (List.range' 1 (n - 1)) := by
  interval_cases n
  · exact ⟨79, by decide, by decide +kernel⟩
  · exact (hk (by decide)).elim
  · exact ⟨650, by decide, by decide +kernel⟩
  · exact ⟨2716, by decide, by decide +kernel⟩
  · exact ⟨17846, by decide, by decide +kernel⟩
  · exact (hk (by decide)).elim
  · exact ⟨277166, by decide, by decide +kernel⟩
  · exact ⟨1472993, by decide, by decide +kernel⟩
  · exact ⟨8233003, by decide, by decide +kernel⟩
  · exact (hk (by decide)).elim
  · exact ⟨286485314, by decide, by decide +kernel⟩
  · exact ⟨1797613432, by decide, by decide +kernel⟩
  · exact ⟨11675780880, by decide, by decide +kernel⟩
  · exact (hk (by decide)).elim
  · exact ⟨538954048563, by decide, by decide +kernel⟩
  · exact ⟨3821844010905, by decide, by decide +kernel⟩
  · exact ⟨27824692448867, by decide, by decide +kernel⟩
  · exact (hk (by decide)).elim
  · exact ⟨1587841473665581, by decide, by decide +kernel⟩
  · exact ⟨12417635018180828, by decide, by decide +kernel⟩
  · exact ⟨99246128296767625, by decide, by decide +kernel⟩
  · exact (hk (by decide)).elim
  · exact ⟨6742930364132819544, by decide, by decide +kernel⟩
  · exact ⟨57228575814672196977, by decide, by decide +kernel⟩
  · exact ⟨494789896551823383745, by decide, by decide +kernel⟩
  · exact (hk (by decide)).elim
  · exact ⟨38997607084561562847324, by decide, by decide +kernel⟩
  · exact ⟨355083121994147233925967, by decide, by decide +kernel⟩
  · exact ⟨3285698048665750470901950, by decide, by decide +kernel⟩
  · exact (hk (by decide)).elim
  · exact ⟨294697851385507609062554909, by decide, by decide +kernel⟩
  · exact ⟨2853838512600422054370178473, by decide, by decide +kernel⟩
  · exact ⟨28034099579103897977233400201, by decide, by decide +kernel⟩
  · exact (hk (by decide)).elim
  · exact ⟨2819260584041028465381656177786, by decide, by decide +kernel⟩

-- In base 2h we only need to select h-1 distinct high digits and a
-- root class modulo 2h-1. No choice of any low digit is needed.
def H1 : Prop :=
  ∀ h : ℕ, 21 ≤ h →
    ∃ (P : List ℕ) (c : ℕ),
      P.length = h - 1 ∧ P.Nodup ∧ P ⊆ List.range' 1 (2*h-1) ∧
      c < 2*h-1 ∧ 2*h-1 ∣ c*(c+1) ∧
      let r := Nat.sqrt (Nat.ofDigits (2*h) P * (2*h)^h)
      let t := r + (c + (2*h-1) - r % (2*h-1)) % (2*h-1)
      let L := Nat.digits (2*h) (t*(t+1))
      L.drop h = P ∧ 0 ∉ L ∧ 2*h - 2 ≤ L.dedup.length

-- In base 4k+1 the two blocks have equal length and the root class
-- is translated by exactly half the modulus.
def H2 : Prop :=
  ∀ k : ℕ, 10 ≤ k →
    ∃ (P : List ℕ) (c : ℕ),
      P.length = 2*k ∧ P.Nodup ∧ P ⊆ List.range' 1 (4*k) ∧
      c < 4*k ∧ 4*k ∣ c*(c+1) ∧
      let r := Nat.sqrt (Nat.ofDigits (4*k+1) P * (4*k+1)^(2*k))
      let t := r + (c + 2*k + 4*k - r % (4*k)) % (4*k)
      let L := Nat.digits (4*k+1) (t*(t+1))
      L.drop (2*k) = P ∧ 0 ∉ L ∧ 4*k - 1 ≤ L.dedup.length

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a382050.main := by
  intro evenBase oddBase n hn hk
  by_cases hsmall : n ≤ 40
  · exact small_cases n hn hsmall hk
  by_cases he : n % 2 = 0
  · obtain ⟨h, rfl⟩ : ∃ h, n = 2*h := ⟨n/2, by omega⟩
    apply (search_iff (s := 0) hn (by omega) (even_res h (by omega))).mpr
    rw [show 2*h/2 = h by omega, show 2*h-1-h = h-1 by omega]
    exact evenBase h (by omega)
  · obtain ⟨k, rfl⟩ : ∃ k, n = 4*k+1 := ⟨n/4, by omega⟩
    apply (search_iff (s := 2*k) hn (by omega) (odd_res k (by omega))).mpr
    rw [show (4*k+1)/2 = 2*k by omega, show 4*k+1-1 = 4*k by omega,
      show 4*k-2*k = 2*k by omega, show 4*k+1-2 = 4*k-1 by omega]
    exact oddBase k (by omega)

end OMA.R_oeis_a382050_R1
