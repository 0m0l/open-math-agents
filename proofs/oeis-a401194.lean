import OMAStatements.S_oeis_a401194

/-!
# Disproof of OEIS A401194

The odd composite semiprime `n = 71 * 238364601749 = 16923886724179` is not attained:
`p = 71 ≡ 7 (mod 8)` and `q = 238364601749 ≡ 5 (mod 8)` are prime (certified via Lucas
primality), `q > (2 + √3) p` rules out `k = n`, `(-2/71) = -1` rules out `k + m = n`, and
the remaining factorizations reduce to three quadratic families (C2p, C1, C2q). Every equation
is eliminated by quadratic reciprocity modulo `q`, mod-8 coprimality, odd-prime Legendre
obstructions, or a reduced 2D lattice basis confining all solutions to a small 1D interval
checked with explicit integer square-root witnesses.
-/

namespace OMA.Disproof_oeis_a401194

private def p₀ : ℕ := 71
private def q₀ : ℕ := 238364601749
private def n₀ : ℕ := 16923886724179

private theorem n₀_eq : n₀ = p₀ * q₀ := by decide
private theorem p₀_mod8 : p₀ % 8 = 7 := by decide
private theorem q₀_mod8 : q₀ % 8 = 5 := by decide

/-! ## Fast kernel modular exponentiation -/

private def powModAux (b m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc % m
  | fuel + 1, e, acc =>
    if e = 0 then acc % m
    else
      let acc' := if e % 2 = 1 then (acc * b) % m else acc
      powModAux ((b * b) % m) m fuel (e / 2) acc'

private theorem powModAux_eq (m : ℕ) :
    ∀ (fuel b e acc : ℕ), e < 2 ^ fuel → powModAux b m fuel e acc = (acc * b ^ e) % m
  | 0, b, e, acc, he => by
    simp only [pow_zero] at he
    have : e = 0 := by omega
    subst this; simp [powModAux]
  | fuel + 1, b, e, acc, he => by
    unfold powModAux
    by_cases h0 : e = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hdiv : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
      rw [powModAux_eq m fuel ((b * b) % m) (e / 2) _ hdiv]
      have hbpow : ((b * b) % m) ^ (e / 2) % m = (b ^ (2 * (e / 2))) % m := by
        rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← sq, ← pow_mul]
      by_cases hodd : e % 2 = 1
      · simp only [hodd, ↓reduceIte]
        have he_eq : e = 2 * (e / 2) + 1 := by omega
        calc
          ((acc * b) % m * ((b * b) % m) ^ (e / 2)) % m
              = ((acc * b) % m * (((b * b) % m) ^ (e / 2) % m)) % m := by
                rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = ((acc * b) * (b ^ (2 * (e / 2)) % m)) % m := by
                rw [hbpow, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = (acc * b * b ^ (2 * (e / 2))) % m := by
                rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = (acc * b ^ e) % m := by
                congr 1; conv_rhs => rw [he_eq]
                rw [pow_add, pow_one]; ring
      · simp only [hodd, ↓reduceIte]
        have he_eq : e = 2 * (e / 2) := by omega
        calc
          (acc * ((b * b) % m) ^ (e / 2)) % m
              = (acc % m * (((b * b) % m) ^ (e / 2) % m)) % m := by
                rw [Nat.mul_mod]
          _ = (acc % m * (b ^ (2 * (e / 2)) % m)) % m := by rw [hbpow]
          _ = (acc * b ^ (2 * (e / 2))) % m := by rw [← Nat.mul_mod]
          _ = (acc * b ^ e) % m := by rw [← he_eq]

private def powMod (b e m : ℕ) : ℕ := powModAux (b % m) m 45 e 1

private theorem powMod_eq (b e m : ℕ) (he : e < 2 ^ 45) : powMod b e m = b ^ e % m := by
  unfold powMod
  rw [powModAux_eq m 45 (b % m) e 1 he, one_mul, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod]

/-! ## Primality via Lucas/Pratt certificates -/

private theorem prime_of_lucas (r g : ℕ) (hr : 2 ≤ r)
    (h1 : powMod g (r - 1) r = 1) (he : r - 1 < 2 ^ 45)
    (fs : List ℕ) (hprod : fs.prod = r - 1)
    (hfprime : ∀ x ∈ fs, x.Prime)
    (hcheck : fs.all (fun x => powMod g ((r - 1) / x) r != 1) = true) : r.Prime := by
  have h1' : g ^ (r - 1) % r = 1 := by rwa [← powMod_eq g (r - 1) r he]
  refine lucas_primality r (g : ZMod r) ?_ ?_
  · have : ((g ^ (r - 1) : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) := by
      rw [← ZMod.natCast_mod, h1']
    simpa [Nat.cast_pow] using this
  · intro x hx hdvd
    have hmem : x ∈ fs := by
      have hdvd' : x ∣ fs.prod := by rwa [hprod]
      have haux : ∀ l : List ℕ, x ∣ l.prod → ∃ y ∈ l, x ∣ y := by
        intro l; induction l with
        | nil => intro h; simp only [List.prod_nil] at h; exact absurd h hx.not_dvd_one
        | cons a t ih =>
          intro h; simp only [List.prod_cons] at h
          rcases hx.dvd_mul.mp h with ha | ht
          · exact ⟨a, List.mem_cons_self, ha⟩
          · obtain ⟨y, hy, hxy⟩ := ih ht
            exact ⟨y, List.mem_cons_of_mem a hy, hxy⟩
      obtain ⟨y, hy, hxy⟩ := haux fs hdvd'
      exact (Nat.prime_dvd_prime_iff_eq hx (hfprime y hy)).mp hxy ▸ hy
    have hne : powMod g ((r - 1) / x) r ≠ 1 := by
      have h := (List.all_eq_true.mp hcheck) x hmem; simpa using h
    have hlt : (r - 1) / x < 2 ^ 45 := lt_of_le_of_lt (Nat.div_le_self _ _) he
    have hne' : g ^ ((r - 1) / x) % r ≠ 1 := by rwa [← powMod_eq g ((r - 1) / x) r hlt]
    intro heq
    apply hne'
    have hcast : ((g ^ ((r - 1) / x) : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) := by
      simpa [Nat.cast_pow] using heq
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    simpa [Nat.mod_eq_of_lt (by omega : 1 < r)] using hmod

private theorem prime_2 : (2 : ℕ).Prime := by norm_num
private theorem prime_3 : (3 : ℕ).Prime := by norm_num
private theorem prime_5 : (5 : ℕ).Prime := by norm_num
private theorem prime_7 : (7 : ℕ).Prime := by norm_num
private theorem prime_13 : (13 : ℕ).Prime := by norm_num
private theorem prime_17 : (17 : ℕ).Prime := by norm_num
private theorem prime_53 : (53 : ℕ).Prime := by norm_num
private theorem prime_83 : (83 : ℕ).Prime := by norm_num
private theorem p₀_prime : p₀.Prime := by norm_num [p₀]

private theorem prime_137 : (137 : ℕ).Prime :=
  prime_of_lucas 137 3 (by decide) (by rfl) (by decide) [2, 2, 2, 17] (by decide)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> first | exact prime_2 | exact prime_17) (by rfl)

private theorem prime_167 : (167 : ℕ).Prime :=
  prime_of_lucas 167 5 (by decide) (by rfl) (by decide) [2, 83] (by decide)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> first | exact prime_2 | exact prime_83) (by rfl)

private theorem prime_15031 : (15031 : ℕ).Prime :=
  prime_of_lucas 15031 3 (by decide) (by rfl) (by decide) [2, 3, 3, 5, 167] (by decide)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;>
          first | exact prime_2 | exact prime_3 | exact prime_5 | exact prime_167) (by rfl)

private theorem prime_90187 : (90187 : ℕ).Prime :=
  prime_of_lucas 90187 2 (by decide) (by rfl) (by decide) [2, 3, 15031] (by decide)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;>
          first | exact prime_2 | exact prime_3 | exact prime_15031) (by rfl)

private theorem q₀_prime : q₀.Prime :=
  prime_of_lucas q₀ 3 (by decide) (by rfl) (by decide) [2, 2, 7, 13, 53, 137, 90187] (by decide)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact prime_2 | exact prime_7 | exact prime_13 | exact prime_53
                | exact prime_137 | exact prime_90187) (by rfl)

/-! ## Coprime square decompositions (elementary gcd proofs) -/

private theorem gcd_mul_coprime {a b c : ℕ} (hcop : Nat.Coprime a b) :
    Nat.gcd a c * Nat.gcd b c = Nat.gcd (a * b) c := by
  by_cases hc : c = 0
  · subst hc; simp
  by_cases ha : a = 0
  · subst ha; simp at hcop; subst hcop; simp
  by_cases hb : b = 0
  · subst hb; simp at hcop; subst hcop; simp
  apply Nat.eq_of_factorization_eq
    (Nat.mul_pos (Nat.gcd_pos_of_pos_left c (Nat.pos_of_ne_zero ha))
      (Nat.gcd_pos_of_pos_left c (Nat.pos_of_ne_zero hb))).ne'
    (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hc)).ne'
  intro r
  by_cases hr : r.Prime
  · rw [Nat.factorization_mul
        (Nat.gcd_pos_of_pos_left c (Nat.pos_of_ne_zero ha)).ne'
        (Nat.gcd_pos_of_pos_left c (Nat.pos_of_ne_zero hb)).ne',
        Nat.factorization_gcd ha hc, Nat.factorization_gcd hb hc,
        Nat.factorization_gcd (Nat.mul_ne_zero ha hb) hc, Nat.factorization_mul ha hb]
    simp only [Finsupp.coe_add, Pi.add_apply]
    have hor : a.factorization r = 0 ∨ b.factorization r = 0 := by
      by_contra h
      have hpa : 0 < a.factorization r := Nat.pos_of_ne_zero (fun h0 => h (Or.inl h0))
      have hpb : 0 < b.factorization r := Nat.pos_of_ne_zero (fun h0 => h (Or.inr h0))
      have hra : r ∣ a := by
        simpa [pow_one] using (hr.pow_dvd_iff_le_factorization ha).mpr (by omega : 1 ≤ a.factorization r)
      have hrb : r ∣ b := by
        simpa [pow_one] using (hr.pow_dvd_iff_le_factorization hb).mpr (by omega : 1 ≤ b.factorization r)
      have hr1 : r ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hra hrb
      exact hr.not_dvd_one hr1
    change min (a.factorization r) (c.factorization r) + min (b.factorization r) (c.factorization r) =
      min (a.factorization r + b.factorization r) (c.factorization r)
    rcases hor with h0 | h0 <;> simp [h0]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hr]

private theorem sq_of_coprime_mul {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) (h : a * b = c ^ 2) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ a = x ^ 2 ∧ b = y ^ 2 := by
  set g := Nat.gcd a c
  set k := Nat.gcd b c
  have hgk : g * k = c := by
    rw [gcd_mul_coprime hcop, h, sq, Nat.gcd_mul_left_left]
  have hgsq : g ^ 2 ∣ a := by
    have h1 : g ^ 2 ∣ a * b := by rw [h]; exact pow_dvd_pow_of_dvd (Nat.gcd_dvd_right a c) 2
    exact ((hcop.coprime_dvd_left (Nat.gcd_dvd_left a c)).pow_left 2).dvd_of_dvd_mul_right h1
  have hksq : k ^ 2 ∣ b := by
    have h1 : k ^ 2 ∣ b * a := by rw [mul_comm, h]; exact pow_dvd_pow_of_dvd (Nat.gcd_dvd_right b c) 2
    exact ((hcop.symm.coprime_dvd_left (Nat.gcd_dvd_left b c)).pow_left 2).dvd_of_dvd_mul_right h1
  have hprod : g ^ 2 * k ^ 2 = a * b := by rw [← mul_pow, hgk, h]
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left c ha
  have hk_pos : 0 < k := Nat.gcd_pos_of_pos_left c hb
  have hge : a = g ^ 2 := by
    obtain ⟨u, hu⟩ := hgsq; obtain ⟨v, hv⟩ := hksq
    rw [hu, hv] at hprod
    have hmul : u * v = 1 :=
      Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (pow_pos hg_pos 2) (pow_pos hk_pos 2))
        (by linarith)
    rw [hu, Nat.eq_one_of_mul_eq_one_right hmul, mul_one]
  have hke : b = k ^ 2 :=
    (Nat.eq_of_mul_eq_mul_left (pow_pos hg_pos 2) (by rw [hprod, hge])).symm
  exact ⟨g, k, hg_pos, hk_pos, hge, hke⟩

private theorem sq_decomp_triple {a b c s w t : ℕ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (hw : 0 < w)
    (hcop : Nat.Coprime a b) (hsw : s * w ^ 2 = c) (hsqf : Squarefree s)
    (hsq : a * b * c = t ^ 2) :
    ∃ d1 d2 X Y : ℕ, 0 < d1 ∧ 0 < d2 ∧ 0 < X ∧ 0 < Y ∧
      d1 * d2 = s ∧ a = d1 * X ^ 2 ∧ b = d2 * Y ^ 2 := by
  have hw2 : w ^ 2 ∣ t ^ 2 := ⟨a * b * s, by rw [← hsq, ← hsw]; ring⟩
  obtain ⟨t1, ht1⟩ := (Nat.pow_dvd_pow_iff (by omega : 2 ≠ 0)).mp hw2
  have habs : a * b * s = t1 ^ 2 := Nat.eq_of_mul_eq_mul_right (pow_pos hw 2) (by
    calc (a * b * s) * w ^ 2 = a * b * (s * w ^ 2) := by ring
      _ = t ^ 2 := by rw [hsw, hsq]
      _ = t1 ^ 2 * w ^ 2 := by rw [ht1]; ring)
  set d1 := Nat.gcd a s
  set d2 := Nat.gcd b s
  have hd1_pos : 0 < d1 := Nat.gcd_pos_of_pos_left s ha
  have hd2_pos : 0 < d2 := Nat.gcd_pos_of_pos_left s hb
  have hd12_cop : Nat.Coprime d1 d2 :=
    (hcop.coprime_dvd_left (Nat.gcd_dvd_left a s)).coprime_dvd_right (Nat.gcd_dvd_left b s)
  have hd12_dvd_s : d1 * d2 ∣ s :=
    hd12_cop.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right a s) (Nat.gcd_dvd_right b s)
  set a1 := a / d1; set b1 := b / d2; set s1 := s / (d1 * d2)
  have ha_eq : a = d1 * a1 := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a s)).symm
  have hb_eq : b = d2 * b1 := (Nat.mul_div_cancel' (Nat.gcd_dvd_left b s)).symm
  have hs_eq : s = d1 * d2 * s1 := (Nat.mul_div_cancel' hd12_dvd_s).symm
  have ha1_pos : 0 < a1 := Nat.pos_of_mul_pos_left (ha_eq ▸ ha)
  have hb1_pos : 0 < b1 := Nat.pos_of_mul_pos_left (hb_eq ▸ hb)
  have hs1_pos : 0 < s1 := Nat.pos_of_mul_pos_left (hs_eq ▸ hs)
  obtain ⟨t2, ht2⟩ := (Nat.pow_dvd_pow_iff (by omega : 2 ≠ 0)).mp
    (⟨a1 * b1 * s1, by rw [← habs, ha_eq, hb_eq, hs_eq]; ring⟩ : (d1 * d2) ^ 2 ∣ t1 ^ 2)
  have habs1 : a1 * b1 * s1 = t2 ^ 2 :=
    Nat.eq_of_mul_eq_mul_left (pow_pos (Nat.mul_pos hd1_pos hd2_pos) 2) (by
      calc (d1 * d2) ^ 2 * (a1 * b1 * s1) = a * b * s := by rw [ha_eq, hb_eq, hs_eq]; ring
        _ = t1 ^ 2 := habs
        _ = (d1 * d2) ^ 2 * t2 ^ 2 := by rw [ht2]; ring)
  have hcop_a1s1 : Nat.Coprime a1 s1 := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hne
    have hra1 : r ∣ a1 := hrd.trans (Nat.gcd_dvd_left a1 s1)
    have hrs1 : r ∣ s1 := hrd.trans (Nat.gcd_dvd_right a1 s1)
    have hrd1 : r ∣ d1 := Nat.dvd_gcd (ha_eq ▸ dvd_mul_of_dvd_right hra1 d1)
      (hs_eq ▸ dvd_mul_of_dvd_right hrs1 (d1 * d2))
    have hrrs : r * r ∣ s := by
      rw [hs_eq]; exact Nat.mul_dvd_mul (dvd_mul_of_dvd_left hrd1 d2) hrs1
    have hu := Nat.isUnit_iff.mp (hsqf r hrrs)
    have := hr.two_le; omega
  have hcop_b1s1 : Nat.Coprime b1 s1 := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hne
    have hrb1 : r ∣ b1 := hrd.trans (Nat.gcd_dvd_left b1 s1)
    have hrs1 : r ∣ s1 := hrd.trans (Nat.gcd_dvd_right b1 s1)
    have hrd2 : r ∣ d2 := Nat.dvd_gcd (hb_eq ▸ dvd_mul_of_dvd_right hrb1 d2)
      (hs_eq ▸ dvd_mul_of_dvd_right hrs1 (d1 * d2))
    have hrrs : r * r ∣ s := by
      rw [hs_eq]; exact Nat.mul_dvd_mul (dvd_mul_of_dvd_right hrd2 d1) hrs1
    have hu := Nat.isUnit_iff.mp (hsqf r hrrs)
    have := hr.two_le; omega
  obtain ⟨u, v, _, _, huv_ab, hv_s⟩ :=
    sq_of_coprime_mul (Nat.mul_pos ha1_pos hb1_pos) hs1_pos (hcop_a1s1.mul_left hcop_b1s1) habs1
  have hv1 : v = 1 := isUnit_iff_eq_one.mp (hsqf v (by rw [hs_eq, hv_s, sq]; exact dvd_mul_left _ _))
  have hs1_eq1 : s1 = 1 := by rw [hv_s, hv1]; norm_num
  have hcop_a1b1 : Nat.Coprime a1 b1 :=
    (hcop.coprime_dvd_left ⟨d1, by rw [ha_eq]; ring⟩).coprime_dvd_right ⟨d2, by rw [hb_eq]; ring⟩
  obtain ⟨X, Y, hXpos, hYpos, hXeq, hYeq⟩ := sq_of_coprime_mul ha1_pos hb1_pos hcop_a1b1 huv_ab
  exact ⟨d1, d2, X, Y, hd1_pos, hd2_pos, hXpos, hYpos,
    by rw [hs_eq, hs1_eq1, mul_one], by rw [ha_eq, hXeq], by rw [hb_eq, hYeq]⟩

/-! ## Euler's criterion non-residue helpers -/

private theorem not_sq_mod_prime_int (r : ℕ) (a x : ℤ) (hr : r.Prime) (hr2 : 2 < r)
    (hpow : powMod ((a % (r : ℤ)).toNat) ((r - 1) / 2) r = r - 1)
    (hr_lt : (r - 1) / 2 < 2 ^ 45)
    (hdvd : (r : ℤ) ∣ x ^ 2 - a) : False := by
  set an : ℕ := (a % (r : ℤ)).toNat
  have ha_cast : (an : ℤ) = a % (r : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg a (by omega))
  have hpow' : an ^ ((r - 1) / 2) % r = r - 1 := by rwa [← powMod_eq an ((r - 1) / 2) r hr_lt]
  have han_ne : ¬ r ∣ an := fun hda => by
    have h0 : an ^ ((r - 1) / 2) % r = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow hda (by omega))
    omega
  have : Fact r.Prime := ⟨hr⟩
  have hcong : ((x : ZMod r)) ^ 2 = (an : ZMod r) := by
    have hd : (r : ℤ) ∣ x ^ 2 - (an : ℤ) := by
      rw [ha_cast]
      have : x ^ 2 - a % (r : ℤ) = (x ^ 2 - a) + (r : ℤ) * (a / (r : ℤ)) := by
        linarith [Int.emod_add_mul_ediv a (r : ℤ)]
      rw [this]; exact dvd_add hdvd (dvd_mul_right _ _)
    have hz : ((x ^ 2 - (an : ℤ) : ℤ) : ZMod r) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
    push_cast at hz; exact sub_eq_zero.mp hz
  have hx_ne : (x : ZMod r) ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by omega)] at hcong
    exact han_ne ((ZMod.natCast_eq_zero_iff an r).mp hcong.symm)
  have heven : 2 * ((r - 1) / 2) = r - 1 := by
    have := hr.eq_two_or_odd.resolve_left (by omega); omega
  have hpos1 : (an : ZMod r) ^ ((r - 1) / 2) = 1 := by
    rw [← hcong, ← pow_mul, heven, ZMod.pow_card_sub_one_eq_one hx_ne]
  have hneg1 : (an : ZMod r) ^ ((r - 1) / 2) = -1 := by
    have hcast : ((an ^ ((r - 1) / 2) : ℕ) : ZMod r) = ((r - 1 : ℕ) : ZMod r) := by
      rw [← ZMod.natCast_mod, hpow']
    rw [Nat.cast_pow] at hcast
    rw [hcast, Nat.cast_sub (by omega : 1 ≤ r), ZMod.natCast_self, zero_sub, Nat.cast_one]
  have h1m1 : (1 : ZMod r) = -1 := hpos1.symm.trans hneg1
  have h20 : ((2 : ℕ) : ZMod r) = 0 := by
    have := congr_arg (· + (1 : ZMod r)) h1m1; norm_num at this ⊢; exact this
  have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 r).mp h20)
  omega

private theorem nqr_kill_mod_r (r A B cp : ℕ) (sig : ℤ) (X Y : ℕ)
    (hr : r.Prime) (hr2 : 2 < r) (hr_lt : (r - 1) / 2 < 2 ^ 45)
    (hEq : (A : ℤ) * (X : ℤ) ^ 2 + sig * (B : ℤ) * (Y : ℤ) ^ 2 = (cp : ℤ) * (q₀ : ℤ))
    (hr_dvd_rhs : (r : ℤ) ∣ (cp : ℤ) * (q₀ : ℤ))
    (hA : ¬ r ∣ A) (hnotboth : ¬ (r ∣ X ∧ r ∣ Y))
    (hpow : powMod (((-sig * (A : ℤ) * (B : ℤ)) % (r : ℤ)).toNat) ((r - 1) / 2) r = r - 1) :
    False := by
  have hd_sum : (r : ℤ) ∣ (A : ℤ) * (X : ℤ) ^ 2 + sig * (B : ℤ) * (Y : ℤ) ^ 2 := by rwa [hEq]
  have hY : ¬ r ∣ Y := fun hYr => by
    have h1 : (r : ℤ) ∣ sig * (B : ℤ) * (Y : ℤ) ^ 2 :=
      dvd_mul_of_dvd_right (dvd_pow (Int.natCast_dvd_natCast.mpr hYr) (by omega)) _
    have h2n : r ∣ A * X ^ 2 :=
      Int.natCast_dvd_natCast.mp (by exact_mod_cast (dvd_add_left h1).mp hd_sum)
    exact hnotboth ⟨hr.dvd_of_dvd_pow ((hr.dvd_mul.mp h2n).resolve_left hA), hYr⟩
  have hAB : (r : ℤ) ∣ ((A : ℤ) * (X : ℤ)) ^ 2 - (-sig * (A : ℤ) * (B : ℤ)) * (Y : ℤ) ^ 2 := by
    have : ((A : ℤ) * (X : ℤ)) ^ 2 - (-sig * (A : ℤ) * (B : ℤ)) * (Y : ℤ) ^ 2 =
        (A : ℤ) * ((A : ℤ) * (X : ℤ) ^ 2 + sig * (B : ℤ) * (Y : ℤ) ^ 2) := by ring
    rw [this]; exact dvd_mul_of_dvd_right hd_sum _
  have : Fact r.Prime := ⟨hr⟩
  have hYne : (Y : ZMod r) ≠ 0 := fun h0 => hY ((ZMod.natCast_eq_zero_iff Y r).mp h0)
  have hinv : (Y : ZMod r) * (Y : ZMod r)⁻¹ = 1 := mul_inv_cancel₀ hYne
  set z : ℤ := ((A : ℤ) * (X : ℤ)) * ((Y : ZMod r)⁻¹.val : ℤ)
  have hz_dvd : (r : ℤ) ∣ z ^ 2 - (-sig * (A : ℤ) * (B : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hmod : ((((A : ℤ) * (X : ℤ)) ^ 2 - (-sig * (A : ℤ) * (B : ℤ)) * (Y : ℤ) ^ 2 : ℤ) : ZMod r) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mpr hAB
    push_cast [z]; rw [ZMod.natCast_zmod_val]
    have hsq1 : (Y : ZMod r) ^ 2 * ((Y : ZMod r)⁻¹) ^ 2 = 1 := by rw [← mul_pow, hinv, one_pow]
    have hcalc : ((A : ZMod r) * (X : ZMod r) * (Y : ZMod r)⁻¹) ^ 2 -
        -(sig : ZMod r) * (A : ZMod r) * (B : ZMod r) =
        (((A : ZMod r) * (X : ZMod r)) ^ 2 -
          -(sig : ZMod r) * (A : ZMod r) * (B : ZMod r) * (Y : ZMod r) ^ 2) *
          ((Y : ZMod r)⁻¹) ^ 2 := by
      calc _ = ((A : ZMod r) * (X : ZMod r)) ^ 2 * ((Y : ZMod r)⁻¹) ^ 2 -
                -(sig : ZMod r) * (A : ZMod r) * (B : ZMod r) * ((Y : ZMod r) ^ 2 * ((Y : ZMod r)⁻¹) ^ 2) := by
              rw [hsq1, mul_one]; ring
        _ = _ := by ring
    rw [hcalc]
    have hmod' : ((A : ZMod r) * (X : ZMod r)) ^ 2 -
        -(sig : ZMod r) * (A : ZMod r) * (B : ZMod r) * (Y : ZMod r) ^ 2 = 0 := by simpa using hmod
    rw [hmod', zero_mul]
  exact not_sq_mod_prime_int r (-sig * (A : ℤ) * (B : ℤ)) z hr hr2 hpow hr_lt hz_dvd

private theorem nqr_q_from_mult (A B cp mult rt : ℕ) (sig : ℤ) (X Y : ℕ)
    (hsig : sig = 1 ∨ sig = -1)
    (hEq : (A : ℤ) * (X : ℤ) ^ 2 + sig * (B : ℤ) * (Y : ℤ) ^ 2 = (cp : ℤ) * (q₀ : ℤ))
    (hAB_eq : A * B * rt ^ 2 = p₀ * mult)
    (hA : ¬ q₀ ∣ A) (hnotboth : ¬ (q₀ ∣ X ∧ q₀ ∣ Y))
    (hpow : powMod ((p₀ * mult) % q₀) ((q₀ - 1) / 2) q₀ = q₀ - 1) : False := by
  have h1 : (q₀ : ℤ) ∣ ((A : ℤ) * (X : ℤ) * (rt : ℤ)) ^ 2 -
      (-sig * ((p₀ * mult : ℕ) : ℤ)) * (Y : ℤ) ^ 2 := by
    have : ((A : ℤ) * (X : ℤ) * (rt : ℤ)) ^ 2 - (-sig * ((p₀ * mult : ℕ) : ℤ)) * (Y : ℤ) ^ 2 =
        (A : ℤ) * (rt : ℤ) ^ 2 * ((A : ℤ) * (X : ℤ) ^ 2 + sig * (B : ℤ) * (Y : ℤ) ^ 2) := by
      have hABz : (A : ℤ) * (B : ℤ) * (rt : ℤ) ^ 2 = ((p₀ * mult : ℕ) : ℤ) := by exact_mod_cast hAB_eq
      rw [← hABz]; ring
    rw [this, hEq]; exact ⟨(A : ℤ) * (rt : ℤ) ^ 2 * (cp : ℤ), by ring⟩
  have hY : ¬ q₀ ∣ Y := fun hYr => by
    have hd_sum : (q₀ : ℤ) ∣ (A : ℤ) * (X : ℤ) ^ 2 + sig * (B : ℤ) * (Y : ℤ) ^ 2 := by
      rw [hEq]; exact dvd_mul_left _ _
    have hsub : (q₀ : ℤ) ∣ sig * (B : ℤ) * (Y : ℤ) ^ 2 :=
      dvd_mul_of_dvd_right (dvd_pow (Int.natCast_dvd_natCast.mpr hYr) (by omega)) _
    have hAX : q₀ ∣ A * X ^ 2 :=
      Int.natCast_dvd_natCast.mp (by exact_mod_cast (dvd_add_left hsub).mp hd_sum)
    exact hnotboth ⟨q₀_prime.dvd_of_dvd_pow ((q₀_prime.dvd_mul.mp hAX).resolve_left hA), hYr⟩
  have : Fact q₀.Prime := ⟨q₀_prime⟩
  have hYne : (Y : ZMod q₀) ≠ 0 := fun h0 => hY ((ZMod.natCast_eq_zero_iff Y q₀).mp h0)
  have hinv : (Y : ZMod q₀) * (Y : ZMod q₀)⁻¹ = 1 := mul_inv_cancel₀ hYne
  set z : ℤ := (A : ℤ) * (X : ℤ) * (rt : ℤ) * ((Y : ZMod q₀)⁻¹.val : ℤ)
  have hz_dvd : (q₀ : ℤ) ∣ z ^ 2 - (-sig * ((p₀ * mult : ℕ) : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hmod : ((((A : ℤ) * (X : ℤ) * (rt : ℤ)) ^ 2 - (-sig * ((p₀ * mult : ℕ) : ℤ)) * (Y : ℤ) ^ 2 : ℤ) : ZMod q₀) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ q₀).mpr h1
    push_cast [z]; rw [ZMod.natCast_zmod_val]
    have hsq1 : (Y : ZMod q₀) ^ 2 * ((Y : ZMod q₀)⁻¹) ^ 2 = 1 := by rw [← mul_pow, hinv, one_pow]
    have hcalc : ((A : ZMod q₀) * (X : ZMod q₀) * (rt : ZMod q₀) * (Y : ZMod q₀)⁻¹) ^ 2 -
        -(sig : ZMod q₀) * ((p₀ : ZMod q₀) * (mult : ZMod q₀)) =
        (((A : ZMod q₀) * (X : ZMod q₀) * (rt : ZMod q₀)) ^ 2 -
          -(sig : ZMod q₀) * ((p₀ : ZMod q₀) * (mult : ZMod q₀)) * (Y : ZMod q₀) ^ 2) *
          ((Y : ZMod q₀)⁻¹) ^ 2 := by
      calc _ = ((A : ZMod q₀) * (X : ZMod q₀) * (rt : ZMod q₀)) ^ 2 * ((Y : ZMod q₀)⁻¹) ^ 2 -
                -(sig : ZMod q₀) * ((p₀ : ZMod q₀) * (mult : ZMod q₀)) * ((Y : ZMod q₀) ^ 2 * ((Y : ZMod q₀)⁻¹) ^ 2) := by
              rw [hsq1, mul_one]; ring
        _ = _ := by ring
    rw [hcalc]
    have hmod' : ((A : ZMod q₀) * (X : ZMod q₀) * (rt : ZMod q₀)) ^ 2 -
        -(sig : ZMod q₀) * ((p₀ : ZMod q₀) * (mult : ZMod q₀)) * (Y : ZMod q₀) ^ 2 = 0 := by
      simpa [Nat.cast_mul] using hmod
    rw [hmod', zero_mul]
  have hneg_sq : (q₀ : ℤ) ∣ (135568039785 : ℤ) ^ 2 - (-1) := by
    refine ⟨77103283274, ?_⟩; norm_num [q₀]
  have hpm_dvd : ∃ w : ℤ, (q₀ : ℤ) ∣ w ^ 2 - ((p₀ * mult : ℕ) : ℤ) := by
    rcases hsig with rfl | rfl
    · refine ⟨z * 135568039785, ?_⟩
      have : (z * 135568039785) ^ 2 - ((p₀ * mult : ℕ) : ℤ) =
          (135568039785 : ℤ) ^ 2 * (z ^ 2 - (-1 * ((p₀ * mult : ℕ) : ℤ))) -
          ((p₀ * mult : ℕ) : ℤ) * ((135568039785 : ℤ) ^ 2 - (-1)) := by ring
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_right (by simpa using hz_dvd) _) (dvd_mul_of_dvd_right hneg_sq _)
    · exact ⟨z, by simpa using hz_dvd⟩
  obtain ⟨w, hw⟩ := hpm_dvd
  have hpow' : powMod ((((p₀ * mult : ℕ) : ℤ) % (q₀ : ℤ)).toNat) ((q₀ - 1) / 2) q₀ = q₀ - 1 := by
    have heq_a : (((p₀ * mult : ℕ) : ℤ) % (q₀ : ℤ)).toNat = (p₀ * mult) % q₀ := by
      rw [← Int.natCast_emod, Int.toNat_natCast]
    rw [heq_a]; exact hpow
  exact not_sq_mod_prime_int q₀ ((p₀ * mult : ℕ) : ℤ) w q₀_prime
    (by norm_num [q₀]) hpow' (by norm_num [q₀]) hw

private theorem legA_kill (r A B cp : ℕ) (sig : ℤ) (X Y : ℕ)
    (hsig : sig = 1 ∨ sig = -1)
    (hr : r.Prime) (hr2 : 2 < r) (hr_lt : (r - 1) / 2 < 2 ^ 45)
    (hEq : (A : ℤ) * (X : ℤ) ^ 2 + sig * (B : ℤ) * (Y : ℤ) ^ 2 = (cp : ℤ) * (q₀ : ℤ))
    (hAr : r ∣ A)
    (hpow : powMod (((sig * (B : ℤ) * ((cp * q₀ : ℕ) : ℤ)) % (r : ℤ)).toNat) ((r - 1) / 2) r = r - 1) :
    False := by
  have hd : (r : ℤ) ∣ ((B : ℤ) * (Y : ℤ)) ^ 2 - sig * (B : ℤ) * ((cp * q₀ : ℕ) : ℤ) := by
    have hmul : ((B : ℤ) * (Y : ℤ)) ^ 2 - sig * (B : ℤ) * ((cp * q₀ : ℕ) : ℤ) =
        -(sig * (B : ℤ) * (A : ℤ) * (X : ℤ) ^ 2) := by
      push_cast
      have h1 : sig * (B : ℤ) * ((A : ℤ) * (X : ℤ) ^ 2 + sig * (B : ℤ) * (Y : ℤ) ^ 2) =
          sig * (B : ℤ) * ((cp : ℤ) * (q₀ : ℤ)) := congr_arg (sig * (B : ℤ) * ·) hEq
      have hss : sig * sig = 1 := by rcases hsig with rfl | rfl <;> norm_num
      have h2 : sig * sig * (B : ℤ) ^ 2 * (Y : ℤ) ^ 2 = ((B : ℤ) * (Y : ℤ)) ^ 2 := by
        rw [hss]; ring
      linarith
    rw [hmul]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hAr) _) _)
  exact not_sq_mod_prime_int r (sig * (B : ℤ) * ((cp * q₀ : ℕ) : ℤ)) ((B : ℤ) * (Y : ℤ)) hr hr2 hpow hr_lt hd

private theorem legB_kill (r A B cp : ℕ) (sig : ℤ) (X Y : ℕ)
    (hr : r.Prime) (hr2 : 2 < r) (hr_lt : (r - 1) / 2 < 2 ^ 45)
    (hEq : (A : ℤ) * (X : ℤ) ^ 2 + sig * (B : ℤ) * (Y : ℤ) ^ 2 = (cp : ℤ) * (q₀ : ℤ))
    (hBr : r ∣ B)
    (hpow : powMod ((((A : ℤ) * ((cp * q₀ : ℕ) : ℤ)) % (r : ℤ)).toNat) ((r - 1) / 2) r = r - 1) :
    False := by
  have hd : (r : ℤ) ∣ ((A : ℤ) * (X : ℤ)) ^ 2 - (A : ℤ) * ((cp * q₀ : ℕ) : ℤ) := by
    have : ((A : ℤ) * (X : ℤ)) ^ 2 - (A : ℤ) * ((cp * q₀ : ℕ) : ℤ) =
        -(sig * (A : ℤ) * (B : ℤ) * (Y : ℤ) ^ 2) := by
      push_cast
      have h1 : (A : ℤ) * ((A : ℤ) * (X : ℤ) ^ 2 + sig * (B : ℤ) * (Y : ℤ) ^ 2) =
          (A : ℤ) * ((cp : ℤ) * (q₀ : ℤ)) := congr_arg ((A : ℤ) * ·) hEq
      linarith
    rw [this]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hBr) _) _)
  exact not_sq_mod_prime_int r ((A : ℤ) * ((cp * q₀ : ℕ) : ℤ)) ((A : ℤ) * (X : ℤ)) hr hr2 hpow hr_lt hd

/-! ## Mod-8 coprime check -/

private def mod8cOk (A B cp : ℕ) (sig : ℤ) : Bool :=
  let a : ℤ := (A % 8 : ℕ)
  let b : ℤ := (B % 8 : ℕ)
  let c : ℤ := ((cp * 5) % 8 : ℕ)
  let chk (x y : ℤ) : Bool := (a * x + sig * b * y - c) % 8 == 0
  chk 1 0 || chk 1 1 || chk 1 4 || chk 0 1 || chk 4 1

private theorem sq_mod8_cases (n : ℕ) : n ^ 2 % 8 = 0 ∨ n ^ 2 % 8 = 1 ∨ n ^ 2 % 8 = 4 := by
  have h : n = 8 * (n / 8) + n % 8 := by omega
  rw [h]
  have hm : n % 8 < 8 := Nat.mod_lt _ (by omega)
  interval_cases (n % 8) <;> ring_nf <;> omega

private theorem sq_mod8_odd (n : ℕ) (hn : n % 2 = 1) : n ^ 2 % 8 = 1 := by
  have h : n = 8 * (n / 8) + n % 8 := by omega
  rw [h]
  have hm : n % 8 < 8 := Nat.mod_lt _ (by omega)
  have ho : (n % 8) % 2 = 1 := by omega
  interval_cases (n % 8) <;> ring_nf <;> omega

private theorem mod8c_kill (A B cp : ℕ) (sig : ℤ) (X Y : ℕ)
    (hEq : (A : ℤ) * (X : ℤ) ^ 2 + sig * (B : ℤ) * (Y : ℤ) ^ 2 = (cp : ℤ) * (q₀ : ℤ))
    (hcop : ¬ (2 ∣ X ∧ 2 ∣ Y))
    (hfalse : mod8cOk A B cp sig = false) : False := by
  have hcongr : ∀ x y : ℕ,
      X ^ 2 % 8 = x → Y ^ 2 % 8 = y →
      (((A % 8 : ℕ) : ℤ) * (x : ℤ) + sig * ((B % 8 : ℕ) : ℤ) * (y : ℤ) - ((cp * 5 % 8 : ℕ) : ℤ)) % 8 = 0 := by
    intro x y hx hy
    have hz : (((A : ℤ) * (X : ℤ) ^ 2 + sig * (B : ℤ) * (Y : ℤ) ^ 2 - (cp : ℤ) * (q₀ : ℤ) : ℤ) : ZMod 8) = 0 := by
      rw [hEq, sub_self]; simp
    have hq8 : (q₀ : ZMod 8) = (5 : ZMod 8) := by decide
    have htarget : ((((A % 8 : ℕ) : ℤ) * (x : ℤ) + sig * ((B % 8 : ℕ) : ℤ) * (y : ℤ) -
        ((cp * 5 % 8 : ℕ) : ℤ) : ℤ) : ZMod 8) = 0 := by
      simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast,
        ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat] at hz ⊢
      have hX8 : (x : ZMod 8) = (X : ZMod 8) ^ 2 := by
        rw [← hx, ZMod.natCast_mod, Nat.cast_pow]
      have hY8 : (y : ZMod 8) = (Y : ZMod 8) ^ 2 := by
        rw [← hy, ZMod.natCast_mod, Nat.cast_pow]
      rw [hX8, hY8, ← hq8]
      simpa [Nat.cast_pow] using hz
    exact Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp htarget)
  unfold mod8cOk at hfalse
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hfalse
  have hX := sq_mod8_cases X
  have hY := sq_mod8_cases Y
  by_cases hXo : X % 2 = 1
  · have hX1 : X ^ 2 % 8 = 1 := sq_mod8_odd X hXo
    rcases hY with hY0 | hY1 | hY4
    · exact hfalse.1.1.1.1 (by simpa using hcongr 1 0 hX1 hY0)
    · exact hfalse.1.1.1.2 (by simpa using hcongr 1 1 hX1 hY1)
    · exact hfalse.1.1.2 (by simpa using hcongr 1 4 hX1 hY4)
  · have hYo : Y % 2 = 1 := by omega
    have hY1 : Y ^ 2 % 8 = 1 := sq_mod8_odd Y hYo
    rcases hX with hX0 | hX1 | hX4
    · exact hfalse.1.2 (by simpa using hcongr 0 1 hX0 hY1)
    · exact hfalse.1.1.1.2 (by simpa using hcongr 1 1 hX1 hY1)
    · exact hfalse.2 (by simpa using hcongr 4 1 hX4 hY1)

/-! ## Small primality and squarefree checkers -/

private def isPrimeSmall (r : ℕ) : Bool :=
  2 ≤ r && (List.range 15).all (fun i => let d := i + 2; d * d > r || r % d != 0)

private theorem isPrimeSmall_sound (r : ℕ) (hbound : r ≤ 250) (h : isPrimeSmall r = true) : r.Prime := by
  unfold isPrimeSmall at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  rw [Nat.prime_def]
  refine ⟨h.1, ?_⟩
  intro m hmdvd
  by_contra hne
  have hm1 : m ≠ 1 := fun h1 => hne (Or.inl h1)
  have hmr : m ≠ r := fun h2 => hne (Or.inr h2)
  have hm_ge2 : 2 ≤ m := by
    have hm1' : 1 ≤ m := Nat.pos_of_dvd_of_pos hmdvd (by omega)
    omega
  set k := r / m
  have hmk : m * k = r := Nat.mul_div_cancel' hmdvd
  have hk_ge2 : 2 ≤ k := by
    have h1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with hk0 | hkp
      · rw [hk0, mul_zero] at hmk; omega
      · exact hkp
    by_contra hk
    have : k = 1 := by omega
    rw [this, mul_one] at hmk; exact hmr hmk
  set d := min m k
  have hd_ge2 : 2 ≤ d := le_min hm_ge2 hk_ge2
  have hd_sq : d * d ≤ r := calc
    d * d ≤ m * k := Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)
    _ = r := hmk
  have hd_lt17 : d - 2 < 15 := by
    have : d < 17 := by by_contra h; push Not at h; have : 17 * 17 ≤ d * d := Nat.mul_le_mul h h; omega
    omega
  have hd_dvd : d ∣ r := by
    by_cases hle : m ≤ k
    · have : d = m := min_eq_left hle
      rw [this]; exact hmdvd
    · have : d = k := min_eq_right (Nat.le_of_not_le hle)
      rw [this]; exact ⟨m, by linarith⟩
  have hchk := h.2 (d - 2) hd_lt17
  have hdeq : d - 2 + 2 = d := by omega
  rw [hdeq] at hchk
  rcases hchk with hgt | hndvd
  · omega
  · exact hndvd (Nat.mod_eq_zero_of_dvd hd_dvd)

private def isSqfreeSmall (s : ℕ) : Bool :=
  0 < s && (List.range 15).all (fun i => let d := i + 2; d * d > s || s % (d * d) != 0)

private theorem isSqfreeSmall_sound (s : ℕ) (hbound : s ≤ 250) (h : isSqfreeSmall s = true) :
    Squarefree s := by
  unfold isSqfreeSmall at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  rw [Nat.squarefree_iff_prime_squarefree]
  intro r hr hrr
  have hle : r * r ≤ s := Nat.le_of_dvd h.1 hrr
  have hr2 : 2 ≤ r := hr.two_le
  have hr_lt17 : r - 2 < 15 := by
    have : r < 17 := by by_contra h; push Not at h; have : 17 * 17 ≤ r * r := Nat.mul_le_mul h h; omega
    omega
  have hchk := h.2 (r - 2) hr_lt17
  have hreq : r - 2 + 2 = r := by omega
  rw [hreq] at hchk
  rcases hchk with hgt | hndvd
  · omega
  · exact hndvd (Nat.mod_eq_zero_of_dvd hrr)

/-! ## Lattice certificate checker and soundness -/

private structure LatCert where
  A : ℕ
  B : ℕ
  cp : ℕ
  sig : ℤ
  umax : ℕ
  ymax : ℕ
  r : ℤ
  u1 : ℤ
  v1 : ℤ
  u2 : ℤ
  v2 : ℤ
  a : ℤ
  b : ℤ
  c : ℤ
  tmax : ℕ
  wits : List (List ℕ)

private def checkOneT (A B cp : ℕ) (sig u1 v1 u2 v2 a b : ℤ) (umax ymax : ℕ) (t : ℤ) (w : ℕ) : Bool :=
  let D : ℤ := ((A * B : ℕ) : ℤ)
  let rem : ℤ := a * ((A * cp : ℕ) : ℤ) - sig * D * t * t
  if rem < 0 then true
  else
    let wz : ℤ := (w : ℤ)
    if wz * wz < rem && rem < (wz + 1) * (wz + 1) then true
    else if wz * wz == rem then
      let checkS (ww : ℤ) : Bool :=
        let num := ww - b * t
        if num % a != 0 then true
        else
          let s := num / a
          let u := s * u1 + t * u2
          let v := s * v1 + t * v2
          u == 0 || v == 0 || u % (A : ℤ) != 0 || u.natAbs > umax || v.natAbs > ymax
      checkS wz && checkS (-wz)
    else false

private theorem checkOneT_sound (A B cp : ℕ) (sig u1 v1 u2 v2 a b : ℤ) (umax ymax : ℕ)
    (t : ℤ) (w : ℕ) (s u v : ℤ)
    (ha : a ≠ 0)
    (hsq : (a * s + b * t) ^ 2 = a * ((A * cp : ℕ) : ℤ) - sig * ((A * B : ℕ) : ℤ) * t * t)
    (hu : u = s * u1 + t * u2) (hv : v = s * v1 + t * v2)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) (huA : (A : ℤ) ∣ u)
    (hub : u.natAbs ≤ umax) (hvb : v.natAbs ≤ ymax)
    (hchk : checkOneT A B cp sig u1 v1 u2 v2 a b umax ymax t w = true) : False := by
  dsimp only [checkOneT] at hchk
  set D : ℤ := ((A * B : ℕ) : ℤ)
  set rem : ℤ := a * ((A * cp : ℕ) : ℤ) - sig * D * t * t
  have hrem_nn : 0 ≤ rem := by rw [← hsq]; exact sq_nonneg _
  rw [if_neg (by omega)] at hchk
  set wz : ℤ := (w : ℤ)
  by_cases hlt : wz * wz < rem ∧ rem < (wz + 1) * (wz + 1)
  · set k : ℤ := |a * s + b * t|
    have hk_sq : k * k = rem := by
      have : k ^ 2 = (a * s + b * t) ^ 2 := sq_abs _
      linarith [sq k]
    have hk_nn : 0 ≤ k := abs_nonneg _
    have hw_lt : wz < k := by nlinarith
    have hk_lt : k < wz + 1 := by nlinarith
    omega
  · have hlt_bool : (decide (wz * wz < rem) && decide (rem < (wz + 1) * (wz + 1))) = false := by
      by_cases hb1 : wz * wz < rem
      · have hb2 : ¬ rem < (wz + 1) * (wz + 1) := fun h2 => hlt ⟨hb1, h2⟩
        simp [hb1, hb2]
      · simp [hb1]
    change (if (decide (wz * wz < rem) && decide (rem < (wz + 1) * (wz + 1))) = true then true
      else if (wz * wz == rem) = true then
        let checkS (ww : ℤ) : Bool :=
          let num := ww - b * t
          if num % a != 0 then true
          else
            let s' := num / a
            let u' := s' * u1 + t * u2
            let v' := s' * v1 + t * v2
            u' == 0 || v' == 0 || u' % (A : ℤ) != 0 || decide (u'.natAbs > umax) || decide (v'.natAbs > ymax)
        checkS wz && checkS (-wz)
      else false) = true at hchk
    rw [hlt_bool] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    by_cases heq : wz * wz = rem
    · simp only [heq, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
      have hpm : a * s + b * t = wz ∨ a * s + b * t = -wz := by
        have : (a * s + b * t) ^ 2 = wz ^ 2 := by rw [hsq, ← heq]; ring
        exact sq_eq_sq_iff_eq_or_eq_neg.mp this
      have kill_branch : ∀ ww : ℤ, a * s + b * t = ww →
          (if (ww - b * t) % a != 0 then true
           else
             let s' := (ww - b * t) / a
             let u' := s' * u1 + t * u2
             let v' := s' * v1 + t * v2
             u' == 0 || v' == 0 || u' % (A : ℤ) != 0 || decide (u'.natAbs > umax) || decide (v'.natAbs > ymax)) = true →
          False := by
        intro ww hww hc
        have hnum : ww - b * t = a * s := by linarith
        have hmod0 : (ww - b * t) % a = 0 := by rw [hnum]; exact Int.mul_emod_right a s
        have hbne : ((ww - b * t) % a != 0) = false := by simp [hmod0]
        rw [hbne] at hc; simp only [Bool.false_eq_true, ↓reduceIte] at hc
        have hs_eq : (ww - b * t) / a = s := by rw [hnum]; exact Int.mul_ediv_cancel_left s ha
        simp only [hs_eq, ← hu, ← hv, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
          decide_eq_true_eq] at hc
        rcases hc with ((((hc1 | hc2) | hc3) | hc4) | hc5)
        · exact hu0 hc1
        · exact hv0 hc2
        · exact hc3 (Int.emod_eq_zero_of_dvd huA)
        · omega
        · omega
      rcases hpm with hpos | hneg
      · exact kill_branch wz hpos hchk.1
      · exact kill_branch (-wz) hneg hchk.2
    · have : (wz * wz == rem) = false := by simp [heq]
      rw [this] at hchk; simp at hchk

private def checkWitsAux (A B cp : ℕ) (sig u1 v1 u2 v2 a b : ℤ) (umax ymax : ℕ)
    (t0 : ℤ) : List ℕ → Bool
  | [] => true
  | w :: ws =>
    checkOneT A B cp sig u1 v1 u2 v2 a b umax ymax t0 w &&
    checkWitsAux A B cp sig u1 v1 u2 v2 a b umax ymax (t0 + 1) ws

private theorem checkWitsAux_get (A B cp : ℕ) (sig u1 v1 u2 v2 a b : ℤ) (umax ymax : ℕ) :
    ∀ (ws : List ℕ) (t0 t : ℤ),
      checkWitsAux A B cp sig u1 v1 u2 v2 a b umax ymax t0 ws = true →
      t0 ≤ t → t < t0 + ws.length →
      ∃ w : ℕ, checkOneT A B cp sig u1 v1 u2 v2 a b umax ymax t w = true
  | [], _, _, _, h1, h2 => by simp at h2; omega
  | w :: ws, t0, t, hc, h1, h2 => by
    simp only [checkWitsAux, Bool.and_eq_true] at hc
    by_cases ht : t = t0
    · subst ht; exact ⟨w, hc.1⟩
    · apply checkWitsAux_get A B cp sig u1 v1 u2 v2 a b umax ymax ws (t0 + 1) t hc.2 (by omega)
      simp only [List.length_cons] at h2; push_cast at h2 ⊢; omega

private def checkWitsFast (A B cp : ℕ) (sig u1 v1 u2 v2 a b : ℤ) (umax ymax : ℕ)
    (t0 : ℤ) : List (List ℕ) → Bool
  | [] => true
  | ch :: chs =>
    checkWitsAux A B cp sig u1 v1 u2 v2 a b umax ymax t0 ch &&
    checkWitsFast A B cp sig u1 v1 u2 v2 a b umax ymax (t0 + ch.length) chs

private def witsLen : List (List ℕ) → ℕ
  | [] => 0
  | ch :: chs => ch.length + witsLen chs

private theorem checkWitsFast_get (A B cp : ℕ) (sig u1 v1 u2 v2 a b : ℤ) (umax ymax : ℕ) :
    ∀ (wss : List (List ℕ)) (t0 t : ℤ),
      checkWitsFast A B cp sig u1 v1 u2 v2 a b umax ymax t0 wss = true →
      t0 ≤ t → t < t0 + witsLen wss →
      ∃ w : ℕ, checkOneT A B cp sig u1 v1 u2 v2 a b umax ymax t w = true
  | [], _, _, _, h1, h2 => by simp [witsLen] at h2; omega
  | ch :: chs, t0, t, hc, h1, h2 => by
    simp only [checkWitsFast, Bool.and_eq_true] at hc
    by_cases hlt : t < t0 + ch.length
    · exact checkWitsAux_get A B cp sig u1 v1 u2 v2 a b umax ymax ch t0 t hc.1 h1 hlt
    · apply checkWitsFast_get A B cp sig u1 v1 u2 v2 a b umax ymax chs (t0 + ch.length) t hc.2 (by omega)
      simp only [witsLen] at h2; push_cast at h2 ⊢; omega

private def checkLatCert (A B cp : ℕ) (sig : ℤ) (umax ymax : ℕ) (lc : LatCert) : Bool :=
  let D : ℤ := ((A * B : ℕ) : ℤ)
  lc.A == A && lc.B == B && lc.cp == cp && lc.sig == sig &&
  lc.umax == umax && lc.ymax == ymax &&
  lc.a != 0 &&
  (lc.r * lc.r + sig * D) % (q₀ : ℤ) == 0 &&
  lc.u1 * lc.v2 - lc.u2 * lc.v1 == (q₀ : ℤ) &&
  (lc.u1 - lc.r * lc.v1) % (q₀ : ℤ) == 0 &&
  (lc.u2 - lc.r * lc.v2) % (q₀ : ℤ) == 0 &&
  lc.u1 * lc.u1 + sig * D * lc.v1 * lc.v1 == lc.a * (q₀ : ℤ) &&
  lc.u1 * lc.u2 + sig * D * lc.v1 * lc.v2 == lc.b * (q₀ : ℤ) &&
  lc.u2 * lc.u2 + sig * D * lc.v2 * lc.v2 == lc.c * (q₀ : ℤ) &&
  lc.a * lc.c - lc.b * lc.b == sig * D &&
  (if sig == 1 then
      lc.a > 0 && lc.a * ((A * cp : ℕ) : ℤ) < D * ((lc.tmax + 1 : ℕ) : ℤ) * ((lc.tmax + 1 : ℕ) : ℤ)
   else
      lc.u1.natAbs * ymax + lc.v1.natAbs * umax < q₀ * (lc.tmax + 1)) &&
  witsLen lc.wits == 2 * lc.tmax + 1 &&
  checkWitsFast A B cp sig lc.u1 lc.v1 lc.u2 lc.v2 lc.a lc.b umax ymax (-(lc.tmax : ℤ)) lc.wits

private theorem lat_kill (A B cp : ℕ) (sig : ℤ) (X Y umax ymax : ℕ) (lc : LatCert)
    (hsig : sig = 1 ∨ sig = -1)
    (hDpos : 0 < A * B)
    (hEq : (A : ℤ) * (X : ℤ) ^ 2 + sig * (B : ℤ) * (Y : ℤ) ^ 2 = (cp : ℤ) * (q₀ : ℤ))
    (hXpos : 0 < X) (hYpos : 0 < Y)
    (hUbd : A * X ≤ umax) (hYbd : Y ≤ ymax)
    (hchk : checkLatCert A B cp sig umax ymax lc = true) : False := by
  unfold checkLatCert at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, ha0⟩, hr2⟩, hdet⟩,
    hu1r⟩, hu2r⟩, haq⟩, hbq⟩, hcq⟩, hdisc⟩, htbd⟩, hlen⟩, hwits⟩
  set D : ℤ := ((A * B : ℕ) : ℤ)
  set u : ℤ := (A : ℤ) * (X : ℤ)
  have hApos : 0 < A := Nat.pos_of_mul_pos_right hDpos
  have hu_pos : u ≠ 0 := by
    have : 0 < (A : ℤ) * (X : ℤ) := mul_pos (by omega) (by omega); omega
  have heq_u : u ^ 2 + sig * D * (Y : ℤ) ^ 2 = ((A * cp : ℕ) : ℤ) * (q₀ : ℤ) := by
    have hmul : (A : ℤ) * ((A : ℤ) * (X : ℤ) ^ 2 + sig * (B : ℤ) * (Y : ℤ) ^ 2) =
        (A : ℤ) * ((cp : ℤ) * (q₀ : ℤ)) := congr_arg ((A : ℤ) * ·) hEq
    simp only [u, D]; push_cast; linarith
  have hq_dvd_prod : (q₀ : ℤ) ∣ (u - lc.r * (Y : ℤ)) * (u + lc.r * (Y : ℤ)) := by
    have h1 : (q₀ : ℤ) ∣ u ^ 2 + sig * D * (Y : ℤ) ^ 2 := ⟨((A * cp : ℕ) : ℤ), by linarith⟩
    have h2 : (q₀ : ℤ) ∣ lc.r * lc.r + sig * D := Int.dvd_of_emod_eq_zero hr2
    have h3 : (u - lc.r * (Y : ℤ)) * (u + lc.r * (Y : ℤ)) =
        (u ^ 2 + sig * D * (Y : ℤ) ^ 2) - (lc.r * lc.r + sig * D) * (Y : ℤ) ^ 2 := by ring
    rw [h3]; exact dvd_sub h1 (dvd_mul_of_dvd_left h2 _)
  have hqp : Prime (q₀ : ℤ) := Nat.prime_iff_prime_int.mp q₀_prime
  obtain ⟨v, hv_abs, hv_ne, hvr⟩ : ∃ v : ℤ, v.natAbs = Y ∧ v ≠ 0 ∧ (q₀ : ℤ) ∣ u - lc.r * v := by
    rcases hqp.dvd_or_dvd hq_dvd_prod with h1 | h2
    · exact ⟨(Y : ℤ), by simp, by omega, h1⟩
    · exact ⟨-(Y : ℤ), by simp, by omega, by simpa [sub_neg_eq_add] using h2⟩
  have hv_sq : v ^ 2 = (Y : ℤ) ^ 2 := by
    have : (v.natAbs : ℤ) ^ 2 = v ^ 2 := by simp [sq_abs]
    rw [← this, hv_abs]
  have hq_u1r : (q₀ : ℤ) ∣ lc.u1 - lc.r * lc.v1 := Int.dvd_of_emod_eq_zero hu1r
  have hq_u2r : (q₀ : ℤ) ∣ lc.u2 - lc.r * lc.v2 := Int.dvd_of_emod_eq_zero hu2r
  have hq_s : (q₀ : ℤ) ∣ lc.v2 * u - lc.u2 * v := by
    have : lc.v2 * u - lc.u2 * v = lc.v2 * (u - lc.r * v) - (lc.u2 - lc.r * lc.v2) * v := by ring
    rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hvr _) (dvd_mul_of_dvd_left hq_u2r _)
  have hq_t : (q₀ : ℤ) ∣ lc.u1 * v - lc.v1 * u := by
    have : lc.u1 * v - lc.v1 * u = (lc.u1 - lc.r * lc.v1) * v - lc.v1 * (u - lc.r * v) := by ring
    rw [this]; exact dvd_sub (dvd_mul_of_dvd_left hq_u1r _) (dvd_mul_of_dvd_right hvr _)
  obtain ⟨s, hs⟩ := hq_s
  obtain ⟨t, ht⟩ := hq_t
  have hqne : (q₀ : ℤ) ≠ 0 := by decide
  have hu_eq : u = s * lc.u1 + t * lc.u2 := by
    apply mul_left_cancel₀ hqne
    calc (q₀ : ℤ) * u = (lc.u1 * lc.v2 - lc.u2 * lc.v1) * u := by rw [hdet]
      _ = (lc.v2 * u - lc.u2 * v) * lc.u1 + (lc.u1 * v - lc.v1 * u) * lc.u2 := by ring
      _ = ((q₀ : ℤ) * s) * lc.u1 + ((q₀ : ℤ) * t) * lc.u2 := by rw [hs, ht]
      _ = (q₀ : ℤ) * (s * lc.u1 + t * lc.u2) := by ring
  have hv_eq : v = s * lc.v1 + t * lc.v2 := by
    apply mul_left_cancel₀ hqne
    calc (q₀ : ℤ) * v = (lc.u1 * lc.v2 - lc.u2 * lc.v1) * v := by rw [hdet]
      _ = (lc.v2 * u - lc.u2 * v) * lc.v1 + (lc.u1 * v - lc.v1 * u) * lc.v2 := by ring
      _ = ((q₀ : ℤ) * s) * lc.v1 + ((q₀ : ℤ) * t) * lc.v2 := by rw [hs, ht]
      _ = (q₀ : ℤ) * (s * lc.v1 + t * lc.v2) := by ring
  have hquad : lc.a * s ^ 2 + 2 * lc.b * s * t + lc.c * t ^ 2 = ((A * cp : ℕ) : ℤ) := by
    apply mul_right_cancel₀ hqne
    calc (lc.a * s ^ 2 + 2 * lc.b * s * t + lc.c * t ^ 2) * (q₀ : ℤ)
        = s ^ 2 * (lc.a * (q₀ : ℤ)) + 2 * s * t * (lc.b * (q₀ : ℤ)) + t ^ 2 * (lc.c * (q₀ : ℤ)) := by ring
      _ = s ^ 2 * (lc.u1 * lc.u1 + sig * D * lc.v1 * lc.v1) +
          2 * s * t * (lc.u1 * lc.u2 + sig * D * lc.v1 * lc.v2) +
          t ^ 2 * (lc.u2 * lc.u2 + sig * D * lc.v2 * lc.v2) := by rw [← haq, ← hbq, ← hcq]
      _ = (s * lc.u1 + t * lc.u2) ^ 2 + sig * D * (s * lc.v1 + t * lc.v2) ^ 2 := by ring
      _ = u ^ 2 + sig * D * v ^ 2 := by rw [← hu_eq, ← hv_eq]
      _ = ((A * cp : ℕ) : ℤ) * (q₀ : ℤ) := by rw [hv_sq, heq_u]
  have hsq : (lc.a * s + lc.b * t) ^ 2 = lc.a * ((A * cp : ℕ) : ℤ) - sig * D * t * t := by
    have : (lc.a * s + lc.b * t) ^ 2 =
        lc.a * (lc.a * s ^ 2 + 2 * lc.b * s * t + lc.c * t ^ 2) - (lc.a * lc.c - lc.b * lc.b) * t * t := by ring
    rw [this, hquad, hdisc]
  have hu_abs : u.natAbs ≤ umax := by
    have : u.natAbs = A * X := by
      rw [show u = ((A * X : ℕ) : ℤ) by simp [u], Int.natAbs_natCast]
    rwa [this]
  have hv_abs_bd : v.natAbs ≤ ymax := by rwa [hv_abs]
  have ht_bd : t.natAbs ≤ lc.tmax := by
    rcases hsig with rfl | rfl
    · simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at htbd
      have h1 : D * t * t ≤ lc.a * ((A * cp : ℕ) : ℤ) := by
        have hnn : 0 ≤ (lc.a * s + lc.b * t) ^ 2 := sq_nonneg _
        linarith [hsq]
      have h2 : D * (t.natAbs : ℤ) ^ 2 = D * t * t := by
        rw [show (t.natAbs : ℤ) ^ 2 = t * t by rw [sq, Int.natCast_natAbs, abs_mul_abs_self]]; ring
      have hDt : D * (t.natAbs : ℤ) ^ 2 < D * ((lc.tmax + 1 : ℕ) : ℤ) ^ 2 := by
        rw [h2]
        have hlt2 : lc.a * ((A * cp : ℕ) : ℤ) < D * ((lc.tmax + 1 : ℕ) : ℤ) ^ 2 := by
          calc lc.a * ((A * cp : ℕ) : ℤ)
              < D * ((lc.tmax + 1 : ℕ) : ℤ) * ((lc.tmax + 1 : ℕ) : ℤ) := htbd.2
            _ = D * ((lc.tmax + 1 : ℕ) : ℤ) ^ 2 := by ring
        exact lt_of_le_of_lt h1 hlt2
      have hDgt : (0 : ℤ) < D := by simp only [D]; exact_mod_cast hDpos
      have htsq : t.natAbs ^ 2 < (lc.tmax + 1) ^ 2 := by
        exact_mod_cast lt_of_mul_lt_mul_left hDt (le_of_lt hDgt)
      have hlt : t.natAbs < lc.tmax + 1 := by
        by_contra h; push Not at h
        have := Nat.mul_le_mul h h
        rw [← sq, ← sq] at this; omega
      omega
    · have hlt_bool : (if (-1 : ℤ) = 1 then decide (lc.a > 0) && decide (lc.a * ↑(A * cp) < D * ↑(lc.tmax + 1) * ↑(lc.tmax + 1))
          else decide (lc.u1.natAbs * ymax + lc.v1.natAbs * umax < q₀ * (lc.tmax + 1))) = true := htbd
      rw [if_neg (by decide : (-1 : ℤ) ≠ 1), decide_eq_true_eq] at hlt_bool
      have hqt : q₀ * t.natAbs ≤ lc.u1.natAbs * ymax + lc.v1.natAbs * umax := by
        have h1 : q₀ * t.natAbs = (lc.u1 * v - lc.v1 * u).natAbs := by
          rw [ht, Int.natAbs_mul]; rfl
        rw [h1]
        have h2 : (lc.u1 * v - lc.v1 * u).natAbs ≤ (lc.u1 * v).natAbs + (lc.v1 * u).natAbs := by
          simpa [sub_eq_add_neg] using Int.natAbs_add_le (lc.u1 * v) (-(lc.v1 * u))
        rw [Int.natAbs_mul, Int.natAbs_mul] at h2
        calc (lc.u1 * v - lc.v1 * u).natAbs
            ≤ lc.u1.natAbs * v.natAbs + lc.v1.natAbs * u.natAbs := h2
          _ ≤ lc.u1.natAbs * ymax + lc.v1.natAbs * umax :=
              Nat.add_le_add (Nat.mul_le_mul_left _ hv_abs_bd) (Nat.mul_le_mul_left _ hu_abs)
      have : t.natAbs < lc.tmax + 1 := Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hqt hlt_bool)
      omega
  have ht_le_z : |t| ≤ (lc.tmax : ℤ) := by
    rw [← Int.natCast_natAbs]; exact_mod_cast ht_bd
  have ht_lo : -(lc.tmax : ℤ) ≤ t := (abs_le.mp ht_le_z).1
  have ht_hi : t < -(lc.tmax : ℤ) + witsLen lc.wits := by
    rw [hlen]; push_cast; have := (abs_le.mp ht_le_z).2; omega
  obtain ⟨w, hw⟩ := checkWitsFast_get A B cp sig lc.u1 lc.v1 lc.u2 lc.v2 lc.a lc.b umax ymax
    lc.wits (-(lc.tmax : ℤ)) t hwits ht_lo ht_hi
  exact checkOneT_sound A B cp sig lc.u1 lc.v1 lc.u2 lc.v2 lc.a lc.b umax ymax t w s u v
    ha0 hsq hu_eq hv_eq hu_pos hv_ne ⟨(X : ℤ), by simp [u]⟩ hu_abs hv_abs_bd hw

/-! ## Unified single-equation certificate checker -/

private def famSig (fam : ℕ) : ℤ := if fam == 0 then 1 else -1
private def famA (fam d1 d2 : ℕ) : ℕ :=
  if fam == 0 then p₀ * d1 else if fam == 1 then d2 else p₀ * d2
private def famB (fam d1 d2 : ℕ) : ℕ :=
  if fam == 0 then d2 else if fam == 1 then p₀ * d1 else d1

private def checkOneEq (fam g cp d1 d2 : ℕ) (k : ℕ) (ls : List LatCert) : Bool × List LatCert :=
  let sig := famSig fam
  let A := famA fam d1 d2
  let B := famB fam d1 d2
  if k == 0 then
    (!mod8cOk A B cp sig, ls)
  else if k == 1 then
    match ls with
    | [] => (false, [])
    | lc :: ls' =>
      let bdOk :=
        if fam == 0 then
          g * d1 * (lc.umax + 1) * (lc.umax + 1) ≥ A * A * q₀ &&
          g * d2 * (lc.ymax + 1) * (lc.ymax + 1) ≥ p₀ * q₀
        else if fam == 1 then
          g * d1 * (lc.ymax + 1) * (lc.ymax + 1) ≥ q₀ &&
          (lc.umax + 1) * (lc.umax + 1) > A * (B * lc.ymax * lc.ymax + cp * q₀)
        else
          g * d1 * (lc.ymax + 1) * (lc.ymax + 1) ≥ p₀ * q₀ &&
          (lc.umax + 1) * (lc.umax + 1) > A * (B * lc.ymax * lc.ymax + cp * q₀)
      (bdOk && checkLatCert A B cp sig lc.umax lc.ymax lc, ls')
  else
    let r := k
    let ok := r ≤ 250 && isPrimeSmall r && 2 < r && r != q₀ &&
      ((A % r == 0 && B % r != 0 && cp % r != 0 &&
          powMod (((sig * (B : ℤ) * ((cp * q₀ : ℕ) : ℤ)) % (r : ℤ)).toNat) ((r - 1) / 2) r == r - 1) ||
       (B % r == 0 && A % r != 0 && cp % r != 0 &&
          powMod (((A : ℤ) * ((cp * q₀ : ℕ) : ℤ) % (r : ℤ)).toNat) ((r - 1) / 2) r == r - 1) ||
       (cp % r == 0 && A % r != 0 && B % r != 0 &&
          powMod (((-sig * (A : ℤ) * (B : ℤ)) % (r : ℤ)).toNat) ((r - 1) / 2) r == r - 1))
    (ok, ls)

private theorem lt_of_sq_lt_sq_nat {a b : ℕ} (h : a ^ 2 < b ^ 2) : a < b := by
  by_contra hle; push Not at hle
  have := Nat.mul_le_mul hle hle
  rw [← sq, ← sq] at this; omega

private theorem checkOneEq_sound (fam g cp d1 d2 X Y : ℕ) (k : ℕ) (ls : List LatCert)
    (hfam : fam = 0 ∨ fam = 1 ∨ fam = 2)
    (_hg : 0 < g) (hd1 : 0 < d1) (hd2 : 0 < d2) (hX : 0 < X) (hY : 0 < Y)
    (hEq : (famA fam d1 d2 : ℤ) * (X : ℤ) ^ 2 + famSig fam * (famB fam d1 d2 : ℤ) * (Y : ℤ) ^ 2 =
      (cp : ℤ) * (q₀ : ℤ))
    (hcop : Nat.Coprime X Y)
    (hbd : if fam = 0 then g * d1 * X ^ 2 < q₀ ∧ g * d2 * Y ^ 2 < p₀ * q₀
           else if fam = 1 then g * d1 * Y ^ 2 < q₀
           else g * d1 * Y ^ 2 < p₀ * q₀)
    (hchk : (checkOneEq fam g cp d1 d2 k ls).1 = true) : False := by
  unfold checkOneEq at hchk
  set sig := famSig fam
  set A := famA fam d1 d2
  set B := famB fam d1 d2
  have hsig : sig = 1 ∨ sig = -1 := by
    rcases hfam with rfl | rfl | rfl <;> simp [sig, famSig]
  have hDpos : 0 < A * B := by
    have hp : 0 < p₀ := p₀_prime.pos
    rcases hfam with rfl | rfl | rfl <;>
      simp only [A, B, famA, famB, beq_self_eq_true, ↓reduceIte,
        show (1 == 0) = false by decide, show (2 == 0) = false by decide,
        show (2 == 1) = false by decide, Bool.false_eq_true] <;> positivity
  by_cases hk0 : k = 0
  · subst hk0; simp only [beq_self_eq_true, ↓reduceIte, Bool.not_eq_true'] at hchk
    have hcop2 : ¬ (2 ∣ X ∧ 2 ∣ Y) := fun ⟨h1, h2⟩ => by
      have : 2 ∣ Nat.gcd X Y := Nat.dvd_gcd h1 h2
      rw [hcop.gcd_eq_one] at this; omega
    exact mod8c_kill A B cp sig X Y hEq hcop2 hchk
  · by_cases hk1 : k = 1
    · subst hk1
      simp only [show (1 == 0) = false by decide, beq_self_eq_true, ↓reduceIte,
        Bool.false_eq_true] at hchk
      cases ls with
      | nil => simp at hchk
      | cons lc ls' =>
        simp only [Bool.and_eq_true] at hchk
        have hYbd : Y ≤ lc.ymax := by
          rcases hfam with rfl | rfl | rfl
          · simp only [↓reduceIte, beq_self_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hbd hchk
            have hge : p₀ * q₀ ≤ g * d2 * (lc.ymax + 1) ^ 2 := by
              calc p₀ * q₀ ≤ g * d2 * (lc.ymax + 1) * (lc.ymax + 1) := hchk.1.2
                _ = g * d2 * (lc.ymax + 1) ^ 2 := by ring
            have h2 := lt_of_sq_lt_sq_nat (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hbd.2 hge))
            omega
          · simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, show (1 == 0) = false by decide,
              Bool.false_eq_true, beq_self_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hbd hchk
            have hge : q₀ ≤ g * d1 * (lc.ymax + 1) ^ 2 := by
              calc q₀ ≤ g * d1 * (lc.ymax + 1) * (lc.ymax + 1) := hchk.1.1
                _ = g * d1 * (lc.ymax + 1) ^ 2 := by ring
            have h2 := lt_of_sq_lt_sq_nat (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hbd hge))
            omega
          · simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
              show (2 == 0) = false by decide, show (2 == 1) = false by decide,
              Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hbd hchk
            have hge : p₀ * q₀ ≤ g * d1 * (lc.ymax + 1) ^ 2 := by
              calc p₀ * q₀ ≤ g * d1 * (lc.ymax + 1) * (lc.ymax + 1) := hchk.1.1
                _ = g * d1 * (lc.ymax + 1) ^ 2 := by ring
            have h2 := lt_of_sq_lt_sq_nat (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hbd hge))
            omega
        have hUbd : A * X ≤ lc.umax := by
          rcases hfam with rfl | rfl | rfl
          · simp only [↓reduceIte, beq_self_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hbd hchk
            have hApos : 0 < A * A := Nat.mul_pos (Nat.pos_of_mul_pos_right hDpos) (Nat.pos_of_mul_pos_right hDpos)
            have hlt1 : A * A * (g * d1 * X ^ 2) < A * A * q₀ := Nat.mul_lt_mul_of_pos_left hbd.1 hApos
            have hge : A * A * q₀ ≤ g * d1 * (lc.umax + 1) ^ 2 := by
              calc A * A * q₀ ≤ g * d1 * (lc.umax + 1) * (lc.umax + 1) := hchk.1.1
                _ = g * d1 * (lc.umax + 1) ^ 2 := by ring
            have hlt2 : g * d1 * (A * X) ^ 2 < g * d1 * (lc.umax + 1) ^ 2 := by
              have : g * d1 * (A * X) ^ 2 = A * A * (g * d1 * X ^ 2) := by ring
              rw [this]; exact lt_of_lt_of_le hlt1 hge
            have h2 := lt_of_sq_lt_sq_nat (Nat.lt_of_mul_lt_mul_left hlt2)
            omega
          · simp only [show (1 == 0) = false by decide, Bool.false_eq_true, beq_self_eq_true,
              ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
            have hAX2 : (A * X) ^ 2 = A * (B * Y ^ 2 + cp * q₀) := by
              have hs1 : sig = -1 := rfl
              rw [hs1] at hEq
              have hnat : A * X ^ 2 = B * Y ^ 2 + cp * q₀ := by
                exact_mod_cast (by linarith : (A : ℤ) * (X : ℤ) ^ 2 = (B : ℤ) * (Y : ℤ) ^ 2 + (cp : ℤ) * (q₀ : ℤ))
              calc (A * X) ^ 2 = A * (A * X ^ 2) := by ring
                _ = A * (B * Y ^ 2 + cp * q₀) := by rw [hnat]
            have hle : A * (B * Y ^ 2 + cp * q₀) ≤ A * (B * lc.ymax * lc.ymax + cp * q₀) := by
              apply Nat.mul_le_mul_left A
              apply Nat.add_le_add_right
              rw [mul_assoc B lc.ymax lc.ymax, ← sq]
              exact Nat.mul_le_mul_left B (Nat.pow_le_pow_left hYbd 2)
            have h2 : (A * X) ^ 2 < (lc.umax + 1) ^ 2 := by
              rw [hAX2, sq (lc.umax + 1)]; exact lt_of_le_of_lt hle hchk.1.2
            have := lt_of_sq_lt_sq_nat h2; omega
          · simp only [show (2 == 0) = false by decide, show (2 == 1) = false by decide,
              Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
            have hAX2 : (A * X) ^ 2 = A * (B * Y ^ 2 + cp * q₀) := by
              have hs1 : sig = -1 := rfl
              rw [hs1] at hEq
              have hnat : A * X ^ 2 = B * Y ^ 2 + cp * q₀ := by
                exact_mod_cast (by linarith : (A : ℤ) * (X : ℤ) ^ 2 = (B : ℤ) * (Y : ℤ) ^ 2 + (cp : ℤ) * (q₀ : ℤ))
              calc (A * X) ^ 2 = A * (A * X ^ 2) := by ring
                _ = A * (B * Y ^ 2 + cp * q₀) := by rw [hnat]
            have hle : A * (B * Y ^ 2 + cp * q₀) ≤ A * (B * lc.ymax * lc.ymax + cp * q₀) := by
              apply Nat.mul_le_mul_left A
              apply Nat.add_le_add_right
              rw [mul_assoc B lc.ymax lc.ymax, ← sq]
              exact Nat.mul_le_mul_left B (Nat.pow_le_pow_left hYbd 2)
            have h2 : (A * X) ^ 2 < (lc.umax + 1) ^ 2 := by
              rw [hAX2, sq (lc.umax + 1)]; exact lt_of_le_of_lt hle hchk.1.2
            have := lt_of_sq_lt_sq_nat h2; omega
        exact lat_kill A B cp sig X Y lc.umax lc.ymax lc hsig hDpos hEq hX hY hUbd hYbd hchk.2
    · simp only [show (k == 0) = false by simp [hk0], show (k == 1) = false by simp [hk1],
        Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
        bne_iff_ne, ne_eq, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨⟨hle, hpr_b⟩, hr2⟩, _⟩, hbranches⟩
      have hr : k.Prime := isPrimeSmall_sound k hle hpr_b
      have hr_lt : (k - 1) / 2 < 2 ^ 45 := by omega
      rcases hbranches with (hA_br | hB_br) | hC_br
      · rcases hA_br with ⟨⟨⟨hAk, _⟩, _⟩, hpow⟩
        exact legA_kill k A B cp sig X Y hsig hr hr2 hr_lt hEq (Nat.dvd_of_mod_eq_zero hAk) hpow
      · rcases hB_br with ⟨⟨⟨hBk, _⟩, _⟩, hpow⟩
        exact legB_kill k A B cp sig X Y hr hr2 hr_lt hEq (Nat.dvd_of_mod_eq_zero hBk) hpow
      · rcases hC_br with ⟨⟨⟨hCk, hAnd⟩, _⟩, hpow⟩
        have hnotboth : ¬ (k ∣ X ∧ k ∣ Y) := fun ⟨h1, h2⟩ => by
          have : k ∣ Nat.gcd X Y := Nat.dvd_gcd h1 h2
          rw [hcop.gcd_eq_one] at this; have := Nat.le_of_dvd (by omega) this; omega
        have hr_dvd_rhs : (k : ℤ) ∣ (cp : ℤ) * (q₀ : ℤ) :=
          dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero hCk)) _
        exact nqr_kill_mod_r k A B cp sig X Y hr hr2 hr_lt hEq hr_dvd_rhs
          (fun h => hAnd (Nat.mod_eq_zero_of_dvd h)) hnotboth hpow

/-! ## O(√m) divisor pair checkers (tiny recursion depth ≤ 14!) -/

private def checkPair (fam g cp d1 d2 : ℕ) (ks : List ℕ) (ls : List LatCert) :
    Option (List ℕ × List LatCert) :=
  if fam == 0 && d2 % p₀ == 0 then some (ks, ls)
  else
    match ks with
    | [] => none
    | k :: ks' =>
      let res := checkOneEq fam g cp d1 d2 k ls
      if res.1 then some (ks', res.2) else none

private theorem checkPair_sound (fam g cp d1 d2 : ℕ) (ks : List ℕ) (ls : List LatCert)
    (res : List ℕ × List LatCert) (hchk : checkPair fam g cp d1 d2 ks ls = some res)
    (hnp : fam = 0 → ¬ p₀ ∣ d2) :
    ∃ (k : ℕ) (ls' : List LatCert), (checkOneEq fam g cp d1 d2 k ls').1 = true := by
  unfold checkPair at hchk
  have hskip : (fam == 0 && d2 % p₀ == 0) = false := by
    by_cases h0 : fam = 0
    · subst h0; simp only [beq_self_eq_true, Bool.true_and, beq_eq_false_iff_ne]
      exact fun hm => hnp rfl (Nat.dvd_of_mod_eq_zero hm)
    · simp [h0]
  rw [hskip] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  cases ks with
  | nil => simp at hchk
  | cons k ks' =>
    dsimp only at hchk
    by_cases hok : (checkOneEq fam g cp d1 d2 k ls).1 = true
    · exact ⟨k, ls, hok⟩
    · simp [hok] at hchk

private def checkD1sSqrt (fam g cp sf : ℕ) : ℕ → List ℕ → List LatCert →
    Option (List ℕ × List LatCert)
  | 0, ks, ls => some (ks, ls)
  | d + 1, ks, ls =>
    if (d + 1) * (d + 1) > sf || sf % (d + 1) != 0 then checkD1sSqrt fam g cp sf d ks ls
    else
      let q := sf / (d + 1)
      match checkPair fam g cp (d + 1) q ks ls with
      | none => none
      | some (ks1, ls1) =>
        if d + 1 == q then checkD1sSqrt fam g cp sf d ks1 ls1
        else
          match checkPair fam g cp q (d + 1) ks1 ls1 with
          | none => none
          | some (ks2, ls2) => checkD1sSqrt fam g cp sf d ks2 ls2

private theorem checkD1sSqrt_sound (fam g cp sf : ℕ) :
    ∀ (fuel : ℕ) (ks : List ℕ) (ls : List LatCert) (res : List ℕ × List LatCert),
      checkD1sSqrt fam g cp sf fuel ks ls = some res →
      ∀ d1 d2 : ℕ, 0 < d1 → 0 < d2 → min d1 d2 ≤ fuel → d1 * d2 = sf →
        (fam = 0 → ¬ p₀ ∣ d2) →
        ∃ (k : ℕ) (ls' : List LatCert), (checkOneEq fam g cp d1 d2 k ls').1 = true
  | 0, _, _, _, _, _, _, _, _, hmin, _, _ => by omega
  | fuel + 1, ks, ls, res, hchk, d1, d2, hd1p, hd2p, hmin, hmul, hnp => by
    unfold checkD1sSqrt at hchk
    by_cases hf : min d1 d2 = fuel + 1
    · have hle_sf : ¬ (fuel + 1) * (fuel + 1) > sf := by
        have h1 : min d1 d2 * min d1 d2 ≤ d1 * d2 := Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)
        rw [hf, hmul] at h1; omega
      have hmod0 : sf % (fuel + 1) = 0 := by
        rcases min_choice d1 d2 with h1 | h2
        · rw [h1] at hf; exact Nat.mod_eq_zero_of_dvd ⟨d2, by rw [← hmul, hf]⟩
        · rw [h2] at hf; exact Nat.mod_eq_zero_of_dvd ⟨d1, by rw [← hmul, hf]; ring⟩
      have hcond : (decide ((fuel + 1) * (fuel + 1) > sf) || (sf % (fuel + 1) != 0)) = false := by
        simp [hle_sf, hmod0]
      rw [hcond] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      cases hp1 : checkPair fam g cp (fuel + 1) (sf / (fuel + 1)) ks ls with
      | none => rw [hp1] at hchk; simp at hchk
      | some p1 =>
        rw [hp1] at hchk
        rcases min_choice d1 d2 with h1 | h2
        · have hd1eq : d1 = fuel + 1 := by omega
          have hd2eq : sf / (fuel + 1) = d2 := by
            rw [← hmul, hd1eq]; exact Nat.mul_div_cancel_left d2 (by omega)
          have hp1' : checkPair fam g cp d1 d2 ks ls = some p1 := by
            rw [hd1eq, ← hd2eq]; exact hp1
          exact checkPair_sound fam g cp d1 d2 ks ls p1 hp1' hnp
        · have hd2eq : d2 = fuel + 1 := by omega
          have hd1eq : sf / (fuel + 1) = d1 := by
            rw [← hmul, hd2eq, mul_comm]; exact Nat.mul_div_cancel_left d1 (by omega)
          by_cases heq : fuel + 1 = sf / (fuel + 1)
          · have h1 : d1 = fuel + 1 := by rw [← hd1eq, ← heq]
            have h2 : sf / (fuel + 1) = fuel + 1 := heq.symm
            have hp1' : checkPair fam g cp d1 d2 ks ls = some p1 := by
              rw [h1, hd2eq]; rwa [h2] at hp1
            exact checkPair_sound fam g cp d1 d2 ks ls p1 hp1' hnp
          · have hbeq : ((fuel + 1) == sf / (fuel + 1)) = false := beq_false_of_ne heq
            rw [hbeq] at hchk; dsimp only [Bool.false_eq_true, ↓reduceIte] at hchk
            cases hp2 : checkPair fam g cp (sf / (fuel + 1)) (fuel + 1) p1.1 p1.2 with
            | none => rw [hp2] at hchk; simp at hchk
            | some p2 =>
              have hp2' : checkPair fam g cp d1 d2 p1.1 p1.2 = some p2 := by
                rw [← hd1eq, hd2eq]; exact hp2
              exact checkPair_sound fam g cp d1 d2 p1.1 p1.2 p2 hp2' hnp
    · have hle : min d1 d2 ≤ fuel := by omega
      by_cases hcond : (decide ((fuel + 1) * (fuel + 1) > sf) || (sf % (fuel + 1) != 0)) = true
      · rw [hcond] at hchk; simp only [↓reduceIte] at hchk
        exact checkD1sSqrt_sound fam g cp sf fuel ks ls res hchk d1 d2 hd1p hd2p hle hmul hnp
      · have hcondF : (decide ((fuel + 1) * (fuel + 1) > sf) || (sf % (fuel + 1) != 0)) = false :=
          Bool.eq_false_iff.mpr hcond
        rw [hcondF] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
        cases hp1 : checkPair fam g cp (fuel + 1) (sf / (fuel + 1)) ks ls with
        | none => rw [hp1] at hchk; simp at hchk
        | some p1 =>
          rw [hp1] at hchk
          by_cases heq : fuel + 1 = sf / (fuel + 1)
          · have hbeq : ((fuel + 1) == sf / (fuel + 1)) = true := beq_iff_eq.mpr heq
            rw [hbeq] at hchk; dsimp only [↓reduceIte] at hchk
            exact checkD1sSqrt_sound fam g cp sf fuel p1.1 p1.2 res hchk d1 d2 hd1p hd2p hle hmul hnp
          · have hbeq : ((fuel + 1) == sf / (fuel + 1)) = false := beq_false_of_ne heq
            rw [hbeq] at hchk; dsimp only [Bool.false_eq_true, ↓reduceIte] at hchk
            cases hp2 : checkPair fam g cp (sf / (fuel + 1)) (fuel + 1) p1.1 p1.2 with
            | none => rw [hp2] at hchk; simp at hchk
            | some p2 =>
              rw [hp2] at hchk
              exact checkD1sSqrt_sound fam g cp sf fuel p2.1 p2.2 res hchk d1 d2 hd1p hd2p hle hmul hnp

private def checkGsSqrt (fam num sf sroot : ℕ) : ℕ → List ℕ → List LatCert →
    Option (List ℕ × List LatCert)
  | 0, ks, ls => some (ks, ls)
  | g + 1, ks, ls =>
    if (g + 1) * (g + 1) > num || num % (g + 1) != 0 then checkGsSqrt fam num sf sroot g ks ls
    else
      let cp := num / (g + 1)
      match checkD1sSqrt fam (g + 1) cp sf sroot ks ls with
      | none => none
      | some (ks1, ls1) =>
        if g + 1 == cp then checkGsSqrt fam num sf sroot g ks1 ls1
        else
          match checkD1sSqrt fam cp (g + 1) sf sroot ks1 ls1 with
          | none => none
          | some (ks2, ls2) => checkGsSqrt fam num sf sroot g ks2 ls2

private theorem checkGsSqrt_sound (fam num sf sroot : ℕ)
    (hsr : sf < (sroot + 1) * (sroot + 1)) :
    ∀ (fuel : ℕ) (ks : List ℕ) (ls : List LatCert) (res : List ℕ × List LatCert),
      checkGsSqrt fam num sf sroot fuel ks ls = some res →
      ∀ g cp d1 d2 : ℕ, 0 < g → 0 < cp → min g cp ≤ fuel → g * cp = num →
        0 < d1 → 0 < d2 → d1 * d2 = sf → (fam = 0 → ¬ p₀ ∣ d2) →
        ∃ (k : ℕ) (ls' : List LatCert), (checkOneEq fam g cp d1 d2 k ls').1 = true
  | 0, _, _, _, _, _, _, _, _, _, _, hmin, _, _, _, _, _ => by omega
  | fuel + 1, ks, ls, res, hchk, g, cp, d1, d2, hgp, hcpp, hmin, hgmul, hd1p, hd2p, hdmul, hnp => by
    have hd_min : min d1 d2 ≤ sroot := by
      have : min d1 d2 * min d1 d2 ≤ d1 * d2 := Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)
      have : min d1 d2 < sroot + 1 := lt_of_sq_lt_sq_nat (by rw [sq, sq]; omega)
      omega
    unfold checkGsSqrt at hchk
    by_cases hf : min g cp = fuel + 1
    · have hle_num : ¬ (fuel + 1) * (fuel + 1) > num := by
        have h1 : min g cp * min g cp ≤ g * cp := Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)
        rw [hf, hgmul] at h1; omega
      have hmod0 : num % (fuel + 1) = 0 := by
        rcases min_choice g cp with h1 | h2
        · rw [h1] at hf; exact Nat.mod_eq_zero_of_dvd ⟨cp, by rw [← hgmul, hf]⟩
        · rw [h2] at hf; exact Nat.mod_eq_zero_of_dvd ⟨g, by rw [← hgmul, hf]; ring⟩
      have hcond : (decide ((fuel + 1) * (fuel + 1) > num) || (num % (fuel + 1) != 0)) = false := by
        simp [hle_num, hmod0]
      rw [hcond] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      cases hp1 : checkD1sSqrt fam (fuel + 1) (num / (fuel + 1)) sf sroot ks ls with
      | none => rw [hp1] at hchk; simp at hchk
      | some p1 =>
        rw [hp1] at hchk
        rcases min_choice g cp with h1 | h2
        · have hgeq : g = fuel + 1 := by omega
          have hcpeq : num / (fuel + 1) = cp := by
            rw [← hgmul, hgeq]; exact Nat.mul_div_cancel_left cp (by omega)
          have hp1' : checkD1sSqrt fam g cp sf sroot ks ls = some p1 := by
            rw [hgeq, ← hcpeq]; exact hp1
          exact checkD1sSqrt_sound fam g cp sf sroot ks ls p1 hp1' d1 d2 hd1p hd2p hd_min hdmul hnp
        · have hcpeq : cp = fuel + 1 := by omega
          have hgeq : num / (fuel + 1) = g := by
            rw [← hgmul, hcpeq, mul_comm]; exact Nat.mul_div_cancel_left g (by omega)
          by_cases heq : fuel + 1 = num / (fuel + 1)
          · have h1 : g = fuel + 1 := by rw [← hgeq, ← heq]
            have h2 : num / (fuel + 1) = fuel + 1 := heq.symm
            have hp1' : checkD1sSqrt fam g cp sf sroot ks ls = some p1 := by
              rw [h1, hcpeq]; rwa [h2] at hp1
            exact checkD1sSqrt_sound fam g cp sf sroot ks ls p1 hp1' d1 d2 hd1p hd2p hd_min hdmul hnp
          · have hbeq : ((fuel + 1) == num / (fuel + 1)) = false := beq_false_of_ne heq
            rw [hbeq] at hchk; dsimp only [Bool.false_eq_true, ↓reduceIte] at hchk
            cases hp2 : checkD1sSqrt fam (num / (fuel + 1)) (fuel + 1) sf sroot p1.1 p1.2 with
            | none => rw [hp2] at hchk; simp at hchk
            | some p2 =>
              have hp2' : checkD1sSqrt fam g cp sf sroot p1.1 p1.2 = some p2 := by
                rw [← hgeq, hcpeq]; exact hp2
              exact checkD1sSqrt_sound fam g cp sf sroot p1.1 p1.2 p2 hp2' d1 d2 hd1p hd2p hd_min hdmul hnp
    · have hle : min g cp ≤ fuel := by omega
      by_cases hcond : (decide ((fuel + 1) * (fuel + 1) > num) || (num % (fuel + 1) != 0)) = true
      · rw [hcond] at hchk; simp only [↓reduceIte] at hchk
        exact checkGsSqrt_sound fam num sf sroot hsr fuel ks ls res hchk g cp d1 d2
          hgp hcpp hle hgmul hd1p hd2p hdmul hnp
      · have hcondF : (decide ((fuel + 1) * (fuel + 1) > num) || (num % (fuel + 1) != 0)) = false :=
          Bool.eq_false_iff.mpr hcond
        rw [hcondF] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
        cases hp1 : checkD1sSqrt fam (fuel + 1) (num / (fuel + 1)) sf sroot ks ls with
        | none => rw [hp1] at hchk; simp at hchk
        | some p1 =>
          rw [hp1] at hchk
          by_cases heq : fuel + 1 = num / (fuel + 1)
          · have hbeq : ((fuel + 1) == num / (fuel + 1)) = true := beq_iff_eq.mpr heq
            rw [hbeq] at hchk; dsimp only [↓reduceIte] at hchk
            exact checkGsSqrt_sound fam num sf sroot hsr fuel p1.1 p1.2 res hchk g cp d1 d2
              hgp hcpp hle hgmul hd1p hd2p hdmul hnp
          · have hbeq : ((fuel + 1) == num / (fuel + 1)) = false := beq_false_of_ne heq
            rw [hbeq] at hchk; dsimp only [Bool.false_eq_true, ↓reduceIte] at hchk
            cases hp2 : checkD1sSqrt fam (num / (fuel + 1)) (fuel + 1) sf sroot p1.1 p1.2 with
            | none => rw [hp2] at hchk; simp at hchk
            | some p2 =>
              rw [hp2] at hchk
              exact checkGsSqrt_sound fam num sf sroot hsr fuel p2.1 p2.2 res hchk g cp d1 d2
                hgp hcpp hle hgmul hd1p hd2p hdmul hnp

private structure WCert where
  w : ℕ
  nqr : Bool
  sf : ℕ
  rt : ℕ
  ks : List ℕ
  ls : List LatCert

private def checkWCert (fam : ℕ) (wc : WCert) : Bool :=
  let mult := if fam == 0 then p₀ + wc.w else wc.w
  let num := if fam == 0 then wc.w else p₀ + wc.w
  0 < wc.sf && 0 < wc.rt && wc.sf ≤ 212 && wc.rt < q₀ &&
  wc.sf * wc.rt * wc.rt == mult && isSqfreeSmall wc.sf &&
  (if wc.nqr then
      powMod ((p₀ * mult) % q₀) ((q₀ - 1) / 2) q₀ == q₀ - 1
   else
      match checkGsSqrt fam num wc.sf 14 11 wc.ks wc.ls with
      | some ([], []) => num < 144
      | _ => false)

private theorem checkWCert_elim (fam : ℕ) (wc : WCert)
    (hfam : fam = 0 ∨ fam = 1 ∨ fam = 2)
    (hchk : checkWCert fam wc = true)
    (a b g cp t : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) (hcp : 0 < cp)
    (hcop : Nat.Coprime a b)
    (hgmul : g * cp = if fam = 0 then wc.w else p₀ + wc.w)
    (hsq : a * b * (if fam = 0 then p₀ + wc.w else wc.w) = t ^ 2)
    (hEq : (if fam = 0 then (p₀ : ℤ) * (a : ℤ) + (b : ℤ)
            else if fam = 1 then (b : ℤ) - (p₀ : ℤ) * (a : ℤ)
            else (p₀ : ℤ) * (b : ℤ) - (a : ℤ)) = (cp : ℤ) * (q₀ : ℤ))
    (hnp_b : fam = 0 → ¬ p₀ ∣ b)
    (hbd : if fam = 0 then g * a < q₀ ∧ g * b < p₀ * q₀
           else if fam = 1 then g * a < q₀
           else g * a < p₀ * q₀) : False := by
  unfold checkWCert at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hsf_p, hrt_p⟩, hsf_le⟩, hrt_lt⟩, hsw_eq⟩, hsqf_b⟩, hrest⟩
  have hsw : wc.sf * wc.rt ^ 2 = (if fam = 0 then p₀ + wc.w else wc.w) := by
    have : (if fam == 0 then p₀ + wc.w else wc.w) = (if fam = 0 then p₀ + wc.w else wc.w) := by
      rcases hfam with rfl | rfl | rfl <;> rfl
    rw [← this]; linarith [sq wc.rt]
  have hsqf : Squarefree wc.sf := isSqfreeSmall_sound wc.sf (by omega) hsqf_b
  obtain ⟨d1, d2, X, Y, hd1p, hd2p, hXp, hYp, hdmul, ha_eq, hb_eq⟩ :=
    sq_decomp_triple ha hb hsf_p hrt_p hcop hsw hsqf hsq
  have hcopXY : Nat.Coprime X Y :=
    (hcop.coprime_dvd_left ⟨d1 * X, by rw [ha_eq]; ring⟩).coprime_dvd_right ⟨d2 * Y, by rw [hb_eq]; ring⟩
  -- For fam = 0, equation is (p₀*d1)*X^2 + d2*Y^2 = cp*q₀ (vars X, Y).
  -- For fam = 1, equation is d2*Y^2 - (p₀*d1)*X^2 = cp*q₀ (vars Y, X!).
  -- For fam = 2, equation is (p₀*d2)*Y^2 - d1*X^2 = cp*q₀ (vars Y, X!).
  have hEq' : (famA fam d1 d2 : ℤ) * ((if fam = 0 then X else Y) : ℤ) ^ 2 +
      famSig fam * (famB fam d1 d2 : ℤ) * ((if fam = 0 then Y else X) : ℤ) ^ 2 =
      (cp : ℤ) * (q₀ : ℤ) := by
    rcases hfam with rfl | rfl | rfl <;>
      simp only [famA, famB, famSig, ↓reduceIte, beq_self_eq_true,
        show (1 == 0) = false by decide, show (2 == 0) = false by decide,
        show (2 == 1) = false by decide, Bool.false_eq_true,
        show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
        show (2 : ℕ) ≠ 1 by decide] at hEq ⊢ <;>
      rw [ha_eq, hb_eq] at hEq <;> push_cast at hEq ⊢ <;> linarith
  have hcop' : Nat.Coprime (if fam = 0 then X else Y) (if fam = 0 then Y else X) := by
    rcases hfam with rfl | rfl | rfl
    · simpa using hcopXY
    · simpa using hcopXY.symm
    · simpa using hcopXY.symm
  have hX' : 0 < (if fam = 0 then X else Y) := by rcases hfam with rfl | rfl | rfl <;> simpa
  have hY' : 0 < (if fam = 0 then Y else X) := by rcases hfam with rfl | rfl | rfl <;> simpa
  have hbd' : if fam = 0 then g * d1 * (if fam = 0 then X else Y) ^ 2 < q₀ ∧
                  g * d2 * (if fam = 0 then Y else X) ^ 2 < p₀ * q₀
              else if fam = 1 then g * d1 * (if fam = 0 then Y else X) ^ 2 < q₀
              else g * d1 * (if fam = 0 then Y else X) ^ 2 < p₀ * q₀ := by
    rcases hfam with rfl | rfl | rfl
    · simp only [↓reduceIte] at hbd ⊢; rw [ha_eq, hb_eq] at hbd; exact ⟨by linarith, by linarith⟩
    · simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at hbd ⊢; rw [ha_eq] at hbd; linarith
    · simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hbd ⊢
      rw [ha_eq] at hbd; linarith
  have hnp_d2 : fam = 0 → ¬ p₀ ∣ d2 := fun h0 hp =>
    hnp_b h0 (hb_eq ▸ dvd_mul_of_dvd_left hp (Y ^ 2))
  by_cases hnqr : wc.nqr = true
  · simp only [hnqr, ↓reduceIte, beq_iff_eq] at hrest
    have hpow : powMod ((p₀ * (if fam = 0 then p₀ + wc.w else wc.w)) % q₀) ((q₀ - 1) / 2) q₀ = q₀ - 1 := by
      rcases hfam with rfl | rfl | rfl <;> simpa using hrest
    have hsig : famSig fam = 1 ∨ famSig fam = -1 := by
      rcases hfam with rfl | rfl | rfl <;> simp [famSig]
    have hAB_eq : famA fam d1 d2 * famB fam d1 d2 * wc.rt ^ 2 =
        p₀ * (if fam = 0 then p₀ + wc.w else wc.w) := by
      rcases hfam with rfl | rfl | rfl <;>
        simp only [famA, famB, ↓reduceIte, beq_self_eq_true,
          show (1 == 0) = false by decide, show (2 == 0) = false by decide,
          show (2 == 1) = false by decide, Bool.false_eq_true,
          show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide] at hsw ⊢ <;>
        rw [← hsw, ← hdmul] <;> ring
    have hA_nq : ¬ q₀ ∣ famA fam d1 d2 := fun hd => by
      have hle : q₀ ≤ famA fam d1 d2 := Nat.le_of_dvd (by
        have hp : 0 < p₀ := p₀_prime.pos
        rcases hfam with rfl | rfl | rfl <;> simp only [famA, ↓reduceIte, beq_self_eq_true,
          show (1 == 0) = false by decide, show (2 == 0) = false by decide,
          show (2 == 1) = false by decide, Bool.false_eq_true] <;> positivity) hd
      have hd1_le : d1 ≤ wc.sf := Nat.le_of_dvd hsf_p ⟨d2, hdmul.symm⟩
      have hd2_le : d2 ≤ wc.sf := Nat.le_of_dvd hsf_p ⟨d1, by linarith⟩
      have hp0_eq : p₀ = 71 := rfl
      have hq0_gt : 71 * 212 < q₀ := by decide
      rcases hfam with rfl | rfl | rfl <;>
        simp only [famA, ↓reduceIte, beq_self_eq_true,
          show (1 == 0) = false by decide, show (2 == 0) = false by decide,
          show (2 == 1) = false by decide, Bool.false_eq_true] at hle
      · have : p₀ * d1 ≤ 71 * 212 := Nat.mul_le_mul (by omega) (by omega); omega
      · omega
      · have : p₀ * d2 ≤ 71 * 212 := Nat.mul_le_mul (by omega) (by omega); omega
    have hnotboth : ¬ (q₀ ∣ (if fam = 0 then X else Y) ∧ q₀ ∣ (if fam = 0 then Y else X)) := by
      rintro ⟨h1, h2⟩
      have hd1' : q₀ ∣ 1 := hcop'.gcd_eq_one ▸ Nat.dvd_gcd h1 h2
      have hle1 : q₀ ≤ 1 := Nat.le_of_dvd (by decide) hd1'
      have hgt1 : 1 < q₀ := by decide
      omega
    have hEq'' : (famA fam d1 d2 : ℤ) * ((if fam = 0 then X else Y : ℕ) : ℤ) ^ 2 +
        famSig fam * (famB fam d1 d2 : ℤ) * ((if fam = 0 then Y else X : ℕ) : ℤ) ^ 2 =
        (cp : ℤ) * (q₀ : ℤ) := by
      rcases hfam with rfl | rfl | rfl <;> simpa using hEq'
    exact nqr_q_from_mult (famA fam d1 d2) (famB fam d1 d2) cp
      (if fam = 0 then p₀ + wc.w else wc.w) wc.rt (famSig fam) _ _ hsig hEq'' hAB_eq
      hA_nq hnotboth hpow
  · simp only [Bool.not_eq_true] at hnqr
    simp only [hnqr, Bool.false_eq_true, ↓reduceIte] at hrest
    have hnum_eq : (if fam == 0 then wc.w else p₀ + wc.w) = (if fam = 0 then wc.w else p₀ + wc.w) := by
      rcases hfam with rfl | rfl | rfl <;> rfl
    rw [← hnum_eq] at hrest
    cases hgs : checkGsSqrt fam (if fam == 0 then wc.w else p₀ + wc.w) wc.sf 14 11 wc.ks wc.ls with
    | none => rw [hgs] at hrest; simp at hrest
    | some p =>
      rw [hgs] at hrest
      have hnum_lt : (if fam == 0 then wc.w else p₀ + wc.w) < 144 := by
        cases p with
        | mk ks1 ls1 =>
          cases ks1 <;> cases ls1 <;> simp_all
      have hgmul' : g * cp = if fam == 0 then wc.w else p₀ + wc.w := by
        rcases hfam with rfl | rfl | rfl <;> simpa using hgmul
      have hg_min : min g cp ≤ 11 := by
        have h1 : min g cp * min g cp ≤ g * cp := Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)
        have h2 : min g cp < 12 := lt_of_sq_lt_sq_nat (by rw [sq, sq]; omega)
        omega
      have hsr : wc.sf < (14 + 1) * (14 + 1) := by omega
      obtain ⟨k, ls', hkeq⟩ := checkGsSqrt_sound fam (if fam == 0 then wc.w else p₀ + wc.w) wc.sf 14
        hsr 11 wc.ks wc.ls p hgs g cp d1 d2 hg hcp hg_min hgmul' hd1p hd2p hdmul hnp_d2
      have hEq'' : (famA fam d1 d2 : ℤ) * ((if fam = 0 then X else Y : ℕ) : ℤ) ^ 2 +
          famSig fam * (famB fam d1 d2 : ℤ) * ((if fam = 0 then Y else X : ℕ) : ℤ) ^ 2 =
          (cp : ℤ) * (q₀ : ℤ) := by
        rcases hfam with rfl | rfl | rfl <;> simpa using hEq'
      exact checkOneEq_sound fam g cp d1 d2 _ _ k ls' hfam hg hd1p hd2p hX' hY' hEq'' hcop' hbd' hkeq

/-! ## Elementary cases: primes ≡ 5, 7 (mod 8), k = n, and k + m = n -/

set_option maxHeartbeats 800000 in
private theorem not_attained_prime_5_7_mod8 {r : ℕ} (hr : r.Prime)
    (hmod : r % 8 = 5 ∨ r % 8 = 7) : ¬ OMA.S_oeis_a401194.Attained r := by
  rintro ⟨k, m, area, hm_pos, hmk, hkn, hEq⟩
  have hr5 : 5 ≤ r := by have := hr.two_le; omega
  by_cases hkr : k = r
  · rw [hkr] at hEq hmk
    have hmul : r ^ 2 * (m * (2 * r + m)) = area ^ 2 := by linarith
    obtain ⟨y, hy⟩ := (Nat.pow_dvd_pow_iff (by omega : 2 ≠ 0)).mp
      (⟨m * (2 * r + m), hmul.symm⟩ : r ^ 2 ∣ area ^ 2)
    have hmy : m * (2 * r + m) = y ^ 2 :=
      Nat.eq_of_mul_eq_mul_left (pow_pos hr.pos 2) (by rw [hmul, hy]; ring)
    set d := Nat.gcd m (2 * r + m)
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ hm_pos
    have hdm_eq : m = d * (m / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m (2 * r + m))).symm
    have hds_eq : 2 * r + m = d * ((2 * r + m) / d) :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right m (2 * r + m))).symm
    have hd_dvd_2r : d ∣ 2 * r :=
      (Nat.dvd_add_left (Nat.gcd_dvd_left m (2 * r + m))).mp (Nat.gcd_dvd_right m (2 * r + m))
    have hdm_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm_pos (Nat.gcd_dvd_left m (2 * r + m))) hd_pos
    have hds_pos : 0 < (2 * r + m) / d := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right m (2 * r + m))) hd_pos
    obtain ⟨y1, hy1⟩ := (Nat.pow_dvd_pow_iff (by omega : 2 ≠ 0)).mp
      (⟨(m / d) * ((2 * r + m) / d), by
        calc y ^ 2 = m * (2 * r + m) := hmy.symm
          _ = (d * (m / d)) * (d * ((2 * r + m) / d)) := by
              congr 1
          _ = d ^ 2 * ((m / d) * ((2 * r + m) / d)) := by ring⟩ : d ^ 2 ∣ y ^ 2)
    have hms1 : (m / d) * ((2 * r + m) / d) = y1 ^ 2 :=
      Nat.eq_of_mul_eq_mul_left (pow_pos hd_pos 2) (by
        calc d ^ 2 * ((m / d) * ((2 * r + m) / d))
            = (d * (m / d)) * (d * ((2 * r + m) / d)) := by ring
          _ = m * (2 * r + m) := by rw [← hdm_eq, ← hds_eq]
          _ = y ^ 2 := hmy
          _ = d ^ 2 * y1 ^ 2 := by rw [hy1]; ring)
    obtain ⟨a, b, hap, hbp, hae, hbe⟩ :=
      sq_of_coprime_mul hdm_pos hds_pos (Nat.coprime_div_gcd_div_gcd hd_pos) hms1
    have hm_eq : m = d * a ^ 2 := by rw [← hae]; exact hdm_eq
    have hs_eq : 2 * r + m = d * b ^ 2 := by rw [← hbe]; exact hds_eq
    have hdiff : d * (b ^ 2 - a ^ 2) = 2 * r := by
      have : d * (b ^ 2 - a ^ 2) = d * b ^ 2 - d * a ^ 2 := Nat.mul_sub _ _ _
      omega
    have hab_lt : a < b := by
      by_contra hle
      have : d * (b ^ 2 - a ^ 2) = 0 := by
        rw [Nat.sub_eq_zero_of_le (Nat.pow_le_pow_left (by omega : b ≤ a) 2), mul_zero]
      omega
    have hd_cases : d = 1 ∨ d = 2 ∨ d = r ∨ d = 2 * r := by
      by_cases h2d : 2 ∣ d
      · obtain ⟨e, he⟩ := h2d
        have he_dvd : e ∣ r := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 2) (he ▸ hd_dvd_2r)
        rcases (Nat.dvd_prime hr).mp he_dvd with he1 | her
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (Or.inr (by omega)))
      · have hd_r : d ∣ r :=
          ((prime_2.coprime_iff_not_dvd.mpr h2d).symm).dvd_of_dvd_mul_left hd_dvd_2r
        rcases (Nat.dvd_prime hr).mp hd_r with hd1 | hdr
        · exact Or.inl hd1
        · exact Or.inr (Or.inr (Or.inl hdr))
    rcases hd_cases with hd1 | hd2 | hdr | hd2r
    · rw [hd1] at hdiff; simp only [one_mul] at hdiff
      have hfac : (b - a) * (b + a) = 2 * r := by
        have hba : (b - a) * (b + a) = b ^ 2 - a ^ 2 := by
          zify [le_of_lt hab_lt, Nat.pow_le_pow_left (le_of_lt hab_lt) 2]; ring
        rw [hba]; exact hdiff
      by_cases ho : (b - a) % 2 = 0
      · have h4 : 4 ∣ (b - a) * (b + a) := by
          have h1 : 2 ∣ b - a := by omega
          have h2 : 2 ∣ b + a := by omega
          exact Nat.mul_dvd_mul h1 h2
        rw [hfac] at h4; have := hr.eq_two_or_odd.resolve_left (by omega); omega
      · have hodd : ((b - a) * (b + a)) % 2 = 1 := by
          rw [Nat.mul_mod]; have : (b + a) % 2 = 1 := by omega
          rw [this]; omega
        rw [hfac] at hodd; omega
    · rw [hd2] at hdiff hm_eq
      have hba : b ^ 2 - a ^ 2 = r := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) hdiff
      have hfac : (b - a) * (b + a) = r := by
        have : (b - a) * (b + a) = b ^ 2 - a ^ 2 := by
          zify [le_of_lt hab_lt, Nat.pow_le_pow_left (le_of_lt hab_lt) 2]; ring
        rw [this]; exact hba
      rcases (Nat.dvd_prime hr).mp ⟨b + a, hfac.symm⟩ with hba1 | hbar
      · have hbp' : b + a = r := by rw [hba1, one_mul] at hfac; exact hfac
        have : 2 * a + 1 = r := by omega
        have : 2 * a ^ 2 ≤ r := by linarith
        nlinarith
      · rw [hbar] at hfac
        have : b + a = 1 := Nat.eq_of_mul_eq_mul_left hr.pos (by linarith)
        omega
    · rw [hdr] at hdiff
      have hba : b ^ 2 - a ^ 2 = 2 := Nat.eq_of_mul_eq_mul_left hr.pos (by rw [mul_comm 2 r] at hdiff; exact hdiff)
      have hfac : (b - a) * (b + a) = 2 := by
        have : (b - a) * (b + a) = b ^ 2 - a ^ 2 := by
          zify [le_of_lt hab_lt, Nat.pow_le_pow_left (le_of_lt hab_lt) 2]; ring
        rw [this]; exact hba
      have h1 : b - a ≤ 2 := Nat.le_of_dvd (by omega) ⟨b + a, hfac.symm⟩
      have h2 : b - a ≥ 1 := by omega
      interval_cases (b - a) <;> omega
    · rw [hd2r] at hm_eq
      have : 2 * r * a ^ 2 ≤ r := by linarith
      nlinarith
  · have hkl : k < r := by omega
    have hnk : ¬ r ∣ k := fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
    have hnm : ¬ r ∣ m := fun hd => by have := Nat.le_of_dvd hm_pos hd; omega
    have hr_dvd_s : r ∣ r + k + m := by
      have h2 : r ∣ area := hr.dvd_of_dvd_pow (⟨k * m * (r + k + m), by rw [← hEq]; ring⟩ : r ∣ area ^ 2)
      have h3 : r * r ∣ area ^ 2 := by rw [← sq]; exact pow_dvd_pow_of_dvd h2 2
      have h4 : r ∣ k * m * (r + k + m) :=
        Nat.dvd_of_mul_dvd_mul_left hr.pos (by
          have : r * (k * m * (r + k + m)) = area ^ 2 := by rw [← hEq]; ring
          rw [this]; exact h3)
      exact (hr.dvd_mul.mp h4).resolve_left (fun h => by
        rcases hr.dvd_mul.mp h with hk | hm
        · exact hnk hk
        · exact hnm hm)
    have hr_dvd_km : r ∣ k + m :=
      (Nat.dvd_add_right (dvd_refl r)).mp (by rwa [show r + (k + m) = r + k + m by omega])
    have hkm : k + m = r := by
      obtain ⟨c, hc⟩ := hr_dvd_km
      have hc1 : c = 1 := by nlinarith
      rw [hc, hc1, mul_one]
    have h2km : r ^ 2 * (2 * k * m) = area ^ 2 := by
      rw [show r + k + m = 2 * r by omega] at hEq; linarith
    obtain ⟨y, hy⟩ := (Nat.pow_dvd_pow_iff (by omega : 2 ≠ 0)).mp
      (⟨2 * k * m, h2km.symm⟩ : r ^ 2 ∣ area ^ 2)
    have h2kmy : 2 * k * m = y ^ 2 :=
      Nat.eq_of_mul_eq_mul_left (pow_pos hr.pos 2) (by rw [h2km, hy]; ring)
    have hcop_km : Nat.Coprime k m := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hg : Nat.gcd k m ∣ r := by
        rw [← hkm]; exact dvd_add (Nat.gcd_dvd_left k m) (Nat.gcd_dvd_right k m)
      rcases (Nat.dvd_prime hr).mp hg with h1 | hr1
      · exact h1
      · exact absurd (hr1 ▸ Nat.gcd_dvd_left k m) hnk
    by_cases hk2 : 2 ∣ k
    · obtain ⟨k1, hk1⟩ := hk2
      have hcop2 : Nat.Coprime (2 * k) m :=
        (prime_2.coprime_iff_not_dvd.mpr (fun h2m => by
          have : 2 ∣ Nat.gcd k m := Nat.dvd_gcd ⟨k1, hk1⟩ h2m
          rw [hcop_km.gcd_eq_one] at this; omega)).mul_left hcop_km
      obtain ⟨a, b, _, _, hae, hbe⟩ := sq_of_coprime_mul (by omega) hm_pos hcop2 h2kmy
      obtain ⟨a1, ha1⟩ := prime_2.dvd_of_dvd_pow (⟨k, by linarith⟩ : 2 ∣ a ^ 2)
      have hsum : 2 * a1 ^ 2 + b ^ 2 = r := by
        have : 2 * k = 4 * a1 ^ 2 := by rw [hae, ha1]; ring
        omega
      have ha1m := sq_mod8_cases a1
      have hbm1 := sq_mod8_odd b (by
        have h1 : (2 * a1 ^ 2 + b ^ 2) % 2 = 1 := by rw [hsum]; omega
        have h2 : b ^ 2 % 2 = 1 := by omega
        by_contra he; have : b = 2 * (b / 2) := by omega
        rw [this] at h2; ring_nf at h2; omega)
      rcases ha1m with h0 | h1 | h4 <;> omega
    · have hm2 : 2 ∣ m := by
        have h2d : 2 ∣ y ^ 2 := ⟨k * m, by linarith⟩
        have h2km2 : 2 ∣ k * m := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 2) (by
          have := pow_dvd_pow_of_dvd (prime_2.dvd_of_dvd_pow h2d) 2
          rwa [sq, ← h2kmy, mul_assoc] at this)
        exact (prime_2.dvd_mul.mp h2km2).resolve_left hk2
      have hcop2 : Nat.Coprime k (2 * m) := by
        rw [mul_comm]; exact hcop_km.mul_right (prime_2.coprime_iff_not_dvd.mpr hk2).symm
      obtain ⟨a, b, _, _, hae, hbe⟩ := sq_of_coprime_mul (by omega) (by omega) hcop2
        (by rw [← h2kmy]; ring : k * (2 * m) = y ^ 2)
      obtain ⟨b1, hb1⟩ := prime_2.dvd_of_dvd_pow (⟨m, by rw [← hbe]⟩ : 2 ∣ b ^ 2)
      have hsum : a ^ 2 + 2 * b1 ^ 2 = r := by
        have h4 : 2 * m = 4 * b1 ^ 2 := by rw [hbe, hb1]; ring
        have hm2b : m = 2 * b1 ^ 2 := by omega
        rw [← hae, ← hm2b]; exact hkm
      have ha_odd : a % 2 = 1 := by
        have hrm2 : r % 2 = 1 := by rcases hmod with h5 | h7 <;> omega
        have h1 : (a ^ 2 + 2 * b1 ^ 2) % 2 = 1 := by rw [hsum]; exact hrm2
        have h2 : a ^ 2 % 2 = 1 := by
          rw [Nat.add_mod] at h1
          have hb0 : (2 * b1 ^ 2) % 2 = 0 := by simp
          rw [hb0] at h1; simpa using h1
        by_contra he
        have he2 : a % 2 = 0 := by omega
        obtain ⟨a0, ha0⟩ : 2 ∣ a := Nat.dvd_of_mod_eq_zero he2
        rw [ha0] at h2
        have hz : (2 * a0) ^ 2 % 2 = 0 := by rw [show (2 * a0) ^ 2 = 2 * (2 * a0 ^ 2) by ring]; simp
        rw [hz] at h2; exact absurd h2 (by decide)
      have ham1 := sq_mod8_odd a ha_odd
      have hb1m := sq_mod8_cases b1
      rcases hb1m with h0 | h1 | h4
      · have : (a ^ 2 + 2 * b1 ^ 2) % 8 = 1 := by
          rw [Nat.add_mod, ham1, Nat.mul_mod, h0]
        rw [hsum] at this; rcases hmod with h5 | h7 <;> omega
      · have : (a ^ 2 + 2 * b1 ^ 2) % 8 = 3 := by
          rw [Nat.add_mod, ham1, Nat.mul_mod, h1]
        rw [hsum] at this; rcases hmod with h5 | h7 <;> omega
      · have : (a ^ 2 + 2 * b1 ^ 2) % 8 = 1 := by
          rw [Nat.add_mod, ham1, Nat.mul_mod, h4]
        rw [hsum] at this; rcases hmod with h5 | h7 <;> omega

private theorem no_k_eq_n (m area : ℕ) (hm_pos : 0 < m) (hmn : m ≤ n₀)
    (hEq : n₀ * n₀ * m * (n₀ + n₀ + m) = area ^ 2) : False := by
  have hmul : n₀ ^ 2 * (m * (2 * n₀ + m)) = area ^ 2 := by linarith
  have hn_pos : 0 < n₀ := by decide
  obtain ⟨y, hy⟩ := (Nat.pow_dvd_pow_iff (by omega : 2 ≠ 0)).mp
    (⟨m * (2 * n₀ + m), hmul.symm⟩ : n₀ ^ 2 ∣ area ^ 2)
  have hmy : m * (2 * n₀ + m) = y ^ 2 :=
    Nat.eq_of_mul_eq_mul_left (pow_pos hn_pos 2) (by rw [hmul, hy]; ring)
  set d := Nat.gcd m (2 * n₀ + m)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ hm_pos
  have hdm_eq : m = d * (m / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m (2 * n₀ + m))).symm
  have hds_eq : 2 * n₀ + m = d * ((2 * n₀ + m) / d) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right m (2 * n₀ + m))).symm
  have hd_dvd_2n : d ∣ 2 * n₀ :=
    (Nat.dvd_add_left (Nat.gcd_dvd_left m _)).mp (Nat.gcd_dvd_right m _)
  have hdm_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm_pos (Nat.gcd_dvd_left m (2 * n₀ + m))) hd_pos
  have hds_pos : 0 < (2 * n₀ + m) / d := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right m (2 * n₀ + m))) hd_pos
  obtain ⟨y1, hy1⟩ := (Nat.pow_dvd_pow_iff (by omega : 2 ≠ 0)).mp
    (⟨(m / d) * ((2 * n₀ + m) / d), by
      calc y ^ 2 = m * (2 * n₀ + m) := hmy.symm
        _ = (d * (m / d)) * (d * ((2 * n₀ + m) / d)) := by
            congr 1
        _ = d ^ 2 * ((m / d) * ((2 * n₀ + m) / d)) := by ring⟩ : d ^ 2 ∣ y ^ 2)
  have hms1 : (m / d) * ((2 * n₀ + m) / d) = y1 ^ 2 :=
    Nat.eq_of_mul_eq_mul_left (pow_pos hd_pos 2) (by
      calc d ^ 2 * ((m / d) * ((2 * n₀ + m) / d))
          = (d * (m / d)) * (d * ((2 * n₀ + m) / d)) := by ring
        _ = m * (2 * n₀ + m) := by rw [← hdm_eq, ← hds_eq]
        _ = y ^ 2 := hmy
        _ = d ^ 2 * y1 ^ 2 := by rw [hy1]; ring)
  obtain ⟨a, b, hap, hbp, hae, hbe⟩ :=
    sq_of_coprime_mul hdm_pos hds_pos (Nat.coprime_div_gcd_div_gcd hd_pos) hms1
  have hm_eq : m = d * a ^ 2 := by rw [← hae]; exact hdm_eq
  have hs_eq : 2 * n₀ + m = d * b ^ 2 := by rw [← hbe]; exact hds_eq
  have hdiff : d * (b ^ 2 - a ^ 2) = 2 * n₀ := by
    have : d * (b ^ 2 - a ^ 2) = d * b ^ 2 - d * a ^ 2 := Nat.mul_sub _ _ _
    omega
  have hab_lt : a < b := by
    by_contra hle
    have : d * (b ^ 2 - a ^ 2) = 0 := by
      rw [Nat.sub_eq_zero_of_le (Nat.pow_le_pow_left (by omega : b ≤ a) 2), mul_zero]
    omega
  have hfac : d * ((b - a) * (b + a)) = 2 * n₀ := by
    have : (b - a) * (b + a) = b ^ 2 - a ^ 2 := by
      zify [le_of_lt hab_lt, Nat.pow_le_pow_left (le_of_lt hab_lt) 2]; ring
    rw [this]; exact hdiff
  have h2d : 2 ∣ d := by
    by_contra hnd
    have h4 : 4 ∣ (b - a) * (b + a) ∨ ((b - a) * (b + a)) % 2 = 1 := by
      by_cases ho : (b - a) % 2 = 0
      · have h1 : 2 ∣ b - a := Nat.dvd_of_mod_eq_zero ho
        have h2 : 2 ∣ b + a := Nat.dvd_of_mod_eq_zero (by omega)
        exact Or.inl (Nat.mul_dvd_mul h1 h2)
      · have hodd2 : (b + a) % 2 = 1 := by omega
        exact Or.inr (by rw [Nat.mul_mod, hodd2]; omega)
    rcases h4 with h4 | hodd
    · have : 4 ∣ 2 * n₀ := hfac ▸ dvd_mul_of_dvd_right h4 d
      have : n₀ % 2 = 1 := by decide
      omega
    · have : (d * ((b - a) * (b + a))) % 2 = 1 := by
        rw [Nat.mul_mod, hodd]; omega
      rw [hfac] at this; omega
  obtain ⟨e, he_eq⟩ := h2d
  rw [he_eq] at hfac hm_eq
  have hba_eq : e * ((b - a) * (b + a)) = p₀ * q₀ :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) (by rw [← n₀_eq]; linarith)
  have h2ea : 2 * e * a ^ 2 ≤ p₀ * q₀ := by rw [← n₀_eq]; linarith
  have hba_div : ∀ u v : ℕ, u * v = p₀ * q₀ → u ≤ v →
      (u = 1 ∧ v = p₀ * q₀) ∨ (u = p₀ ∧ v = q₀) := by
    intro u v huv hle
    have hpu : p₀ ∣ u * v := ⟨q₀, huv⟩
    have hqu : q₀ ∣ u * v := ⟨p₀, by rw [huv, mul_comm]⟩
    have hcop_pq : Nat.Coprime p₀ q₀ := p₀_prime.coprime_iff_not_dvd.mpr (by decide)
    rcases p₀_prime.dvd_mul.mp hpu with hpu1 | hpv1
    · rcases q₀_prime.dvd_mul.mp hqu with hqu1 | hqv1
      · have hle_u : p₀ * q₀ ≤ u :=
          Nat.le_of_dvd (Nat.pos_of_mul_pos_right (huv.symm ▸ (by decide : 0 < p₀ * q₀)))
            (hcop_pq.mul_dvd_of_dvd_of_dvd hpu1 hqu1)
        have hge_v : p₀ * q₀ ≤ v := le_trans hle_u hle
        have hsq : (p₀ * q₀) * (p₀ * q₀) ≤ p₀ * q₀ := by
          calc (p₀ * q₀) * (p₀ * q₀) ≤ u * v := Nat.mul_le_mul hle_u hge_v
            _ = p₀ * q₀ := huv
        exact absurd hsq (by decide)
      · obtain ⟨u1, hu1⟩ := hpu1; obtain ⟨v1, hv1⟩ := hqv1
        have h1 : u1 * v1 = 1 := Nat.eq_of_mul_eq_mul_left (by decide : 0 < p₀ * q₀) (by
          calc p₀ * q₀ * (u1 * v1) = (p₀ * u1) * (q₀ * v1) := by ring
            _ = u * v := by rw [← hu1, ← hv1]
            _ = p₀ * q₀ * 1 := by rw [huv, mul_one])
        exact Or.inr ⟨by rw [hu1, Nat.eq_one_of_mul_eq_one_right h1, mul_one],
                      by rw [hv1, Nat.eq_one_of_mul_eq_one_left h1, mul_one]⟩
    · rcases q₀_prime.dvd_mul.mp hqu with hqu1 | hqv1
      · obtain ⟨u1, hu1⟩ := hqu1; obtain ⟨v1, hv1⟩ := hpv1
        have h1 : u1 * v1 = 1 := Nat.eq_of_mul_eq_mul_left (by decide : 0 < p₀ * q₀) (by
          calc p₀ * q₀ * (u1 * v1) = (q₀ * u1) * (p₀ * v1) := by ring
            _ = u * v := by rw [← hu1, ← hv1]
            _ = p₀ * q₀ * 1 := by rw [huv, mul_one])
        have : q₀ ≤ p₀ := by
          rw [hu1, Nat.eq_one_of_mul_eq_one_right h1, mul_one,
              hv1, Nat.eq_one_of_mul_eq_one_left h1, mul_one] at hle; exact hle
        exact absurd this (by decide)
      · obtain ⟨v1, hv1⟩ := hcop_pq.mul_dvd_of_dvd_of_dvd hpv1 hqv1
        have h1 : u * v1 = 1 := Nat.eq_of_mul_eq_mul_left (by decide : 0 < p₀ * q₀) (by
          calc p₀ * q₀ * (u * v1) = u * (p₀ * q₀ * v1) := by ring
            _ = u * v := by rw [← hv1]
            _ = p₀ * q₀ * 1 := by rw [huv, mul_one])
        exact Or.inl ⟨Nat.eq_one_of_mul_eq_one_right h1,
                      by rw [hv1, Nat.eq_one_of_mul_eq_one_left h1, mul_one]⟩
  have he_cases : e = 1 ∨ e = p₀ ∨ e = q₀ ∨ e = p₀ * q₀ := by
    by_cases hle : e ≤ (b - a) * (b + a)
    · rcases hba_div e _ hba_eq hle with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · rcases hba_div ((b - a) * (b + a)) e (by rw [mul_comm]; exact hba_eq) (Nat.le_of_not_le hle)
        with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inr (Or.inl rfl))
  rcases he_cases with rfl | rfl | rfl | rfl
  · simp only [one_mul] at hba_eq
    rcases hba_div (b - a) (b + a) hba_eq (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ha_val : a = 8461943362089 := by
        have : 2 * a + 1 = 16923886724179 := by
          have : p₀ * q₀ = 16923886724179 := by norm_num [p₀, q₀]
          omega
        omega
      rw [ha_val] at h2ea; norm_num [p₀, q₀] at h2ea
    · have ha_val : a = 119182300839 := by
        have hpv : p₀ = 71 := rfl
        have hqv : q₀ = 238364601749 := rfl
        omega
      rw [ha_val] at h2ea; norm_num [p₀, q₀] at h2ea
  · have hba : (b - a) * (b + a) = q₀ := Nat.eq_of_mul_eq_mul_left p₀_prime.pos hba_eq
    have h1 : b - a = 1 ∧ b + a = q₀ := by
      rcases (Nat.dvd_prime q₀_prime).mp ⟨b + a, hba.symm⟩ with h | h
      · exact ⟨h, by rw [h, one_mul] at hba; exact hba⟩
      · rw [h] at hba
        have hba1 : b + a = 1 := Nat.eq_of_mul_eq_mul_left q₀_prime.pos (by linarith)
        omega
    have ha_val : a = 119182300874 := by
      have hqv : q₀ = 238364601749 := rfl; omega
    rw [ha_val] at h2ea; norm_num [p₀, q₀] at h2ea
  · have hba : (b - a) * (b + a) = p₀ :=
      Nat.eq_of_mul_eq_mul_left q₀_prime.pos (by rw [mul_comm p₀ q₀] at hba_eq; exact hba_eq)
    have h1 : b - a = 1 ∧ b + a = p₀ := by
      rcases (Nat.dvd_prime p₀_prime).mp ⟨b + a, hba.symm⟩ with h | h
      · exact ⟨h, by rw [h, one_mul] at hba; exact hba⟩
      · rw [h] at hba
        have hba1 : b + a = 1 := Nat.eq_of_mul_eq_mul_left p₀_prime.pos (by linarith)
        omega
    have ha_val : a = 35 := by have : p₀ = 71 := rfl; omega
    have hle_p : 2 * a ^ 2 ≤ p₀ :=
      Nat.le_of_mul_le_mul_left (by linarith : q₀ * (2 * a ^ 2) ≤ q₀ * p₀) q₀_prime.pos
    rw [ha_val] at hle_p; norm_num [p₀] at hle_p
  · have hle1 : 2 * a ^ 2 ≤ 1 :=
      Nat.le_of_mul_le_mul_left (by linarith : (p₀ * q₀) * (2 * a ^ 2) ≤ (p₀ * q₀) * 1)
        (by decide : 0 < p₀ * q₀)
    have : 1 ≤ a ^ 2 := Nat.one_le_pow 2 a hap
    omega

private theorem no_k_add_m_eq_n (k m area : ℕ) (hk_pos : 0 < k) (hm_pos : 0 < m) (hkm : k + m = n₀)
    (hnpk : ¬ p₀ ∣ k) (hnpm : ¬ p₀ ∣ m) (hnqk : ¬ q₀ ∣ k)
    (hEq : n₀ * k * m * (n₀ + k + m) = area ^ 2) : False := by
  have h2km : n₀ ^ 2 * (2 * k * m) = area ^ 2 := by
    rw [show n₀ + k + m = 2 * n₀ by omega] at hEq; linarith
  obtain ⟨y, hy⟩ := (Nat.pow_dvd_pow_iff (by omega : 2 ≠ 0)).mp
    (⟨2 * k * m, h2km.symm⟩ : n₀ ^ 2 ∣ area ^ 2)
  have h2kmy : 2 * k * m = y ^ 2 :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < n₀ ^ 2) (by rw [h2km, hy]; ring)
  have hcop_km : Nat.Coprime k m := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hg : Nat.gcd k m ∣ p₀ * q₀ := by
      rw [← n₀_eq, ← hkm]; exact dvd_add (Nat.gcd_dvd_left k m) (Nat.gcd_dvd_right k m)
    by_contra hne
    obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hne
    have hrm : r ∣ k := hrd.trans (Nat.gcd_dvd_left _ _)
    rcases hr.dvd_mul.mp (hrd.trans hg) with hp | hq
    · exact hnpk ((Nat.prime_dvd_prime_iff_eq hr p₀_prime).mp hp ▸ hrm)
    · exact hnqk ((Nat.prime_dvd_prime_iff_eq hr q₀_prime).mp hq ▸ hrm)
  have hex : ∃ a b : ℕ, (a ^ 2 + 2 * b ^ 2 = n₀) ∧ ¬ p₀ ∣ a := by
    by_cases hk2 : 2 ∣ k
    · have hm2 : ¬ 2 ∣ m := fun hm2 => by
        have : 2 ∣ Nat.gcd k m := Nat.dvd_gcd hk2 hm2
        rw [hcop_km.gcd_eq_one] at this; omega
      have hcop2 : Nat.Coprime (2 * k) m :=
        (prime_2.coprime_iff_not_dvd.mpr hm2).mul_left hcop_km
      obtain ⟨a, b, _, _, hae, hbe⟩ := sq_of_coprime_mul (by omega) hm_pos hcop2 h2kmy
      obtain ⟨a1, ha1⟩ := prime_2.dvd_of_dvd_pow (⟨k, by linarith⟩ : 2 ∣ a ^ 2)
      have hsum : b ^ 2 + 2 * a1 ^ 2 = n₀ := by
        have h4 : 2 * k = 4 * a1 ^ 2 := by rw [hae, ha1]; ring
        have hk2a : k = 2 * a1 ^ 2 := by omega
        rw [← hbe, ← hk2a, add_comm]; exact hkm
      exact ⟨b, a1, hsum, fun hpb => hnpm (hbe ▸ dvd_pow hpb (by omega))⟩
    · have hm2 : 2 ∣ m := by
        have h2d : 2 ∣ y ^ 2 := ⟨k * m, by linarith⟩
        have h2km2 : 2 ∣ k * m := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 2) (by
          have := pow_dvd_pow_of_dvd (prime_2.dvd_of_dvd_pow h2d) 2
          rwa [sq, ← h2kmy, mul_assoc] at this)
        exact (prime_2.dvd_mul.mp h2km2).resolve_left hk2
      have hcop2 : Nat.Coprime k (2 * m) := by
        rw [mul_comm]; exact hcop_km.mul_right (prime_2.coprime_iff_not_dvd.mpr hk2).symm
      obtain ⟨a, b, _, _, hae, hbe⟩ := sq_of_coprime_mul (by omega) (by omega) hcop2
        (by rw [← h2kmy]; ring : k * (2 * m) = y ^ 2)
      obtain ⟨b1, hb1⟩ := prime_2.dvd_of_dvd_pow (⟨m, by linarith⟩ : 2 ∣ b ^ 2)
      have hsum : a ^ 2 + 2 * b1 ^ 2 = n₀ := by
        have : 2 * m = 4 * b1 ^ 2 := by rw [hbe, hb1]; ring
        omega
      exact ⟨a, b1, hsum, fun hpa => hnpk (hae ▸ dvd_pow hpa (by omega))⟩
  obtain ⟨a, b, hsum, hnpa⟩ := hex
  have h1 : (p₀ : ℤ) ∣ (a : ℤ) ^ 2 - (-2 : ℤ) * (b : ℤ) ^ 2 := by
    have : (a : ℤ) ^ 2 - (-2 : ℤ) * (b : ℤ) ^ 2 = (n₀ : ℤ) := by
      have : (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = (n₀ : ℤ) := by exact_mod_cast hsum
      linarith
    rw [this, n₀_eq]; push_cast; exact dvd_mul_right _ _
  have hpow : powMod (((-2 : ℤ) % (p₀ : ℤ)).toNat) ((p₀ - 1) / 2) p₀ = p₀ - 1 := by rfl
  have hnpb : ¬ p₀ ∣ b := fun hpb => by
    have hpd : p₀ ∣ a ^ 2 + 2 * b ^ 2 := hsum ▸ (n₀_eq ▸ dvd_mul_right _ _)
    have hpa2 : p₀ ∣ a ^ 2 :=
      (Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow hpb (by omega)) 2)).mp hpd
    exact hnpa (p₀_prime.dvd_of_dvd_pow hpa2)
  have : Fact p₀.Prime := ⟨p₀_prime⟩
  have hbne : (b : ZMod p₀) ≠ 0 := fun h0 => hnpb ((ZMod.natCast_eq_zero_iff b p₀).mp h0)
  have hinv : (b : ZMod p₀) * (b : ZMod p₀)⁻¹ = 1 := mul_inv_cancel₀ hbne
  set z : ℤ := (a : ℤ) * ((b : ZMod p₀)⁻¹.val : ℤ)
  have hz : (p₀ : ℤ) ∣ z ^ 2 - (-2 : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hmod : (((a : ℤ) ^ 2 - (-2 : ℤ) * (b : ℤ) ^ 2 : ℤ) : ZMod p₀) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p₀).mpr h1
    push_cast [z]; rw [ZMod.natCast_zmod_val]
    have hsq1 : (b : ZMod p₀) ^ 2 * ((b : ZMod p₀)⁻¹) ^ 2 = 1 := by rw [← mul_pow, hinv, one_pow]
    have hcalc : ((a : ZMod p₀) * (b : ZMod p₀)⁻¹) ^ 2 - (-2 : ZMod p₀) =
        ((a : ZMod p₀) ^ 2 - (-2 : ZMod p₀) * (b : ZMod p₀) ^ 2) * ((b : ZMod p₀)⁻¹) ^ 2 := by
      calc _ = (a : ZMod p₀) ^ 2 * ((b : ZMod p₀)⁻¹) ^ 2 -
                (-2 : ZMod p₀) * ((b : ZMod p₀) ^ 2 * ((b : ZMod p₀)⁻¹) ^ 2) := by
              rw [hsq1, mul_one]; ring
        _ = _ := by ring
    rw [hcalc]
    have hmod' : (a : ZMod p₀) ^ 2 - (-2 : ZMod p₀) * (b : ZMod p₀) ^ 2 = 0 := by simpa using hmod
    rw [hmod', zero_mul]
  exact not_sq_mod_prime_int p₀ (-2) z p₀_prime (by decide) hpow (by decide) hz

/-! ## Concrete certificates for C2p, C1, C2q -/

private def c2p_0 : List WCert := [
  ⟨1,false,2,6,[0,0],[]⟩,
  ⟨2,true,73,1,[],[]⟩,
  ⟨3,false,74,1,[0,0,71,71,71,37,0,0],[]⟩,
  ⟨4,false,3,5,[71,0,0,0,0,3],[]⟩,
  ⟨5,true,19,2,[],[]⟩,
  ⟨6,false,77,1,[7,7,71,7,0,0,0,0,0,0,0,0,1,1,71,11],[⟨497,11,1,1,37441446,506381,42623685264,3125287,11481,(-2207836),68159,44,(-11),127,2,[[0,128,147,128,0]]⟩,⟨781,7,1,1,46935337,634783,42623685264,3125287,11481,(-2207836),68159,44,(-11),127,2,[[111,169,185,169,111]]⟩]⟩,
  ⟨7,true,78,1,[],[]⟩,
  ⟨8,false,79,1,[0,0,0,71,0,0,0,71],[]⟩,
  ⟨9,true,5,4,[],[]⟩,
  ⟨10,true,1,9,[],[]⟩,
  ⟨11,true,82,1,[],[]⟩,
  ⟨12,false,83,1,[0,0,71,0,0,71,71,0,0,0,0,71],[]⟩,
  ⟨13,false,21,2,[3,1,71,3,3,7,1,3],[⟨497,3,13,1,91712440,2375141,115286392929,1859606,57237,(-2066375),64579,35,7,44,12,[[106,213,277,324,361,391,415,434,449,461,469,473,475,473,469,461,449,434,415,391],[361,324,277,213,106]]⟩,⟨71,21,1,1,9614076,248982,115286392929,1859606,57237,(-2066375),64579,35,7,44,1,[[31,49,31]]⟩]⟩,
  ⟨14,false,85,1,[71,17,71,5,0,0,0,0,0,0,0,0,5,71,1,17],[⟨71,85,1,1,9264355,119254,113077565186,1432807,(-35766),4600597,51521,41,(-19),156,0,[[53]]⟩]⟩,
  ⟨15,false,86,1,[71,0,0,43,0,71,71,0,71,0,0,71,0,43,71,0],[]⟩,
  ⟨16,false,87,1,[0,0,0,0,0,0,0,0,3,0,0,29,0,0,0,0,71,0,0,3],[]⟩,
  ⟨17,true,22,2,[],[]⟩,
  ⟨18,true,89,1,[],[]⟩
]
private theorem c2p_0_ok : c2p_0.all (checkWCert 0) = true := by rfl
private theorem c2p_0_ws : c2p_0.map WCert.w = List.range' 1 18 := by rfl

private def c2p_1 : List WCert := [
  ⟨19,false,10,3,[0,0,71,71,71,5,0,0],[]⟩,
  ⟨20,true,91,1,[],[]⟩,
  ⟨21,false,23,2,[71,0,23,0,0,3,0,23],[]⟩,
  ⟨22,false,93,1,[71,3,71,31,0,0,0,0,0,0,0,0,3,31,1,3],[⟨71,93,1,1,7390399,90948,26575822,2358898,35877,(-3695333),44846,59,8,113,0,[[64]]⟩]⟩,
  ⟨23,false,94,1,[0,47,0,47,1,0,1,0],[⟨142,47,1,1,10221868,125123,63030238780,3265473,19147,(-1967168),61461,55,6,122,1,[[33,88,33]]⟩,⟨71,94,1,1,7227952,88475,63030238780,3265473,19147,(-1967168),61461,55,6,122,0,[[62]]⟩]⟩,
  ⟨24,true,95,1,[],[]⟩,
  ⟨25,true,6,4,[],[]⟩,
  ⟨26,true,97,1,[],[]⟩,
  ⟨27,false,2,7,[0,0,71,71,71,71,0,0],[]⟩,
  ⟨28,false,11,3,[71,0,0,0,0,11,1,0,0,0,0,11],[⟨71,11,2,1,9264355,331504,15363898383,920279,53696,(-2871937),91443,13,5,62,1,[[32,42,32]]⟩]⟩,
  ⟨29,true,1,10,[],[]⟩,
  ⟨30,true,101,1,[],[]⟩,
  ⟨31,false,102,1,[71,0,0,17,71,0,0,3,0,71,3,0,0,17,1,0],[⟨71,102,1,1,6225846,73159,112100122607,(-1406373),(-31789),6552068,(-21389),39,(-18),194,0,[[52]]⟩]⟩,
  ⟨32,false,103,1,[0,0,0,0,0,0,0,71,0,0,0,71],[]⟩,
  ⟨33,false,26,2,[0,0,71,13,0,0,13,71,71,3,0,0,1,13,0,0],[⟨142,13,1,1,8533697,198619,19578954072,2802699,(-16253),1097461,78684,35,3,53,1,[[55,70,55]]⟩]⟩,
  ⟨34,false,105,1,[7,71,5,3,3,1,71,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,71,3,3,7,5,5,1,3],[⟨2485,3,17,1,145010100,1679478,98408772979,(-2225657),(-33557),5301897,(-27160),56,(-21),141,17,[[459,676,829,951,1051,1136,1209,1272,1327,1374,1414,1448,1476,1498,1516,1528,1535,1538,1535,1528],[1516,1498,1476,1448,1414,1374,1327,1272,1209,1136,1051,951,829,676,459]]⟩,⟨71,105,1,1,5944834,68851,98408772979,(-2225657),(-33557),5301897,(-27160),56,(-21),141,0,[[63]]⟩]⟩,
  ⟨35,false,106,1,[71,53,0,0,0,0,1,53,0,0,71,53,1,53,0,0],[⟨71,106,5,1,13101777,151024,112392292892,(-941855),15183,(-10131063),(-89764),11,(-3),685,0,[[62]]⟩,⟨142,53,1,1,8286291,95516,112392292892,(-941855),15183,(-10131063),(-89764),11,(-3),685,0,[[39]]⟩]⟩,
  ⟨36,false,107,1,[0,71,0,71,0,0,0,0,71,0,71,0,71,0,0,0,0,71],[]⟩
]
private theorem c2p_1_ok : c2p_1.all (checkWCert 0) = true := by rfl
private theorem c2p_1_ws : c2p_1.map WCert.w = List.range' 19 18 := by rfl

private def c2p_2 : List WCert := [
  ⟨37,false,3,6,[0,3,0,3],[]⟩,
  ⟨38,false,109,1,[71,71,0,0,0,0,71,71],[]⟩,
  ⟨39,true,110,1,[],[]⟩,
  ⟨40,false,111,1,[0,0,0,0,71,0,0,37,3,0,0,3,0,0,0,0,0,0,0,0,71,0,0,37,0,0,0,0,3,0,0,3],[]⟩,
  ⟨41,true,7,4,[],[]⟩,
  ⟨42,false,113,1,[71,113,0,0,0,0,113,71,71,3,0,0,0,0,1,71],[⟨71,113,1,1,5348778,59715,42962378715,(-1706970),(-17893),6093113,(-75772),23,2,349,0,[[40]]⟩]⟩,
  ⟨43,true,114,1,[],[]⟩,
  ⟨44,false,115,1,[5,0,71,0,0,0,0,0,0,23,0,5,1,0,5,0,0,0,0,0,0,71,0,23],[⟨355,23,2,1,16525434,182883,112653645807,294001,19953,(-11741875),13874,14,(-5),585,1,[[42,99,42]]⟩]⟩,
  ⟨45,true,29,2,[],[]⟩,
  ⟨46,true,13,3,[],[]⟩,
  ⟨47,true,118,1,[],[]⟩,
  ⟨48,false,119,1,[0,0,0,0,0,17,71,0,0,0,0,0,0,0,0,0,0,0,0,0,0,17,71,0,0,0,0,0,7,0,0,17,0,0,0,0,7,0,0,17],[]⟩,
  ⟨49,true,30,2,[],[]⟩,
  ⟨50,true,1,11,[],[]⟩,
  ⟨51,true,122,1,[],[]⟩,
  ⟨52,true,123,1,[],[]⟩,
  ⟨53,true,31,2,[],[]⟩,
  ⟨54,true,5,5,[],[]⟩
]
private theorem c2p_2_ok : c2p_2.all (checkWCert 0) = true := by rfl
private theorem c2p_2_ws : c2p_2.map WCert.w = List.range' 37 18 := by rfl

private def c2p_3 : List WCert := [
  ⟨55,false,14,3,[71,0,71,0,0,7,0,7,0,7,0,7,1,0,1,0],[⟨142,7,1,1,6610173,209661,48994252853,(-407481),(-73133),3302350,7721,23,(-8),46,1,[[47,57,47]]⟩,⟨71,14,1,1,4674098,148253,48994252853,(-407481),(-73133),3302350,7721,23,(-8),46,1,[[25,40,25]]⟩]⟩,
  ⟨56,true,127,1,[],[]⟩,
  ⟨57,false,2,8,[71,71,71,71,0,0,0,0],[]⟩,
  ⟨58,false,129,1,[71,71,71,43,0,0,0,0,0,0,0,0,3,43,71,3],[]⟩,
  ⟨59,false,130,1,[0,0,0,0,71,5,71,13,5,71,1,13,0,0,0,0],[⟨355,26,1,1,10091093,105035,44784722893,(-1519949),39136,(-5147036),(-24297),69,(-4),134,1,[[123,156,123]]⟩]⟩,
  ⟨60,true,131,1,[],[]⟩,
  ⟨61,true,33,2,[],[]⟩,
  ⟨62,true,133,1,[],[]⟩,
  ⟨63,true,134,1,[],[]⟩,
  ⟨64,false,15,3,[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,5,0,0,0,0,71,0,0,3],[]⟩,
  ⟨65,true,34,2,[],[]⟩,
  ⟨66,true,137,1,[],[]⟩,
  ⟨67,false,138,1,[71,3,0,0,0,0,71,3,0,0,3,23,3,23,0,0],[]⟩,
  ⟨68,false,139,1,[0,1,0,0,71,0,1,0,0,0,0,71],[⟨9869,1,17,1,204341526,2056932,49543148144,(-3980561),25312,(-1872833),(-47973),93,(-19),110,39,[[769,1162,1446,1677,1874,2048,2203,2344,2473,2592,2702,2804,2899,2988,3071,3149,3222,3290,3354,3413],[3469,3522,3570,3616,3658,3697,3732,3765,3795,3823,3847,3869,3888,3904,3918,3930,3938,3945,3948,3950],[3948,3945,3938,3930,3918,3904,3888,3869,3847,3823,3795,3765,3732,3697,3658,3616,3570,3522,3469,3413],[3354,3290,3222,3149,3071,2988,2899,2804,2702,2592,2473,2344,2203,2048,1874,1677,1446,1162,769]]⟩,⟨71,139,2,1,5944834,59841,49543148144,(-3980561),25312,(-1872833),(-47973),93,(-19),110,1,[[57,114,57]]⟩]⟩,
  ⟨69,true,35,2,[],[]⟩,
  ⟨70,false,141,1,[0,0,0,0,71,3,71,3,0,0,0,0,3,47,3,47,3,47,71,47,0,0,0,0,0,0,0,0,1,71,1,3],[⟨213,47,1,1,7176138,71721,41505701046,(-2979154),(-22765),3155801,(-55896),59,14,173,1,[[50,112,50]]⟩,⟨71,141,1,1,4143145,41408,41505701046,(-2979154),(-22765),3155801,(-55896),59,14,173,0,[[64]]⟩]⟩,
  ⟨71,true,142,1,[],[]⟩,
  ⟨72,false,143,1,[3,0,0,11,0,0,0,0,0,0,0,0,0,11,71,0,11,0,0,13,0,0,0,0,0,0,0,0,0,13,71,0,0,0,0,0,11,0,0,13,0,0,0,0,1,0,0,11],[⟨781,13,1,1,13549064,134465,4837559982,3562244,(-13501),1079193,62824,61,(-20),173,2,[[83,193,218,193,83]]⟩]⟩
]
private theorem c2p_3_ok : c2p_3.all (checkWCert 0) = true := by rfl
private theorem c2p_3_ws : c2p_3.map WCert.w = List.range' 55 18 := by rfl

private def c2p_4 : List WCert := [
  ⟨73,true,1,12,[],[]⟩,
  ⟨74,true,145,1,[],[]⟩,
  ⟨75,false,146,1,[0,0,0,0,71,71,71,71,0,0,0,0,71,71,71,71,71,71,71,71,0,0,0,0],[]⟩,
  ⟨76,false,3,7,[71,0,0,0,0,71,71,0,0,0,0,3],[]⟩,
  ⟨77,true,37,2,[],[]⟩,
  ⟨78,false,149,1,[71,1,0,0,0,0,149,71,71,149,0,0,0,0,1,71],[⟨10579,1,13,1,172741520,1679478,25289309612,(-2716309),(-17145),4430875,(-59786),44,(-5),241,23,[[674,964,1177,1348,1494,1619,1730,1828,1915,1994,2064,2127,2184,2234,2279,2318,2352,2381,2405,2425],[2440,2451,2457,2459,2457,2451,2440,2425,2405,2381,2352,2318,2279,2234,2184,2127,2064,1994,1915,1828],[1730,1619,1494,1348,1177,964,674]]⟩,⟨71,149,1,1,3924930,38160,25289309612,(-2716309),(-17145),4430875,(-59786),44,(-5),241,0,[[55]]⟩]⟩,
  ⟨79,true,6,5,[],[]⟩,
  ⟨80,true,151,1,[],[]⟩,
  ⟨81,false,38,2,[0,19,71,0,0,71,71,0,0,71,71,0,0,19,71,0,0,19,71,0],[]⟩,
  ⟨82,false,17,3,[71,1,0,0,0,0,1,17],[⟨1207,1,41,1,101062186,2908941,24827556027,1287862,68905,(-3015201),23762,31,(-8),41,35,[[235,372,468,546,611,669,720,766,808,847,883,915,946,974,1000,1025,1048,1069,1088,1106],[1123,1139,1153,1166,1178,1188,1198,1207,1214,1220,1226,1230,1234,1236,1238,1238,1238,1236,1234,1230],[1226,1220,1214,1207,1198,1188,1178,1166,1153,1139,1123,1106,1088,1069,1048,1025,1000,974,946,915],[883,847,808,766,720,669,611,546,468,372,235]]⟩,⟨71,17,1,1,3828003,110184,24827556027,1287862,68905,(-3015201),23762,31,(-8),41,1,[[31,46,31]]⟩]⟩,
  ⟨83,true,154,1,[],[]⟩,
  ⟨84,true,155,1,[],[]⟩,
  ⟨85,false,39,2,[71,0,0,1,1,0,0,13,3,0,0,3,3,0,0,3],[⟨2769,1,17,1,96811406,1839776,68214789413,(-1832857),(-32015),4326026,(-54487),26,(-13),113,21,[[52,341,473,571,650,717,775,825,869,908,942,973,999,1023,1043,1060,1074,1086,1094,1101],[1105,1106,1105,1101,1094,1086,1074,1060,1043,1023,999,973,942,908,869,825,775,717,650,571],[473,341,52]]⟩,⟨213,13,5,1,14561811,276728,68214789413,(-1832857),(-32015),4326026,(-54487),26,(-13),113,3,[[52,128,157,166,157,128,52]]⟩]⟩,
  ⟨86,false,157,1,[71,71,0,0,0,0,71,71],[]⟩,
  ⟨87,true,158,1,[],[]⟩,
  ⟨88,false,159,1,[0,53,71,0,0,0,0,0,0,3,71,0,0,0,0,0,0,0,0,0,3,0,0,53,0,0,0,0,1,0,0,3],[⟨213,53,1,1,6400273,60238,61095211343,3117117,(-5111),1596415,73852,42,3,269,0,[[94]]⟩]⟩,
  ⟨89,false,10,4,[71,5,0,0,71,5,0,0],[]⟩,
  ⟨90,false,161,1,[0,0,0,0,3,3,71,23,23,23,71,71,0,0,0,0,0,0,0,0,7,23,71,7,0,0,0,0,7,7,71,7,7,23,71,7,0,0,0,0,0,0,0,0,1,1,71,23],[⟨497,23,1,1,9667340,90420,48142921059,(-2871629),(-33371),2996899,(-48180),88,41,149,1,[[179,209,179]]⟩,⟨1633,7,1,1,17523541,163900,48142921059,(-2871629),(-33371),2996899,(-48180),88,41,149,3,[[202,313,363,379,363,313,202]]⟩]⟩
]
private theorem c2p_4_ok : c2p_4.all (checkWCert 0) = true := by rfl
private theorem c2p_4_ws : c2p_4.map WCert.w = List.range' 73 18 := by rfl

private def c2p_5 : List WCert := [
  ⟨91,false,2,9,[1,1,0,0,71,71,0,0],[⟨71,2,13,1,13101777,1099476,43129939512,(-1546349),(-40317),661033,(-136912),11,(-1),13,8,[[32,56,71,81,88,94,97,100,100,100,97,94,88,81,71,56,32]]⟩,⟨142,1,13,1,18528710,1554894,43129939512,(-1546349),(-40317),661033,(-136912),11,(-1),13,11,[[55,78,93,105,115,123,129,134,137,140,142,142,142,140,137,134,129,123,115,105],[93,78,55]]⟩]⟩,
  ⟨92,true,163,1,[],[]⟩,
  ⟨93,false,41,2,[71,41,41,71,71,3,1,41],[⟨71,41,1,1,3594493,66621,96347332089,(-733879),29656,(-6697115),(-54171),13,1,224,0,[[30]]⟩]⟩,
  ⟨94,true,165,1,[],[]⟩,
  ⟨95,true,166,1,[],[]⟩,
  ⟨96,false,167,1,[0,0,0,0,0,0,71,0,0,0,0,0,0,0,71,0,0,0,0,71,0,0,0,71],[]⟩,
  ⟨97,true,42,2,[],[]⟩,
  ⟨98,true,1,13,[],[]⟩,
  ⟨99,true,170,1,[],[]⟩,
  ⟨100,true,19,3,[],[]⟩,
  ⟨101,true,43,2,[],[]⟩,
  ⟨102,true,173,1,[],[]⟩,
  ⟨103,true,174,1,[],[]⟩,
  ⟨104,true,7,5,[],[]⟩,
  ⟨105,false,11,4,[11,0,71,0,0,3,0,11,71,0,11,0,0,3,0,11],[]⟩,
  ⟨106,true,177,1,[],[]⟩,
  ⟨107,false,178,1,[71,71,71,71,0,0,0,0],[]⟩,
  ⟨108,false,179,1,[0,0,0,71,71,0,0,71,71,0,0,0,0,0,71,0,0,71,71,0,0,0,0,71],[]⟩
]
private theorem c2p_5_ok : c2p_5.all (checkWCert 0) = true := by rfl
private theorem c2p_5_ws : c2p_5.map WCert.w = List.range' 91 18 := by rfl

private def c2p_6 : List WCert := [
  ⟨109,true,5,6,[],[]⟩,
  ⟨110,false,181,1,[71,181,0,0,0,0,1,71,71,181,0,0,0,0,1,71],[⟨71,181,5,1,7390399,65192,81716308875,(-2257504),(-5481),4142125,(-95531),23,(-11),564,0,[[90]]⟩,⟨71,181,1,1,3305086,29155,81716308875,(-2257504),(-5481),4142125,(-95531),23,(-11),564,0,[[40]]⟩]⟩,
  ⟨111,false,182,1,[13,0,7,0,71,0,0,13,0,13,0,13,0,7,71,0,13,0,13,0,71,0,0,7,0,7,0,13,0,13,71,0],[]⟩,
  ⟨112,true,183,1,[],[]⟩,
  ⟨113,true,46,2,[],[]⟩,
  ⟨114,true,185,1,[],[]⟩,
  ⟨115,true,186,1,[],[]⟩,
  ⟨116,true,187,1,[],[]⟩,
  ⟨117,true,47,2,[],[]⟩,
  ⟨118,false,21,3,[71,3,71,7,0,0,0,0,0,0,0,0,3,7,1,3],[⟨71,21,1,1,3191083,82641,115286392929,1859606,57237,(-2066375),64579,35,7,44,1,[[31,49,31]]⟩]⟩,
  ⟨119,false,190,1,[0,19,0,1,1,0,5,0,5,0,19,0,0,19,0,5,71,0,5,0,0,5,0,71,0,19,0,71,71,0,71,0],[⟨2698,5,17,1,80764778,695370,25225479004,1635495,36106,(-5634029),21365,85,5,159,17,[[0,667,929,1120,1272,1398,1505,1596,1675,1742,1799,1847,1887,1919,1943,1960,1971,1974,1971,1960],[1943,1919,1887,1847,1799,1742,1675,1596,1505,1398,1272,1120,929,667,0]]⟩,⟨142,95,17,1,18528710,159528,25225479004,1635495,36106,(-5634029),21365,85,5,159,3,[[289,388,437,452,437,388,289]]⟩]⟩,
  ⟨120,false,191,1,[0,0,0,71,71,0,0,0,0,0,71,0,0,0,0,71,71,0,0,0,0,0,71,0,0,0,0,71,0,0,0,71],[]⟩,
  ⟨121,false,3,8,[3,0,0,3,0,3],[]⟩,
  ⟨122,true,193,1,[],[]⟩,
  ⟨123,false,194,1,[0,0,0,0,97,71,97,71,71,97,71,97,0,0,0,0],[]⟩,
  ⟨124,false,195,1,[5,0,71,0,0,5,71,0,0,0,0,0,0,0,0,0,0,71,0,3,3,0,0,5,71,0,5,0,0,13,3,0,0,0,0,0,0,0,0,0,0,3,0,13,5,0,0,3],[]⟩,
  ⟨125,true,1,14,[],[]⟩,
  ⟨126,false,197,1,[0,0,3,71,0,0,71,197,71,3,0,0,0,0,197,71,71,197,0,0,0,0,1,71],[⟨71,197,1,1,3088118,26111,36843129061,3012947,(-10041),4219038,65053,44,15,323,0,[[55]]⟩]⟩
]
private theorem c2p_6_ok : c2p_6.all (checkWCert 0) = true := by rfl
private theorem c2p_6_ws : c2p_6.map WCert.w = List.range' 109 18 := by rfl

private def c2p_7 : List WCert := [
  ⟨127,true,22,3,[],[]⟩,
  ⟨128,true,199,1,[],[]⟩,
  ⟨129,false,2,10,[71,71,71,71,0,0,0,0],[]⟩,
  ⟨130,true,201,1,[],[]⟩,
  ⟨131,false,202,1,[0,0,71,71,71,71,0,0],[]⟩,
  ⟨132,true,203,1,[],[]⟩,
  ⟨133,true,51,2,[],[]⟩,
  ⟨134,false,205,1,[5,5,71,5,0,0,0,0,0,0,0,0,1,41,1,41],[⟨355,41,1,1,6695944,55501,48685329439,1298186,(-38801),5520949,18600,99,(-14),149,1,[[143,187,143]]⟩,⟨71,205,1,1,2994517,24821,48685329439,1298186,(-38801),5520949,18600,99,(-14),149,0,[[83]]⟩]⟩,
  ⟨135,true,206,1,[],[]⟩,
  ⟨136,false,23,3,[0,1,0,0,0,1,0,0,0,0,0,23,0,0,0,23],[⟨1633,1,17,1,58775746,1454470,45612284688,(-1779294),(-23297),1819225,(-110146),17,4,97,17,[[0,232,323,389,442,486,523,555,582,606,626,642,656,667,676,682,685,686,685,682],[676,667,656,642,626,606,582,555,523,486,442,389,323,232,0]]⟩,⟨1633,1,34,1,83121457,2056932,45612284688,(-1779294),(-23297),1819225,(-110146),17,4,97,24,[[57,282,391,472,539,595,644,686,725,759,789,817,841,863,883,900,916,929,940,950],[957,963,968,970,971,970,968,963,957,950,940,929,916,900,883,863,841,817,789,759],[725,686,644,595,539,472,391,282,57]]⟩]⟩,
  ⟨137,true,13,4,[],[]⟩,
  ⟨138,false,209,1,[19,71,71,11,0,0,0,0,0,0,0,0,71,19,11,11,3,19,71,11,0,0,0,0,0,0,0,0,71,1,11,11],[⟨1349,11,1,1,12862236,105587,16390675981,4403339,(-7664),1648778,51263,85,6,175,2,[[235,315,338,315,235]]⟩]⟩,
  ⟨139,true,210,1,[],[]⟩,
  ⟨140,true,211,1,[],[]⟩,
  ⟨141,true,53,2,[],[]⟩
]
private theorem c2p_7_ok : c2p_7.all (checkWCert 0) = true := by rfl
private theorem c2p_7_ws : c2p_7.map WCert.w = List.range' 127 15 := by rfl

private def c1_0 : List WCert := [
  ⟨1,true,1,1,[],[]⟩,
  ⟨2,false,2,1,[0,0,0,0],[]⟩,
  ⟨3,false,3,1,[3,3,0,0,0,0,3,3],[]⟩,
  ⟨4,true,1,2,[],[]⟩,
  ⟨5,true,5,1,[],[]⟩,
  ⟨6,true,6,1,[],[]⟩,
  ⟨7,true,7,1,[],[]⟩,
  ⟨8,false,2,2,[71,71,0,0],[]⟩,
  ⟨9,true,1,3,[],[]⟩,
  ⟨10,false,10,1,[5,5,0,0,71,71,0,0,71,71,0,0,5,5,0,0,5,5,0,0],[]⟩,
  ⟨11,false,11,1,[11,1,0,0,0,0,1,11],[⟨1,781,41,(-1),4270230,104090,98768310929,(-294523),36495,(-6168449),(-44978),(-4),13,153,0,[[0]]⟩,⟨11,71,1,(-1),2211841,53915,98768310929,(-294523),36495,(-6168449),(-44978),(-4),13,153,0,[[0]]⟩]⟩,
  ⟨12,false,3,2,[71,71,3,3],[]⟩,
  ⟨13,true,13,1,[],[]⟩,
  ⟨14,false,14,1,[0,0,0,0,1,7,1,7,7,1,7,1,0,0,0,0],[⟨7,142,5,(-1),3912979,83730,2060891707,(-1191770),(-53551),3707279,(-33426),(-6),(-26),53,1,[[28,0,28]]⟩,⟨14,71,5,(-1),5533786,118412,2060891707,(-1191770),(-53551),3707279,(-33426),(-6),(-26),53,1,[[23,0,23]]⟩,⟨2,497,85,(-1),8623788,184532,2060891707,(-1191770),(-53551),3707279,(-33426),(-6),(-26),53,2,[[54,0,0,0,54]]⟩,⟨1,994,85,(-1),6097921,130483,2060891707,(-1191770),(-53551),3707279,(-33426),(-6),(-26),53,2,[[58,22,0,22,58]]⟩]⟩,
  ⟨15,false,15,1,[71,71,3,3,0,0,0,0,0,0,0,0,5,5,3,3],[]⟩,
  ⟨16,true,1,4,[],[]⟩,
  ⟨17,false,17,1,[0,0,0,0,0,0,0,0,0,0,1,17,0,0,1,17],[⟨17,71,2,(-1),3826620,73602,2502339159,(-1568497),56773,(-3316934),(-31911),(-6),31,41,1,[[31,0,31]]⟩,⟨17,71,1,(-1),2705841,52045,2502339159,(-1568497),56773,(-3316934),(-31911),(-6),31,41,0,[[0]]⟩]⟩,
  ⟨18,false,2,3,[0,0,0,0],[]⟩
]
private theorem c1_0_ok : c1_0.all (checkWCert 1) = true := by rfl
private theorem c1_0_ws : c1_0.map WCert.w = List.range' 1 18 := by rfl

private def c1_1 : List WCert := [
  ⟨19,true,19,1,[],[]⟩,
  ⟨20,true,5,2,[],[]⟩,
  ⟨21,false,21,1,[71,7,0,0,0,0,0,0,0,0,3,3,1,7,0,0,0,0,0,0,0,0,3,3],[⟨7,213,2,(-1),2431544,41560,21083527632,(-3588709),(-12832),1128662,(-62385),53,(-22),(-19),0,[[27]]⟩]⟩,
  ⟨22,true,22,1,[],[]⟩,
  ⟨23,false,23,1,[71,23,0,0,0,0,1,23],[⟨23,71,1,(-1),3102132,50356,109898990947,(-2652029),42726,(-3695876),(-30337),17,50,51,1,[[44,19,44]]⟩]⟩,
  ⟨24,true,6,2,[],[]⟩,
  ⟨25,true,1,5,[],[]⟩,
  ⟨26,false,26,1,[13,1,0,0,1,13,0,0],[⟨2,923,97,(-1),8949315,135409,75418294293,(-1918417),(-48796),4446912,(-11141),(-3),(-40),82,2,[[82,35,0,35,82]]⟩,⟨13,142,1,(-1),2316638,35052,75418294293,(-1918417),(-48796),4446912,(-11141),(-3),(-40),82,0,[[0]]⟩]⟩,
  ⟨27,false,3,3,[0,0,3,3,3,3,0,0,0,0,3,3],[]⟩,
  ⟨28,true,7,2,[],[]⟩,
  ⟨29,true,29,1,[],[]⟩,
  ⟨30,true,30,1,[],[]⟩,
  ⟨31,true,31,1,[],[]⟩,
  ⟨32,false,2,4,[71,71,0,0],[]⟩,
  ⟨33,true,33,1,[],[]⟩,
  ⟨34,true,34,1,[],[]⟩,
  ⟨35,true,35,1,[],[]⟩,
  ⟨36,true,1,6,[],[]⟩
]
private theorem c1_1_ok : c1_1.all (checkWCert 1) = true := by rfl
private theorem c1_1_ws : c1_1.map WCert.w = List.range' 19 18 := by rfl

private def c1_2 : List WCert := [
  ⟨37,true,37,1,[],[]⟩,
  ⟨38,false,38,1,[0,0,19,19,19,19,0,0],[]⟩,
  ⟨39,false,39,1,[71,13,71,13,0,0,0,0,0,0,0,0,1,13,1,13,13,3,3,3,0,0,0,0,0,0,0,0,13,3,3,3],[⟨13,213,5,(-1),5049160,60096,52924661454,2134013,(-13462),2954015,93063,17,41,(-64),0,[[33]]⟩,⟨39,71,5,(-1),8745425,104090,52924661454,2134013,(-13462),2954015,93063,17,41,(-64),1,[[78,57,78]]⟩]⟩,
  ⟨40,false,10,2,[0,0,5,5,71,71,0,0,0,0,71,71,5,5,0,0],[]⟩,
  ⟨41,false,41,1,[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,41,0,0,1,41],[⟨41,71,2,(-1),5651216,65241,88229744671,4071940,6773,(-1425653),56167,69,(-29),(-30),1,[[92,75,92]]⟩,⟨41,71,1,(-1),3996034,46133,88229744671,4071940,6773,(-1425653),56167,69,(-29),(-30),0,[[53]]⟩]⟩,
  ⟨42,true,42,1,[],[]⟩,
  ⟨43,true,43,1,[],[]⟩,
  ⟨44,false,11,2,[71,11,1,11,71,11,1,11],[⟨11,71,5,(-1),4604786,101802,98768310929,(-294523),36495,(-6462972),(-8483),(-4),9,175,0,[[0]]⟩,⟨11,71,1,(-1),2059319,45527,98768310929,(-294523),36495,(-6462972),(-8483),(-4),9,175,0,[[0]]⟩]⟩,
  ⟨45,true,5,3,[],[]⟩,
  ⟨46,true,46,1,[],[]⟩,
  ⟨47,true,47,1,[],[]⟩,
  ⟨48,false,3,4,[1,1,3,3,71,71,3,3],[⟨3,71,17,(-1),4405642,184532,96987105901,1645394,(-20013),958707,133207,11,9,(-12),1,[[27,23,27]]⟩,⟨1,213,17,(-1),2543593,106539,96987105901,1645394,(-20013),958707,133207,11,9,(-12),0,[[13]]⟩]⟩,
  ⟨49,true,1,7,[],[]⟩,
  ⟨50,false,2,5,[0,0,0,0,0,0],[]⟩,
  ⟨51,true,51,1,[],[]⟩,
  ⟨52,true,13,2,[],[]⟩,
  ⟨53,true,53,1,[],[]⟩,
  ⟨54,true,6,3,[],[]⟩
]
private theorem c1_2_ok : c1_2.all (checkWCert 1) = true := by rfl
private theorem c1_2_ws : c1_2.map WCert.w = List.range' 37 18 := by rfl

private def c1_3 : List WCert := [
  ⟨55,false,55,1,[0,0,0,0,3,11,3,11,0,0,0,0,11,5,5,5,11,3,11,3,0,0,0,0,0,0,0,0,5,5,5,5,11,5,5,5,0,0,0,0,0,0,0,0,1,11,1,11],[⟨11,355,1,(-1),2024705,19451,107051427680,1072760,(-24493),8401433,30378,(-5),50,281,0,[[0]]⟩,⟨55,71,1,(-1),4527388,43494,107051427680,1072760,(-24493),8401433,30378,(-5),50,281,0,[[0]]⟩]⟩,
  ⟨56,false,14,2,[0,0,0,0,0,0,0,0],[]⟩,
  ⟨57,false,57,1,[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,19,19,0,0,0,0,0,0,3,3],[]⟩,
  ⟨58,false,58,1,[71,71,0,0,71,71,0,0,29,29,0,0,29,29,0,0],[]⟩,
  ⟨59,false,59,1,[59,1,0,0,0,0,1,59,59,1,0,0,0,0,1,59],[⟨1,4189,13,(-1),2188828,20099,95000060176,(-324961),26609,(-8828397),(-10616),(-12),17,325,0,[[0]]⟩,⟨59,71,5,(-1),10426934,95748,95000060176,(-324961),26609,(-8828397),(-10616),(-12),17,325,1,[[25,0,25]]⟩,⟨1,4189,65,(-1),4894417,44944,95000060176,(-324961),26609,(-8828397),(-10616),(-12),17,325,0,[[0]]⟩,⟨59,71,1,(-1),4663074,42820,95000060176,(-324961),26609,(-8828397),(-10616),(-12),17,325,0,[[0]]⟩]⟩,
  ⟨60,false,15,2,[5,3,71,71,5,5,3,3],[]⟩,
  ⟨61,false,61,1,[0,0,0,0,71,61,61,71,61,3,0,0,0,0,0,0,0,0,0,0,0,0,1,61],[⟨61,71,1,(-1),4728731,42494,111591998165,(-246473),23757,(-10067331),3266,(-10),9,425,0,[[0]]⟩]⟩,
  ⟨62,false,62,1,[31,71,31,71,0,0,0,0,31,7,31,7,0,0,0,0],[]⟩,
  ⟨63,true,7,3,[],[]⟩,
  ⟨64,true,1,8,[],[]⟩,
  ⟨65,true,65,1,[],[]⟩,
  ⟨66,false,66,1,[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[]⟩,
  ⟨67,false,67,1,[71,67,0,0,0,0,67,71,67,3,0,0,0,0,1,67],[⟨67,71,1,(-1),4918015,41560,17693169534,1397504,(-7733),9119201,120104,7,72,61,0,[[21]]⟩]⟩,
  ⟨68,false,17,2,[0,0,1,17],[⟨17,71,1,(-1),2474256,41410,2502339159,(-1568497),56773,(-3316934),(-31911),(-6),31,41,0,[[0]]⟩]⟩,
  ⟨69,true,69,1,[],[]⟩,
  ⟨70,false,70,1,[0,0,7,5,71,7,0,0,71,7,0,0,0,0,5,5,5,5,0,0,0,0,7,3,0,0,1,7,5,5,0,0],[⟨14,355,1,(-1),2239948,18387,94360316470,1635303,3241,(-3887558),138057,11,(-36),(-334),0,[[12]]⟩]⟩
]
private theorem c1_3_ok : c1_3.all (checkWCert 1) = true := by rfl
private theorem c1_3_ws : c1_3.map WCert.w = List.range' 55 16 := by rfl

private def c2q_0 : List WCert := [
  ⟨1,true,1,1,[],[]⟩,
  ⟨2,false,2,1,[1,1,1,1],[⟨142,1,73,(-1),69814605,4113865,5000953895,(-716149),72735,(-2450731),(-83936),(-1),11,21,33,[[379,367,355,342,330,317,305,292,279,267,254,241,228,215,202,188,175,161,146,132],[116,100,82,61,33,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,33,61,82,100,116,132,146,161,175,188,202,215,228,241,254,267,279,292],[305,317,330,342,355,367,379]]⟩,⟨71,2,73,(-1),49366374,2908941,5000953895,(-716149),72735,(-2450731),(-83936),(-1),11,21,23,[[264,252,239,227,214,202,189,176,163,150,137,123,109,94,79,62,42,0,0,0],[0,0,0,0,0,0,0,0,0,0,42,62,79,94,109,123,137,150,163,176],[189,202,214,227,239,252,264]]⟩,⟨142,1,1,(-1),8171177,481491,5000953895,(-716149),72735,(-2450731),(-83936),(-1),11,21,3,[[33,20,0,0,0,20,33]]⟩,⟨71,2,1,(-1),5777890,340465,5000953895,(-716149),72735,(-2450731),(-83936),(-1),11,21,2,[[22,8,0,8,22]]⟩]⟩,
  ⟨3,false,3,1,[1,1,0,0,0,0,1,1],[⟨213,1,37,(-1),60670785,2908941,96987105901,1645394,(-20013),958707,133207,11,9,(-12),25,[[468,457,446,435,424,414,404,394,385,375,366,358,350,342,335,328,322,316,311,307],[303,300,297,295,294,294,294,295,297,300,303,307,311,316,322,328,335,342,350,358],[366,375,385,394,404,414,424,435,446,457,468]]⟩,⟨71,3,37,(-1),35028295,1679478,96987105901,1645394,(-20013),958707,133207,11,9,(-12),14,[[265,254,244,233,224,214,206,198,191,184,179,175,172,170,169,170,172,175,179,184],[191,198,206,214,224,233,244,254,265]]⟩,⟨213,1,1,(-1),9974216,478227,96987105901,1645394,(-20013),958707,133207,11,9,(-12),4,[[75,65,56,50,48,50,56,65,75]]⟩,⟨71,3,1,(-1),5758611,276104,96987105901,1645394,(-20013),958707,133207,11,9,(-12),2,[[40,31,27,31,40]]⟩]⟩,
  ⟨4,true,1,2,[],[]⟩,
  ⟨5,true,5,1,[],[]⟩,
  ⟨6,true,6,1,[],[]⟩,
  ⟨7,true,7,1,[],[]⟩,
  ⟨8,false,2,2,[0,0,1,1],[⟨142,1,1,(-1),8016719,462845,5000953895,(-716149),72735,(-2450731),(-83936),(-1),11,21,3,[[33,20,0,0,0,20,33]]⟩,⟨71,2,1,(-1),5668678,327281,5000953895,(-716149),72735,(-2450731),(-83936),(-1),11,21,2,[[22,8,0,8,22]]⟩]⟩,
  ⟨9,true,1,3,[],[]⟩,
  ⟨10,false,10,1,[0,0,3,3,0,0,5,5,0,0,5,5,0,0,3,3,0,0,1,1],[⟨710,1,1,(-1),17820885,457096,14887737895,(-461031),25201,(-7750028),(-93391),(-1),22,226,2,[[46,0,0,0,46]]⟩,⟨71,10,1,(-1),5635450,144546,14887737895,(-461031),25201,(-7750028),(-93391),(-1),22,226,0,[[0]]⟩]⟩,
  ⟨11,false,11,1,[11,1,0,0,0,0,1,71],[⟨71,11,41,(-1),35981624,877079,98768310929,(-294523),36495,(-6168449),(-44978),(-4),13,153,6,[[128,88,29,0,0,0,0,0,0,0,29,88,128]]⟩,⟨781,1,1,(-1),18637386,454300,98768310929,(-294523),36495,(-6168449),(-44978),(-4),13,153,3,[[62,0,0,0,0,0,62]]⟩]⟩,
  ⟨12,false,3,2,[3,3,1,1],[⟨213,1,1,(-1),9705811,451555,96987105901,1645394,(-20013),958707,133207,11,9,(-12),3,[[65,56,50,48,50,56,65]]⟩,⟨71,3,1,(-1),5603648,260705,96987105901,1645394,(-20013),958707,133207,11,9,(-12),2,[[40,31,27,31,40]]⟩]⟩
]
private theorem c2q_0_ok : c2q_0.all (checkWCert 2) = true := by rfl
private theorem c2q_0_ws : c2q_0.map WCert.w = List.range' 1 12 := by rfl

private def c2q_1 : List WCert := [
  ⟨13,true,13,1,[],[]⟩,
  ⟨14,false,14,1,[0,0,0,0,1,71,1,71,7,1,7,1,0,0,0,0],[⟨497,2,5,(-1),32971362,705522,2060891707,(-1191770),(-53551),3707279,(-33426),(-6),(-26),53,10,[[290,256,220,183,144,99,31,0,0,0,0,0,0,0,31,99,144,183,220,256],[290]]⟩,⟨994,1,5,(-1),46628531,997758,2060891707,(-1191770),(-53551),3707279,(-33426),(-6),(-26),53,15,[[440,406,371,336,300,263,225,183,137,77,0,0,0,0,0,0,0,0,0,0],[0,77,137,183,225,263,300,336,371,406,440]]⟩,⟨142,7,85,(-1),72665328,1554894,2060891707,(-1191770),(-53551),3707279,(-33426),(-6),(-26),53,24,[[707,673,639,604,570,535,499,463,426,388,349,309,265,218,164,89,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,89,164,218,265,309,349,388],[426,463,499,535,570,604,639,673,707]]⟩,⟨71,14,85,(-1),51382144,1099476,2060891707,(-1191770),(-53551),3707279,(-33426),(-6),(-26),53,17,[[501,467,432,398,363,326,289,251,210,165,111,0,0,0,0,0,0,0,0,0],[0,0,0,0,111,165,210,251,289,326,363,398,432,467,501]]⟩]⟩,
  ⟨15,false,15,1,[3,3,5,5,0,0,0,0,0,0,0,0,5,3,1,1],[⟨1065,1,1,(-1),21527622,443609,3841938757,456697,66696,(-3305826),39149,(-19),(-18),39,6,[[134,79,0,0,0,0,0,0,0,0,0,79,134]]⟩,⟨71,15,1,(-1),5558400,114539,3841938757,456697,66696,(-3305826),39149,(-19),(-18),39,1,[[0,0,0]]⟩]⟩,
  ⟨16,true,1,4,[],[]⟩,
  ⟨17,false,17,1,[71,17,0,0,71,17,0,0,0,0,0,0,0,0,0,0],[]⟩,
  ⟨18,false,2,3,[1,1,1,1],[⟨142,1,89,(-1),73591056,4113865,5000953895,(-716149),72735,(-2450731),(-83936),(-1),11,21,34,[[389,376,364,351,339,326,314,301,288,275,262,249,236,223,210,196,182,168,153,138],[123,106,88,67,39,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,39,67,88,106,123,138,153,168,182,196,210,223,236,249,262,275],[288,301,314,326,339,351,364,376,389]]⟩,⟨71,2,89,(-1),52036728,2908941,5000953895,(-716149),72735,(-2450731),(-83936),(-1),11,21,24,[[274,262,249,237,224,211,199,186,173,160,146,132,118,104,88,71,52,25,0,0],[0,0,0,0,0,0,0,0,0,0,0,25,52,71,88,104,118,132,146,160],[173,186,199,211,224,237,249,262,274]]⟩,⟨142,1,1,(-1),7800629,436068,5000953895,(-716149),72735,(-2450731),(-83936),(-1),11,21,3,[[33,20,0,0,0,20,33]]⟩,⟨71,2,1,(-1),5515881,308347,5000953895,(-716149),72735,(-2450731),(-83936),(-1),11,21,2,[[22,8,0,8,22]]⟩]⟩,
  ⟨19,true,19,1,[],[]⟩,
  ⟨20,true,5,2,[],[]⟩,
  ⟨21,false,21,1,[0,0,3,3,0,0,0,0,71,7,0,0,0,0,3,71,0,0,0,0,1,71,0,0],[⟨497,3,1,(-1),14487669,247625,21083527632,(-3588709),(-12832),1128662,(-62385),53,(-22),(-19),4,[[224,199,179,166,162,166,179,199,224]]⟩]⟩,
  ⟨22,true,22,1,[],[]⟩,
  ⟨23,false,23,1,[71,23,0,0,0,0,1,71],[⟨1633,1,1,(-1),26139162,424312,109898990947,(-2652029),42726,(-3695876),(-30337),17,50,51,9,[[400,363,328,294,261,232,206,185,171,166,171,185,206,232,261,294,328,363,400]]⟩]⟩,
  ⟨24,true,6,2,[],[]⟩
]
private theorem c2q_1_ok : c2q_1.all (checkWCert 2) = true := by rfl
private theorem c2q_1_ws : c2q_1.map WCert.w = List.range' 13 12 := by rfl

private def c2q_2 : List WCert := [
  ⟨25,true,1,5,[],[]⟩,
  ⟨26,false,26,1,[0,0,13,1,0,0,1,71],[⟨71,26,97,(-1),53321777,806795,75418294293,(-1918417),(-48796),4446912,(-11141),(-3),(-40),82,17,[[716,672,628,584,539,495,450,404,358,312,264,213,159,94,0,0,0,0,0,0],[0,94,159,213,264,312,358,404,450,495,539,584,628,672,716]]⟩,⟨1846,1,1,(-1),27606108,417699,75418294293,(-1918417),(-48796),4446912,(-11141),(-3),(-40),82,9,[[379,335,291,246,201,154,105,42,0,0,0,42,105,154,201,246,291,335,379]]⟩]⟩,
  ⟨27,false,3,3,[0,0,71,71,7,7,0,0,0,0,1,1],[⟨213,1,1,(-1),9357092,415563,96987105901,1645394,(-20013),958707,133207,11,9,(-12),3,[[65,56,50,48,50,56,65]]⟩,⟨71,3,1,(-1),5402316,239925,96987105901,1645394,(-20013),958707,133207,11,9,(-12),2,[[40,31,27,31,40]]⟩]⟩,
  ⟨28,true,7,2,[],[]⟩,
  ⟨29,true,29,1,[],[]⟩,
  ⟨30,true,30,1,[],[]⟩,
  ⟨31,true,31,1,[],[]⟩,
  ⟨32,false,2,4,[0,0,1,1],[⟨142,1,1,(-1),7561726,405351,5000953895,(-716149),72735,(-2450731),(-83936),(-1),11,21,3,[[33,20,0,0,0,20,33]]⟩,⟨71,2,1,(-1),5346944,286626,5000953895,(-716149),72735,(-2450731),(-83936),(-1),11,21,2,[[22,8,0,8,22]]⟩]⟩,
  ⟨33,true,33,1,[],[]⟩,
  ⟨34,true,34,1,[],[]⟩,
  ⟨35,true,35,1,[],[]⟩,
  ⟨36,true,1,6,[],[]⟩
]
private theorem c2q_2_ok : c2q_2.all (checkWCert 2) = true := by rfl
private theorem c2q_2_ws : c2q_2.map WCert.w = List.range' 25 12 := by rfl

private def c2q_3 : List WCert := [
  ⟨37,true,37,1,[],[]⟩,
  ⟨38,false,38,1,[0,0,1,1,1,1,0,0],[⟨2698,1,109,(-1),340234303,4113865,94005970550,3885933,14410,(-700433),58743,61,(-21),(-37),87,[[6193,6155,6118,6080,6043,6006,5969,5933,5897,5861,5825,5789,5754,5719,5684,5650,5616,5582,5548,5514],[5481,5448,5416,5384,5352,5320,5289,5258,5227,5197,5167,5138,5108,5079,5051,5023,4995,4968,4941,4914],[4888,4862,4837,4812,4788,4764,4740,4717,4694,4672,4651,4629,4609,4588,4569,4549,4531,4513,4495,4478],[4461,4445,4430,4415,4400,4386,4373,4360,4348,4337,4326,4316,4306,4297,4288,4281,4273,4267,4261,4255],[4251,4246,4243,4240,4238,4236,4235,4235,4235,4236,4238,4240,4243,4246,4251,4255,4261,4267,4273,4281],[4288,4297,4306,4316,4326,4337,4348,4360,4373,4386,4400,4415,4430,4445,4461,4478,4495,4513,4531,4549],[4569,4588,4609,4629,4651,4672,4694,4717,4740,4764,4788,4812,4837,4862,4888,4914,4941,4968,4995,5023],[5051,5079,5108,5138,5167,5197,5227,5258,5289,5320,5352,5384,5416,5448,5481,5514,5548,5582,5616,5650],[5684,5719,5754,5789,5825,5861,5897,5933,5969,6006,6043,6080,6118,6155,6193]]⟩,⟨71,38,109,(-1),55193291,667357,94005970550,3885933,14410,(-700433),58743,61,(-21),(-37),14,[[1000,963,927,893,861,831,802,777,754,734,717,704,694,689,687,689,694,704,717,734],[754,777,802,831,861,893,927,963,1000]]⟩,⟨1349,2,1,(-1),23043571,278626,94005970550,3885933,14410,(-700433),58743,61,(-21),(-37),5,[[386,354,326,305,291,286,291,305,326,354,386]]⟩,⟨142,19,1,(-1),7476314,90398,94005970550,3885933,14410,(-700433),58743,61,(-21),(-37),1,[[106,93,106]]⟩]⟩,
  ⟨39,false,39,1,[13,3,3,3,0,0,0,0,0,0,0,0,13,3,3,71,71,13,71,13,0,0,0,0,0,0,0,0,1,71,1,71],[⟨923,3,1,(-1),19026725,226460,52924661454,2134013,(-13462),2954015,93063,17,41,(-64),3,[[201,163,135,125,135,163,201]]⟩,⟨2769,1,1,(-1),32955280,392241,52924661454,2134013,(-13462),2954015,93063,17,41,(-64),5,[[341,302,268,241,223,216,223,241,268,302,341]]⟩]⟩,
  ⟨40,false,10,2,[1,1,0,0,0,0,5,5,5,5,0,0,0,0,1,1],[⟨355,2,37,(-1),71648991,1679478,14887737895,(-461031),25201,(-8211059),(-68190),(-1),21,269,10,[[240,210,179,147,111,67,0,0,0,0,0,0,0,0,0,67,111,147,179,210],[240]]⟩,⟨142,5,37,(-1),45314798,1062195,14887737895,(-461031),25201,(-8211059),(-68190),(-1),21,269,6,[[142,111,78,33,0,0,0,0,0,33,78,111,142]]⟩,⟨710,1,1,(-1),16658040,390470,14887737895,(-461031),25201,(-8211059),(-68190),(-1),21,269,2,[[46,0,0,0,46]]⟩,⟨71,10,1,(-1),5267727,123477,14887737895,(-461031),25201,(-8211059),(-68190),(-1),21,269,0,[[0]]⟩]⟩,
  ⟨41,false,41,1,[71,41,0,0,0,0,71,41,0,0,0,0,0,0,0,0,0,0,0,0],[]⟩,
  ⟨42,true,42,1,[],[]⟩,
  ⟨43,true,43,1,[],[]⟩,
  ⟨44,false,11,2,[71,11,1,71,71,11,1,71],[⟨781,1,5,(-1),38800642,857800,98768310929,(-294523),36495,(-6462972),(-8483),(-4),9,175,7,[[150,111,62,0,0,0,0,0,0,0,0,0,62,111,150]]⟩,⟨781,1,1,(-1),17352160,383619,98768310929,(-294523),36495,(-6462972),(-8483),(-4),9,175,3,[[62,0,0,0,0,0,62]]⟩]⟩,
  ⟨45,true,5,3,[],[]⟩,
  ⟨46,true,46,1,[],[]⟩,
  ⟨47,true,47,1,[],[]⟩,
  ⟨48,false,3,4,[3,71,71,71,3,3,1,1],[⟨213,1,1,(-1),9003550,377117,96987105901,1645394,(-20013),958707,133207,11,9,(-12),3,[[65,56,50,48,50,56,65]]⟩,⟨71,3,1,(-1),5198197,217728,96987105901,1645394,(-20013),958707,133207,11,9,(-12),1,[[31,27,31]]⟩]⟩
]
private theorem c2q_3_ok : c2q_3.all (checkWCert 2) = true := by rfl
private theorem c2q_3_ws : c2q_3.map WCert.w = List.range' 37 12 := by rfl

private def c2q_4 : List WCert := [
  ⟨49,true,1,7,[],[]⟩,
  ⟨50,false,2,5,[71,71,11,11,1,1],[⟨142,1,1,(-1),7328627,373987,5000953895,(-716149),72735,(-2450731),(-83936),(-1),11,21,3,[[33,20,0,0,0,20,33]]⟩,⟨71,2,1,(-1),5182124,264449,5000953895,(-716149),72735,(-2450731),(-83936),(-1),11,21,2,[[22,8,0,8,22]]⟩]⟩,
  ⟨51,true,51,1,[],[]⟩,
  ⟨52,true,13,2,[],[]⟩,
  ⟨53,true,53,1,[],[]⟩,
  ⟨54,true,6,3,[],[]⟩,
  ⟨55,false,55,1,[0,0,0,0,3,71,3,71,0,0,0,0,11,5,5,5,11,3,11,3,0,0,0,0,0,0,0,0,5,5,5,71,11,5,5,5,0,0,0,0,0,0,0,0,1,71,1,71],[⟨781,5,1,(-1),17060585,163900,107051427680,1072760,(-24493),8401433,30378,(-5),50,281,2,[[108,0,0,0,108]]⟩,⟨3905,1,1,(-1),38148646,366492,107051427680,1072760,(-24493),8401433,30378,(-5),50,281,5,[[279,207,124,0,0,0,0,0,124,207,279]]⟩]⟩,
  ⟨56,false,14,2,[0,0,0,0,0,0,0,0],[]⟩,
  ⟨57,false,57,1,[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,19,3,0,0,0,0,0,0,1,1,0,0],[⟨1349,3,1,(-1),22358765,209934,113364452705,(-2207921),(-14258),5567319,(-72007),17,(-69),42,3,[[243,197,164,151,164,197,243]]⟩,⟨213,19,1,(-1),8884460,83419,113364452705,(-2207921),(-14258),5567319,(-72007),17,(-69),42,1,[[87,60,87]]⟩]⟩,
  ⟨58,false,58,1,[0,0,29,29,0,0,29,29,0,0,3,3,0,0,1,1],[⟨4118,1,1,(-1),39010716,362205,6843366874,(-2588606),(-18809),4480443,(-59527),22,(-68),23,7,[[540,488,439,395,357,327,307,300,307,327,357,395,439,488,540]]⟩,⟨71,58,1,(-1),5122325,47559,6843366874,(-2588606),(-18809),4480443,(-59527),22,(-68),23,0,[[39]]⟩]⟩,
  ⟨59,false,59,1,[59,1,0,0,0,0,1,71,59,1,0,0,0,0,1,71],[⟨71,59,13,(-1),18443695,169365,95000060176,(-324961),26609,(-8828397),(-10616),(-12),17,325,2,[[75,0,0,0,75]]⟩,⟨4189,1,5,(-1),87859221,806795,95000060176,(-324961),26609,(-8828397),(-10616),(-12),17,325,10,[[409,296,129,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,296],[409]]⟩,⟨71,59,65,(-1),41241332,378711,95000060176,(-324961),26609,(-8828397),(-10616),(-12),17,325,5,[[222,107,0,0,0,0,0,0,0,107,222]]⟩,⟨4189,1,1,(-1),39291811,360809,95000060176,(-324961),26609,(-8828397),(-10616),(-12),17,325,4,[[129,0,0,0,0,0,0,0,129]]⟩]⟩,
  ⟨60,false,15,2,[5,5,3,3,5,3,1,1],[⟨1065,1,1,(-1),19784983,359430,3841938757,456697,66696,(-3305826),39149,(-19),(-18),39,6,[[134,79,0,0,0,0,0,0,0,0,0,79,134]]⟩,⟨71,15,1,(-1),5108452,92804,3841938757,456697,66696,(-3305826),39149,(-19),(-18),39,1,[[0,0,0]]⟩]⟩
]
private theorem c2q_4_ok : c2q_4.all (checkWCert 2) = true := by rfl
private theorem c2q_4_ws : c2q_4.map WCert.w = List.range' 49 12 := by rfl

private def c2q_5 : List WCert := [
  ⟨61,false,61,1,[0,0,71,61,0,0,0,0,0,0,0,0,0,0,61,71,61,3,1,71,0,0,0,0],[⟨4331,1,2,(-1),56349593,506381,111591998165,(-246473),23757,(-10067331),3266,(-10),9,425,6,[[263,147,0,0,0,0,0,0,0,0,0,147,263]]⟩]⟩,
  ⟨62,false,62,1,[31,71,31,71,0,0,0,0,31,7,31,7,0,0,0,0],[]⟩,
  ⟨63,true,7,3,[],[]⟩,
  ⟨64,true,1,8,[],[]⟩,
  ⟨65,true,65,1,[],[]⟩,
  ⟨66,false,66,1,[11,1,71,3,11,1,3,3,11,3,1,71,3,71,1,71],[⟨426,11,137,(-1),145330693,1240377,93026468186,4057282,18951,(-2232313),48323,62,(-56),(-25),32,[[2901,2849,2799,2749,2700,2652,2605,2558,2513,2469,2426,2384,2343,2304,2266,2229,2195,2161,2130,2100],[2072,2045,2021,1999,1979,1961,1946,1932,1921,1913,1907,1903,1902,1903,1907,1913,1921,1932,1946,1961],[1979,1999,2021,2045,2072,2100,2130,2161,2195,2229,2266,2304,2343,2384,2426,2469,2513,2558,2605,2652],[2700,2749,2799,2849,2901]]⟩,⟨142,33,137,(-1),83906715,716132,93026468186,4057282,18951,(-2232313),48323,62,(-56),(-25),18,[[1650,1600,1551,1503,1457,1413,1371,1331,1294,1259,1227,1198,1172,1150,1131,1117,1106,1100,1098,1100],[1106,1117,1131,1150,1172,1198,1227,1259,1294,1331,1371,1413,1457,1503,1551,1600,1650]]⟩,⟨1562,3,1,(-1),23775670,202922,93026468186,4057282,18951,(-2232313),48323,62,(-56),(-25),5,[[462,414,372,339,318,311,318,339,372,414,462]]⟩,⟨4686,1,1,(-1),41180660,351471,93026468186,4057282,18951,(-2232313),48323,62,(-56),(-25),9,[[818,768,721,677,638,604,576,556,543,539,543,556,576,604,638,677,721,768,818]]⟩]⟩,
  ⟨67,false,67,1,[71,67,0,0,0,0,67,71,67,3,0,0,0,0,1,71],[⟨4757,1,1,(-1),41440106,350195,17693169534,1397504,(-7733),9119201,120104,7,72,61,3,[[275,228,195,182,195,228,275]]⟩]⟩,
  ⟨68,false,17,2,[71,17,0,0],[]⟩,
  ⟨69,true,69,1,[],[]⟩,
  ⟨70,false,70,1,[0,0,7,5,71,7,0,0,71,7,0,0,0,0,5,71,5,71,0,0,0,0,7,3,0,0,1,71,5,71,0,0],[⟨994,5,1,(-1),18874364,154937,94360316470,1635303,3241,(-3887558),138057,11,(-36),(-334),1,[[126,104,126]]⟩]⟩
]
private theorem c2q_5_ok : c2q_5.all (checkWCert 2) = true := by rfl
private theorem c2q_5_ws : c2q_5.map WCert.w = List.range' 61 10 := by rfl

private theorem lookup_c2p (w : ℕ) (hlo : 1 ≤ w) (hhi : w ≤ 141) :
    ∃ wc : WCert, wc.w = w ∧ checkWCert 0 wc = true := by
  by_cases h0 : w ≤ 18
  · have hmem : w ∈ c2p_0.map WCert.w := by
      rw [c2p_0_ws, List.mem_range']; exact ⟨w - 1, by omega, by omega⟩
    obtain ⟨wc, hwm, hwe⟩ := List.mem_map.mp hmem
    exact ⟨wc, hwe, (List.all_eq_true.mp c2p_0_ok) wc hwm⟩
  by_cases h1 : w ≤ 36
  · have hmem : w ∈ c2p_1.map WCert.w := by
      rw [c2p_1_ws, List.mem_range']; exact ⟨w - 19, by omega, by omega⟩
    obtain ⟨wc, hwm, hwe⟩ := List.mem_map.mp hmem
    exact ⟨wc, hwe, (List.all_eq_true.mp c2p_1_ok) wc hwm⟩
  by_cases h2 : w ≤ 54
  · have hmem : w ∈ c2p_2.map WCert.w := by
      rw [c2p_2_ws, List.mem_range']; exact ⟨w - 37, by omega, by omega⟩
    obtain ⟨wc, hwm, hwe⟩ := List.mem_map.mp hmem
    exact ⟨wc, hwe, (List.all_eq_true.mp c2p_2_ok) wc hwm⟩
  by_cases h3 : w ≤ 72
  · have hmem : w ∈ c2p_3.map WCert.w := by
      rw [c2p_3_ws, List.mem_range']; exact ⟨w - 55, by omega, by omega⟩
    obtain ⟨wc, hwm, hwe⟩ := List.mem_map.mp hmem
    exact ⟨wc, hwe, (List.all_eq_true.mp c2p_3_ok) wc hwm⟩
  by_cases h4 : w ≤ 90
  · have hmem : w ∈ c2p_4.map WCert.w := by
      rw [c2p_4_ws, List.mem_range']; exact ⟨w - 73, by omega, by omega⟩
    obtain ⟨wc, hwm, hwe⟩ := List.mem_map.mp hmem
    exact ⟨wc, hwe, (List.all_eq_true.mp c2p_4_ok) wc hwm⟩
  by_cases h5 : w ≤ 108
  · have hmem : w ∈ c2p_5.map WCert.w := by
      rw [c2p_5_ws, List.mem_range']; exact ⟨w - 91, by omega, by omega⟩
    obtain ⟨wc, hwm, hwe⟩ := List.mem_map.mp hmem
    exact ⟨wc, hwe, (List.all_eq_true.mp c2p_5_ok) wc hwm⟩
  by_cases h6 : w ≤ 126
  · have hmem : w ∈ c2p_6.map WCert.w := by
      rw [c2p_6_ws, List.mem_range']; exact ⟨w - 109, by omega, by omega⟩
    obtain ⟨wc, hwm, hwe⟩ := List.mem_map.mp hmem
    exact ⟨wc, hwe, (List.all_eq_true.mp c2p_6_ok) wc hwm⟩
  · have hmem : w ∈ c2p_7.map WCert.w := by
      rw [c2p_7_ws, List.mem_range']; exact ⟨w - 127, by omega, by omega⟩
    obtain ⟨wc, hwm, hwe⟩ := List.mem_map.mp hmem
    exact ⟨wc, hwe, (List.all_eq_true.mp c2p_7_ok) wc hwm⟩

private theorem lookup_c1 (w : ℕ) (hlo : 1 ≤ w) (hhi : w ≤ 70) :
    ∃ wc : WCert, wc.w = w ∧ checkWCert 1 wc = true := by
  by_cases h0 : w ≤ 18
  · have hmem : w ∈ c1_0.map WCert.w := by
      rw [c1_0_ws, List.mem_range']; exact ⟨w - 1, by omega, by omega⟩
    obtain ⟨wc, hwm, hwe⟩ := List.mem_map.mp hmem
    exact ⟨wc, hwe, (List.all_eq_true.mp c1_0_ok) wc hwm⟩
  by_cases h1 : w ≤ 36
  · have hmem : w ∈ c1_1.map WCert.w := by
      rw [c1_1_ws, List.mem_range']; exact ⟨w - 19, by omega, by omega⟩
    obtain ⟨wc, hwm, hwe⟩ := List.mem_map.mp hmem
    exact ⟨wc, hwe, (List.all_eq_true.mp c1_1_ok) wc hwm⟩
  by_cases h2 : w ≤ 54
  · have hmem : w ∈ c1_2.map WCert.w := by
      rw [c1_2_ws, List.mem_range']; exact ⟨w - 37, by omega, by omega⟩
    obtain ⟨wc, hwm, hwe⟩ := List.mem_map.mp hmem
    exact ⟨wc, hwe, (List.all_eq_true.mp c1_2_ok) wc hwm⟩
  · have hmem : w ∈ c1_3.map WCert.w := by
      rw [c1_3_ws, List.mem_range']; exact ⟨w - 55, by omega, by omega⟩
    obtain ⟨wc, hwm, hwe⟩ := List.mem_map.mp hmem
    exact ⟨wc, hwe, (List.all_eq_true.mp c1_3_ok) wc hwm⟩

private theorem lookup_c2q (w : ℕ) (hlo : 1 ≤ w) (hhi : w ≤ 70) :
    ∃ wc : WCert, wc.w = w ∧ checkWCert 2 wc = true := by
  by_cases h0 : w ≤ 12
  · have hmem : w ∈ c2q_0.map WCert.w := by
      rw [c2q_0_ws, List.mem_range']; exact ⟨w - 1, by omega, by omega⟩
    obtain ⟨wc, hwm, hwe⟩ := List.mem_map.mp hmem
    exact ⟨wc, hwe, (List.all_eq_true.mp c2q_0_ok) wc hwm⟩
  by_cases h1 : w ≤ 24
  · have hmem : w ∈ c2q_1.map WCert.w := by
      rw [c2q_1_ws, List.mem_range']; exact ⟨w - 13, by omega, by omega⟩
    obtain ⟨wc, hwm, hwe⟩ := List.mem_map.mp hmem
    exact ⟨wc, hwe, (List.all_eq_true.mp c2q_1_ok) wc hwm⟩
  by_cases h2 : w ≤ 36
  · have hmem : w ∈ c2q_2.map WCert.w := by
      rw [c2q_2_ws, List.mem_range']; exact ⟨w - 25, by omega, by omega⟩
    obtain ⟨wc, hwm, hwe⟩ := List.mem_map.mp hmem
    exact ⟨wc, hwe, (List.all_eq_true.mp c2q_2_ok) wc hwm⟩
  by_cases h3 : w ≤ 48
  · have hmem : w ∈ c2q_3.map WCert.w := by
      rw [c2q_3_ws, List.mem_range']; exact ⟨w - 37, by omega, by omega⟩
    obtain ⟨wc, hwm, hwe⟩ := List.mem_map.mp hmem
    exact ⟨wc, hwe, (List.all_eq_true.mp c2q_3_ok) wc hwm⟩
  by_cases h4 : w ≤ 60
  · have hmem : w ∈ c2q_4.map WCert.w := by
      rw [c2q_4_ws, List.mem_range']; exact ⟨w - 49, by omega, by omega⟩
    obtain ⟨wc, hwm, hwe⟩ := List.mem_map.mp hmem
    exact ⟨wc, hwe, (List.all_eq_true.mp c2q_4_ok) wc hwm⟩
  · have hmem : w ∈ c2q_5.map WCert.w := by
      rw [c2q_5_ws, List.mem_range']; exact ⟨w - 61, by omega, by omega⟩
    obtain ⟨wc, hwm, hwe⟩ := List.mem_map.mp hmem
    exact ⟨wc, hwe, (List.all_eq_true.mp c2q_5_ok) wc hwm⟩

/-! ## Reduction of `Attained n₀` to C2p, C1, C2q -/

private theorem elim_c2p (u v area : ℕ) (hu : 0 < u) (hv : 0 < v)
    (hun : u < n₀) (hvn : v < n₀)
    (hpu : p₀ ∣ u) (hpv : ¬ p₀ ∣ v) (hqs : q₀ ∣ n₀ + u + v)
    (hEq : n₀ * u * v * (n₀ + u + v) = area ^ 2) : False := by
  obtain ⟨x, hx⟩ := hpu
  obtain ⟨w, hw⟩ := hqs
  have hx_pos : 0 < x := by nlinarith
  have hx_lt : x < q₀ := by rw [n₀_eq, hx] at hun; nlinarith
  have hwp : p₀ < w := by
    have : p₀ * q₀ < q₀ * w := by rw [← n₀_eq, ← hw]; omega
    nlinarith
  have hwlt : w < 3 * p₀ := by
    have : q₀ * w < 3 * (p₀ * q₀) := by rw [← hw, ← n₀_eq]; omega
    nlinarith
  set c := w - p₀
  have hc_lo : 1 ≤ c := by omega
  have hc_hi : c ≤ 141 := by have : p₀ = 71 := rfl; omega
  have hw_eq : w = p₀ + c := by omega
  have hsum : p₀ * x + v = c * q₀ := by
    have : q₀ * (p₀ + c) = p₀ * q₀ + p₀ * x + v := by rw [← hw_eq, ← hw, n₀_eq, hx]
    linarith
  have hxy_sq : ∃ t : ℕ, x * v * (p₀ + c) = t ^ 2 := by
    have hprod : (p₀ * q₀) ^ 2 * (x * v * (p₀ + c)) = area ^ 2 := by
      rw [← hEq, hw, hw_eq, n₀_eq, hx]; ring
    obtain ⟨t, ht⟩ := (Nat.pow_dvd_pow_iff (by omega : 2 ≠ 0)).mp
      (⟨x * v * (p₀ + c), hprod.symm⟩ : (p₀ * q₀) ^ 2 ∣ area ^ 2)
    exact ⟨t, Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < p₀ * q₀) 2) (by rw [hprod, ht]; ring)⟩
  set g := Nat.gcd x v
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left v hx_pos
  have hgx : g ∣ x := Nat.gcd_dvd_left x v
  have hgv : g ∣ v := Nat.gcd_dvd_right x v
  have hg_cop_q : Nat.Coprime g q₀ :=
    (q₀_prime.coprime_iff_not_dvd.mpr (fun hd => by
      have : q₀ ≤ g := Nat.le_of_dvd hg_pos hd
      have : g ≤ x := Nat.le_of_dvd hx_pos hgx
      omega)).symm
  have hg_dvd_c : g ∣ c := hg_cop_q.dvd_of_dvd_mul_right
    (hsum ▸ dvd_add (dvd_mul_of_dvd_right hgx p₀) hgv)
  set a := x / g; set b := v / g; set cp := c / g
  have ha_eq : x = g * a := (Nat.mul_div_cancel' hgx).symm
  have hb_eq : v = g * b := (Nat.mul_div_cancel' hgv).symm
  have hc_eq : c = g * cp := (Nat.mul_div_cancel' hg_dvd_c).symm
  have ha_pos : 0 < a := Nat.pos_of_mul_pos_left (ha_eq ▸ hx_pos)
  have hb_pos : 0 < b := Nat.pos_of_mul_pos_left (hb_eq ▸ hv)
  have hcp_pos : 0 < cp := Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd_c) hg_pos
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg_pos
  obtain ⟨t, ht⟩ := hxy_sq
  obtain ⟨t1, ht1⟩ := (Nat.pow_dvd_pow_iff (by omega : 2 ≠ 0)).mp
    (⟨a * b * (p₀ + c), by rw [← ht, ha_eq, hb_eq]; ring⟩ : g ^ 2 ∣ t ^ 2)
  have hsq1 : a * b * (p₀ + c) = t1 ^ 2 :=
    Nat.eq_of_mul_eq_mul_left (pow_pos hg_pos 2) (by
      calc g ^ 2 * (a * b * (p₀ + c)) = x * v * (p₀ + c) := by rw [ha_eq, hb_eq]; ring
        _ = t ^ 2 := ht
        _ = g ^ 2 * t1 ^ 2 := by rw [ht1]; ring)
  have hEq' : (p₀ : ℤ) * (a : ℤ) + (b : ℤ) = (cp : ℤ) * (q₀ : ℤ) := by
    have : g * (p₀ * a + b) = g * (cp * q₀) := by
      calc g * (p₀ * a + b) = p₀ * (g * a) + g * b := by ring
        _ = p₀ * x + v := by rw [← ha_eq, ← hb_eq]
        _ = c * q₀ := hsum
        _ = g * (cp * q₀) := by rw [hc_eq]; ring
    exact_mod_cast Nat.eq_of_mul_eq_mul_left hg_pos this
  have hnp_b : ¬ p₀ ∣ b := fun hd => hpv (hb_eq ▸ dvd_mul_of_dvd_right hd g)
  have hbd : g * a < q₀ ∧ g * b < p₀ * q₀ :=
    ⟨by rw [← ha_eq]; exact hx_lt, by rw [← hb_eq, ← n₀_eq]; exact hvn⟩
  obtain ⟨wc, hww, hwchk⟩ := lookup_c2p c hc_lo hc_hi
  rw [← hww] at hc_eq hsq1
  exact checkWCert_elim 0 wc (Or.inl rfl) hwchk a b g cp t1 ha_pos hb_pos hg_pos hcp_pos hcop
    (by simpa using hc_eq.symm) (by simpa using hsq1) (by simpa using hEq')
    (fun _ => hnp_b) (by simpa using hbd)

private theorem elim_c1 (u v area : ℕ) (hu : 0 < u) (hv : 0 < v)
    (hun : u < n₀) (hvn : v < n₀)
    (hpu : p₀ ∣ u) (hqv : q₀ ∣ v)
    (hEq : n₀ * u * v * (n₀ + u + v) = area ^ 2) : False := by
  obtain ⟨x, hx⟩ := hpu
  obtain ⟨b0, hb0⟩ := hqv
  have hx_pos : 0 < x := by nlinarith
  have hx_lt : x < q₀ := by rw [n₀_eq, hx] at hun; nlinarith
  have hb0_lo : 1 ≤ b0 := by nlinarith
  have hb0_hi : b0 ≤ 70 := by rw [n₀_eq, hb0] at hvn; have : p₀ = 71 := rfl; nlinarith
  set s := n₀ + u + v
  have hs_eq : s = q₀ * (p₀ + b0) + p₀ * x := by
    show n₀ + u + v = _; rw [n₀_eq, hx, hb0]; ring
  have hs_pos : 0 < s := by omega
  have hsq0 : ∃ t : ℕ, x * s * b0 = t ^ 2 := by
    have hprod : (p₀ * q₀) ^ 2 * (x * s * b0) = area ^ 2 := by
      rw [← hEq, n₀_eq, hx, hb0]; ring
    obtain ⟨t, ht⟩ := (Nat.pow_dvd_pow_iff (by omega : 2 ≠ 0)).mp
      (⟨x * s * b0, hprod.symm⟩ : (p₀ * q₀) ^ 2 ∣ area ^ 2)
    exact ⟨t, Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < p₀ * q₀) 2) (by rw [hprod, ht]; ring)⟩
  set g := Nat.gcd x s
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left s hx_pos
  have hgx : g ∣ x := Nat.gcd_dvd_left x s
  have hgs : g ∣ s := Nat.gcd_dvd_right x s
  have hg_cop_q : Nat.Coprime g q₀ :=
    (q₀_prime.coprime_iff_not_dvd.mpr (fun hd => by
      have : q₀ ≤ g := Nat.le_of_dvd hg_pos hd
      have : g ≤ x := Nat.le_of_dvd hx_pos hgx
      omega)).symm
  have hg_dvd_pb : g ∣ p₀ + b0 := hg_cop_q.dvd_of_dvd_mul_left
    ((Nat.dvd_add_left (dvd_mul_of_dvd_right hgx p₀)).mp (hs_eq ▸ hgs))
  set a := x / g; set b := s / g; set cp := (p₀ + b0) / g
  have ha_eq : x = g * a := (Nat.mul_div_cancel' hgx).symm
  have hb_eq : s = g * b := (Nat.mul_div_cancel' hgs).symm
  have hc_eq : p₀ + b0 = g * cp := (Nat.mul_div_cancel' hg_dvd_pb).symm
  have ha_pos : 0 < a := Nat.pos_of_mul_pos_left (ha_eq ▸ hx_pos)
  have hb_pos : 0 < b := Nat.pos_of_mul_pos_left (hb_eq ▸ hs_pos)
  have hcp_pos : 0 < cp := Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd_pb) hg_pos
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg_pos
  obtain ⟨t, ht⟩ := hsq0
  obtain ⟨t1, ht1⟩ := (Nat.pow_dvd_pow_iff (by omega : 2 ≠ 0)).mp
    (⟨a * b * b0, by rw [← ht, ha_eq, hb_eq]; ring⟩ : g ^ 2 ∣ t ^ 2)
  have hsq1 : a * b * b0 = t1 ^ 2 :=
    Nat.eq_of_mul_eq_mul_left (pow_pos hg_pos 2) (by
      calc g ^ 2 * (a * b * b0) = x * s * b0 := by rw [ha_eq, hb_eq]; ring
        _ = t ^ 2 := ht
        _ = g ^ 2 * t1 ^ 2 := by rw [ht1]; ring)
  have hEq' : (b : ℤ) - (p₀ : ℤ) * (a : ℤ) = (cp : ℤ) * (q₀ : ℤ) := by
    have hnat : b = p₀ * a + cp * q₀ := Nat.eq_of_mul_eq_mul_left hg_pos (by
      calc g * b = s := hb_eq.symm
        _ = q₀ * (p₀ + b0) + p₀ * x := hs_eq
        _ = q₀ * (g * cp) + p₀ * (g * a) := by rw [hc_eq, ha_eq]
        _ = g * (p₀ * a + cp * q₀) := by ring)
    have : (b : ℤ) = (p₀ : ℤ) * (a : ℤ) + (cp : ℤ) * (q₀ : ℤ) := by exact_mod_cast hnat
    linarith
  have hbd : g * a < q₀ := by rw [← ha_eq]; exact hx_lt
  obtain ⟨wc, hww, hwchk⟩ := lookup_c1 b0 hb0_lo hb0_hi
  rw [← hww] at hc_eq hsq1
  exact checkWCert_elim 1 wc (Or.inr (Or.inl rfl)) hwchk a b g cp t1 ha_pos hb_pos hg_pos hcp_pos hcop
    (by simpa using hc_eq.symm) (by simpa using hsq1) (by simpa using hEq')
    (by intro h; omega) (by simpa using hbd)

private theorem elim_c2q (u v area : ℕ) (hu : 0 < u) (hv : 0 < v)
    (hun : u < n₀) (hvn : v < n₀)
    (hqu : q₀ ∣ u) (hqv : ¬ q₀ ∣ v) (hps : p₀ ∣ n₀ + u + v)
    (hEq : n₀ * u * v * (n₀ + u + v) = area ^ 2) : False := by
  obtain ⟨x0, hx0⟩ := hqu
  obtain ⟨s0, hs0⟩ := hps
  have hx0_lo : 1 ≤ x0 := by nlinarith
  have hx0_hi : x0 ≤ 70 := by rw [n₀_eq, hx0] at hun; have : p₀ = 71 := rfl; nlinarith
  have hs0_pos : 0 < s0 := by nlinarith
  have hps0 : p₀ * s0 = q₀ * (p₀ + x0) + v := by rw [← hs0, n₀_eq, hx0]; ring
  have hsq0 : ∃ t : ℕ, v * s0 * x0 = t ^ 2 := by
    have hprod : (p₀ * q₀) ^ 2 * (v * s0 * x0) = area ^ 2 := by
      rw [← hEq, hs0, n₀_eq, hx0]; ring
    obtain ⟨t, ht⟩ := (Nat.pow_dvd_pow_iff (by omega : 2 ≠ 0)).mp
      (⟨v * s0 * x0, hprod.symm⟩ : (p₀ * q₀) ^ 2 ∣ area ^ 2)
    exact ⟨t, Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < p₀ * q₀) 2) (by rw [hprod, ht]; ring)⟩
  set g := Nat.gcd v s0
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left s0 hv
  have hgv : g ∣ v := Nat.gcd_dvd_left v s0
  have hgs0 : g ∣ s0 := Nat.gcd_dvd_right v s0
  have hg_cop_q : Nat.Coprime g q₀ :=
    (q₀_prime.coprime_iff_not_dvd.mpr (fun hd => hqv (hd.trans hgv))).symm
  have hg_dvd_px : g ∣ p₀ + x0 := hg_cop_q.dvd_of_dvd_mul_left
    ((Nat.dvd_add_left hgv).mp (hps0 ▸ dvd_mul_of_dvd_right hgs0 p₀))
  set a := v / g; set b := s0 / g; set cp := (p₀ + x0) / g
  have ha_eq : v = g * a := (Nat.mul_div_cancel' hgv).symm
  have hb_eq : s0 = g * b := (Nat.mul_div_cancel' hgs0).symm
  have hc_eq : p₀ + x0 = g * cp := (Nat.mul_div_cancel' hg_dvd_px).symm
  have ha_pos : 0 < a := Nat.pos_of_mul_pos_left (ha_eq ▸ hv)
  have hb_pos : 0 < b := Nat.pos_of_mul_pos_left (hb_eq ▸ hs0_pos)
  have hcp_pos : 0 < cp := Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd_px) hg_pos
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg_pos
  obtain ⟨t, ht⟩ := hsq0
  obtain ⟨t1, ht1⟩ := (Nat.pow_dvd_pow_iff (by omega : 2 ≠ 0)).mp
    (⟨a * b * x0, by rw [← ht, ha_eq, hb_eq]; ring⟩ : g ^ 2 ∣ t ^ 2)
  have hsq1 : a * b * x0 = t1 ^ 2 :=
    Nat.eq_of_mul_eq_mul_left (pow_pos hg_pos 2) (by
      calc g ^ 2 * (a * b * x0) = v * s0 * x0 := by rw [ha_eq, hb_eq]; ring
        _ = t ^ 2 := ht
        _ = g ^ 2 * t1 ^ 2 := by rw [ht1]; ring)
  have hEq' : (p₀ : ℤ) * (b : ℤ) - (a : ℤ) = (cp : ℤ) * (q₀ : ℤ) := by
    have hnat : p₀ * b = a + cp * q₀ := Nat.eq_of_mul_eq_mul_left hg_pos (by
      calc g * (p₀ * b) = p₀ * (g * b) := by ring
        _ = p₀ * s0 := by rw [← hb_eq]
        _ = q₀ * (p₀ + x0) + v := hps0
        _ = q₀ * (g * cp) + g * a := by rw [hc_eq, ha_eq]
        _ = g * (a + cp * q₀) := by ring)
    have : (p₀ : ℤ) * (b : ℤ) = (a : ℤ) + (cp : ℤ) * (q₀ : ℤ) := by exact_mod_cast hnat
    linarith
  have hbd : g * a < p₀ * q₀ := by rw [← ha_eq, ← n₀_eq]; exact hvn
  obtain ⟨wc, hww, hwchk⟩ := lookup_c2q x0 hx0_lo hx0_hi
  rw [← hww] at hc_eq hsq1
  exact checkWCert_elim 2 wc (Or.inr (Or.inr rfl)) hwchk a b g cp t1 ha_pos hb_pos hg_pos hcp_pos hcop
    (by simpa using hc_eq.symm) (by simpa using hsq1) (by simpa using hEq')
    (by intro h; omega) (by simpa using hbd)

private theorem not_attained_n₀ : ¬ OMA.S_oeis_a401194.Attained n₀ := by
  rintro ⟨k, m, area, hm_pos, hmk, hkn, hEq⟩
  by_cases hk_eq : k = n₀
  · subst hk_eq; exact no_k_eq_n m area hm_pos hmk hEq
  have hkl : k < n₀ := by omega
  have hml : m < n₀ := by omega
  have hk_pos : 0 < k := by omega
  have hnot_pp : ¬ (p₀ ∣ k ∧ p₀ ∣ m) := by
    rintro ⟨⟨k1, hk1⟩, ⟨m1, hm1⟩⟩
    have hprod : p₀ ^ 4 * (q₀ * k1 * m1 * (q₀ + k1 + m1)) = area ^ 2 := by
      rw [← hEq, n₀_eq, hk1, hm1]; ring
    obtain ⟨y, hy⟩ := (Nat.pow_dvd_pow_iff (by omega : 2 ≠ 0)).mp
      (⟨q₀ * k1 * m1 * (q₀ + k1 + m1), by rw [← hprod]; ring⟩ : (p₀ ^ 2) ^ 2 ∣ area ^ 2)
    exact not_attained_prime_5_7_mod8 q₀_prime (Or.inl q₀_mod8)
      ⟨k1, m1, y, by nlinarith, by nlinarith, by rw [n₀_eq, hk1] at hkl; nlinarith,
       Nat.eq_of_mul_eq_mul_left (pow_pos p₀_prime.pos 4) (by rw [hprod, hy]; ring)⟩
  have hnot_qq : ¬ (q₀ ∣ k ∧ q₀ ∣ m) := by
    rintro ⟨⟨k1, hk1⟩, ⟨m1, hm1⟩⟩
    have hprod : q₀ ^ 4 * (p₀ * k1 * m1 * (p₀ + k1 + m1)) = area ^ 2 := by
      rw [← hEq, n₀_eq, hk1, hm1]; ring
    obtain ⟨y, hy⟩ := (Nat.pow_dvd_pow_iff (by omega : 2 ≠ 0)).mp
      (⟨p₀ * k1 * m1 * (p₀ + k1 + m1), by rw [← hprod]; ring⟩ : (q₀ ^ 2) ^ 2 ∣ area ^ 2)
    exact not_attained_prime_5_7_mod8 p₀_prime (Or.inr p₀_mod8)
      ⟨k1, m1, y, by nlinarith, by nlinarith, by rw [n₀_eq, hk1] at hkl; nlinarith,
       Nat.eq_of_mul_eq_mul_left (pow_pos q₀_prime.pos 4) (by rw [hprod, hy]; ring)⟩
  have hdiv_exact : ∀ r : ℕ, r.Prime → r ∣ n₀ → r ∣ k ∨ r ∣ m ∨ r ∣ n₀ + k + m := by
    intro r hr hrn
    have hn0_ne : n₀ ≠ 0 := by decide
    have hs_ne : n₀ + k + m ≠ 0 := by omega
    have hnot_rr : ¬ r ^ 2 ∣ n₀ := fun hrr => by
      rw [n₀_eq] at hrr
      rcases hr.dvd_mul.mp (n₀_eq ▸ hrn) with hp | hq
      · have hrp := (Nat.prime_dvd_prime_iff_eq hr p₀_prime).mp hp; subst hrp
        have := (Nat.prime_dvd_prime_iff_eq p₀_prime q₀_prime).mp
          (Nat.dvd_of_mul_dvd_mul_left p₀_prime.pos (by simpa [sq] using hrr))
        exact absurd this (by decide)
      · have hrq := (Nat.prime_dvd_prime_iff_eq hr q₀_prime).mp hq; subst hrq
        have := (Nat.prime_dvd_prime_iff_eq q₀_prime p₀_prime).mp
          (Nat.dvd_of_mul_dvd_mul_left q₀_prime.pos (by rw [mul_comm p₀ q₀] at hrr; simpa [sq] using hrr))
        exact absurd this (by decide)
    have hf1 := congr_arg (fun x => x.factorization r) hEq
    rw [Nat.factorization_mul (by positivity) hs_ne,
        Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul hn0_ne (by positivity),
        Nat.factorization_pow] at hf1
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hf1
    have hrn_f : n₀.factorization r = 1 := by
      have hge := (hr.pow_dvd_iff_le_factorization hn0_ne).mp (by rwa [pow_one])
      have hlt : ¬ 2 ≤ n₀.factorization r := fun h2 =>
        hnot_rr ((hr.pow_dvd_iff_le_factorization hn0_ne).mpr h2)
      omega
    have hpos : 1 ≤ k.factorization r ∨ 1 ≤ m.factorization r ∨ 1 ≤ (n₀ + k + m).factorization r := by
      omega
    rcases hpos with h1 | h2 | h3
    · exact Or.inl (by simpa using (hr.pow_dvd_iff_le_factorization hk_pos.ne').mpr h1)
    · exact Or.inr (Or.inl (by simpa using (hr.pow_dvd_iff_le_factorization hm_pos.ne').mpr h2))
    · exact Or.inr (Or.inr (by simpa using (hr.pow_dvd_iff_le_factorization hs_ne).mpr h3))
  have hpn : p₀ ∣ n₀ := ⟨q₀, n₀_eq⟩
  have hqn : q₀ ∣ n₀ := ⟨p₀, by rw [n₀_eq, mul_comm]⟩
  have huniq_p : ∀ hps : p₀ ∣ n₀ + k + m, ¬ p₀ ∣ k ∧ ¬ p₀ ∣ m := fun hps =>
    ⟨fun hpk => hnot_pp ⟨hpk, (Nat.dvd_add_left (dvd_add hpn hpk)).mp (by rwa [show m + (n₀ + k) = n₀ + k + m by omega])⟩,
     fun hpm => hnot_pp ⟨(Nat.dvd_add_left (dvd_add hpn hpm)).mp (by rwa [show k + (n₀ + m) = n₀ + k + m by omega]), hpm⟩⟩
  have huniq_q : ∀ hqs : q₀ ∣ n₀ + k + m, ¬ q₀ ∣ k ∧ ¬ q₀ ∣ m := fun hqs =>
    ⟨fun hqk => hnot_qq ⟨hqk, (Nat.dvd_add_left (dvd_add hqn hqk)).mp (by rwa [show m + (n₀ + k) = n₀ + k + m by omega])⟩,
     fun hqm => hnot_qq ⟨(Nat.dvd_add_left (dvd_add hqn hqm)).mp (by rwa [show k + (n₀ + m) = n₀ + k + m by omega]), hqm⟩⟩
  have hnot_pq_k : ¬ (p₀ ∣ k ∧ q₀ ∣ k) := fun ⟨h1, h2⟩ => by
    have : n₀ ∣ k := n₀_eq ▸ (p₀_prime.coprime_iff_not_dvd.mpr (by decide)).mul_dvd_of_dvd_of_dvd h1 h2
    have := Nat.le_of_dvd hk_pos this; omega
  have hnot_pq_m : ¬ (p₀ ∣ m ∧ q₀ ∣ m) := fun ⟨h1, h2⟩ => by
    have : n₀ ∣ m := n₀_eq ▸ (p₀_prime.coprime_iff_not_dvd.mpr (by decide)).mul_dvd_of_dvd_of_dvd h1 h2
    have := Nat.le_of_dvd hm_pos this; omega
  rcases hdiv_exact p₀ p₀_prime hpn with hpk | hpm | hps
  · have hnpm : ¬ p₀ ∣ m := fun h => hnot_pp ⟨hpk, h⟩
    rcases hdiv_exact q₀ q₀_prime hqn with hqk | hqm | hqs
    · exact hnot_pq_k ⟨hpk, hqk⟩
    · exact elim_c1 k m area hk_pos hm_pos hkl hml hpk hqm hEq
    · exact elim_c2p k m area hk_pos hm_pos hkl hml hpk hnpm hqs hEq
  · have hnpk : ¬ p₀ ∣ k := fun h => hnot_pp ⟨h, hpm⟩
    rcases hdiv_exact q₀ q₀_prime hqn with hqk | hqm | hqs
    · exact elim_c1 m k area hm_pos hk_pos hml hkl hpm hqk
        (by rw [show n₀ * m * k * (n₀ + m + k) = n₀ * k * m * (n₀ + k + m) by ring]; exact hEq)
    · exact hnot_pq_m ⟨hpm, hqm⟩
    · exact elim_c2p m k area hm_pos hk_pos hml hkl hpm hnpk
        (by rwa [show n₀ + m + k = n₀ + k + m by omega])
        (by rw [show n₀ * m * k * (n₀ + m + k) = n₀ * k * m * (n₀ + k + m) by ring]; exact hEq)
  · obtain ⟨hnpk, hnpm⟩ := huniq_p hps
    rcases hdiv_exact q₀ q₀_prime hqn with hqk | hqm | hqs
    · exact elim_c2q k m area hk_pos hm_pos hkl hml hqk (fun h => hnot_qq ⟨hqk, h⟩) hps hEq
    · exact elim_c2q m k area hm_pos hk_pos hml hkl hqm (fun h => hnot_qq ⟨h, hqm⟩)
        (by rwa [show n₀ + m + k = n₀ + k + m by omega])
        (by rw [show n₀ * m * k * (n₀ + m + k) = n₀ * k * m * (n₀ + k + m) by ring]; exact hEq)
    · have hns : n₀ ∣ n₀ + k + m :=
        n₀_eq ▸ (p₀_prime.coprime_iff_not_dvd.mpr (by decide)).mul_dvd_of_dvd_of_dvd hps hqs
      have hnkm : n₀ ∣ k + m :=
        (Nat.dvd_add_right (dvd_refl n₀)).mp (by rwa [show n₀ + (k + m) = n₀ + k + m by omega])
      have hkm : k + m = n₀ := by
        obtain ⟨c, hc⟩ := hnkm
        have hc1 : c = 1 := by nlinarith
        rw [hc, hc1, mul_one]
      obtain ⟨hnqk, _⟩ := huniq_q hqs
      exact no_k_add_m_eq_n k m area hk_pos hm_pos hkm hnpk hnpm hnqk hEq

end OMA.Disproof_oeis_a401194

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a401194.main) := by
  intro h
  have hspec := h OMA.Disproof_oeis_a401194.n₀
  have hrhs := hspec.mp OMA.Disproof_oeis_a401194.not_attained_n₀
  rcases hrhs with hle | ⟨hpr, _⟩ | ⟨p, _, _, heq, _⟩
  · exact absurd hle (by decide)
  · have hd : OMA.Disproof_oeis_a401194.p₀ ∣ OMA.Disproof_oeis_a401194.n₀ :=
      ⟨OMA.Disproof_oeis_a401194.q₀, OMA.Disproof_oeis_a401194.n₀_eq⟩
    rcases (Nat.dvd_prime hpr).mp hd with h1 | h2
    · exact absurd h1 (by decide)
    · exact absurd h2 (by decide)
  · have : OMA.Disproof_oeis_a401194.n₀ % 2 = 1 := by decide
    omega
