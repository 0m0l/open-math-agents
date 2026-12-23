import OMAStatements.S_oeis_a232802

namespace OMA.R_oeis_a232802_R1

open OMA.S_oeis_a232802

private theorem no_square_at {n k y : ℕ} (hy : n.factorial + 1 = y ^ 2)
    (lo : k ^ 2 < n.factorial + 1) (hi : n.factorial + 1 < (k + 1) ^ 2) : False :=
  Nat.not_exists_sq' lo hi ⟨y, hy.symm⟩

private theorem fixed_square_root {n y k : ℕ}
    (hy : n.factorial + 1 = y ^ 2) (hk : n.factorial + 1 = k ^ 2) : y = k := by
  calc
    y = Nat.sqrt (y ^ 2) := (Nat.sqrt_eq' y).symm
    _ = Nat.sqrt (k ^ 2) := congrArg Nat.sqrt (hy.symm.trans hk)
    _ = k := Nat.sqrt_eq' k

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem small_cases (n : ℕ) (hn : n < 65) {y : ℕ}
    (hy : n.factorial + 1 = y ^ 2) :
    (n, y) = (4, 5) ∨ (n, y) = (5, 11) ∨ (n, y) = (7, 71) := by
  interval_cases n
  · exact (no_square_at (k := 1) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 1) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 1) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 2) hy (by norm_num) (by norm_num)).elim
  · have h : y = 5 := fixed_square_root hy (by norm_num)
    exact Or.inl (by rw [h])
  · have h : y = 11 := fixed_square_root hy (by norm_num)
    exact Or.inr (Or.inl (by rw [h]))
  · exact (no_square_at (k := 26) hy (by norm_num) (by norm_num)).elim
  · have h : y = 71 := fixed_square_root hy (by norm_num)
    exact Or.inr (Or.inr (by rw [h]))
  · exact (no_square_at (k := 200) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 602) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 1904) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 6317) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 21886) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 78911) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 295259) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 1143535) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 4574143) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 18859677) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 80014834) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 348776576) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 1559776268) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 7147792818) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 33526120082) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 160785623545) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 787685471322) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 3938427356614) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 20082117944245) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 104349745809073) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 552166953567228) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 2973510046012910) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 16286585271694955) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 90679869067935485) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 512962802680363491) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 2946746955341073478) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 17182339742875652406) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 101652092779175702171) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 609912556675054213027) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 3709953246501409085690) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 22869687743093501007951) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 142821154179615294686593) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 903280290523322408635610) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 5783815921445270815783609) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 37483411234209726053065805) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 245795164849461258960674062) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 1630420674178430788228519563) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 10937194378152021970306618007) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 74179661362209580727623742159) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 508550136674023695658451670185) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 3523338699662022653505900576721) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 24663370897634158574541304037050) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 174396368086360611696209329639024) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 1245439180886558699493562057691804) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 8980989654316715588967781706572076) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 65382591597917144387816492317568177) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 480461962427038942460267525096444474) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 3563201278858419461033351267854721464) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 26664556771205919519070097139612996000) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 201312988912482288333668455069536465757) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 1533154046820761769413164705689608744377) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 11776379687564843276211019969710858039009) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 91219444817107882594696857529818207676198) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 712446639319201784948673912308403605115342) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 5609810447812647575362248801595614968784558) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 44526490041372451122965980435912297622389065) hy (by norm_num) (by norm_num)).elim
  · exact (no_square_at (k := 356211920330979608983727843487298380979112523) hy (by norm_num) (by norm_num)).elim

private theorem odd_multiplier {m a k : ℕ} (hm : m ≠ 0)
    (hv : 2 ≤ m.factorization 2)
    (ha : a = 2 ^ (m.factorization 2 - 2) * k)
    (hdiv : 4 * a ∣ m) : Odd k := by
  by_contra h
  have hmod : k % 2 = 0 := by
    have hnot : k % 2 ≠ 1 := fun h₁ => h (Nat.odd_iff.mpr h₁)
    omega
  obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero hmod
  have hextra : 2 ^ (m.factorization 2 + 1) ∣ 4 * a := by
    refine ⟨j, ?_⟩
    calc
      4 * a = 4 * (2 ^ (m.factorization 2 - 2) * (2 * j)) := by rw [ha, hj]
      _ = 2 ^ (m.factorization 2 - 2) * 2 ^ 3 * j := by ring
      _ = 2 ^ (m.factorization 2 + 1) * j := by
        rw [← pow_add, show m.factorization 2 - 2 + 3 = m.factorization 2 + 1 by omega]
  have htoo := (Nat.prime_two.pow_dvd_iff_le_factorization hm).mp (hextra.trans hdiv)
  omega

private theorem large_factor_forms {n y : ℕ} (hn : 65 ≤ n)
    (hy : n.factorial + 1 = y ^ 2) :
    (∃ k : ℕ, Odd k ∧
      let a := 2 ^ (n.factorial.factorization 2 - 2) * k
      n.factorial = 4 * a * (a + 1)) ∨
    (∃ k : ℕ, Odd k ∧
      let a := 2 ^ (n.factorial.factorization 2 - 2) * k
      n.factorial = 4 * (a - 1) * a) := by
  let v := n.factorial.factorization 2
  have h8 : (2 : ℕ) ^ 3 ∣ n.factorial :=
    (by decide : (2 : ℕ) ^ 3 ∣ Nat.factorial 4).trans
      (Nat.factorial_dvd_factorial (by omega : 4 ≤ n))
  have hv : 3 ≤ v :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero n)).mp h8
  have heven : 2 ∣ n.factorial := (by decide : (2 : ℕ) ∣ 2 ^ 3).trans h8
  have hyMod : y % 2 = 1 := by
    by_contra h
    have hzero : y % 2 = 0 := by omega
    have hmod := congrArg (fun z : ℕ => z % 2) hy
    rw [pow_two, Nat.add_mod, Nat.mod_eq_zero_of_dvd heven, Nat.mul_mod, hzero] at hmod
    norm_num at hmod
  let t := y / 2
  have hyForm : y = 2 * t + 1 := by
    dsimp [t]
    omega
  have hf : n.factorial = 4 * (t * (t + 1)) := by
    rw [hyForm] at hy
    nlinarith only [hy]
  have hpow : (2 : ℕ) ^ v ∣ n.factorial :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero n)).mpr le_rfl
  have hpowForm : (2 : ℕ) ^ v = 4 * 2 ^ (v - 2) := by
    calc
      (2 : ℕ) ^ v = 2 ^ ((v - 2) + 2) := by rw [Nat.sub_add_cancel (by omega : 2 ≤ v)]
      _ = 4 * 2 ^ (v - 2) := by rw [pow_add]; ring
  have hsplit : 2 ^ (v - 2) ∣ t * (t + 1) := by
    obtain ⟨j, hj⟩ := hpow
    have hc : 4 * (t * (t + 1)) = 4 * (2 ^ (v - 2) * j) := by
      calc
        4 * (t * (t + 1)) = n.factorial := hf.symm
        _ = 2 ^ v * j := hj
        _ = 4 * (2 ^ (v - 2) * j) := by rw [hpowForm, mul_assoc]
    exact ⟨j, by omega⟩
  have hcop : t.Coprime (t + 1) := by simp
  have hprimePow : IsPrimePow ((2 : ℕ) ^ (v - 2)) :=
    (isPrimePow_nat_iff _).mpr ⟨2, v - 2, Nat.prime_two, by omega, rfl⟩
  rcases (hcop.isPrimePow_dvd_mul hprimePow).mp hsplit with hleft | hright
  · obtain ⟨k, hk⟩ := hleft
    have hd : 4 * t ∣ n.factorial := ⟨t + 1, by rw [hf, mul_assoc]⟩
    have hkOdd := odd_multiplier (Nat.factorial_ne_zero n) (by omega : 2 ≤ v) hk hd
    refine Or.inl ⟨k, hkOdd, ?_⟩
    change n.factorial = 4 * (2 ^ (v - 2) * k) * (2 ^ (v - 2) * k + 1)
    rw [← hk]
    exact hf.trans (mul_assoc 4 t (t + 1)).symm
  · obtain ⟨k, hk⟩ := hright
    have hd : 4 * (t + 1) ∣ n.factorial := ⟨t, by rw [hf]; ring⟩
    have hkOdd := odd_multiplier (Nat.factorial_ne_zero n) (by omega : 2 ≤ v) hk hd
    refine Or.inr ⟨k, hkOdd, ?_⟩
    change n.factorial = 4 * (2 ^ (v - 2) * k - 1) * (2 ^ (v - 2) * k)
    rw [← hk]
    simpa [mul_assoc] using hf

/-- The full power of two in one factor lies on the smaller side of the consecutive pair. -/
def H1 : Prop :=
  ∀ n k : ℕ, 65 ≤ n → Odd k →
    let a := 2 ^ (n.factorial.factorization 2 - 2) * k
    n.factorial ≠ 4 * a * (a + 1)

/-- The full power of two in one factor lies on the larger side of the consecutive pair. -/
def H2 : Prop :=
  ∀ n k : ℕ, 65 ≤ n → Odd k →
    let a := 2 ^ (n.factorial.factorization 2 - 2) * k
    n.factorial ≠ 4 * (a - 1) * a

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a232802.main := by
  intro h₁ h₂
  ext p
  rcases p with ⟨n, y⟩
  constructor
  · intro hp
    change 0 < n ∧ 0 < y ∧ n.factorial + 1 = y ^ 2 at hp
    by_cases hn : n < 65
    · simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using small_cases n hn hp.2.2
    · have hge : 65 ≤ n := by omega
      rcases large_factor_forms hge hp.2.2 with ⟨k, hk, hform⟩ | ⟨k, hk, hform⟩
      · exact (h₁ n k hge hk hform).elim
      · exact (h₂ n k hge hk hform).elim
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h | h)
    all_goals
      change 0 < n ∧ 0 < y ∧ n.factorial + 1 = y ^ 2
      cases h
      decide

end OMA.R_oeis_a232802_R1
