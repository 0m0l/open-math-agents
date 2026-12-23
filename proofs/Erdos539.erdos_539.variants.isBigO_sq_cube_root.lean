import FormalConjectures.ErdosProblems.«539»

/-! Uses `w = ⌈n^(1/3)⌉` and the smooth-number lattice `2^x * 3^(w^2 - x + j)` (`x ≤ w^2, j < w`):
all pairwise cofactors `a / gcd(a, b)` fall into three small exponent boxes of total size
`≤ 3 w^2 + w + 1 = O(n^(2/3))`. Shortened from the proof by shenxicao (#145526): the cofactor formula now splits
off the common factor `2^min * 3^min` instead of computing the gcd prime by prime. -/

open Finset Filter Erdos539

theorem OMA.solution : type_of% @Erdos539.erdos_539.variants.isBigO_sq_cube_root := by
  have s (x y x' y' : ℕ) : 2 ^ x * 3 ^ y = 2 ^ (x - x') * 3 ^ (y - y') * (2 ^ min x x' * 3 ^ min y y') := by
    rw [mul_mul_mul_comm, ← pow_add, ← pow_add]
    congr <;> omega
  have cof (x y x' y' : ℕ) :
      (2 ^ x * 3 ^ y) / (2 ^ x * 3 ^ y).gcd (2 ^ x' * 3 ^ y') = 2 ^ (x - x') * 3 ^ (y - y') := by
    rw [s x y x' y', s x' y' x y, min_comm x', min_comm y', Nat.gcd_mul_right, Nat.Coprime.gcd_eq_one, one_mul,
      Nat.mul_div_cancel _ (by positivity)]
    obtain h | h := le_total x x' <;> obtain g | g := le_total y y' <;> simp [h, g] <;> exact .pow _ _ (by decide)
  refine .of_bound 15 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  let t : ℝ := (n : ℝ) ^ ((1 : ℝ) / 3)
  have t1 : 1 ≤ t := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have tpow (k : ℕ) : t ^ k = (n : ℝ) ^ ((k : ℝ) / 3) := by
    dsimp [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf
  let w := ⌈t⌉₊
  have hw1 : t ≤ w := Nat.le_ceil t
  have hw2 : (w : ℝ) < t + 1 := Nat.ceil_lt_add_one (by linarith)
  have hnw : n ≤ w ^ 3 := by
    exact_mod_cast (show (n : ℝ) ≤ (w : ℝ) ^ 3 by
      have := tpow 3; norm_num at this; rw [← this]; gcongr)
  let m := w ^ 2
  let f (p : ℕ × ℕ) := 2 ^ p.1 * 3 ^ (m - p.1 + p.2)
  let D := range (m + 1) ×ˢ range w
  have hinj : Set.InjOn f D := by
    rintro ⟨x, j⟩ hx ⟨x', j'⟩ hx' he
    simp only [D, coe_product, Set.mem_prod, mem_coe, mem_range] at hx hx'
    have h2 := congrArg (·.factorization 2) he; have h3 := congrArg (·.factorization 3) he
    simp [f, Nat.factorization_mul, Nat.prime_two, Nat.prime_three] at h2 h3
    ext <;> dsimp <;> omega
  obtain ⟨A, hAsub, hAcard⟩ := exists_subset_card_eq (show n ≤ #(D.image f) by
    rw [card_image_of_injOn hinj]; simp only [D, card_product, card_range]; dsimp [m]; nlinarith)
  let T := (range (m + 1) ×ˢ {0}) ∪ (range w ×ˢ range w) ∪ ({0} ×ˢ range (m + w))
  have hsub : ((A ×ˢ A).image fun p : ℕ × ℕ => p.1 / p.1.gcd p.2) ⊆
      T.image fun p => 2 ^ p.1 * 3 ^ p.2 := by
    rintro _ hc; obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp hc
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    obtain ⟨⟨x, j⟩, hxj, rfl⟩ := mem_image.mp (hAsub ha)
    obtain ⟨⟨x', j'⟩, hxj', rfl⟩ := mem_image.mp (hAsub hb)
    simp only [D, mem_product, mem_range] at hxj hxj'
    rw [cof]; exact mem_image.mpr ⟨(x - x', (m - x + j) - (m - x' + j')), by
      simp only [T, mem_union, mem_product, mem_range, mem_singleton]; omega, rfl⟩
  have hle : #((A ×ˢ A).image fun p : ℕ × ℕ => p.1 / p.1.gcd p.2) ≤ 3 * w ^ 2 + w + 1 :=
    (card_le_card hsub).trans <| card_image_le.trans <| (card_union_le _ _).trans <|
      (Nat.add_le_add_right (card_union_le _ _) _).trans (by simp [m]; nlinarith)
  have hk : cofactorThreshold n ≤ 3 * w ^ 2 + w + 1 :=
    csSup_le ⟨0, fun _ _ => Nat.zero_le _⟩ fun k hk => (hk A hAcard).trans hle
  have hk' : (cofactorThreshold n : ℝ) ≤ 3 * (w : ℝ) ^ 2 + w + 1 := by exact_mod_cast hk
  have t2 : t ^ 2 = (n : ℝ) ^ ((2 : ℝ) / 3) := by simpa using tpow 2
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), ← t2]
  nlinarith
