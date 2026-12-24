import OMAReductions.R_oeis_a373444_R1_H2_R1

-- Reduction oeis-a373444.R1.H2.R1.H2.R1 of step oeis-a373444.R1.H2.R1.H2
-- Credit: @YhuiYin

/-!
We give an elementary power saving for the exceptional set of A373444.
On [8M,10M), use q = 2^a * 5^(i+1) with 5M ≤ q² < 20M. For each residue
modulo 2^A * 5^i, the even-index permutation supplies a heptagonal number
below 8M in the prescribed class modulo q/5. By CRT one of the five lifts
then works modulo q. The practical multiplier criterion covers that entire
child. Counting the surviving children gives at most 20000 * 20^k exceptions
below 32 * 25^k. The estimate also holds for the explicit residual test
in the hypotheses, independently of whether those numbers are representable.

A second construction uses any square divisor d² of 40n+9 with d ≥ 7 and
10d⁴ ≤ n. This generalizes the ramified cases in the parent reduction by
@AndrewG179. Its practical multiplier lemma and the permutation argument
there are the starting point for both constructions.

The remaining local split distinguishes the class with two simple roots
modulo 3 from the cases with no simple root. The power bound alone does
not imply that the set of exceptions is finite.
-/

namespace OMA.R_oeis_a373444_R1_H2_R1_H2_R1

open OMA.S_oeis_a373444 OMA.R_oeis_a373444_R1_H2_R1

lemma twiceIndex (x : ℕ) : polygonal (2*x) = x*(10*x-3) := by
  unfold polygonal
  rw [show 5*(2*x) = 10*x by ring, mul_assoc, Nat.mul_div_cancel_left _ (by decide)]

lemma index_add (x : ℕ) : polygonal (2*x) + 3*x = 10*x*x := by
  rw [twiceIndex]
  by_cases h : x = 0
  · simp [h]
  · have e := congrArg (fun z => x*z) (Nat.sub_add_cancel (by omega : 3 ≤ 10*x))
    nlinarith only [e]

/-- Adapt the finite permutation argument of modRoot in the parent reduction.
The two factors 2 and 5 never divide the second factor of a difference. -/
lemma root_even (a b r : ℕ) :
    ∃ t < 2^a * 5^b, r ≡ polygonal (2*t) [MOD 2^a * 5^b] := by
  let m := 2^a * 5^b
  have hm : 0 < m := by dsimp [m]; positivity
  let F (x : Fin m) : Fin m := ⟨polygonal (2*x.val) % m, Nat.mod_lt _ hm⟩
  have hinj : Function.Injective F := by
    intro x y h
    have he : polygonal (2*x.val) ≡ polygonal (2*y.val) [MOD m] := congrArg Fin.val h
    by_cases hz : x.val+y.val = 0
    · apply Fin.ext; omega
    let c := 10*(x.val+y.val)-3
    have ec : c+3 = 10*(x.val+y.val) := Nat.sub_add_cancel (by omega)
    have c2 : Nat.Coprime 2 c :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)
    have c5 : Nat.Coprime 5 c :=
      (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).2 (by omega)
    have cc : Nat.Coprime m c := (c2.pow_left a).mul_left (c5.pow_left b)
    have hx : c*x.val = polygonal (2*x.val) + 10*x.val*y.val := by
      nlinarith only [congrArg (fun z => z*x.val) ec, index_add x.val]
    have hy : c*y.val = polygonal (2*y.val) + 10*x.val*y.val := by
      nlinarith only [congrArg (fun z => z*y.val) ec, index_add y.val]
    have hxy : c*x.val ≡ c*y.val [MOD m] := by rw [hx,hy]; exact he.add_right _
    apply Fin.ext
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] using
      Nat.ModEq.cancel_left_of_coprime cc hxy
  obtain ⟨t, ht⟩ := (Finite.surjective_of_injective hinj) ⟨r % m, Nat.mod_lt _ hm⟩
  exact ⟨t.val, t.isLt, (congrArg Fin.val ht).symm⟩

lemma scale_practical (a b : ℕ) (ha : 2 ≤ a) : IsPractical (2^a * 5^b) := by
  induction b with
  | zero => simpa using twoPrac a
  | succ b ih =>
    rw [pow_succ, ← Nat.mul_assoc]
    apply pracMul ih (by decide)
    have h4 : 4 ≤ 2^a := Nat.pow_le_pow_right (n := 2) (by decide) ha
    have hm : 4 ≤ 2^a * 5^b := h4.trans (Nat.le_mul_of_pos_right _ (by positivity))
    have hs : 2^a * 5^b ≤ ∑ d ∈ (2^a * 5^b).divisors, d := Finset.single_le_sum
      (f := fun d : ℕ => d) (fun d _ => Nat.zero_le d) (Nat.mem_divisors.mpr ⟨dvd_rfl, ih.1.ne'⟩)
    omega

lemma scale_sum (a b : ℕ) (ha : 2 ≤ a) :
    2*(2^a * 5^(b+1)) ≤ ∑ d ∈ (2^a * 5^(b+1)).divisors, d := by
  have cp : Nat.Coprime (2^a) (5^(b+1)) :=
    Nat.Coprime.pow_right _ (Nat.Coprime.pow_left _ (by decide))
  have s2 : (∑ d ∈ (2^a).divisors, d) = 2^(a+1)-1 := by
    rw [Nat.sum_divisors_prime_pow Nat.prime_two]
    simpa using (geom_sum_mul_of_one_le (R := ℕ) (by decide : 1 ≤ 2) (a+1))
  have s5 : 5^(b+1)+5^b ≤ ∑ d ∈ (5^(b+1)).divisors, d := by
    rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 5), Finset.sum_range_succ,
      Finset.sum_range_succ]
    omega
  rw [Nat.Coprime.sum_divisors_mul cp, s2]
  refine le_trans ?_ (Nat.mul_le_mul_left _ s5)
  rw [pow_succ, pow_succ]
  have h4 : 4 ≤ 2^a := Nat.pow_le_pow_right (n := 2) (by decide) ha
  have e : 2^a*2-1+1 = 2^a*2 := by omega
  nlinarith only [Nat.mul_le_mul_right (5^b) h4, congrArg (fun z => z*5^b) e,
    Nat.zero_le ((5:ℕ)^b)]

lemma digit_lift {a A i r p : ℕ} (ha : a ≤ A) (hr : r < 2^A*5^i)
    (h : r ≡ p [MOD 2^a*5^i]) :
    ∃ j < 5, r + 2^A*5^i*j ≡ p [MOD 2^a*5^(i+1)] := by
  have cp (u v : ℕ) : Nat.Coprime (2^u) (5^v) :=
    Nat.Coprime.pow_right _ (Nat.Coprime.pow_left _ (by decide))
  let X := Nat.chineseRemainder (cp A (i+1)) r p
  have hx : X.val < 2^A*5^(i+1) :=
    Nat.chineseRemainder_lt_mul (cp A (i+1)) r p (by positivity) (by positivity)
  have e := (Nat.modEq_and_modEq_iff_modEq_mul (cp a i)).mpr h
  have hxr : X.val ≡ r [MOD 2^A*5^i] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (cp A i)).mp
      ⟨X.property.1, (X.property.2.of_dvd (pow_dvd_pow 5 (Nat.le_succ i))).trans e.2.symm⟩
  have hxp : X.val ≡ p [MOD 2^a*5^(i+1)] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (cp a (i+1))).mp
      ⟨(X.property.1.of_dvd (pow_dvd_pow 2 ha)).trans e.1, X.property.2⟩
  refine ⟨X.val/(2^A*5^i), (Nat.div_lt_iff_lt_mul (by positivity)).mpr ?_, ?_⟩
  · convert hx using 1
    rw [pow_succ]; ring
  · have hx' := Nat.mod_add_div X.val (2^A*5^i)
    change X.val % (2^A*5^i) = r % (2^A*5^i) at hxr
    rw [hxr, Nat.mod_eq_of_lt hr] at hx'
    rw [hx']
    exact hxp

lemma choose_level (M i A : ℕ) (hl : 16*(5^(i+1))^2 ≤ 5*M) (hu : 5*M ≤ (2^A)^2) :
    ∃ a ≤ A, 2 ≤ a ∧ 5*M ≤ (2^a*5^(i+1))^2 ∧ (2^a*5^(i+1))^2 < 20*M := by
  have ex : ∃ a : ℕ, 5*M ≤ (2^a*5^(i+1))^2 :=
    ⟨A, hu.trans (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (by positivity)) _)⟩
  let a := Nat.find ex
  have hlo : 5*M ≤ (2^a*5^(i+1))^2 := Nat.find_spec ex
  have ha : 2 ≤ a := by
    by_contra! h
    have ha1 : 2^a ≤ 2 := Nat.pow_le_pow_right (n := 2) (by decide) (show a ≤ 1 by omega)
    have hsq := Nat.pow_le_pow_left (Nat.mul_le_mul_right (5^(i+1)) ha1) 2
    nlinarith only [hsq, hlo, hl, show 0 < (5^(i+1):ℕ)^2 by positivity]
  refine ⟨a, Nat.find_min' ex (hu.trans
    (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (by positivity)) _)), ha, hlo, ?_⟩
  have hsub : a-1 < Nat.find ex := by change a-1 < a; omega
  have hmin : (2^(a-1)*5^(i+1))^2 < 5*M := lt_of_not_ge (Nat.find_min ex hsub)
  have e : 2^a = 2^(a-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ a)]
  rw [e]
  nlinarith only [hmin]

lemma smooth_witness (n a b k : ℕ) (ha : 2 ≤ a) (hk : polygonal k < n)
    (hd : (2^a*5^b) ∣ n - polygonal k)
    (hs : n - polygonal k ≤ (2^a*5^b)*((∑ d ∈ (2^a*5^b).divisors, d)+1)) :
    IsRepresentable n := by
  obtain ⟨c,hc⟩ := hd
  rw [hc] at hs
  have hc0 : 0 < c := by
    by_contra! h
    rw [show c = 0 by omega, Nat.mul_zero] at hc
    omega
  have hq := scale_practical a b ha
  exact ⟨2^a*5^b*c, k, pracMul hq hc0 (Nat.le_of_mul_le_mul_left hs hq.1), by omega⟩

lemma fit_level (P : ℕ → Prop) (hP : ∀ n a b k : ℕ, 2 ≤ a → polygonal k < n →
      (2^a*5^b) ∣ n - polygonal k →
      n - polygonal k ≤ (2^a*5^b)*((∑ d ∈ (2^a*5^b).divisors, d)+1) → P n)
    {a i M t n : ℕ} (ha : 2 ≤ a) (hlo : 5*M ≤ (2^a*5^(i+1))^2)
    (hhi : (2^a*5^(i+1))^2 < 20*M) (ht : t < 2^a*5^i)
    (hn : 8*M ≤ n) (hn' : n < 10*M)
    (hc : n ≡ polygonal (2*t) [MOD 2^a*5^(i+1)]) : P n := by
  let q := 2^a*5^(i+1)
  have hp : polygonal (2*t) < n := by
    rw [pow_succ 5 i] at hhi
    nlinarith only [hhi, hn, Nat.mul_self_lt_mul_self ht, index_add t, Nat.zero_le t]

  apply hP n a (i+1) (2*t) ha hp ((Nat.modEq_iff_dvd' hp.le).mp hc.symm)
  have hsum : 2*q ≤ ∑ d ∈ q.divisors, d := scale_sum a i ha
  change 5*M ≤ q^2 at hlo
  change n - polygonal (2*t) ≤ q*((∑ d ∈ q.divisors, d)+1)
  refine le_trans ?_ (Nat.mul_le_mul_left q (hsum.trans (Nat.le_succ _)))
  nlinarith only [hlo, hn', Nat.sub_le n (polygonal (2*t))]

lemma digit_cover (P : ℕ → Prop) (hP : ∀ n a b k : ℕ, 2 ≤ a → polygonal k < n →
      (2^a*5^b) ∣ n - polygonal k →
      n - polygonal k ≤ (2^a*5^b)*((∑ d ∈ (2^a*5^b).divisors, d)+1) → P n)
    (M B A : ℕ) (hl : 16*(5^B)^2 ≤ 5*M) (hu : 5*M ≤ (2^A)^2)
    (i : ℕ) (hi : i < B) (r : ℕ) (hr : r < 2^A*5^i) :
    ∃ j < 5, ∀ n : ℕ, 8*M ≤ n → n < 10*M →
      n % (2^A*5^(i+1)) = r + 2^A*5^i*j → P n := by
  have hpow := Nat.pow_le_pow_right (n := 5) (by decide) (show i+1 ≤ B from hi)
  obtain ⟨a, haA, ha, hlo, hhi⟩ := choose_level M i A
    ((Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hpow 2)).trans hl) hu
  obtain ⟨t, ht, he⟩ := root_even a i r
  obtain ⟨j, hj, hj'⟩ := digit_lift haA hr he
  refine ⟨j,hj,?_⟩
  intro n hn hn' hc
  apply fit_level P hP ha hlo hhi ht hn hn'
  have hnmod : n ≡ r + 2^A*5^i*j [MOD 2^A*5^(i+1)] := by
    rw [← hc]; exact (Nat.mod_modEq _ _).symm
  exact (hnmod.of_dvd (mul_dvd_mul (pow_dvd_pow 2 haA) (dvd_refl _))).trans hj'

/-- In each residue class, the quotient determines the original integer. -/
private theorem quotient_bound {U T : Finset ℕ} {M C : ℕ}
    (hm : ∀ x ∈ U, x % M ∈ T)
    (hf : ∀ r ∈ T, ∃ D : Finset ℕ, D.card ≤ C ∧
      ∀ x ∈ U, x % M = r → x / M ∈ D) :
    U.card ≤ T.card * C := by
  rw [Nat.mul_comm]
  refine Finset.card_le_mul_card_image_of_maps_to (f := fun x => x % M) hm C ?_
  intro r hr
  obtain ⟨D, hD, hq⟩ := hf r hr
  refine le_trans (Finset.card_le_card_of_injOn (fun x : ℕ => x / M) ?_ ?_) hD
  · intro x hx
    obtain ⟨hxu, he⟩ := Finset.mem_filter.mp hx
    exact hq x hxu he
  · intro x hx y hy hxy
    have hxr : x % M = r := (Finset.mem_filter.mp hx).2
    have hyr : y % M = r := (Finset.mem_filter.mp hy).2
    change x / M = y / M at hxy
    calc
      x = x % M + M * (x / M) := (Nat.mod_add_div x M).symm
      _ = y % M + M * (y / M) := by rw [hxr, hyr, hxy]
      _ = y := Nat.mod_add_div y M

/-- Each surviving residue has at most L - 1 surviving lifts at the next level. -/
theorem sieve_card {S : Finset ℕ} {Q L N B : ℕ} (hQ : 0 < Q) (hL : 2 ≤ L)
    (hN : ∀ n ∈ S, n < N)
    (hmiss : ∀ i < B, ∀ r < Q * L ^ i, ∃ j < L,
      ∀ n ∈ S, n % (Q * L ^ (i + 1)) ≠ r + Q * L ^ i * j) :
    S.card ≤ Q * (L - 1) ^ B * (N / (Q * L ^ B) + 1) := by
  let R := fun i : ℕ => S.image (fun n => n % (Q * L ^ i))
  have hpos : 0 < L := by omega
  have size : ∀ i ≤ B, (R i).card ≤ Q * (L - 1) ^ i := by
    intro i hi
    induction i with
    | zero =>
      have hs : R 0 ⊆ Finset.range Q := by
        intro x hx
        obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hx
        simpa using Nat.mod_lt n hQ
      simpa using Finset.card_le_card hs
    | succ i ih =>
      let M := Q * L ^ i
      have hM : 0 < M := Nat.mul_pos hQ (pow_pos hpos i)
      have hstep : Q * L ^ (i + 1) = M * L := by rw [pow_succ, ← Nat.mul_assoc]
      have hd : M ∣ Q * L ^ (i + 1) := hstep.symm ▸ dvd_mul_right M L
      have hm : ∀ x ∈ R (i+1), x % M ∈ R i := by
        intro x hx
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_image.mpr ⟨n, hn, (Nat.mod_mod_of_dvd n hd).symm⟩
      rw [pow_succ, ← Nat.mul_assoc]
      refine le_trans (quotient_bound (M := M) hm ?_)
        (Nat.mul_le_mul_right (L - 1) (ih (by omega)))
      intro r hr
      have hrM : r < M := by
        obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hr
        exact Nat.mod_lt n hM
      obtain ⟨j, hj, hjmiss⟩ := hmiss i hi r hrM
      refine ⟨(Finset.range L).erase j, ?_, ?_⟩
      · rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hj), Finset.card_range]
      · intro x hx hxr
        obtain ⟨n, hn, he⟩ := Finset.mem_image.mp hx
        change n % (Q * L ^ (i + 1)) = x at he
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr ?_⟩
        · intro heq
          apply hjmiss n hn
          change n % (Q * L ^ (i + 1)) = r + M * j
          rw [he, ← hxr, ← heq, Nat.mod_add_div]
        · apply (Nat.div_lt_iff_lt_mul hM).mpr
          rw [← he, hstep, Nat.mul_comm L M]
          exact Nat.mod_lt n (Nat.mul_pos hM hpos)
  refine le_trans (quotient_bound (M := Q * L ^ B) (T := R B)
      (fun n hn => Finset.mem_image_of_mem _ hn) ?_)
    (Nat.mul_le_mul_right _ (size B le_rfl))
  intro r _
  refine ⟨Finset.range (N / (Q * L ^ B) + 1), (Finset.card_range _).le, ?_⟩
  intro n hn _
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hN n hn).le))

/-- The intervals [8c,10c), for c from 4 to 80, cover [32,800).
The same cover works when every endpoint is multiplied by W. -/
private theorem band_cover {W n : ℕ} (hW : 0 < W)
    (hn : 32 * W ≤ n) (hn' : n < 800 * W) :
    ∃ c ∈ Finset.Icc 4 80, n ∈ Finset.Ico (8 * (c * W)) (10 * (c * W)) := by
  have h1 : 32 ≤ n / W := (Nat.le_div_iff_mul_le hW).mpr hn
  have h2 : n / W < 800 := (Nat.div_lt_iff_lt_mul hW).mpr hn'
  refine ⟨n / W / 10 + 1, Finset.mem_Icc.mpr (by omega), Finset.mem_Ico.mpr ⟨?_, ?_⟩⟩
  · rw [← Nat.mul_assoc]
    exact (Nat.le_div_iff_mul_le hW).mp (by omega)
  · rw [← Nat.mul_assoc]
    exact (Nat.div_lt_iff_lt_mul hW).mp (by omega)

/-- A uniform estimate on short intervals gives a power saving up to 32·25^k. -/
theorem global_card (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ (M B : ℕ), 16 * (5^B)^2 ≤ 5*M →
      ((Finset.Ico (8*M) (10*M)).filter fun n => ¬ P n).card * 5^B ≤ 60*M*4^B)
    (k : ℕ) :
    ((Finset.range (32*25^k)).filter fun n => ¬ P n).card ≤ 20000 * 20^k := by
  induction k with
  | zero =>
    refine le_trans (Finset.card_filter_le _ _) ?_
    simp
  | succ k ih =>
    let W := 25^k
    have hW : 0 < W := by dsimp [W]; positivity
    let T (c : ℕ) := (Finset.Ico (8 * (c*W)) (10 * (c*W))).filter fun n => ¬ P n
    have hT (c : ℕ) (hc : c ∈ Finset.Icc 4 80) : (T c).card ≤ 4800 * 20^k := by
      obtain ⟨hc0, hc1⟩ := Finset.mem_Icc.mp hc
      have hw : (5^k)^2 = W := by
        dsimp [W]
        rw [← pow_mul, Nat.mul_comm k 2, pow_mul]
        rfl
      have ht : 16 * (5^k)^2 ≤ 5 * (c * W) := by
        rw [hw, ← Nat.mul_assoc]
        exact Nat.mul_le_mul_right W (by omega)
      apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 5^k)
      calc
        (T c).card * 5^k ≤ 60 * (c * W) * 4^k := h (c * W) k ht
        _ = 60 * c * 20^k * 5^k := by
          rw [← hw, show (20 : ℕ) = 5 * 4 by decide, mul_pow]
          ring
        _ ≤ 4800 * 20^k * 5^k :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    have hs (z : ℕ) (hz : z = 800 * W) : ((Finset.range z).filter fun n => ¬ P n) ⊆
        ((Finset.range (32 * 25^k)).filter fun n => ¬ P n) ∪
          (Finset.Icc 4 80).biUnion T := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_range] at hn
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, T]
      have hp := hn.2
      by_cases hlo : n < 32 * W
      · exact Or.inl ⟨hlo, hp⟩
      have hu : n < 800 * W := by
        rw [← hz]
        exact hn.1
      obtain ⟨c, hc, hx⟩ := band_cover hW (le_of_not_gt hlo) hu
      exact Or.inr ⟨c, hc, hx, hp⟩
    have hub : ((Finset.Icc 4 80).biUnion T).card ≤ 77 * (4800 * 20^k) := by
      simpa using Finset.card_biUnion_le_card_mul (Finset.Icc 4 80) T _ hT
    have e : 32 * 25^(k+1) = 800 * W := by dsimp [W]; rw [pow_succ]; ring
    refine le_trans (Finset.card_le_card (hs _ e)) (le_trans (Finset.card_union_le _ _) ?_)
    refine le_trans (Nat.add_le_add ih hub) ?_
    rw [pow_succ]
    omega

/-- An integral power bound for the count of exceptions at every cutoff. -/
theorem power_bound (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ k : ℕ, ((Finset.range (32 * 25^k)).filter fun n => ¬ P n).card ≤ 20000 * 20^k)
    (N : ℕ) :
    ((Finset.range N).filter fun n => ¬ P n).card ^ 15 ≤ 20000^15 * N^14 := by
  by_cases hn : N = 0
  · simp [hn]
  let k := Nat.log 25 N
  have hlow : 25^k ≤ N := Nat.pow_log_le_self 25 hn
  have hhigh : N ≤ 32 * 25^k := by
    have hi : N < 25^(k+1) := Nat.lt_pow_succ_log_self (by decide) N
    rw [pow_succ, Nat.mul_comm] at hi
    exact hi.le.trans (Nat.mul_le_mul_right _ (by decide))
  have hc := Finset.card_le_card (Finset.filter_subset_filter (fun n => ¬ P n)
    (Finset.range_mono hhigh))
  apply le_trans (Nat.pow_le_pow_left (hc.trans (h k)) 15)
  rw [mul_pow]
  apply Nat.mul_le_mul_left
  calc
    (20^k)^15 = (20^15)^k := by rw [← pow_mul, Nat.mul_comm k 15, pow_mul]
    _ ≤ (25^14)^k := Nat.pow_le_pow_left (by decide) k
    _ = (25^k)^14 := by rw [← pow_mul, Nat.mul_comm 14 k, pow_mul]
    _ ≤ N^14 := Nat.pow_le_pow_left hlow 14

/-- The elementary inequality (5/4)^k ≥ 1 + k/4, with denominators cleared. -/
private theorem scale_growth (k : ℕ) : (k + 4) * 20^k ≤ 4 * 25^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    calc
      (k+1+4) * (20^k * 20) = (20 * (k+5)) * 20^k := by ring
      _ ≤ (25 * (k+4)) * 20^k := Nat.mul_le_mul_right _ (by omega)
      _ = (k+4) * 20^k * 25 := by ring
      _ ≤ 4 * 25^k * 25 := Nat.mul_le_mul_right 25 ih
      _ = 4 * (25^k * 25) := Nat.mul_assoc _ _ _

/-- Integer formulation of natural density zero, at every cutoff N. -/
theorem density_zero (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ k : ℕ, ((Finset.range (32*25^k)).filter fun n => ¬ P n).card ≤ 20000 * 20^k)
    (d : ℕ) : ∃ T : ℕ, ∀ N ≥ T,
      d * ((Finset.range N).filter fun n => ¬ P n).card ≤ N := by
  refine ⟨32 * 25^(50000*d), ?_⟩
  intro N hN
  have hq : 25^(50000*d) ≤ N / 32 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 32)).mpr (by rw [Nat.mul_comm]; exact hN)
  let k := Nat.log 25 (N / 32)
  have hk : 50000*d ≤ k := Nat.le_log_of_pow_le (by decide) hq
  have hlow : 32 * 25^k ≤ N := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 32)).mp
      (Nat.pow_log_le_self _ (ne_of_gt (lt_of_lt_of_le (by positivity) hq)))
  have hhigh : N ≤ 32 * 25^(k+1) := by
    rw [Nat.mul_comm]
    exact le_of_lt ((Nat.div_lt_iff_lt_mul (by decide : 0 < 32)).mp
      (Nat.lt_pow_succ_log_self (by decide : 1 < 25) (N / 32)))
  have hc := Finset.card_le_card (Finset.filter_subset_filter (fun n => ¬ P n)
    (Finset.range_mono hhigh))
  calc
    d * ((Finset.range N).filter fun n => ¬ P n).card ≤ d * (20000 * 20^(k+1)) :=
      Nat.mul_le_mul_left _ (hc.trans (h (k+1)))
    _ = (8 * (50000*d)) * 20^k := by rw [pow_succ]; ring
    _ ≤ (8 * (k+4)) * 20^k := Nat.mul_le_mul_right _ (by omega)
    _ = 8 * ((k+4) * 20^k) := Nat.mul_assoc _ _ _
    _ ≤ 8 * (4 * 25^k) := Nat.mul_le_mul_left _ (scale_growth k)
    _ = 32 * 25^k := by ring
    _ ≤ N := hlow

lemma start_level (M : ℕ) (hm : 1 ≤ M) :
    ∃ A : ℕ, 5*M ≤ (2^A)^2 ∧ (2^A)^2 < 20*M := by
  have ex : ∃ a : ℕ, 5*M ≤ (2^a)^2 := by
    refine ⟨5*M, ?_⟩
    have h := Nat.lt_two_pow_self (n := 5*M)
    nlinarith only [h]
  let a := Nat.find ex
  have hlo : 5*M ≤ (2^a)^2 := Nat.find_spec ex
  refine ⟨a, hlo, ?_⟩
  have ha : a ≠ 0 := by intro h; rw [h] at hlo; norm_num at hlo; omega
  have hsub : a-1 < Nat.find ex := by change a-1 < a; omega
  have hmin : (2^(a-1))^2 < 5*M := lt_of_not_ge (Nat.find_min ex hsub)
  have e : 2^a = 2^(a-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ a)]
  rw [e]
  nlinarith only [hmin]

lemma bound_count (M B Q : ℕ) (hQ : Q^2 < 20*M) (hb : (5^B)^2 ≤ 5*M) :
    Q * (5-1)^B * (10*M/(Q*5^B)+1) * 5^B ≤ 60*M*4^B := by
  have hprod : Q*5^B ≤ 50*M := by
    rcases le_total Q (5^B) with h | h
    · nlinarith only [Nat.mul_le_mul_right (5^B) h, hb]
    · nlinarith only [Nat.mul_le_mul_left Q h, hQ]
  have hdiv := Nat.mul_div_le (10*M) (Q*5^B)
  calc
    _ = (Q*5^B*(10*M/(Q*5^B)) + Q*5^B) * 4^B := by norm_num; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

lemma interval_estimate (P : ℕ → Prop) [DecidablePred P]
    (hc : ∀ (M B A : ℕ), 16*(5^B)^2 ≤ 5*M → 5*M ≤ (2^A)^2 →
      ∀ i < B, ∀ r < 2^A*5^i, ∃ j < 5, ∀ n : ℕ, 8*M ≤ n → n < 10*M →
      n % (2^A*5^(i+1)) = r + 2^A*5^i*j → P n)
    (M B : ℕ) (hl : 16*(5^B)^2 ≤ 5*M) :
    ((Finset.Ico (8*M) (10*M)).filter fun n => ¬ P n).card * 5^B ≤ 60*M*4^B := by
  have hb : 0 < (5^B:ℕ)^2 := by positivity
  obtain ⟨A, hu, hh⟩ := start_level M (by omega)
  apply le_trans _ (bound_count M B (2^A) hh (by omega))
  apply Nat.mul_le_mul_right
  apply sieve_card (by positivity) (by decide)
  · exact fun n hn => (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).2
  · intro i hi r hr
    obtain ⟨j, hj, h⟩ := hc M B A hl hu i hi r hr
    refine ⟨j, hj, ?_⟩
    intro n hn he
    obtain ⟨hn', hp⟩ := Finset.mem_filter.mp hn
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hn'
    exact hp (h n hlo hhi he)

/-- Even the numbers left by the explicit smooth test satisfy a power saving. -/
theorem residual_power (S : Finset ℕ) (N : ℕ) (hN : ∀ n ∈ S, n < N)
    (hS : ∀ n ∈ S, ∀ a b k : ℕ, 2 ≤ a → polygonal k < n →
      (2^a*5^b) ∣ n - polygonal k →
      (2^a*5^b)*((∑ d ∈ (2^a*5^b).divisors, d)+1) < n - polygonal k) :
    S.card ^ 15 ≤ 20000^15 * N^14 := by
  let P := fun n => n ∉ S
  have hP : ∀ n a b k : ℕ, 2 ≤ a → polygonal k < n →
      (2^a*5^b) ∣ n - polygonal k →
      n - polygonal k ≤ (2^a*5^b)*((∑ d ∈ (2^a*5^b).divisors, d)+1) → P n := by
    intro n a b k ha hk hd hs hmem
    exact (hS n hmem a b k ha hk hd).not_ge hs
  have hc := power_bound P (global_card P (interval_estimate P (digit_cover P hP))) N
  refine le_trans (Nat.pow_le_pow_left (Finset.card_le_card ?_) _) hc
  intro n hn
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hN n hn), fun h => h hn⟩

open scoped Classical in
theorem heptagonal_count (k : ℕ) :
    ((Finset.range (32*25^k)).filter fun n => ¬ IsRepresentable n).card ≤ 20000 * 20^k :=
  global_card _ (interval_estimate _ (digit_cover _ smooth_witness)) k

open scoped Classical in
theorem heptagonal_density (d : ℕ) : ∃ T : ℕ, ∀ N ≥ T,
    d * ((Finset.range N).filter fun n => ¬ IsRepresentable n).card ≤ N :=
  density_zero _ heptagonal_count d

open scoped Classical in
theorem heptagonal_power (N : ℕ) :
    ((Finset.range N).filter fun n => ¬ IsRepresentable n).card ^ 15 ≤ 20000^15 * N^14 :=
  power_bound _ heptagonal_count N

private lemma sf_band (n d : ℕ) (hd : 7 ≤ d) (hn : 10*d^4 ≤ n) :
    ∃ a : ℕ, d < 2 * 2^a ∧ 10*(d*2^a)^2 ≤ n ∧ n < 40*(d*2^a)^2 := by
  have hd0 : 0 < d := by omega
  have h10 : 0 < 10*d^2 := by positivity
  let s := n / (10*d^2)
  have hs : d^2 ≤ s := (Nat.le_div_iff_mul_le h10).mpr (by
    calc d^2 * (10*d^2) = 10*d^4 := by ring
         _ ≤ n := hn)
  have hs0 : s ≠ 0 := (lt_of_lt_of_le (by positivity : 0 < d^2) hs).ne'
  let a := Nat.log 4 s
  have h4 : (4:ℕ)^a = (2^a)^2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have hl : (2^a)^2 ≤ s := h4 ▸ Nat.pow_log_le_self 4 hs0
  have hu : s < (2^a)^2*4 := by
    rw [← h4, ← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 4) s
  refine ⟨a, ?_, ?_, ?_⟩
  · by_contra! hz
    have ht := Nat.pow_le_pow_left hz 2
    nlinarith only [ht,hs,hu]
  · calc 10 * (d * 2^a)^2 = (2^a)^2 * (10*d^2) := by ring
         _ ≤ n := (Nat.le_div_iff_mul_le h10).mp hl
  · calc n < (2^a)^2 * 4 * (10*d^2) := (Nat.div_lt_iff_lt_mul h10).mp hu
         _ = 40*(d*2^a)^2 := by ring

private lemma sf_hept (t : ℕ) : polygonal (2*t) + 3*t = 10*t^2 := by
  rw [index_add]; ring

private lemma sf_crt (n a d : ℕ) (hd : 7 ≤ d) (hs : d^2 ∣ 40*n+9) (ha : 1 < 2^a) :
    ∃ t < d*2^a, polygonal (2*t) ≡ n [MOD 2^a*d^2] := by
  have hdv : d ∣ 40*n+9 := dvd_trans (dvd_pow_self d (by decide : 2 ≠ 0)) hs
  have h2 : Nat.Coprime 2 d := Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun h => by have := dvd_trans h hdv; omega)
  have h5 : Nat.Coprime 5 d := (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr
    (fun h => by have := dvd_trans h hdv; omega)
  have h20 : Nat.Coprime 20 d := (h2.pow_left 2).mul_left h5
  have h40 : Nat.Coprime 40 d := (h2.pow_left 3).mul_left h5
  have hcop : Nat.Coprime d (2^a) := h2.symm.pow_right a
  obtain ⟨v,_,hv⟩ := Nat.exists_mul_mod_eq_one_of_coprime h20 (by omega)
  have hv' : 20*v ≡ 1 [MOD d] := by
    change 20*v % d = 1 % d
    rw [hv, Nat.mod_eq_of_lt (by omega : 1 < d)]
  obtain ⟨r,_,hr0⟩ := root_even a 0 n
  have hr : polygonal (2*r) ≡ n [MOD 2^a] := by simpa using hr0.symm
  let t : ℕ := Nat.chineseRemainder hcop (v*3) r
  have ht := (Nat.chineseRemainder hcop (v*3) r).property
  change t ≡ v*3 [MOD d] ∧ t ≡ r [MOD 2^a] at ht
  refine ⟨t, Nat.chineseRemainder_lt_mul hcop _ _ (by omega) (by omega), ?_⟩
  have ht3 : 20*t ≡ 3 [MOD d] := (ht.1.mul_left 20).trans (by
    simpa only [Nat.mul_assoc, Nat.one_mul] using hv'.mul_right 3)
  have ht0 : 3 ≤ 20*t := by
    have hlt := Nat.mod_eq_of_lt (by omega : 3 < d)
    change 20*t % d = 3 % d at ht3
    rw [hlt] at ht3
    have hle := Nat.mod_le (20*t) d
    omega
  have hsq : d^2 ∣ 40*polygonal (2*t)+9 := by
    have e : 40*polygonal (2*t)+9 = (20*t-3)^2 := by
      have hh := sf_hept t
      have hs' := congrArg (fun x : ℕ => x^2) (Nat.sub_add_cancel ht0)
      nlinarith only [hh, hs', Nat.sub_add_cancel ht0]
    rw [e]
    exact pow_dvd_pow_of_dvd ((Nat.modEq_iff_dvd' ht0).mp ht3.symm) 2
  have hm : polygonal (2*t) ≡ n [MOD d^2] := by
    apply Nat.ModEq.cancel_left_of_coprime (h40.symm.pow_left 2)
    apply Nat.ModEq.add_right_cancel' 9
    exact (Nat.modEq_zero_iff_dvd.mpr hsq).trans (Nat.modEq_zero_iff_dvd.mpr hs).symm
  have hq : polygonal (2*t) ≡ n [MOD 2^a] := by
    refine Nat.ModEq.trans ?_ hr
    apply (ht.2.mul_left 3).add_right_cancel
    rw [sf_hept, sf_hept]
    exact (ht.2.pow 2).mul_left 10
  exact Nat.modEq_and_modEq_iff_modEq_mul (hcop.symm.pow_right 2) |>.mp ⟨hq,hm⟩

private lemma sf_sigma (m : ℕ) (hm : 0 < m) : m ≤ ∑ u ∈ m.divisors, u :=
  Finset.single_le_sum (f := fun u : ℕ => u) (fun u _ => Nat.zero_le u) (Nat.mem_divisors_self m hm.ne')

/-- A square factor of the discriminant gives a double root at lower cost in the index. -/
lemma square_factor_strong (n d : ℕ) (hd : 7 ≤ d) (hs : d^2 ∣ 40*n+9)
    (h : 10*d^4 ≤ n) : IsRepresentable n := by
  obtain ⟨a, hdq, hl, hu⟩ := sf_band n d hd h
  obtain ⟨t, ht, hte⟩ := sf_crt n a d hd hs (by omega)
  have hlt : polygonal (2*t) < n := by
    nlinarith only [sf_hept t, hl, Nat.mul_self_lt_mul_self ht, Nat.zero_le (3*t)]
  obtain ⟨b,hb⟩ := (Nat.modEq_iff_dvd' hlt.le).mp hte
  have hb0 : 0 < b := by
    by_contra! hz
    have e : b = 0 := by omega
    rw [e, Nat.mul_zero] at hb
    omega
  have hd0 : 0 < d := by omega
  have hsum : (∑ u ∈ (2^a).divisors, u) = 2^(a+1)-1 := by
    rw [Nat.sum_divisors_prime_pow Nat.prime_two]
    simpa using (geom_sum_mul_of_one_le (R := ℕ) (by decide : 1 ≤ 2) (a+1))
  have h1 := pracMul (twoPrac a) hd0 (by rw [hsum,pow_succ]; omega)
  have h2 : IsPractical (2^a*d^2) := by
    have hge : d ≤ 2^a*d := Nat.le_mul_of_pos_left _ (by positivity)
    rw [pow_two, ← Nat.mul_assoc]
    exact pracMul h1 hd0 (by have := sf_sigma _ h1.1; omega)
  have hupper : n < (2^a*d^2)^2 := by
    calc n < 40*(d*2^a)^2 := hu
         _ ≤ d^2*(d*2^a)^2 := Nat.mul_le_mul_right _ (by nlinarith only [hd])
         _ = (2^a*d^2)^2 := by ring
  have hbound : b ≤ 2^a*d^2 := Nat.le_of_mul_le_mul_left (by
    rw [← hb, ← pow_two]
    exact (Nat.sub_le _ _).trans hupper.le) h2.1
  exact ⟨2^a*d^2*b, 2*t, pracMul h2 hb0 (by have := sf_sigma _ h2.1; omega), by omega⟩

def H1 : Prop :=
  ∀ n : ℕ, 10^8 ≤ n → ¬9 ∣ n → n%49 ≠ 1 → n%3 = 1 →
    (∀ d : ℕ, 7 ≤ d → 10*d^4 ≤ n → ¬ d^2 ∣ 40*n+9) →
    (∀ a b k : ℕ, 2 ≤ a → polygonal k < n →
      (2^a*5^b) ∣ n - polygonal k →
      (2^a*5^b)*((∑ d ∈ (2^a*5^b).divisors, d)+1) < n - polygonal k) → IsRepresentable n

def H2 : Prop :=
  ∀ n : ℕ, 10^8 ≤ n → ¬9 ∣ n → n%49 ≠ 1 → n%3 ≠ 1 →
    (∀ d : ℕ, 7 ≤ d → 10*d^4 ≤ n → ¬ d^2 ∣ 40*n+9) →
    (∀ a b k : ℕ, 2 ≤ a → polygonal k < n →
      (2^a*5^b) ∣ n - polygonal k →
      (2^a*5^b)*((∑ d ∈ (2^a*5^b).divisors, d)+1) < n - polygonal k) → IsRepresentable n

theorem main : H1 → H2 → OMA.R_oeis_a373444_R1_H2_R1.H2 := by
  intro hs ho n hn h9 h49
  by_contra hbad
  have hsq : ∀ d : ℕ, 7 ≤ d → 10*d^4 ≤ n → ¬ d^2 ∣ 40*n+9 := by
    intro d hd hsize hdiv
    exact hbad (square_factor_strong n d hd hdiv hsize)
  have ht : ∀ a b k : ℕ, 2 ≤ a → polygonal k < n →
      (2^a*5^b) ∣ n - polygonal k →
      (2^a*5^b)*((∑ d ∈ (2^a*5^b).divisors, d)+1) < n - polygonal k := by
    intro a b k ha hk hd
    exact lt_of_not_ge (fun h => hbad (smooth_witness n a b k ha hk hd h))
  by_cases h : n%3 = 1
  · exact hbad (hs n hn h9 h49 h hsq ht)
  · exact hbad (ho n hn h9 h49 h hsq ht)

end OMA.R_oeis_a373444_R1_H2_R1_H2_R1
