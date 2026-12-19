import OMAStatements.S_oeis_a103786

-- Reduction oeis-a103786.R1
-- Credit: @para1lel
/-
Use the complementary divisor formulation in @perturbedmuffin's note
#538885. For n ≤ 144 the certificates give d ≤ e ≤ 2d with d+e prime.
For the tail, X is the nth prime and L counts ordered partitions of the
primes through X for which d+e has no prime divisor at most X².

Unconditionally, fac_power_sieve proves that for every fixed A ≥ 1 the
proportion surviving through X^A stays bounded below by a positive constant.
For a single prime the test costs at most two residue classes, since
q ∣ d+e forces d² ≡ -X# (mod q). For intersections, factor the local
probabilities by CRT and average over subsets by characters. Characters
with too little energy are controlled by Bessel applied to products of
small primes. Toggle one prime to bound the loss on exceptional moduli.
Truncated inclusion-exclusion then suffices for any fixed A.

H1 bounds the loss when continuing from X² to the individual cube roots.
H2 counts prime pairs by a discriminant condition. Every composite still
present has the form qr with X² < q ≤ r < q² and (qr)²−4X# a square.
A pair determines the partition up to orientation. Together the bounds
give more than L/n prime partitions, hence Ω(2^n/n) by the sieve.
Both estimates remain open.
-/
namespace OMA.R_oeis_a103786_R1
open Finset OMA.S_oeis_a103786
open Filter

private theorem fac_expand_term {q n X : ℕ} (χ : DirichletCharacter ℂ q) (hn : n ∈ Icc 1 X) :
    χ (↑(n / ∏ p ∈ n.primeFactors, p) : ZMod q) =
      ∑ s ∈ (Nat.primesLE X).powerset with (∏ p ∈ s, p) ∣ n,
        (∏ p ∈ s, (1 - χ p)) * χ (↑(n / ∏ p ∈ s, p) : ZMod q) := by
  obtain ⟨hn₁, hnX⟩ := mem_Icc.mp hn
  have hf : ((Nat.primesLE X).powerset.filter fun s => (∏ p ∈ s, p) ∣ n) =
      n.primeFactors.powerset := by
    ext s
    simp only [mem_filter, mem_powerset]
    constructor
    · rintro ⟨hs, hd⟩ p hp
      exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primesLE.mp (hs hp)).2,
        (dvd_prod_of_mem (fun a : ℕ => a) hp).trans hd, Nat.one_le_iff_ne_zero.mp hn₁⟩
    · intro hs
      refine ⟨fun p hp => Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors (hs hp)).trans hnX,
        Nat.prime_of_mem_primeFactors (hs hp)⟩, ?_⟩
      exact (prod_dvd_prod_of_subset _ _ (fun a : ℕ => a) hs).trans (Nat.prod_primeFactors_dvd n)
  rw [hf]
  calc
    _ = (∏ p ∈ n.primeFactors, ((1 - χ p) + χ p)) *
        χ (↑(n / ∏ p ∈ n.primeFactors, p) : ZMod q) := by simp
    _ = _ := by
      rw [prod_add, sum_mul]
      refine sum_congr rfl fun s hs => ?_
      have hsub := mem_powerset.mp hs
      have hquot : n / (∏ p ∈ s, p) =
          (n / ∏ p ∈ n.primeFactors, p) * ∏ p ∈ n.primeFactors \ s, p := by
        apply Nat.div_eq_of_eq_mul_left
        · exact prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (hsub hp)).pos
        · rw [mul_assoc, prod_sdiff hsub, Nat.div_mul_cancel (Nat.prod_primeFactors_dvd n)]
      rw [hquot, Nat.cast_mul, map_mul, Nat.cast_prod, map_prod, mul_assoc, mul_comm (χ _)]

private theorem fac_expand {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) :
    (∑ n ∈ Icc 1 X, χ (↑(n / ∏ p ∈ n.primeFactors, p) : ZMod q)) =
      ∑ s ∈ (Nat.primesLE X).powerset, (∏ p ∈ s, (1 - χ p)) *
        ∑ m ∈ Icc 1 (X / ∏ p ∈ s, p), χ m := by
  calc
    _ = ∑ n ∈ Icc 1 X, ∑ s ∈ (Nat.primesLE X).powerset with (∏ p ∈ s, p) ∣ n,
        (∏ p ∈ s, (1 - χ p)) * χ (↑(n / ∏ p ∈ s, p) : ZMod q) :=
      sum_congr rfl fun _ hn => fac_expand_term χ hn
    _ = _ := by
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun s hs => ?_
      let d := ∏ p ∈ s, p
      have hd : 0 < d := prod_pos fun p hp =>
        (Nat.mem_primesLE.mp (mem_powerset.mp hs hp)).2.pos
      rw [← sum_filter, mul_sum]
      refine sum_bij' (fun n _ => n / d) (fun m _ => m * d) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
      · intro n hn
        obtain ⟨hnI, hdvd⟩ := mem_filter.mp hn
        obtain ⟨hn₁, hnX⟩ := mem_Icc.mp hnI
        exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hd).mpr (by
          rw [one_mul]
          exact Nat.le_of_dvd hn₁ hdvd), Nat.div_le_div_right hnX⟩
      · intro m hm
        obtain ⟨hm₁, hmX⟩ := mem_Icc.mp hm
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hm₁ hd,
          (Nat.le_div_iff_mul_le hd).mp hmX⟩, Nat.dvd_mul_left d m⟩
      · exact fun _ hn => Nat.div_mul_cancel (mem_filter.mp hn).2
      · exact fun m _ => Nat.mul_div_cancel m hd

-- The Boolean Euler expansion is constant on squarefree inputs. At other inputs
-- the summand has modulus at most one. Keep a strict margin in this count.
private lemma fac_nonsq (X : ℕ) :
    (((Icc 1 X).filter (fun n => ¬Squarefree n)).card : ℝ) ≤ 35/72 * X := by
  let M (d : ℕ) := (range X.succ).filter fun i => i ≠ 0 ∧ d ∣ i
  let odd (i : ℕ) := M ((2*i+5)^2)
  have sub : (Icc 1 X).filter (fun n => ¬Squarefree n) ⊆
      M 4 ∪ M 9 ∪ (range X).biUnion odd := by
    intro n hn
    obtain ⟨hn,ns⟩ := mem_filter.mp hn
    obtain ⟨lo,up⟩ := mem_Icc.mp hn
    rw [Nat.squarefree_iff_prime_squarefree] at ns
    push Not at ns
    obtain ⟨p,hp,d⟩ := ns
    have use : n ∈ M (p*p) := mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,d⟩
    simp only [mem_union,mem_biUnion]
    rcases hp.eq_two_or_odd with rfl | hodd
    · exact Or.inl (Or.inl use)
    let j := p/2
    have hj : p = 2*j+1 := by omega
    have := hp.two_le
    by_cases h : p = 3
    · rw [h] at use
      exact Or.inl (Or.inr use)
    have bp := (Nat.le_of_dvd (by omega : 0 < n) ((dvd_mul_right p p).trans d))
    refine Or.inr ⟨j-2,mem_range.mpr (by omega),?_⟩
    rwa [show odd (j-2) = M (p*p) by unfold odd; rw [show 2*(j-2)+5=p by omega,sq]]
  have tail : (∑ i ∈ range X, ((odd i).card : ℝ)) ≤ (X:ℝ) / 8 := by
    let f (i : ℕ) : ℝ := -(X:ℝ) / (4*(i+2))
    calc
      _ ≤ ∑ i ∈ range X, (f (i+1) - f i) := by
        refine sum_le_sum fun i _ => ?_
        change ((M ((2*i+5)^2)).card : ℝ) ≤ _
        unfold M
        rw [Nat.card_multiples']
        refine Nat.cast_div_le.trans ?_
        unfold f
        push_cast
        field_simp
        nlinarith [show 0 ≤ (X:ℝ) by positivity]
      _ ≤ _ := by
        rw [sum_range_sub]
        simp only [f,Nat.cast_zero]
        have e : -(X:ℝ) / (4 * (X+2)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)
        linarith
  have count := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) card_biUnion_le))
  have rat : ∀ a : ℕ, ((M a).card : ℝ) ≤ (X:ℝ)/a := by
    intro a; unfold M; rw [Nat.card_multiples']; exact Nat.cast_div_le
  have n4 := rat 4
  have n9 := rat 9
  norm_num at n4 n9
  refine (Nat.cast_le (α := ℝ)).mpr count |>.trans ?_
  push_cast
  linarith

private lemma fac_residual {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) :
    (X:ℝ)/36 ≤ ‖∑ n ∈ Icc 1 X, χ (↑(n / ∏ p ∈ n.primeFactors, p) : ZMod q)‖ := by
  let S := Icc 1 X
  let V (n : ℕ) := χ (↑(n / ∏ p ∈ n.primeFactors, p) : ZMod q)
  have b : (∑ n ∈ S, (1 - (V n).re)) ≤ ∑ n ∈ S, if ¬Squarefree n then (2:ℝ) else 0 := by
    refine sum_le_sum fun n hn => ?_
    split
    · have c : ‖V n‖ ≤ 1 := χ.norm_le_one _
      linarith [(abs_le.mp ((Complex.abs_re_le_norm (V n)).trans c)).1]
    · rename_i h
      have pos := (mem_Icc.mp hn).1
      simp [V,Nat.prod_primeFactors_of_squarefree (not_not.mp h),Nat.div_self pos]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← sum_filter,sum_const,nsmul_eq_mul,
    ← Complex.re_sum] at b
  have sz : S.card = X := by simp [S]
  rw [sz] at b
  have h := fac_nonsq X
  change ((S.filter (fun n => ¬Squarefree n)).card : ℝ) ≤ _ at h
  change _ ≤ ‖∑ n ∈ S, V n‖
  exact le_trans (by linarith : (X:ℝ)/36 ≤ (∑ n ∈ S, V n).re)
    ((le_abs_self _).trans (Complex.abs_re_le_norm _))

-- Inversion fixes zero, so this permutation sends the pole -b to the missing value 1.
private theorem fac_shift_corr {q : ℕ} [Fact q.Prime] (χ : DirichletCharacter ℂ q)
    (hc : χ ≠ 1) {a b : ZMod q} (hne : a ≠ b) :
    (∑ x : ZMod q, χ (x + a) * star (χ (x + b))) = -1 := by
  let e := ((Equiv.addRight b).trans (Equiv.inv (ZMod q))).trans
    ((Equiv.mulLeft₀ (a - b) (sub_ne_zero.mpr hne)).trans (Equiv.addLeft 1))
  have point (x : ZMod q) : χ (x + a) * star (χ (x + b)) +
      (if x = -b then 1 else 0) = χ (e x) := by
    change _ = χ (1 + (a - b) * (x + b)⁻¹)
    split
    · subst x; simp [MulChar.map_zero]
    · rename_i hx
      have h : x + b ≠ 0 := mt eq_neg_iff_add_eq_zero.mpr hx
      rw [add_zero, MulChar.star_apply', MulChar.inv_apply', ← map_mul]
      congr 1
      calc
        _ = ((x + b) + (a - b)) * (x + b)⁻¹ := by ring
        _ = _ := by rw [add_mul, mul_inv_cancel₀ h]
  have s := sum_congr (s₁ := univ) rfl (fun x _ => point x)
  rw [sum_add_distrib, sum_ite_eq', if_pos (mem_univ _), e.sum_comp,
    MulChar.sum_eq_zero_of_ne_one hc] at s
  exact eq_neg_iff_add_eq_zero.mpr s

private theorem fac_shift_moment {q H : ℕ} [Fact q.Prime] (χ : DirichletCharacter ℂ q)
    (hc : χ ≠ 1) (ht : H ≤ q) :
    ∑ x : ZMod q, ‖∑ h ∈ range H, χ (x + h)‖ ^ 2 ≤ (q : ℝ) * H := by
  have prod (z : ℂ) : ‖z‖ ^ 2 = (z * star z).re := by
    change _ = (z * (starRingEnd ℂ) z).re
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp_rw [prod, star_sum, sum_mul_sum, Complex.re_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ range H, (q : ℝ) := by
      refine sum_le_sum fun h hh => ?_
      rw [sum_comm]
      calc
        _ ≤ ∑ k ∈ range H, if h = k then (q : ℝ) else 0 := by
          refine sum_le_sum fun k hk => ?_
          split
          · subst k
            simp_rw [← prod]
            calc
              _ ≤ ∑ _ : ZMod q, (1 : ℝ) := sum_le_sum fun x _ =>
                pow_le_one₀ (norm_nonneg _) (χ.norm_le_one (x + h))
              _ = _ := by simp [ZMod.card]
          · rename_i hne
            have ne : (h : ZMod q) ≠ k := fun eq => hne
              (((ZMod.natCast_eq_natCast_iff h k q).mp eq).eq_of_lt_of_lt
                ((mem_range.mp hh).trans_le ht) ((mem_range.mp hk).trans_le ht))
            rw [← Complex.re_sum, fac_shift_corr χ hc ne]
            norm_num
        _ = _ := by rw [sum_ite_eq, if_pos hh]
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

private theorem fac_shift_boundary (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (L h : ℕ) :
    ‖(∑ n ∈ Icc 1 L, f (n + h)) - ∑ n ∈ Icc 1 L, f n‖ ≤ 2 * (h : ℝ) := by
  let g (n : ℕ) := f (1 + n)
  have small (a : ℕ) : ‖∑ n ∈ range h, g (a + n)‖ ≤ (h : ℝ) := by
    simpa using norm_sum_le_of_le (range h) (fun n _ => hf (1 + (a + n)))
  have t := sum_range_add g h L
  rw [Nat.add_comm h L, sum_range_add, add_comm (∑ n ∈ range L, g n),
    add_comm (∑ n ∈ range h, g n)] at t
  rw [← Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range, sum_Ico_eq_sum_range]
  simp_rw [Nat.add_assoc 1 _ h, Nat.add_comm _ h]
  change ‖(∑ n ∈ range L, g (h + n)) - ∑ n ∈ range L, g n‖ ≤ _
  rw [sub_eq_sub_iff_add_eq_add.mpr t.symm, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (small L) (by simpa using small 0))

private theorem fac_shift {q X H L : ℕ} [Fact q.Prime] (χ : DirichletCharacter ℂ q)
    (hc : χ ≠ 1) (hx : X < q) (hl : L ≤ X) (hh : 0 < H) (ht : H ≤ X) :
    (‖∑ n ∈ Icc 1 L, χ n‖ - 2 * (H : ℝ)) * (H : ℝ) ≤ Real.sqrt ((X : ℝ) * q * H) := by
  let S := ∑ n ∈ Icc 1 L, χ n
  let U (h : ℕ) := ∑ n ∈ Icc 1 L, χ ((n : ZMod q) + h)
  let T (x : ZMod q) := ∑ h ∈ range H, χ (x + h)
  have err : ‖∑ h ∈ range H, (U h - S)‖ ≤ (H : ℝ) * (2 * H) := by
    have step (h : ℕ) (hH : h ∈ range H) : ‖U h - S‖ ≤ 2 * (H : ℝ) := by
      have b := fac_shift_boundary (fun n => χ n) (fun n => χ.norm_le_one n) L h
      simp only [Nat.cast_add] at b
      exact b.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_range.mp hH).le) (by norm_num))
    simpa using norm_sum_le_of_le (range H) step
  have inj : Set.InjOn (fun n : ℕ => (n : ZMod q)) ↑(Icc 1 L) := by
    intro a ha b hb e
    exact ((ZMod.natCast_eq_natCast_iff a b q).mp e).eq_of_lt_of_lt
      (((mem_Icc.mp ha).2.trans hl).trans_lt hx) (((mem_Icc.mp hb).2.trans hl).trans_lt hx)
  have mass : ∑ n ∈ Icc 1 L, ‖T n‖ ^ 2 ≤ (q : ℝ) * H := by
    rw [← sum_image (f := fun x => ‖T x‖ ^ 2) inj]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans
      (fac_shift_moment χ hc (ht.trans hx.le))
  have total : ‖∑ h ∈ range H, U h‖ ≤ Real.sqrt ((X : ℝ) * q * H) := by
    unfold U
    rw [sum_comm]
    refine (norm_sum_le _ _).trans (Real.le_sqrt_of_sq_le (sq_sum_le_card_mul_sum_sq.trans ?_))
    rw [Nat.card_Icc, Nat.add_sub_cancel, mul_assoc]
    exact (mul_le_mul_of_nonneg_left mass (Nat.cast_nonneg L)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl)
        (mul_nonneg (Nat.cast_nonneg q) (Nat.cast_pos.mpr hh).le))
  have tri := norm_le_norm_add_norm_sub (∑ h ∈ range H, U h) (∑ _ ∈ range H, S)
  rw [← sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, norm_mul, Complex.norm_natCast] at tri
  change (‖S‖ - 2 * (H : ℝ)) * H ≤ _
  linarith only [tri, err, total]

private lemma fac_interval {q X L : ℕ} [Fact q.Prime] (χ : DirichletCharacter ℂ q)
    (hc : χ ≠ 1) (hX : 4 ≤ X) (hx : X < q) (hl : L ≤ X)
    (hq : (q:ℝ) ≤ (X:ℝ) ^ (17/10:ℝ)) :
    ‖∑ n ∈ Icc 1 L, χ n‖ ≤ 4 * (X:ℝ) ^ (9/10:ℝ) := by
  let v := (X:ℝ) ^ (9/10:ℝ)
  let H := ⌊v⌋₊
  have x : (4:ℝ) ≤ X := by exact_mod_cast hX
  have xp : 0 < (X:ℝ) := by linarith
  have lo : 2 ≤ v := by
    calc (2:ℝ) = Real.sqrt 4 := by norm_num
         _ ≤ Real.sqrt X := Real.sqrt_le_sqrt x
         _ ≤ v := by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have upper : (H:ℝ) ≤ v := Nat.floor_le (by linarith)
  have lower : v < (H:ℝ) + 1 := Nat.lt_floor_add_one _
  have Hx : H ≤ X := by
    have e : (H:ℝ) ≤ X := upper.trans ((Real.rpow_le_rpow_of_exponent_le
      (x := (X:ℝ)) (by linarith) (by norm_num : (9/10:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
    exact_mod_cast e
  have H0 : (0:ℝ) < H := by linarith
  have hs := fac_shift χ hc hx hl (show 0 < H by exact_mod_cast H0) Hx
  have cp : (X:ℝ)*q ≤ v^3 := by
    refine (mul_le_mul_of_nonneg_left hq xp.le).trans_eq ?_
    unfold v
    rw [← Real.rpow_mul_natCast xp.le,show (9/10:ℝ)*(3:ℕ)=1+17/10 by norm_num,
      Real.rpow_add xp,Real.rpow_one]
  have b : Real.sqrt ((X:ℝ)*q*H) ≤ 2*v*H := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have c : v^3 ≤ (2*v)^2*H := by
      linarith [mul_le_mul_of_nonneg_left (show v ≤ 4*H by linarith) (sq_nonneg v)]
    exact (mul_le_mul_of_nonneg_right (cp.trans c) H0.le).trans_eq (by ring)
  have h := le_of_mul_le_mul_right (hs.trans b) H0
  change _ ≤ 4 * v
  linarith

private lemma fac_interp {q X : ℕ} [Fact q.Prime] (χ : DirichletCharacter ℂ q)
    (hc : χ ≠ 1) (hX : 4 ≤ X) (hx : X < q) (hq : (q:ℝ) ≤ (X:ℝ) ^ (17/10:ℝ))
    {d : ℕ} (hd : 0 < d) :
    ‖∑ n ∈ Icc 1 (X/d), χ n‖ ≤ 2 * (X:ℝ) ^ (39/40:ℝ) * (d:ℝ)^(-(3/4):ℝ) := by
  have xp : 0 < (X:ℝ) := by exact_mod_cast (by omega : 0 < X)
  have dp : 0 < (d:ℝ) := by positivity
  have t : ‖∑ n ∈ Icc 1 (X/d), χ n‖ ≤ (X:ℝ) / d := by
    refine (norm_sum_le _ _).trans ((sum_le_sum (fun (n : ℕ) (_ : n ∈ Icc 1 (X/d)) => χ.norm_le_one n)).trans ?_)
    simpa using (show ((X/d:ℕ):ℝ) ≤ (X:ℝ)/d from Nat.cast_div_le)
  have b := fac_interval χ hc hX hx (Nat.div_le_self X d) hq
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
  calc
    _ = ‖∑ n ∈ Icc 1 (X/d), χ n‖ * ‖∑ n ∈ Icc 1 (X/d), χ n‖^3 := by ring
    _ ≤ 4 * (X:ℝ) ^ (9/10:ℝ) * ((X:ℝ) / d)^3 :=
      mul_le_mul b (pow_le_pow_left₀ (norm_nonneg _) t _) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast xp.le,← Real.rpow_mul_natCast dp.le,
        show (39/40:ℝ)*(4:ℕ)=9/10+(3:ℕ) by norm_num, Real.rpow_add xp, Real.rpow_natCast,
        show (-(3/4):ℝ)*(4:ℕ) = -(3:ℕ) by norm_num,Real.rpow_neg dp.le,Real.rpow_natCast,div_pow]
      field_simp
      norm_num

private noncomputable def facCost := ∑' p : ℕ, (p:ℝ)^(-(3/2):ℝ)

private lemma fac_energy {q X : ℕ} [Fact q.Prime] (χ : DirichletCharacter ℂ q)
    (hc : χ ≠ 1) (hX : 4 ≤ X) (hx : X < q) (hq : (q:ℝ) ≤ (X:ℝ) ^ (17/10:ℝ))
    (budget : 100 * (Real.log 72 + 1000 * facCost) ≤ Real.log X) :
    48 * Real.log X ≤ ∑ p ∈ Nat.primesLE X, ‖1 - χ p‖^2 := by
  let P := Nat.primesLE X
  let u (p : ℕ) : ℝ := ‖1 - χ p‖ * (p:ℝ)^(-(3/4):ℝ)
  let K := 2 * (X:ℝ) ^ (39/40:ℝ)
  have xp : 0 < (X:ℝ) := by exact_mod_cast (by omega : 0 < X)
  have kp : 0 < K := by unfold K; positivity
  have b := fac_residual χ X
  rw [fac_expand] at b
  have top : (X:ℝ) / 36 ≤ K * Real.exp (∑ p ∈ P, u p) := by
    calc
      _ ≤ _ := b.trans (norm_sum_le _ _)
      _ ≤ ∑ s ∈ P.powerset, K * ∏ p ∈ s, u p := by
        refine sum_le_sum fun s hs => ?_
        have ds : 0 < ∏ p ∈ s, p := prod_pos (fun p hp => (Nat.mem_primesLE.mp (mem_powerset.mp hs hp)).2.pos)
        rw [norm_mul,norm_prod]
        apply (mul_le_mul_of_nonneg_left (fac_interp χ hc hX hx hq ds) (by positivity)).trans_eq
        unfold K u
        rw [prod_mul_distrib,Real.finsetProd_rpow s (fun p : ℕ => (p:ℝ)) (by intros; positivity),Nat.cast_prod]
        ring
      _ ≤ _ := by
        rw [← mul_sum, ← prod_one_add,Real.exp_sum]
        exact mul_le_mul_of_nonneg_left (prod_le_prod (by intros; unfold u; positivity)
          (fun p _ => by linarith [Real.add_one_le_exp (u p)])) kp.le
  have lb : Real.log X / 40 ≤ Real.log 72 + ∑ p ∈ P, u p := by
    have h : (X:ℝ) ≤ 72 * (X:ℝ) ^ (39/40:ℝ) * Real.exp (∑ p ∈ P, u p) := by
      unfold K at top
      linarith
    have l := Real.log_le_log xp h
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_mul (by norm_num)
      (by positivity), Real.log_rpow xp] at l
    linarith
  have c : ∑ p ∈ P, u p ≤ (∑ p ∈ P, ‖1 - χ p‖^2)/4000 + 1000 * facCost := by
    have hs : Summable fun p : ℕ => (p:ℝ)^(-(3/2):ℝ) := Real.summable_nat_rpow.mpr (by norm_num)
    have w : ∑ p ∈ P, (p:ℝ)^(-(3/2):ℝ) ≤ facCost :=
      hs.sum_le_tsum P (fun p _ => by positivity)
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left w (by norm_num : (0:ℝ) ≤ 1000)))
    rw [sum_div, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    have pp : 0 < (p:ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos
    have eq : ((p:ℝ)^(-(3/4):ℝ))^2 = (p:ℝ)^(-(3/2):ℝ) := by
      rw [← Real.rpow_mul_natCast pp.le]; norm_num
    unfold u
    rw [← eq]
    linarith [sq_nonneg (‖1 - χ p‖ - 2000 * (p:ℝ)^(-(3/4):ℝ))]
  change _ ≤ ∑ p ∈ P, ‖1 - χ p‖^2
  linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X) : (1:ℝ) ≤ X)]

private lemma fac_cos (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖1+z‖ ≤ 2 * Real.exp (-(‖1-z‖^2/8)) := by
  have eq : ‖1+z‖^2 + ‖1-z‖^2 = 2 + 2 * ‖z‖^2 := by
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_add,Complex.normSq_sub,Complex.sq_norm]
    simp only [Complex.normSq_one]
    ring
  have hn : 0 ≤ ‖1+z‖ := norm_nonneg _
  have b := Real.add_one_le_exp (-(‖1-z‖^2/8))
  nlinarith [sq_nonneg (‖1+z‖ - 2),pow_le_pow_left₀ (norm_nonneg z) hz 2]

private lemma fac_decay {q X : ℕ} [Fact q.Prime] (χ : DirichletCharacter ℂ q)
    (hc : χ ≠ 1) (hX : 4 ≤ X) (hx : X < q) (hq : (q:ℝ) ≤ (X:ℝ) ^ (17/10:ℝ))
    (budget : 100 * (Real.log 72 + 1000 * facCost) ≤ Real.log X) :
    ‖∏ p ∈ Nat.primesLE X, (1+χ p)‖ ≤ 2^(Nat.primesLE X).card / (X:ℝ)^6 := by
  have e := fac_energy χ hc hX hx hq budget
  have xp : 0 < (X:ℝ) := by exact_mod_cast (by omega : 0 < X)
  rw [norm_prod]
  refine (prod_le_prod (by intros; positivity) (fun (p : ℕ) (_ : p ∈ Nat.primesLE X) =>
    fac_cos (χ p) (χ.norm_le_one p))).trans ?_
  rw [prod_mul_distrib,prod_const,← Real.exp_sum, sum_neg_distrib, ← sum_div, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.exp_log (pow_pos xp 6), ← Real.exp_neg, Real.log_pow,Real.exp_le_exp]
  norm_num
  linarith

private noncomputable def facD (s : Finset ℕ) := ∏ p ∈ s, p

private noncomputable def facClass (X q : ℕ) (r : ZMod q) : Finset (Finset ℕ) :=
  (Nat.primesLE X).powerset.filter fun s => (facD s : ZMod q) = r

private lemma fac_orth {q X : ℕ} [Fact q.Prime] {r : ZMod q} (hr : r ≠ 0) :
    ∑ χ : DirichletCharacter ℂ q, χ r⁻¹ * ∏ p ∈ Nat.primesLE X, (1+χ p) =
    ((facClass X q r).card:ℂ) * (q.totient:ℂ) := by
  simp only [prod_one_add,mul_sum,← map_prod,← map_mul]
  rw [sum_comm]
  simp_rw [DirichletCharacter.sum_characters_eq,inv_mul_eq_one₀ hr]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  simp only [facClass,facD,Nat.cast_prod,eq_comm (a := r)]

private lemma fac_count {q X : ℕ} [Fact q.Prime] (hX : 4 ≤ X) (hx : X < q)
    (hq : (q:ℝ) ≤ (X:ℝ) ^ (17/10:ℝ))
    (budget : 100 * (Real.log 72 + 1000 * facCost) ≤ Real.log X)
    {r : ZMod q} (hr : r ≠ 0) :
    ((facClass X q r).card:ℝ) ≤
      (1 + 3/(X:ℝ)) * (q:ℝ)⁻¹ * 2^(Nat.primesLE X).card := by
  classical
  let K : ℝ := 2^(Nat.primesLE X).card
  let w (χ : DirichletCharacter ℂ q) := χ r⁻¹ * ∏ p ∈ Nat.primesLE X, (1+χ p)
  have t : (q.totient:ℝ) = (q:ℝ)-1 := by
    rw [Nat.totient_prime (Fact.out : q.Prime),Nat.cast_sub (by omega),Nat.cast_one]
  have dc : ‖w 1‖ ≤ K := by
    dsimp [w,K]
    rw [norm_mul,norm_prod]
    refine (mul_le_of_le_one_left (by positivity) (DirichletCharacter.norm_le_one _ _)).trans ?_
    rw [← prod_const]
    exact prod_le_prod (by intros; positivity) (fun p hp => (norm_add_le _ _).trans (by
      rw [norm_one]; linarith [DirichletCharacter.norm_le_one (1 : DirichletCharacter ℂ q) (p:ZMod q)]))
  have exc : (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1, ‖w χ‖) ≤
      (q:ℝ) * (K / (X:ℝ)^6) := by
    refine (sum_le_sum (g := fun _ => K / (X:ℝ)^6) (fun χ h => ?_)).trans ?_
    · unfold w
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
        (fac_decay χ (mem_erase.mp h).1 hX hx hq budget)
    · rw [sum_const,nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (by unfold K; positivity)
      refine (card_le_card (erase_subset _ _)).trans ?_
      rw [card_univ,← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
      exact Nat.totient_le q
  have all : ((facClass X q r).card:ℝ) * (q.totient:ℝ) ≤ K + q * (K / (X:ℝ)^6) := by
    have b := norm_sum_le (univ : Finset (DirichletCharacter ℂ q)) w
    rw [show (∑ χ, w χ) = _ from fac_orth (X := X) hr, norm_mul, Complex.norm_natCast,
      Complex.norm_natCast,← add_sum_erase _ _ (mem_univ 1)] at b
    exact b.trans (add_le_add dc exc)
  have x : (4:ℝ) ≤ X := by exact_mod_cast hX
  have xq : (X:ℝ) < q := by exact_mod_cast hx
  have qp : 0 < (q:ℝ) := by linarith
  have xp : 0 < (X:ℝ) := by linarith
  have kp : 0 < K := by unfold K; positivity
  have cost : (q:ℝ) ≤ (X:ℝ)^5 := hq.trans (by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  have fee : q * (K / (X:ℝ)^6) ≤ K / X := by
    refine (mul_le_mul_of_nonneg_right cost (by positivity : 0 ≤ K/(X:ℝ)^6)).trans_eq ?_
    field_simp
  rw [t] at all
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < q-1 by linarith)
  refine (all.trans (add_le_add le_rfl fee)).trans ?_
  change _ ≤ (1+3/(X:ℝ)) * (q:ℝ)⁻¹ * K * (q-1)
  rw [mul_assoc _ K _, mul_comm K _,← mul_assoc]
  field_simp
  nlinarith
-- Credit: @carterleffen
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8ed4f9adb96231169ceac18897ef67211b5f1341/proofs/Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1.R1.H1.lean#L12-L458 (via LTS Wiki)
namespace Erdos687H2.Mertens
open Finset Real

private lemma log_factorial_eq_sum (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE N, ((N.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1, hp.1⟩
  · intro p _
    simp

private lemma div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rcases lt_or_ge N p with h | h
  · simp [Nat.div_eq_of_lt h]
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
    simp only [mem_Ico, le_refl, true_and]
    have := Nat.log_pos hp.one_lt h
    omega
  have := Finset.single_le_sum (f := fun i => N / p ^ i) (fun i _ => Nat.zero_le _) h1
  simpa using this

private lemma real_div_sub_one_le_nat_div (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

private lemma log_factorial_le (N : ℕ) : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
  exact_mod_cast Nat.factorial_le_pow N

private lemma log_factorial_ge (N : ℕ) : N * Real.log N - N ≤ Real.log (N.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h := Real.pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hNp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div hNp.ne' hf.ne', Real.log_pow] at h2
  linarith

private lemma summable_log_div_mul_sub_one :
    Summable (fun n : ℕ => Real.log n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have hs : Summable (fun n : ℕ => 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 4
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      apply div_nonneg (Real.log_nonneg (by linarith))
      nlinarith
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      have hn : (0 : ℝ) < n := by linarith
      have hlog : Real.log n ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) :=
        Real.log_le_rpow_div hn.le (by norm_num)
      have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = n * n := by
        rw [← Real.rpow_add hn]; norm_num; ring
      have hpos : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hn _
      have hden : (n : ℝ) * n / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      have hden0 : 0 < (n : ℝ) * n / 2 := by positivity
      calc Real.log n / ((n : ℝ) * ((n : ℝ) - 1))
          ≤ Real.log n / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) hden0 hden
        _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_right hlog hden0.le
        _ = 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [← hsq]; field_simp; ring

private lemma sum_log_div_le_nat (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ Real.log N + Real.log 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.primesLE_zero, Finset.sum_empty, Nat.cast_zero, Real.log_zero, zero_add]
    exact Real.log_nonneg (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) ≤ Real.log (N.factorial : ℝ) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := real_div_sub_one_le_nat_div N p hpp.pos
      _ ≤ _ := by exact_mod_cast div_le_factorization_factorial hpp N
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ Nat.primesLE N, Real.log p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hf := log_factorial_le N
  rw [hsplit] at key
  have : (N : ℝ) * ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ N * (Real.log N + Real.log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

private noncomputable def primePowerConst : ℝ := ∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1))

private lemma sum_log_div_mul_sub_one_le (s : Finset ℕ) :
    ∑ p ∈ s, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ primePowerConst := by
  apply summable_log_div_mul_sub_one.sum_le_tsum s
  intro n _
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    apply div_nonneg (Real.log_nonneg (by linarith))
    nlinarith

private lemma sum_log_div_ge_nat (N : ℕ) :
    Real.log N - 1 - primePowerConst ≤ ∑ p ∈ Nat.primesLE N, Real.log p / p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have := sum_log_div_mul_sub_one_le ∅
    simp at this ⊢
    linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : Real.log (N.factorial : ℝ) ≤
      ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hl
    have h1 : ((N.factorial.factorization p : ℕ) : ℝ) ≤ ((N / (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorization_factorial_le_div_pred hpp N
    have h2 : ((N / (p - 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
    have h3 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hpp.one_lt.le]; simp
    rw [h3] at h2
    have h4 : (N : ℝ) / ((p : ℝ) - 1) = (N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    linarith
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) =
      N * (∑ p ∈ Nat.primesLE N, Real.log p / p +
        ∑ p ∈ Nat.primesLE N, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hsplit] at key
  have hK := sum_log_div_mul_sub_one_le (Nat.primesLE N)
  have hf := log_factorial_ge N
  have : (N : ℝ) * (Real.log N - 1 - primePowerConst) ≤ N * ∑ p ∈ Nat.primesLE N, Real.log p / p := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

private lemma primePowerConst_nonneg : 0 ≤ primePowerConst := by
  have := sum_log_div_mul_sub_one_le ∅
  simpa using this

private noncomputable def CM : ℝ := Real.log 4 + 1 + primePowerConst

private lemma CM_pos : 0 < CM := by
  have h1 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h2 := primePowerConst_nonneg
  unfold CM
  linarith

private lemma abs_sum_log_div_sub_log_le_nat (N : ℕ) :
    |∑ p ∈ Nat.primesLE N, Real.log p / p - Real.log N| ≤ CM := by
  have h1 := sum_log_div_le_nat N
  have h2 := sum_log_div_ge_nat N
  have h3 := primePowerConst_nonneg
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]; unfold CM; constructor <;> linarith

private lemma sum_Ioc_sub_prev (g : ℕ → ℝ) {A B : ℕ} (hAB : A ≤ B) :
    ∑ n ∈ Finset.Ioc A B, (g n - g (n - 1)) = g B - g A := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIoc : Finset.Ioc A (k + 1) = insert (k + 1) (Finset.Ioc A k) := by
      ext x; simp only [mem_Ioc, mem_insert]; omega
    rw [hIoc, Finset.sum_insert (by simp), ih]
    simp only [Nat.add_sub_cancel]
    ring

private lemma abel_error_sum_le {E f : ℕ → ℝ} {C : ℝ} {A B : ℕ} (hAB : A ≤ B)
    (hE : ∀ n, A ≤ n → n ≤ B → |E n| ≤ C)
    (hf_nn : ∀ n, A ≤ n → n ≤ B → 0 ≤ f n)
    (hf_anti : ∀ n, A ≤ n → n < B → f (n + 1) ≤ f n) :
    ∑ n ∈ Finset.Ioc A B, (E n - E (n - 1)) * f n ≤ 2 * C * f A := by
  have htel : ∀ m, A ≤ m →
      ∑ n ∈ Finset.Ioc A m, (E n - E (n - 1)) * f n =
        E m * f m - E A * f A + ∑ n ∈ Finset.Ico A m, E n * (f n - f (n + 1)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ j hj ihj =>
      have hIoc : Finset.Ioc A (j + 1) = insert (j + 1) (Finset.Ioc A j) := by
        ext x; simp only [mem_Ioc, mem_insert]; omega
      have hIco : Finset.Ico A (j + 1) = insert j (Finset.Ico A j) := by
        ext x; simp only [mem_Ico, mem_insert]; omega
      rw [hIoc, Finset.sum_insert (by simp), hIco, Finset.sum_insert (by simp), ihj]
      simp only [Nat.add_sub_cancel]
      ring
  rw [htel B hAB]
  have hsum_le : ∑ n ∈ Finset.Ico A B, E n * (f n - f (n + 1)) ≤
      ∑ n ∈ Finset.Ico A B, C * (f n - f (n + 1)) := by
    apply Finset.sum_le_sum
    intro n hn
    have hn' := mem_Ico.mp hn
    have hdiff : 0 ≤ f n - f (n + 1) := sub_nonneg.mpr (hf_anti n hn'.1 hn'.2)
    have hEn : E n ≤ C := (abs_le.mp (hE n hn'.1 hn'.2.le)).2
    exact mul_le_mul_of_nonneg_right hEn hdiff
  have htelesc : ∑ n ∈ Finset.Ico A B, C * (f n - f (n + 1)) = C * (f A - f B) := by
    rw [← Finset.mul_sum]
    congr 1
    have hsub : ∀ m, A ≤ m → ∑ n ∈ Finset.Ico A m, (f n - f (n + 1)) = f A - f m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ j hj ihj =>
        have hIco : Finset.Ico A (j + 1) = insert j (Finset.Ico A j) := by
          ext x; simp only [mem_Ico, mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp), ihj]
        ring
    exact hsub B hAB
  have h1 : E B * f B ≤ C * f B :=
    mul_le_mul_of_nonneg_right (abs_le.mp (hE B hAB le_rfl)).2 (hf_nn B hAB le_rfl)
  have h2 : -E A * f A ≤ C * f A := by
    have := (abs_le.mp (hE A le_rfl hAB)).1
    have := hf_nn A le_rfl hAB
    nlinarith
  linarith

private lemma sum_primes_Ioc_weighted_eq {f : ℕ → ℝ} {A B : ℕ} :
    ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (Real.log p / p) * f p =
      ∑ n ∈ Finset.Ioc A B,
        ((∑ p ∈ Nat.primesLE n, Real.log p / p) -
         (∑ p ∈ Nat.primesLE (n - 1), Real.log p / p)) * f n := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  have hn1 : 1 ≤ n := by have := (mem_Ioc.mp hn).1; omega
  have hstep : Nat.primesLE n =
      if n.Prime then insert n (Nat.primesLE (n - 1)) else Nat.primesLE (n - 1) := by
    ext p
    split_ifs with hp
    · simp only [Nat.mem_primesLE, mem_insert]
      constructor
      · rintro ⟨hpn, hpp⟩
        rcases eq_or_lt_of_le hpn with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨by omega, hpp⟩
      · rintro (rfl | ⟨hpn, hpp⟩)
        · exact ⟨le_rfl, hp⟩
        · exact ⟨by omega, hpp⟩
    · simp only [Nat.mem_primesLE]
      constructor
      · rintro ⟨hpn, hpp⟩
        refine ⟨?_, hpp⟩
        rcases eq_or_lt_of_le hpn with rfl | hlt
        · exact absurd hpp hp
        · omega
      · rintro ⟨hpn, hpp⟩
        exact ⟨by omega, hpp⟩
  rw [hstep]
  split_ifs with hp
  · have hnot : n ∉ Nat.primesLE (n - 1) := by
      rw [Nat.mem_primesLE]; omega
    rw [Finset.sum_insert hnot, add_sub_cancel_right]
  · simp

private lemma sum_inv_p_Ioc_le {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (p : ℝ)⁻¹ ≤
      Real.log (Real.log B / Real.log A) + 2 * CM / Real.log A := by
  let f : ℕ → ℝ := fun n => 1 / Real.log n
  let E : ℕ → ℝ := fun n => (∑ p ∈ Nat.primesLE n, Real.log p / p) - Real.log n
  have hrewrite : ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (p : ℝ)⁻¹ =
      ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (Real.log p / p) * f p := by
    apply Finset.sum_congr rfl
    intro p hp
    have hpp := (mem_filter.mp hp).2
    have hlp : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast hpp.one_lt)).ne'
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpp.pos.ne'
    dsimp [f]
    field_simp
  rw [hrewrite, sum_primes_Ioc_weighted_eq]
  have hsplit : ∑ n ∈ Finset.Ioc A B,
      ((∑ p ∈ Nat.primesLE n, Real.log p / p) -
        (∑ p ∈ Nat.primesLE (n - 1), Real.log p / p)) * f n =
      (∑ n ∈ Finset.Ioc A B, (Real.log n - Real.log (n - 1 : ℕ)) * f n) +
      (∑ n ∈ Finset.Ioc A B, (E n - E (n - 1)) * f n) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    dsimp [E]
    ring
  rw [hsplit]
  have hmain : ∑ n ∈ Finset.Ioc A B, (Real.log n - Real.log (n - 1 : ℕ)) * f n ≤
      Real.log (Real.log B / Real.log A) := by
    have hle : ∑ n ∈ Finset.Ioc A B, (Real.log n - Real.log (n - 1 : ℕ)) * f n ≤
        ∑ n ∈ Finset.Ioc A B, (Real.log (Real.log n) - Real.log (Real.log (n - 1 : ℕ))) := by
      apply Finset.sum_le_sum
      intro n hn
      have hnA : A < n := (mem_Ioc.mp hn).1
      have hnm1 : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n - 1 by omega)
      have hl1 : 0 < Real.log (n - 1 : ℕ) := Real.log_pos (by linarith)
      have hl2 : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      have hrat_pos : 0 < Real.log n / Real.log (n - 1 : ℕ) := div_pos hl2 hl1
      have h1 : 1 - (Real.log n / Real.log (n - 1 : ℕ))⁻¹ ≤
          Real.log (Real.log n / Real.log (n - 1 : ℕ)) := by
        have h := Real.add_one_le_exp (-Real.log (Real.log n / Real.log (n - 1 : ℕ)))
        rw [Real.exp_neg, Real.exp_log hrat_pos] at h
        linarith
      rw [Real.log_div hl2.ne' hl1.ne'] at h1
      dsimp [f]
      have heq : (Real.log n - Real.log (n - 1 : ℕ)) * (1 / Real.log n) =
          1 - (Real.log n / Real.log (n - 1 : ℕ))⁻¹ := by
        field_simp
      rwa [heq]
    have htel := sum_Ioc_sub_prev (fun n => Real.log (Real.log (n : ℝ))) hAB
    have hlA : 0 < Real.log A := Real.log_pos (by exact_mod_cast (show 1 < A by omega))
    have hlB : 0 < Real.log B := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
    rw [Real.log_div hlB.ne' hlA.ne']
    exact hle.trans_eq htel
  have herr : ∑ n ∈ Finset.Ioc A B, (E n - E (n - 1)) * f n ≤ 2 * CM / Real.log A := by
    have h1 := abel_error_sum_le (E := E) (f := f) (C := CM) hAB
      (fun n _ _ => abs_sum_log_div_sub_log_le_nat n)
      (fun n hn _ => by
        dsimp [f]
        have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
        positivity)
      (fun n hn _ => by
        dsimp [f]
        have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (hA.trans hn)
        have hl1 : 0 < Real.log n := Real.log_pos (by linarith)
        have hle : Real.log n ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
          Real.log_le_log (by linarith) (by exact_mod_cast Nat.le_succ n)
        exact div_le_div_of_nonneg_left zero_le_one hl1 hle)
    have heq : 2 * CM * f A = 2 * CM / Real.log A := by dsimp [f]; ring
    linarith
  linarith
end Erdos687H2.Mertens

private noncomputable def facPair (X : ℕ) (s : Finset ℕ) :=
  facD s + facD (Nat.primesLE X \ s)

private lemma fac_pos {X : ℕ} {s : Finset ℕ} (hs : s ⊆ Nat.primesLE X) : 0 < facD s :=
  prod_pos fun _ hp => (Nat.mem_primesLE.mp (hs hp)).2.pos

private lemma fac_avoid {X q : ℕ} {s : Finset ℕ} (hs : s ⊆ Nat.primesLE X)
    (hp : q.Prime) (hq : q ∉ s) : ¬q ∣ facD s := by
  apply hp.coprime_iff_not_dvd.mp
  refine Nat.coprime_prod_right_iff.mpr fun p h => hp.coprime_iff_not_dvd.mpr fun e => ?_
  exact hq (((Nat.mem_primesLE.mp (hs h)).2.dvd_iff_eq hp.ne_one).mp e ▸ h)

private lemma fac_rough {X q : ℕ} {s : Finset ℕ} (hs : s ⊆ Nat.primesLE X)
    (hp : q.Prime) (hd : q ∣ facPair X s) : X < q := by
  by_contra! hx
  have h := Nat.mem_primesLE.mpr ⟨hx,hp⟩
  by_cases e : q ∈ s
  · have dv : q ∣ facD s := dvd_prod_of_mem (fun i => i) e
    exact fac_avoid (sdiff_subset (s := Nat.primesLE X) (t := s)) hp
      (fun he => (mem_sdiff.mp he).2 e) ((Nat.dvd_add_iff_right dv).mpr hd)
  · have dv : q ∣ facD (Nat.primesLE X \ s) := dvd_prod_of_mem (fun i => i) (mem_sdiff.mpr ⟨h,e⟩)
    exact fac_avoid hs hp e ((Nat.dvd_add_iff_left dv).mpr hd)

private lemma fac_quad {X q : ℕ} {s : Finset ℕ} (hs : s ⊆ Nat.primesLE X)
    (hd : q ∣ facPair X s) : (facD s : ZMod q)^2 = -(primorial X : ZMod q) := by
  have f : facD (Nat.primesLE X \ s) * facD s = primorial X := by
    rw [primorial_eq_prod_primesLE]; exact prod_sdiff hs
  have a := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [facPair,Nat.cast_add] at a
  rw [← f,Nat.cast_mul]
  linear_combination (facD s : ZMod q) * a

private noncomputable def facBad (X q : ℕ) :=
  (Nat.primesLE X).powerset.filter fun s => q ∣ facPair X s

private lemma fac_bad_bound {q X : ℕ} (hp : q.Prime) (hX : 4 ≤ X) (hx : X < q)
    (hq : (q:ℝ) ≤ (X:ℝ) ^ (17/10:ℝ))
    (budget : 100 * (Real.log 72 + 1000 * facCost) ≤ Real.log X) :
    ((facBad X q).card:ℝ) ≤ 2 * (1 + 3/(X:ℝ)) * 2^(Nat.primesLE X).card * (q:ℝ)⁻¹ := by
  have : Fact q.Prime := ⟨hp⟩
  rcases (facBad X q).eq_empty_or_nonempty with e|⟨s,hs⟩
  · rw [e,card_empty,Nat.cast_zero]; positivity
  obtain ⟨hs,hd⟩ := mem_filter.mp hs
  have sub := mem_powerset.mp hs
  let r : ZMod q := facD s
  have hr : r ≠ 0 := fun h => fac_avoid sub hp
    (fun h' => hx.not_ge (Nat.mem_primesLE.mp (sub h')).1) ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have contain : facBad X q ⊆ facClass X q r ∪ facClass X q (-r) := by
    intro t ht
    obtain ⟨ht,hd'⟩ := mem_filter.mp ht
    have eq : (facD t:ZMod q)^2 = r^2 :=
      (fac_quad (mem_powerset.mp ht) hd').trans (fac_quad sub hd).symm
    rw [mem_union,facClass,facClass,mem_filter,mem_filter]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp eq).imp (fun e => ⟨ht,e⟩) (fun e => ⟨ht,e⟩)
  have c : ((facBad X q).card:ℝ) ≤ (facClass X q r).card + ((facClass X q (-r)).card:ℝ) := by
    exact_mod_cast (card_le_card contain).trans (card_union_le _ _)
  exact (c.trans (add_le_add (fac_count hX hx hq budget hr)
    (fac_count hX hx hq budget (neg_ne_zero.mpr hr)))).trans_eq (by ring)

private noncomputable def facLive (X Y : ℕ) :=
  (Nat.primesLE X).powerset \ (((Ioc X Y).filter Nat.Prime).biUnion (facBad X))

open Erdos687H2.Mertens in
private lemma fac_sift {X Y : ℕ} (hX : 4 ≤ X) (hXY : X ≤ Y)
    (hY : (Y:ℝ) ≤ (X:ℝ) ^ (17/10:ℝ))
    (budget : 100 * (Real.log 72 + 1000 * facCost) ≤ Real.log X) :
    (1 - 2 * (1 + 3/(X:ℝ)) * (Real.log (Real.log Y / Real.log X) + 2 * CM / Real.log X)) *
      2^(Nat.primesLE X).card ≤ (facLive X Y).card := by
  let P := (Ioc X Y).filter Nat.Prime
  let K : ℝ := 2 * (1+3/(X:ℝ))*2^(Nat.primesLE X).card
  have b : ((P.biUnion (facBad X)).card:ℝ) ≤ K *
      (Real.log (Real.log Y / Real.log X) + 2 * CM / Real.log X) := by
    calc
      _ ≤ ∑ q ∈ P, ((facBad X q).card:ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ q ∈ P, K * (q:ℝ)⁻¹ := by
        refine sum_le_sum fun q h => ?_
        obtain ⟨h,hp⟩ := mem_filter.mp h
        obtain ⟨l,u⟩ := mem_Ioc.mp h
        exact fac_bad_bound hp hX l ((Nat.cast_le.mpr u).trans hY) budget
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_inv_p_Ioc_le (by omega) hXY) (by unfold K; positivity)
  have c : (2:ℝ)^(Nat.primesLE X).card ≤
      (facLive X Y).card + ((P.biUnion (facBad X)).card:ℝ) := by
    have a := le_card_sdiff (P.biUnion (facBad X)) (Nat.primesLE X).powerset
    rw [card_powerset,Nat.sub_le_iff_le_add] at a
    exact_mod_cast a
  unfold K at b
  linarith

private def facGood (X D m : ℕ) : Prop :=
  ∀ χ : DirichletCharacter ℂ m, χ ≠ 1 →
    8 * (D:ℝ) * Real.log X ≤ ∑ p ∈ Nat.primesLE X, ‖1 - χ p‖^2

private lemma fac_small_wave {X D m : ℕ} [NeZero m] (hx : 0 < X)
    (g : facGood X D m) (χ : DirichletCharacter ℂ m) (hc : χ ≠ 1) :
    ‖∏ p ∈ Nat.primesLE X, (1 + χ p)‖ ≤ 2^(Nat.primesLE X).card / (X:ℝ)^D := by
  have e := g χ hc
  have xp : 0 < (X:ℝ) := by exact_mod_cast hx
  rw [norm_prod]
  refine (prod_le_prod (by intros; positivity) (fun (p : ℕ) (_ : p ∈ Nat.primesLE X) =>
    fac_cos (χ p) (χ.norm_le_one p))).trans ?_
  rw [prod_mul_distrib,prod_const,← Real.exp_sum,sum_neg_distrib,← sum_div,div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.exp_log (pow_pos xp D),← Real.exp_neg,Real.log_pow,Real.exp_le_exp]
  linarith

private lemma fac_unit_sum {X m : ℕ} [NeZero m] (r : (ZMod m)ˣ) :
    ∑ χ : DirichletCharacter ℂ m, χ (↑r⁻¹) * ∏ p ∈ Nat.primesLE X, (1 + χ p) =
      ((facClass X m ↑r).card:ℂ) * (m.totient:ℂ) := by
  simp only [prod_one_add,mul_sum,← map_prod,← map_mul]
  rw [sum_comm]
  simp_rw [DirichletCharacter.sum_characters_eq,Units.inv_mul_eq_one]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  simp only [facClass,facD,Nat.cast_prod,eq_comm (a := (r:ZMod m))]

private lemma fac_distribute {X D m : ℕ} [NeZero m] (hx : 0 < X) (g : facGood X D m)
    (hu : ∀ p ∈ Nat.primesLE X, IsUnit (p:ZMod m))
    (r : ZMod m) (hr : IsUnit r) :
    |((facClass X m r).card:ℝ) - 2^(Nat.primesLE X).card / (m.totient:ℝ)| ≤
      2^(Nat.primesLE X).card / (X:ℝ)^D := by
  classical
  obtain ⟨u,rfl⟩ := hr
  let w (χ : DirichletCharacter ℂ m) := χ (↑u⁻¹) * ∏ p ∈ Nat.primesLE X, (1 + χ p)
  have main : w 1 = (2:ℂ)^(Nat.primesLE X).card := by
    dsimp [w]
    rw [MulChar.one_apply (Units.isUnit _),one_mul,← prod_const]
    exact prod_congr rfl fun p h => by rw [MulChar.one_apply (hu p h), one_add_one_eq_two]
  have total := fac_unit_sum (X := X) u
  change ∑ χ, w χ = _ at total
  rw [← add_sum_erase _ _ (mem_univ 1),main,add_comm] at total
  have t := norm_sum_le ((univ : Finset (DirichletCharacter ℂ m)).erase 1) w
  rw [eq_sub_of_add_eq total] at t
  let A : ℝ := 2^(Nat.primesLE X).card
  have exc : ‖((facClass X m ↑u).card:ℂ) * (m.totient:ℂ) - 2^(Nat.primesLE X).card‖ ≤
      (m.totient:ℝ) * (A / (X:ℝ)^D) := by
    refine t.trans ((sum_le_sum (g := fun _ => A / (X:ℝ)^D) fun χ h => ?_).trans ?_)
    · unfold w
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
        (fac_small_wave hx g χ (mem_erase.mp h).1)
    · rw [sum_const,nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (by unfold A; positivity)
      refine (card_le_card (erase_subset _ _)).trans_eq ?_
      rw [card_univ,← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hreal : |((facClass X m ↑u).card:ℝ) * m.totient - A| ≤ (m.totient:ℝ) * (A / (X:ℝ)^D) := by
    rw [← Real.norm_eq_abs,← Complex.norm_real]
    simpa only [A,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_natCast,
      Complex.ofReal_pow,Complex.ofReal_ofNat] using exc
  have mp : 0 < (m.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos m)
  apply le_of_mul_le_mul_right _ mp
  rw [← abs_of_pos mp,← abs_mul,abs_of_pos mp,sub_mul,div_mul_cancel₀ _ mp.ne',mul_comm (_ / _)]
  exact hreal

private lemma fac_fibers {X D m : ℕ} [NeZero m] (hx : 0 < X) (g : facGood X D m)
    (hu : ∀ p ∈ Nat.primesLE X, IsUnit (p:ZMod m))
    (R : Finset (ZMod m)) (hr : ∀ r ∈ R, IsUnit r) :
    |((((Nat.primesLE X).powerset.filter fun s => (facD s : ZMod m) ∈ R).card):ℝ) -
      2^(Nat.primesLE X).card * (R.card / (m.totient:ℝ))| ≤
      (m:ℝ) * (2^(Nat.primesLE X).card / (X:ℝ)^D) := by
  rw [← sum_card_fiberwise_eq_card_filter _ _ (fun s => (facD s : ZMod m)),Nat.cast_sum]
  have e : 2^(Nat.primesLE X).card * (R.card / (m.totient:ℝ)) =
      ∑ _ ∈ R, (2:ℝ)^(Nat.primesLE X).card / m.totient := by rw [sum_const,nsmul_eq_mul]; ring
  rw [e,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun r h => fac_distribute hx g hu r (hr r h)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by simpa [ZMod.card] using card_le_univ R)) (by positivity)

-- Toggle a prime and keep one bit telling whether it was removed. The product of the
-- resulting subset determines the residue of the prime, hence the prime itself.
private lemma fac_toggle {q X : ℕ} [Fact q.Prime] (hx : X < q)
    (r : ZMod q) (hr : r ≠ 0) :
    (facClass X q r).card * (Nat.primesLE X).card ≤ 2 * 2^(Nat.primesLE X).card := by
  let P := Nat.primesLE X
  let toggle : Finset ℕ × ℕ → Bool × Finset ℕ := fun (s,p) =>
    if p ∈ s then (true,s.erase p) else (false,insert p s)
  have unique {p t : ℕ} (hp : p ∈ P) (ht : t ∈ P) (e : (p : ZMod q) = t) : p = t :=
    ((ZMod.natCast_eq_natCast_iff p t q).mp e).eq_of_lt_of_lt
      ((Nat.mem_primesLE.mp hp).1.trans_lt hx) ((Nat.mem_primesLE.mp ht).1.trans_lt hx)
  suffices ((facClass X q r) ×ˢ P).card ≤ ((univ : Finset Bool) ×ˢ P.powerset).card by
    simpa [P, card_product] using this
  apply card_le_card_of_injOn toggle
  · rintro ⟨s,p⟩ h
    obtain ⟨hs,hp⟩ := mem_product.mp h
    have sub := mem_powerset.mp (mem_filter.mp hs).1
    refine mem_product.mpr ⟨mem_univ _,mem_powerset.mpr ?_⟩
    simp only [toggle]
    split
    · exact (erase_subset _ _).trans sub
    · exact insert_subset hp sub
  · rintro ⟨s,p⟩ h ⟨u,t⟩ k e
    obtain ⟨hs,hp⟩ := mem_product.mp h
    obtain ⟨hu,ht⟩ := mem_product.mp k
    have rs : (facD s : ZMod q) = r := (mem_filter.mp hs).2
    have ru : (facD u : ZMod q) = r := (mem_filter.mp hu).2
    by_cases a : p ∈ s <;> by_cases b : t ∈ u <;> simp [toggle,a,b] at e
    · have f : (p:ZMod q) * (facD (s.erase p) : ZMod q) = r := by
        rw [← Nat.cast_mul,show p * facD (s.erase p) = facD s from mul_prod_erase s (fun i => i) a,rs]
      have g : (t:ZMod q) * (facD (s.erase p) : ZMod q) = r := by
        rw [e,← Nat.cast_mul,show t * facD (u.erase t) = facD u from mul_prod_erase u (fun i => i) b,ru]
      have ep : p = t := unique hp ht (mul_right_cancel₀ (right_ne_zero_of_mul (f.trans_ne hr)) (f.trans g.symm))
      subst t
      have su := congrArg (insert p) e
      rw [insert_erase a,insert_erase b] at su
      rw [su]
    · have g : (p:ZMod q) * r = t * r := by
        calc
          _ = (facD (insert p s) : ZMod q) := by rw [facD,prod_insert a,Nat.cast_mul]; exact congrArg ((p:ZMod q) * ·) rs.symm
          _ = (facD (insert t u) : ZMod q) := by rw [e]
          _ = t * r := by rw [facD,prod_insert b,Nat.cast_mul]; exact congrArg ((t:ZMod q) * ·) ru
      have ep : p = t := unique hp ht (mul_right_cancel₀ hr g)
      subst t
      have su := congrArg (fun v : Finset ℕ => v.erase p) e
      simp only [erase_insert a,erase_insert b] at su
      rw [su]

private lemma fac_toggle_loss {q X : ℕ} (hp : q.Prime) (hx : X < q) :
    (facBad X q).card * (Nat.primesLE X).card ≤ 4 * 2^(Nat.primesLE X).card := by
  have : Fact q.Prime := ⟨hp⟩
  rcases (facBad X q).eq_empty_or_nonempty with e|⟨s,hs⟩
  · simp [e]
  obtain ⟨hs,hd⟩ := mem_filter.mp hs
  have sub := mem_powerset.mp hs
  let r : ZMod q := facD s
  have hr : r ≠ 0 := fun h => fac_avoid sub hp
    (fun h' => hx.not_ge (Nat.mem_primesLE.mp (sub h')).1) ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have contain : facBad X q ⊆ facClass X q r ∪ facClass X q (-r) := by
    intro t ht
    obtain ⟨ht,hd'⟩ := mem_filter.mp ht
    have eq : (facD t:ZMod q)^2 = r^2 :=
      (fac_quad (mem_powerset.mp ht) hd').trans (fac_quad sub hd).symm
    rw [mem_union,facClass,facClass,mem_filter,mem_filter]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp eq).imp (fun e => ⟨ht,e⟩) (fun e => ⟨ht,e⟩)
  refine (Nat.mul_le_mul_right _ ((card_le_card contain).trans (card_union_le _ _))).trans ?_
  rw [add_mul]
  exact (Nat.add_le_add (fac_toggle hx r hr) (fac_toggle hx _ (neg_ne_zero.mpr hr))).trans_eq (by ring)

private lemma fac_amp_primes (A : ℝ) (hA : 0 < A) :
    ∀ᶠ X : ℕ in atTop, X ≤ 2 * (Nat.primesLE X).card * (Nat.log 2 X + 1) ∧
      A * Real.log X ≤ ((Nat.primesLE X).card : ℝ) := by
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsmall := (isLittleO_log_rpow_rpow_atTop 2 (show (0 : ℝ) < 1 from zero_lt_one)).bound
    (show 0 < Real.log 2 / (2 * A) by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hsmall, eventually_ge_atTop 2,
    Nat.tendsto_primeCounting.eventually_ge_atTop 2] with X hs hX hn
  rw [Nat.primesLE_card_eq_primeCounting]
  have hx : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hn' : (2 : ℝ) ≤ X.primeCounting := by exact_mod_cast hn
  have hlog : 0 < Real.log X := Real.log_pos (by linarith)
  have hplus : Real.log ((X : ℝ) + 1) ≤ 2 * Real.log X := by
    have h := Real.log_le_log (by positivity) (show (X : ℝ) + 1 ≤ (X : ℝ) ^ 2 by nlinarith)
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have hmain : (X : ℝ) * Real.log 2 ≤ 2 * X.primeCounting * Real.log X := by
    have h := (Chebyshev.psi_ge X).trans (Chebyshev.psi_le_primeCounting_mul_log X)
    linarith only [h, hplus, mul_le_mul_of_nonneg_right hn' hlog.le]
  constructor
  · have hu : (X : ℝ) ≤ 2 ^ (Nat.log 2 X + 1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (show 1 < 2 by decide) X).le
    have hl := Real.log_le_log (show (0 : ℝ) < X by linarith) hu
    rw [Real.log_pow] at hl
    have hu' : (X : ℝ) ≤ 2 * X.primeCounting * ((Nat.log 2 X + 1 : ℕ) : ℝ) := by
      apply le_of_mul_le_mul_right _ htwo
      rw [mul_assoc (2 * (X.primeCounting : ℝ))]
      exact hmain.trans (mul_le_mul_of_nonneg_left hl (by positivity))
    exact_mod_cast hu'
  · have hs' : Real.log X ^ 2 ≤ Real.log 2 / (2 * A) * X := by
      simpa only [Real.rpow_two, Real.rpow_one, Real.norm_of_nonneg (sq_nonneg _),
        Real.norm_natCast] using hs
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hs'
    apply le_of_mul_le_mul_right _ hlog
    linarith only [hs', hmain]

private lemma fac_amp_size {h n X L : ℕ} (hh : 0 < h) (hn : 2 * h ≤ n)
    (hL : 4 * h.factorial ≤ L) (hX : X ≤ 2 * n * L) :
    X ^ h ≤ n.choose h * L ^ (2 * h) := by
  have hx : X ≤ (n + 1 - h) * (4 * L) := by
    have ht : 2 * n ≤ (n + 1 - h) * 4 := by omega
    exact hX.trans ((Nat.mul_le_mul_right L ht).trans_eq (mul_assoc _ _ _))
  calc
    X ^ h ≤ ((n + 1 - h) * (4 * L)) ^ h := Nat.pow_le_pow_left hx _
    _ ≤ n.descFactorial h * (4 * L) ^ h := by
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.pow_sub_le_descFactorial n h)
    _ = n.choose h * (h.factorial * (4 * L) ^ h) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      ring
    _ ≤ n.choose h * ((4 * h.factorial * L) ^ h) := by
      rw [show 4 * h.factorial * L = h.factorial * (4 * L) by ring, mul_pow h.factorial]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_self_pow hh.ne' _))
    _ ≤ n.choose h * L ^ (2 * h) := by
      rw [pow_mul, sq]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hL) _)

private lemma fac_amp_incidence (P : Finset ℕ) {h : ℕ} (hh : 0 < h) (f : ℕ → ℝ) :
    (∑ T ∈ P.powersetCard h, ∑ p ∈ T, f p) =
      ((P.card - 1).choose (h - 1) : ℝ) * ∑ p ∈ P, f p := by
  calc
    _ = ∑ T ∈ P.powersetCard h, ∑ p ∈ P, if ({p} : Finset ℕ) ⊆ T then f p else 0 := by
      refine sum_congr rfl fun T hT => ?_
      simp only [singleton_subset_iff]
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_powersetCard.mp hT).1]
    _ = _ := by
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun p hp => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, card_filter_powersetCard_subset _ _ _
        (singleton_subset_iff.mpr hp) (by rw [card_singleton]; exact hh), card_singleton]

private lemma fac_amp_mean (P : Finset ℕ) {h : ℕ} (hh : 0 < h) (f : ℕ → ℝ)
    (hf : 4 * (h : ℝ) ^ 2 * (∑ p ∈ P, f p ^ 2) ≤ P.card) :
    2 * (∑ T ∈ P.powersetCard h, ∑ p ∈ T, f p) ≤ (P.powersetCard h).card := by
  have havg : 2 * (h : ℝ) * (∑ p ∈ P, f p) ≤ P.card := by
    have ht : (∑ p ∈ P, 4 * (h : ℝ) * f p) ≤ ∑ p ∈ P, (1 + 4 * (h : ℝ) ^ 2 * f p ^ 2) := by
      refine sum_le_sum fun p _ => ?_
      linarith only [sq_nonneg (2 * (h : ℝ) * f p - 1)]
    rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← mul_sum] at ht
    linarith only [ht, hf]
  have hb : (P.card.choose h : ℝ) * (h : ℝ) =
      (P.card : ℝ) * ((P.card - 1).choose (h - 1) : ℝ) := by
    have hnat := Nat.choose_mul (n := P.card) (k := h) (s := 1) hh
    rw [Nat.choose_one_right, Nat.choose_one_right] at hnat
    exact_mod_cast hnat
  rw [fac_amp_incidence P hh f, card_powersetCard]
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < h by exact_mod_cast hh)
  rw [hb]
  calc
    _ = (2 * (h : ℝ) * (∑ p ∈ P, f p)) * ((P.card - 1).choose (h - 1) : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right havg (by positivity)

private lemma fac_amp_product {q : ℕ} (χ : DirichletCharacter ℂ q) (T : Finset ℕ) :
    ‖1 - χ (∏ p ∈ T, p : ℕ)‖ ≤ ∑ p ∈ T, ‖1 - χ p‖ := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    rw [prod_insert hp, Nat.cast_mul, map_mul, sum_insert hp]
    calc
      _ = ‖(1 - χ p) + χ p * (1 - χ (∏ r ∈ T, r : ℕ))‖ := by congr 1; ring
      _ ≤ ‖1 - χ p‖ + ‖χ p * (1 - χ (∏ r ∈ T, r : ℕ))‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_mul]
        exact add_le_add le_rfl ((mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans ih)

lemma fac_amplifier (h C : ℕ) (hh : 0 < h) (hC : 0 < C) :
    ∀ᶠ X : ℕ in atTop, ∃ S : Finset ℕ, S ⊆ range (X ^ h + 1) ∧
      X ^ h ≤ S.card * (Nat.log 2 X + 1) ^ (2 * h) ∧
      ∀ (q : ℕ), 0 < q → ∀ χ : DirichletCharacter ℂ q,
        (∑ p ∈ Nat.primesLE X, ‖1 - χ p‖ ^ 2) ≤ (C : ℝ) * Real.log X →
        (S.card : ℝ) ≤ 2 * ‖∑ n ∈ S, χ n‖ := by
  filter_upwards [fac_amp_primes (4 * (h : ℝ) ^ 2 * C) (by positivity),
    Nat.tendsto_primeCounting.eventually_ge_atTop (2 * h),
    eventually_ge_atTop (2 ^ (4 * h.factorial))] with X hX hn hL
  let P := Nat.primesLE X
  let B := P.powersetCard h
  let g := fun T : Finset ℕ => ∏ p ∈ T, p
  have hfac : ∀ T ∈ B, (g T).primeFactors = T := by
    intro T hT
    exact Nat.primeFactors_prod fun _ hp => Nat.prime_of_mem_primesLE ((mem_powersetCard.mp hT).1 hp)
  have hinj : Set.InjOn g ↑B := fun T hT U hU e =>
    (hfac T hT).symm.trans ((congrArg Nat.primeFactors e).trans (hfac U hU))
  refine ⟨B.image g, ?_, ?_, ?_⟩
  · intro n hn'
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hn'
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hT
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    calc
      g T ≤ ∏ _p ∈ T, X := prod_le_prod' fun _ hp => Nat.le_of_mem_primesLE (hsub hp)
      _ = X ^ h := by rw [prod_const, hcard]
  · rw [card_image_of_injOn hinj, show B.card = P.card.choose h from card_powersetCard _ _]
    have hp : 2 * h ≤ P.card := by rwa [show P = Nat.primesLE X from rfl,
      Nat.primesLE_card_eq_primeCounting]
    exact fac_amp_size hh hp (Nat.le_succ_of_le (Nat.le_log_of_pow_le (by decide) hL)) hX.1
  · intro q _ χ hχ
    rw [card_image_of_injOn hinj, sum_image hinj]
    have hf := fac_amp_mean P hh (fun p => ‖1 - χ p‖) (by
      apply (mul_le_mul_of_nonneg_left hχ (by positivity : 0 ≤ 4 * (h : ℝ) ^ 2)).trans
      rw [← mul_assoc]
      exact hX.2)
    have hd : (B.card : ℝ) - ‖∑ T ∈ B, χ (g T)‖ ≤ ∑ T ∈ B, ∑ p ∈ T, ‖1 - χ p‖ := by
      calc
        _ = ‖∑ _T ∈ B, (1 : ℂ)‖ - ‖∑ T ∈ B, χ (g T)‖ := by simp
        _ ≤ ‖(∑ _T ∈ B, (1 : ℂ)) - ∑ T ∈ B, χ (g T)‖ := norm_sub_norm_le _ _
        _ ≤ _ := by
          rw [← sum_sub_distrib]
          exact (norm_sum_le _ _).trans (sum_le_sum fun T _ => fac_amp_product χ T)
    change 2 * (∑ T ∈ B, ∑ p ∈ T, ‖1 - χ p‖) ≤ (B.card : ℝ) at hf
    linarith only [hd, hf]

section
open scoped ComplexConjugate

private lemma fac_period_bound (f : ℕ → ℂ) {p : ℕ} (hp : 0 < p)
    (hper : ∀ n, f (p + n) = f n) (hzero : ∑ n ∈ range p, f n = 0)
    (hbound : ∀ n, ‖f n‖ ≤ 1) (N : ℕ) : ‖∑ n ∈ range N, f n‖ ≤ p := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    rcases lt_or_ge N p with hlt | hle
    · calc
        _ ≤ ∑ _n ∈ range N, (1 : ℝ) := norm_sum_le_of_le _ fun n _ => hbound n
        _ = (N : ℝ) := by simp
        _ ≤ p := by exact_mod_cast hlt.le
    · rw [← Nat.add_sub_of_le hle, sum_range_add, hzero, zero_add]
      simp_rw [hper]
      exact ih (N - p) (by omega)

private lemma fac_corr_bound {q r B : ℕ} (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ r) (hq : 1 < q ∧ q ≤ B) (hr : 1 < r ∧ r ≤ B)
    (hqr : Nat.Coprime q r) (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ range N, χ n * conj (ψ n)‖ ≤ (B : ℝ) ^ 2 := by
  have hqp : 0 < q := by omega
  have hrp : 0 < r := by omega
  let : NeZero q := ⟨hqp.ne'⟩
  let : NeZero r := ⟨hrp.ne'⟩
  let e := ZMod.chineseRemainder hqr
  let g : ZMod q × ZMod r → ℂ := fun x => χ x.1 * conj (ψ x.2)
  have hzero : ∑ n ∈ range (q * r), χ n * conj (ψ n) = 0 := by
    calc
      _ = ∑ z : ZMod (q * r), g (e z) := by
        refine sum_bij' (fun n _ => (n : ZMod (q * r))) (fun z _ => z.val)
          (fun _ _ => mem_univ _) (fun z _ => mem_range.mpr z.val_lt)
          (fun _ hn => ZMod.val_natCast_of_lt (mem_range.mp hn))
          (fun z _ => ZMod.natCast_zmod_val z) ?_
        intro n _
        simp only [map_natCast, g, Prod.fst_natCast, Prod.snd_natCast]
      _ = ∑ x, g x := Fintype.sum_equiv e.toEquiv _ _ fun _ => rfl
      _ = (∑ x, χ x) * ∑ y, conj (ψ y) := by rw [Fintype.sum_prod_type, sum_mul_sum]
      _ = 0 := by rw [MulChar.sum_eq_zero_of_ne_one hχ, zero_mul]
  refine (fac_period_bound (fun n : ℕ => χ n * conj (ψ n)) (Nat.mul_pos hqp hrp)
    ?_ hzero ?_ N).trans ?_
  · intro n
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, mul_zero, zero_add]
  · intro n
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_one₀ (χ.norm_le_one _) (norm_nonneg _) (ψ.norm_le_one _)
  · rw [sq]
    exact_mod_cast Nat.mul_le_mul hq.2 hr.2

private lemma fac_cauchy (S : Finset ℕ) (x : ℕ → ℝ) :
    (∑ n ∈ S, x n) ^ 2 ≤ (S.card : ℝ) * ∑ n ∈ S, x n ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) x

private lemma fac_bessel_dual {U : Finset ℕ} {B N : ℕ}
    (χ : ∀ q : ℕ, DirichletCharacter ℂ q)
    (hU : ∀ q ∈ U, 1 < q ∧ q ≤ B) (hpair : (U : Set ℕ).Pairwise Nat.Coprime)
    (hχ : ∀ q ∈ U, χ q ≠ 1) (hN : B ^ 3 ≤ N) (c : ℕ → ℂ) :
    ∑ n ∈ range N, ‖∑ q ∈ U, c q * χ q n‖ ^ 2 ≤
      3 * (N : ℝ) * ∑ q ∈ U, ‖c q‖ ^ 2 := by
  let K := fun q r : ℕ => ∑ n ∈ range N, χ q n * conj (χ r n)
  have hgram : ((∑ n ∈ range N, ‖∑ q ∈ U, c q * χ q n‖ ^ 2 : ℝ) : ℂ) =
      ∑ q ∈ U, ∑ r ∈ U, c q * conj (c r) * K q r := by
    rw [Complex.ofReal_sum]
    simp_rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    unfold K
    rw [mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [map_mul]
    ring
  have hterm (q : ℕ) (hq : q ∈ U) (r : ℕ) (hr : r ∈ U) :
      ‖c q * conj (c r) * K q r‖ ≤
        (if q = r then (N : ℝ) * ‖c q‖ ^ 2 else 0) + (B : ℝ) ^ 2 * ‖c q‖ * ‖c r‖ := by
    rw [norm_mul, norm_mul, Complex.norm_conj]
    by_cases he : q = r
    · subst r
      rw [if_pos rfl]
      have hk : ‖K q q‖ ≤ N := by
        calc
          _ ≤ ∑ _n ∈ range N, (1 : ℝ) := by
            refine norm_sum_le_of_le _ fun n _ => ?_
            rw [norm_mul, Complex.norm_conj]
            exact mul_le_one₀ ((χ q).norm_le_one _) (norm_nonneg _) ((χ q).norm_le_one _)
          _ = (N : ℝ) := by simp
      apply le_add_of_le_of_nonneg _ (by positivity)
      rw [sq, mul_comm (N : ℝ)]
      exact mul_le_mul_of_nonneg_left hk (by positivity)
    · rw [if_neg he, zero_add, mul_assoc ((B : ℝ) ^ 2), mul_comm ((B : ℝ) ^ 2)]
      exact mul_le_mul_of_nonneg_left
        (fac_corr_bound _ _ (hU q hq) (hU r hr) (hpair hq hr he) (hχ q hq) N) (by positivity)
  have hcard : U.card ≤ B := by
    have hsub : U ⊆ Ioc 0 B := fun q hq => mem_Ioc.mpr ⟨by have := hU q hq; omega, (hU q hq).2⟩
    simpa only [Nat.card_Ioc, Nat.sub_zero] using card_le_card hsub
  have hBN : (B : ℝ) ^ 2 * U.card ≤ N := by
    exact_mod_cast (Nat.mul_le_mul_left (B ^ 2) hcard).trans (by simpa [pow_succ] using hN)
  let A := ∑ q ∈ U, ‖c q‖ ^ 2
  have hA : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ = ‖∑ q ∈ U, ∑ r ∈ U, c q * conj (c r) * K q r‖ := by
      rw [← hgram, Complex.norm_real, Real.norm_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]
    _ ≤ ∑ q ∈ U, ∑ r ∈ U, ((if q = r then (N : ℝ) * ‖c q‖ ^ 2 else 0) +
        (B : ℝ) ^ 2 * ‖c q‖ * ‖c r‖) :=
      norm_sum_le_of_le _ fun q hq => norm_sum_le_of_le _ (hterm q hq)
    _ = (N : ℝ) * A + (B : ℝ) ^ 2 * (∑ q ∈ U, ‖c q‖) ^ 2 := by
      simp_rw [sum_add_distrib]
      congr 1
      · unfold A
        rw [mul_sum]
        refine sum_congr rfl fun q hq => ?_
        rw [sum_ite_eq, if_pos hq]
      · rw [sq (∑ q ∈ U, ‖c q‖), sum_mul_sum]
        simp_rw [mul_sum, mul_assoc]
    _ ≤ N * A + (B : ℝ) ^ 2 * (U.card * A) :=
      add_le_add_right (mul_le_mul_of_nonneg_left (fac_cauchy U fun q => ‖c q‖) (sq_nonneg _)) _
    _ ≤ N * A + N * A := by
      rw [← mul_assoc ((B : ℝ) ^ 2)]
      exact add_le_add_right (mul_le_mul_of_nonneg_right hBN hA) _
    _ ≤ 3 * (N : ℝ) * A := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hA]

private lemma fac_bessel {U S : Finset ℕ} {B N : ℕ}
    (χ : ∀ q : ℕ, DirichletCharacter ℂ q)
    (hU : ∀ q ∈ U, 1 < q ∧ q ≤ B) (hpair : (U : Set ℕ).Pairwise Nat.Coprime)
    (hχ : ∀ q ∈ U, χ q ≠ 1) (hS : S ⊆ range N) (hN : B ^ 3 ≤ N) :
    ∑ q ∈ U, ‖∑ n ∈ S, χ q n‖ ^ 2 ≤ 3 * (N : ℝ) * S.card := by
  let x := fun q : ℕ => ∑ n ∈ S, χ q n
  let c := fun q : ℕ => conj (x q)
  let y := fun n : ℕ => ∑ q ∈ U, c q * χ q n
  let A := ∑ q ∈ U, ‖x q‖ ^ 2
  have hA : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
  have hsum : ∑ n ∈ S, y n = (A : ℂ) := by
    unfold y A
    rw [sum_comm, Complex.ofReal_sum]
    refine sum_congr rfl fun q _ => ?_
    rw [← mul_sum, Complex.ofReal_pow]
    exact Complex.conj_mul' (x q)
  have hdual : ∑ n ∈ range N, ‖y n‖ ^ 2 ≤ 3 * (N : ℝ) * A := by
    simpa only [y, c, A, Complex.norm_conj] using fac_bessel_dual χ hU hpair hχ hN c
  have hsq : A * A ≤ 3 * (N : ℝ) * S.card * A := by
    calc
      _ = ‖∑ n ∈ S, y n‖ ^ 2 := by rw [hsum, Complex.norm_real, Real.norm_of_nonneg hA, sq]
      _ ≤ (∑ n ∈ S, ‖y n‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
      _ ≤ S.card * ∑ n ∈ S, ‖y n‖ ^ 2 := fac_cauchy S fun n => ‖y n‖
      _ ≤ S.card * (3 * (N : ℝ) * A) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact (sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => sq_nonneg _).trans hdual
      _ = _ := by ring
  change A ≤ _
  rcases hA.eq_or_lt with hz | hp
  · rw [← hz]
    positivity
  exact le_of_mul_le_mul_right hsq hp

end
private noncomputable def facRoots (X d : ℕ) [NeZero d] : Finset (ZMod d) :=
  (univ : Finset (ZMod d)).filter fun r => r ^ 2 = -(primorial X : ZMod d)

private lemma fac_root_unit {X d : ℕ} [NeZero d] {T : Finset ℕ}
    (hT : ∀ q ∈ T, q.Prime ∧ X < q) (hd : d = ∏ q ∈ T, q) :
    ∀ r ∈ facRoots X d, IsUnit r := by
  intro r hr
  rw [← isUnit_pow_iff (show (2 : ℕ) ≠ 0 by decide), (mem_filter.mp hr).2]
  apply IsUnit.neg
  rw [ZMod.isUnit_iff_coprime, hd, Nat.coprime_prod_right_iff]
  intro q hq
  obtain ⟨hp, hx⟩ := hT q hq
  exact (hp.coprime_iff_not_dvd.mpr (hp.dvd_primorial_iff.not.mpr (not_le.mpr hx))).symm

private lemma fac_root_count_mul (X : ℕ) {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m * n)]
    (h : m.Coprime n) :
    (facRoots X (m * n)).card = (facRoots X m).card * (facRoots X n).card := by
  let e := ZMod.chineseRemainder h
  rw [← card_product]
  refine card_equiv e.toEquiv fun r => ?_
  simp only [facRoots, mem_filter, mem_univ, true_and, mem_product]
  rw [← e.injective.eq_iff, map_pow, map_neg, map_natCast, Prod.ext_iff]
  simp [sq]

open scoped Classical in
private lemma fac_root_count_prime {X q : ℕ} [NeZero q] (hX : 2 ≤ X)
    (hp : q.Prime) (hx : X < q) :
    ((facRoots X q).card : ℝ) =
      (if ∃ r : ZMod q, r ^ 2 = -(primorial X : ZMod q) then 2 else 0 : ℝ) := by
  let : Fact q.Prime := ⟨hp⟩
  by_cases h : ∃ r : ZMod q, r ^ 2 = -(primorial X : ZMod q)
  · rw [if_pos h]
    obtain ⟨r, hr⟩ := h
    have hu : IsUnit r := fac_root_unit (X := X) (T := {q})
      (by simpa using And.intro hp hx) (by simp) r (by simp [facRoots, hr])
    have htwo : (2 : ZMod q) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using (ZMod.natCast_eq_zero_iff 2 q).not.mpr
        (Nat.not_dvd_of_pos_of_lt (by decide) (lt_of_le_of_lt hX hx))
    have hne : r ≠ -r := by
      intro he
      apply mul_ne_zero htwo hu.ne_zero
      rw [two_mul, ← sub_neg_eq_add, sub_eq_zero]
      exact he
    have heq : facRoots X q = {r, -r} := by
      ext a
      simp only [facRoots, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      rw [← hr, sq_eq_sq_iff_eq_or_eq_neg]
    rw [heq, card_pair_eq_two_iff.mpr hne, Nat.cast_ofNat]
  · have heq : facRoots X q = ∅ :=
      eq_empty_of_forall_notMem fun r hr => h ⟨r, (mem_filter.mp hr).2⟩
    rw [if_neg h, heq, card_empty, Nat.cast_zero]

open scoped Classical in
private lemma fac_root_mass {X d : ℕ} [NeZero d] {T : Finset ℕ} (hX : 2 ≤ X)
    (hT : ∀ q ∈ T, q.Prime ∧ X < q) (hd : d = ∏ q ∈ T, q) :
    ((facRoots X d).card : ℝ) / (d.totient : ℝ) =
      ∏ q ∈ T, ((if ∃ r : ZMod q, r ^ 2 = -(primorial X : ZMod q) then 2 else 0 : ℝ) /
        ((q : ℝ) - 1)) := by
  induction T using Finset.induction_on generalizing d with
  | empty =>
    rw [prod_empty] at hd
    subst d
    have heq : facRoots X 1 = univ := filter_true_of_mem fun _ _ => Subsingleton.elim _ _
    rw [heq, card_univ, ZMod.card, Nat.totient_one, prod_empty, Nat.cast_one, div_one]
  | @insert q T hq ih =>
    obtain ⟨hp, hx⟩ := hT q (mem_insert_self _ _)
    have ht : ∀ p ∈ T, p.Prime ∧ X < p := fun p h => hT p (mem_insert_of_mem h)
    have hc : q.Coprime (∏ p ∈ T, p) := by
      rw [Nat.coprime_prod_right_iff]
      intro p h
      exact (Nat.coprime_primes hp (ht p h).1).mpr (fun he => hq (he ▸ h))
    have : NeZero q := ⟨hp.ne_zero⟩
    have : NeZero (∏ p ∈ T, p) := ⟨prod_ne_zero_iff.mpr fun p h => (ht p h).1.ne_zero⟩
    rw [prod_insert hq] at hd
    subst d
    rw [prod_insert hq, fac_root_count_mul X hc, Nat.totient_mul hc, Nat.cast_mul,
      Nat.cast_mul, mul_div_mul_comm, ih ht rfl, fac_root_count_prime hX hp hx,
      Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
    -- The product uses classical decidability, while the prime count uses finite search.
    split_ifs <;> rfl
private lemma fac_trunc_step {x y z p e u b n t : ℝ} (k : ℕ)
    (hp : 0 ≤ p) (he : 0 ≤ e) (hu : 0 ≤ u) (hb : 0 ≤ b) (hn : 0 ≤ n)
    (hs : y + z = x)
    (hx : |x - p * t| ≤ p * (u ^ (k + 1) / (k + 1).factorial) + e * n ^ (k + 2))
    (hy : |y - p * b * t| ≤ p * b * (u ^ k / k.factorial) + e * n ^ (k + 1)) :
    |z - p * ((1 - b) * t)| ≤
      p * ((b + u) ^ (k + 1) / (k + 1).factorial) + e * (n + 1) ^ (k + 2) := by
  have htail : u ^ (k + 1) / (k + 1).factorial + b * (u ^ k / k.factorial) ≤
      (b + u) ^ (k + 1) / (k + 1).factorial := by
    rw [add_comm b u, Nat.factorial_succ, Nat.cast_mul]
    calc
      _ = (u ^ (k + 1) + ↑(k + 1) * u ^ k * b) / (↑(k + 1) * (k.factorial : ℝ)) := by
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_right
        (pow_add_mul_le_add_pow hu (b := b) (by positivity) (k + 1)) (by positivity)
  have hpoly : n ^ (k + 2) + n ^ (k + 1) ≤ (n + 1) ^ (k + 2) := by
    calc
      _ = n ^ (k + 1) * (n + 1) := by rw [pow_succ n (k + 1), mul_add, mul_one]
      _ ≤ _ := by
        rw [pow_succ (n + 1) (k + 1)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn (by linarith) _) (by positivity)
  rw [abs_sub_le_iff] at hx hy ⊢
  have ht := mul_le_mul_of_nonneg_left htail hp
  have hr := mul_le_mul_of_nonneg_left hpoly he
  constructor <;> linarith only [hx.1, hx.2, hy.1, hy.2, ht, hr, hs]

-- Conditioning on a single event decreases the number of required moments by one.
private lemma fac_trunc (f : ℕ → ℝ) (A : ℕ → Finset (Finset ℕ)) (e : ℝ) (he : 0 ≤ e)
    (k : ℕ) (Q : Finset ℕ) (Ω : Finset (Finset ℕ)) (p : ℝ) (hp : 0 ≤ p)
    (hf : ∀ q ∈ Q, 0 ≤ f q ∧ f q ≤ 1 / 2)
    (h : ∀ T ⊆ Q, T.card ≤ k →
      |((Ω.filter fun s => ∀ q ∈ T, s ∈ A q).card : ℝ) - p * ∏ q ∈ T, f q| ≤ e) :
    |((Ω.filter fun s => ∀ q ∈ Q, s ∉ A q).card : ℝ) - p * ∏ q ∈ Q, (1 - f q)| ≤
      p * ((∑ q ∈ Q, f q) ^ k / k.factorial) + e * ((Q.card : ℝ) + 1) ^ (k + 1) := by
  induction k generalizing Q Ω p with
  | zero =>
    have hbase : |(Ω.card : ℝ) - p| ≤ e := by simpa using h ∅ (empty_subset _) (by simp)
    have hsub : ((Ω.filter fun s => ∀ q ∈ Q, s ∉ A q).card : ℝ) ≤ Ω.card :=
      Nat.cast_le.mpr (card_filter_le _ _)
    have hnon : ∀ q ∈ Q, 0 ≤ 1 - f q := fun q hq => by linarith [(hf q hq).2]
    have hlo := mul_nonneg hp (prod_nonneg hnon)
    have hhi := mul_le_mul_of_nonneg_left (prod_le_one hnon
      (fun q hq => sub_le_self _ (hf q hq).1)) hp
    have he' := mul_nonneg he (Nat.cast_nonneg (α := ℝ) Q.card)
    have hcard := Nat.cast_nonneg (α := ℝ) (Ω.filter fun s => ∀ q ∈ Q, s ∉ A q).card
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, Nat.zero_add,
      pow_one, abs_sub_le_iff]
    constructor <;> linarith only [hsub, (abs_le.mp hbase).2, hlo, hhi, he, he', hcard]
  | succ k ihk =>
    induction Q using Finset.induction_on with
    | empty => simpa using h ∅ (empty_subset _) (by simp)
    | @insert q Q hq ihQ =>
      have hfQ : ∀ r ∈ Q, 0 ≤ f r ∧ f r ≤ 1 / 2 := fun r hr => hf r (mem_insert_of_mem hr)
      have hq0 := (hf q (mem_insert_self _ _)).1
      have hx := ihQ hfQ (fun T hT => h T (hT.trans (subset_insert q Q)))
      have hy := ihk Q (Ω.filter fun s => s ∈ A q) (p * f q) (mul_nonneg hp hq0) hfQ (by
        intro T hT hTk
        have hqt : q ∉ T := fun hmem => hq (hT hmem)
        have hcard : (insert q T).card ≤ k + 1 := by
          rw [card_insert_of_notMem hqt]
          exact Nat.succ_le_succ hTk
        simpa only [forall_mem_insert, filter_filter, prod_insert hqt, mul_assoc] using
          h (insert q T) (insert_subset_insert q hT) hcard)
      rw [prod_insert hq, sum_insert hq, card_insert_of_notMem hq, Nat.cast_add, Nat.cast_one]
      refine fac_trunc_step k hp he (sum_nonneg (fun r hr => (hfQ r hr).1)) hq0
        (by positivity) ?_ hx hy
      have hs := (Ω.filter fun s => ∀ r ∈ Q, s ∉ A r).card_filter_add_card_filter_not
        (fun s => s ∈ A q)
      simpa only [Nat.cast_add, filter_filter, forall_mem_insert, and_comm] using
        congrArg (fun n : ℕ => (n : ℝ)) hs

private lemma fac_bonferroni (L : ℝ) (_hL : 0 ≤ L) :
    ∃ K : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ (Q : Finset ℕ) (f : ℕ → ℝ),
      (∀ q ∈ Q, 0 ≤ f q ∧ f q ≤ 1 / 2) → (∑ q ∈ Q, f q) ≤ L →
      ∀ (Ω : Finset (Finset ℕ)) (A : ℕ → Finset (Finset ℕ)) (ε : ℝ), 0 ≤ ε →
      (∀ T ⊆ Q, T.card ≤ K →
        |((Ω.filter fun s => ∀ q ∈ T, s ∈ A q).card : ℝ) - Ω.card * ∏ q ∈ T, f q| ≤
          (Ω.card : ℝ) * ε) →
      c * Ω.card ≤ ((Ω.filter fun s => ∀ q ∈ Q, s ∉ A q).card : ℝ) +
        Ω.card * ε * ((Q.card : ℝ) + 1) ^ (K + 1) := by
  have hc : 0 < Real.exp (-2 * L) / 2 := by positivity
  obtain ⟨K, hK⟩ := ((FloorSemiring.tendsto_pow_div_factorial_atTop L).eventually_lt_const hc).exists
  refine ⟨K, _, hc, ?_⟩
  intro Q f hf hsum Ω A ε hε h
  have hprod : Real.exp (-2 * L) ≤ ∏ q ∈ Q, (1 - f q) := by
    calc
      _ ≤ Real.exp (-2 * ∑ q ∈ Q, f q) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hsum (by norm_num))
      _ = ∏ q ∈ Q, Real.exp (-2 * f q) := by rw [mul_sum, Real.exp_sum]
      _ ≤ _ := by
        refine prod_le_prod (fun _ _ => (Real.exp_pos _).le) ?_
        intro q hq
        obtain ⟨ha, hb⟩ := hf q hq
        rw [neg_mul, Real.exp_neg, inv_le_iff_one_le_mul₀' (Real.exp_pos _)]
        exact le_trans (by nlinarith : 1 ≤ (2 * f q + 1) * (1 - f q))
          (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by linarith))
  have ht : (∑ q ∈ Q, f q) ^ K / (K.factorial : ℝ) ≤ Real.exp (-2 * L) / 2 :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg (fun q hq => (hf q hq).1))
      hsum K) (Nat.cast_nonneg _)).trans hK.le
  have hn : 0 ≤ (Ω.card : ℝ) := Nat.cast_nonneg _
  have hbound := fac_trunc f A _ (mul_nonneg hn hε) K Q Ω _ hn hf h
  linarith only [(abs_sub_le_iff.mp hbound).2, mul_le_mul_of_nonneg_left ht hn,
    mul_le_mul_of_nonneg_left hprod hn]

-- The test set is long enough that the endpoint terms in Bessel's inequality
-- are harmless. No assertion about primitives or induced characters is needed.
private lemma fac_few (B D : ℕ) (hD : 0 < D) :
    ∀ᶠ X : ℕ in atTop, ∀ U : Finset ℕ,
      (∀ q ∈ U, 1 < q ∧ q ≤ X^B ∧ ¬facGood X D q) →
      (U : Set ℕ).Pairwise Nat.Coprime →
      U.card ≤ 24 * (Nat.log 2 X + 1)^(2*(B*3+1)) := by
  let h := B*3+1
  filter_upwards [fac_amplifier h (8*D) (by unfold h; omega) (by omega),
    eventually_ge_atTop 2] with X hS hX
  intro U hU hp
  obtain ⟨S,sub,many,amp⟩ := hS
  have y : 0 < X^h := pow_pos (by omega) _
  have sp : 0 < S.card := Nat.pos_of_ne_zero fun e => by rw [e,zero_mul] at many; omega
  have chooseχ (q : ℕ) : ∃ χ : DirichletCharacter ℂ q, q ∈ U →
      χ ≠ 1 ∧ (S.card:ℝ) ≤ 2 * ‖∑ n ∈ S, χ n‖ := by
    by_cases a : q ∈ U
    · obtain ⟨l,_,bad⟩ := hU q a
      unfold facGood at bad
      push Not at bad
      obtain ⟨χ,hχ,e⟩ := bad
      refine ⟨χ,fun _ => ⟨hχ, amp q (by omega) χ ?_⟩⟩
      push_cast
      exact e.le
    · exact ⟨1,fun b => (a b).elim⟩
  choose χ ht using chooseχ
  have b := fac_bessel (B := X^B) χ (fun q hq => ⟨(hU q hq).1,(hU q hq).2.1⟩) hp
    (fun q hq => (ht q hq).1) sub (by rw [← pow_mul]; exact
      (Nat.pow_le_pow_right (by omega : 0 < X) (show B*3 ≤ h by unfold h; omega)).trans (Nat.le_succ _))
  have low : (U.card:ℝ) * (S.card:ℝ)^2 ≤ 4 * (3 * ((X^h+1:ℕ):ℝ) * (S.card:ℝ)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 4))
    rw [mul_sum,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun q hq => ?_
    exact (pow_le_pow_left₀ (by positivity) (ht q hq).2 2).trans_eq (by ring)
  have c : U.card * S.card ≤ 24 * X^h := by
    have r : U.card * S.card^2 ≤ 4 * (3 * (X^h+1) * S.card) := by exact_mod_cast low
    apply le_of_mul_le_mul_right _ sp
    rw [mul_assoc U.card,← sq]
    exact r.trans (by nlinarith [Nat.mul_le_mul_right S.card y])
  apply le_of_mul_le_mul_right _ sp
  refine c.trans ((Nat.mul_le_mul_left 24 many).trans_eq ?_)
  unfold h
  ring

private lemma fac_screen (B D : ℕ) (hD : 0 < D) :
    ∀ᶠ X : ℕ in atTop, ∃ E : Finset ℕ,
      E.card ≤ 24 * B * (Nat.log 2 X + 1)^(2*(B*3+1)+1) ∧
      (∀ p ∈ E, Nat.Prime p) ∧
      ∀ m : ℕ, 1 < m → m ≤ X^B → (∀ q ∈ E, ¬q ∣ m) → facGood X D m := by
  classical
  filter_upwards [fac_few B D hD,eventually_ge_atTop 2] with X few hX
  let bad := (Ioc 1 (X^B)).filter fun m => ¬facGood X D m
  let sets := bad.powerset.filter fun U : Finset ℕ => (U : Set ℕ).Pairwise Nat.Coprime
  have ne : sets.Nonempty := ⟨∅,by simp [sets]⟩
  obtain ⟨U,hu,maxU⟩ := sets.exists_max_image card ne
  obtain ⟨sub,hp⟩ := mem_filter.mp hu
  have spec (m) (hm : m ∈ U) : 1 < m ∧ m ≤ X^B ∧ ¬facGood X D m := by
    obtain ⟨a,b⟩ := mem_filter.mp (mem_powerset.mp sub hm)
    exact ⟨(mem_Ioc.mp a).1,(mem_Ioc.mp a).2,b⟩
  have small := few U spec hp
  refine ⟨U.biUnion Nat.primeFactors,?_,?_,?_⟩
  · apply card_biUnion_le.trans
    refine (sum_le_sum (g := fun _ => (Nat.log 2 X + 1)*B) fun m hm => ?_).trans ?_
    · have a := spec m hm
      apply (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp
      calc
        2^m.primeFactors.card = ∏ _ ∈ m.primeFactors, 2 := by rw [prod_const]
        _ ≤ ∏ p ∈ m.primeFactors, p := prod_le_prod' fun p h => (Nat.mem_primeFactors.mp h).1.two_le
        _ ≤ m := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd _)
        _ ≤ X ^ B := a.2.1
        _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) X).le _
    · rw [sum_const,smul_eq_mul]
      exact (Nat.mul_le_mul_right _ small).trans_eq (by ring)
  · intro p h
    obtain ⟨m,_,a⟩ := mem_biUnion.mp h
    exact (Nat.mem_primeFactors.mp a).1
  · intro m hm hb clean
    by_contra badm
    have cop (n : ℕ) (hn : n ∈ U) : Nat.Coprime m n := by
      rw [Nat.coprime_comm]
      by_contra h
      have g := Nat.minFac_prime (mt Nat.coprime_iff_gcd_eq_one.mpr h)
      have q := Nat.minFac_dvd (n.gcd m)
      have hn' := (spec n hn).1
      exact clean _ (mem_biUnion.mpr ⟨n,hn,Nat.mem_primeFactors.mpr
        ⟨g,q.trans (Nat.gcd_dvd_left _ _),by omega⟩⟩) (q.trans (Nat.gcd_dvd_right _ _))
    have nm : m ∉ U := fun a => (Nat.ne_of_gt hm) ((Nat.coprime_self m).mp (cop m a))
    refine (card_lt_card (ssubset_insert nm)).not_ge (maxU _ (mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hm,hb⟩,badm⟩) (mem_powerset.mp sub)),?_⟩))
    rw [coe_insert,Set.pairwise_insert]
    exact ⟨hp,fun n h _ => ⟨cop n h,(cop n h).symm⟩⟩

open scoped Classical in
private noncomputable def facProb (X q : ℕ) : ℝ :=
  (if ∃ r : ZMod q, r ^ 2 = -(primorial X : ZMod q) then 2 else 0 : ℝ) / ((q:ℝ)-1)

private lemma fac_joint_dvd {T : Finset ℕ} (ht : ∀ q ∈ T, q.Prime) (n : ℕ) :
    (∀ q ∈ T, q ∣ n) ↔ (∏ q ∈ T, q) ∣ n := by
  refine ⟨fun h => ?_,fun h q hq => dvd_trans (dvd_prod_of_mem (fun i => i) hq) h⟩
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have a := ht p (mem_insert_self _ _)
    have b (q : ℕ) (hq : q ∈ S) := ht q (mem_insert.mpr (Or.inr hq))
    rw [prod_insert hp]
    have cop : p.Coprime (∏ q ∈ S, q) := Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes a (b q hq)).mpr (fun e => hp (e.symm ▸ hq))
    exact cop.mul_dvd_of_dvd_of_dvd (h p (mem_insert_self _ _))
      (ih b fun q hq => h q (mem_insert_of_mem hq))

private lemma fac_joint {X D : ℕ} (hx : 2 ≤ X) (T : Finset ℕ)
    (ht : ∀ q ∈ T, q.Prime ∧ X < q) (g : facGood X D (∏ q ∈ T, q)) :
    |((((Nat.primesLE X).powerset.filter fun s => ∀ q ∈ T, s ∈ facBad X q).card):ℝ) -
      ((Nat.primesLE X).powerset.card:ℝ) * ∏ q ∈ T, facProb X q| ≤
      ((∏ q ∈ T, q : ℕ):ℝ) * (2^(Nat.primesLE X).card / (X:ℝ)^D) := by
  classical
  let m := ∏ q ∈ T, q
  have : NeZero m := ⟨(prod_pos (fun q h => (ht q h).1.pos)).ne'⟩
  have unit (p) (h : p ∈ Nat.primesLE X) : IsUnit (p:ZMod m) := by
    obtain ⟨b,a⟩ := Nat.mem_primesLE.mp h
    rw [ZMod.isUnit_iff_coprime]
    exact Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes a (ht q hq).1).mpr (b.trans_lt (ht q hq).2).ne
  have eq : ((Nat.primesLE X).powerset.filter fun s => ∀ q ∈ T, s ∈ facBad X q) =
      ((Nat.primesLE X).powerset.filter fun s => (facD s : ZMod m) ∈ facRoots X m) := by
    refine filter_congr fun s h => ?_
    have sub := mem_powerset.mp h
    simp only [facBad,mem_filter,h,true_and,facRoots,mem_univ]
    rw [fac_joint_dvd (fun q hq => (ht q hq).1)]
    refine ⟨fac_quad sub,fun e => ?_⟩
    have r := fac_root_unit (d := m) ht rfl (facD s) (mem_filter.mpr ⟨mem_univ _,e⟩)
    have f : facD (Nat.primesLE X \ s) * facD s = primorial X := by
      rw [primorial_eq_prod_primesLE]; exact prod_sdiff sub
    apply (ZMod.natCast_eq_zero_iff _ m).mp
    apply r.mul_right_cancel
    rw [facPair,Nat.cast_add,zero_mul,add_mul,← sq,e,← Nat.cast_mul,f,neg_add_cancel]
  rw [eq,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  have a := fac_fibers (m := m) (show 0 < X by omega) g unit (facRoots X m) (fac_root_unit ht rfl)
  rw [fac_root_mass hx ht rfl] at a
  exact a

open Erdos687H2.Mertens in
private lemma fac_mass (A : ℕ) (hA : 0 < A) :
    ∀ᶠ X : ℕ in atTop, ∀ Q : Finset ℕ, (∀ q ∈ Q, q.Prime ∧ X < q ∧ q ≤ X^A) →
      (∀ q ∈ Q, 0 ≤ facProb X q ∧ facProb X q ≤ 1/2) ∧
      (∑ q ∈ Q, facProb X q) ≤ 4 * (Real.log A + 1) := by
  have l := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [l.eventually (eventually_ge_atTop (2*CM)),eventually_ge_atTop 5] with X lg hx
  intro Q h
  change 2*CM ≤ Real.log X at lg
  have u : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have point (q) (hq : q ∈ Q) : 0 ≤ facProb X q ∧ facProb X q ≤ 1/2 ∧ facProb X q ≤ 4 * (q:ℝ)⁻¹ := by
    have qx := (h q hq).2.1
    have qp : (5:ℝ) ≤ q := by exact_mod_cast (show 5 ≤ q by omega)
    have p : 0 < (q:ℝ)-1 := by linarith
    have w : 0 < (q:ℝ) := by linarith
    unfold facProb
    split
    · refine ⟨by positivity, (div_le_iff₀ p).mpr (by linarith), ?_⟩
      field_simp
      linarith
    · simp [show 0 ≤ (q:ℝ)⁻¹ by positivity]
  refine ⟨fun q hq => ⟨(point q hq).1,(point q hq).2.1⟩,?_⟩
  have sub : Q ⊆ (Ioc X (X^A)).filter Nat.Prime := fun q hq =>
    mem_filter.mpr ⟨mem_Ioc.mpr (h q hq).2,(h q hq).1⟩
  have b := sum_inv_p_Ioc_le (show 2 ≤ X by omega)
    (show X ≤ X^A by simpa using Nat.pow_le_pow_right (by omega : 0 < X) (show 1 ≤ A by omega))
  rw [Nat.cast_pow,Real.log_pow,mul_div_cancel_right₀ _ u.ne'] at b
  refine (sum_le_sum (fun q hq => (point q hq).2.2)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)).trans
    (b.trans (add_le_add le_rfl ((div_le_iff₀ u).mpr (by simpa using lg))))) (by norm_num)

private lemma fac_slow (H : ℕ) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ X : ℕ in atTop, ((Nat.log 2 X + 1 : ℕ) : ℝ)^H ≤ c * (X:ℝ) := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt H (by norm_num : (1:ℝ) < 2)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.eventually_le_const (by positivity : (0:ℝ) < c / 2))
  filter_upwards [eventually_ge_atTop (2^N)] with X hg
  have l := Nat.log_mono_right (b := 2) hg
  rw [Nat.log_pow (by norm_num)] at l
  have v := hN (Nat.log 2 X + 1) (by omega)
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 2^(Nat.log 2 X + 1)),pow_succ] at v
  have xp : X ≠ 0 := (lt_of_lt_of_le (by positivity) hg).ne'
  have b : (2:ℝ)^(Nat.log 2 X) ≤ X := by exact_mod_cast Nat.pow_log_le_self 2 xp
  linarith [mul_le_mul_of_nonneg_left b hc.le]

private lemma fac_tiny (B : ℕ) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ X : ℕ in atTop, ∀ E : Finset ℕ,
      E.card ≤ 24 * B * (Nat.log 2 X + 1)^(2*(B*3+1)+1) →
      4 * (E.card:ℝ) ≤ c * (Nat.primesLE X).card := by
  let H := 2*(B*3+1)+1
  filter_upwards [fac_amp_primes 1 (by norm_num),
    fac_slow (H+1) (c/(192*((B:ℝ)+1))) (by positivity)] with X pr hl
  intro E he
  let L : ℝ := ((Nat.log 2 X + 1 : ℕ):ℝ)
  have e : (E.card:ℝ) ≤ 24 * ((B:ℝ)+1) * L^H := by
    have a : (E.card:ℝ) ≤ 24 * (B:ℝ) * L^H := by unfold L H; exact_mod_cast he
    exact a.trans (by unfold L; gcongr; linarith)
  have p : (X:ℝ) ≤ 2 * (Nat.primesLE X).card * L := by unfold L; exact_mod_cast pr.1
  change L^(H+1) ≤ _ at hl
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),pow_succ] at hl
  have lp : 0 < L := by unfold L; positivity
  apply le_of_mul_le_mul_right _ lp
  linarith only [hl,mul_le_mul_of_nonneg_right e lp.le,mul_le_mul_of_nonneg_left p hc.le]

private lemma fac_restore {X Y : ℕ} (E : Finset ℕ) (c : ℝ)
    (hp : 0 < (Nat.primesLE X).card) (hc : 4 * (E.card:ℝ) ≤ c * (Nat.primesLE X).card) :
    let P := (Ioc X Y).filter Nat.Prime
    (((Nat.primesLE X).powerset.filter fun s => ∀ q ∈ P \ E, s ∉ facBad X q).card:ℝ) ≤
      (facLive X Y).card + c * (Nat.primesLE X).powerset.card := by
  classical
  intro P
  let W := (P ∩ E).biUnion (facBad X)
  have cover : ((Nat.primesLE X).powerset.filter fun s => ∀ q ∈ P \ E, s ∉ facBad X q) ⊆
      facLive X Y ∪ W := by
    intro s hs
    obtain ⟨a,b⟩ := mem_filter.mp hs
    rw [mem_union]
    by_cases e : s ∈ P.biUnion (facBad X)
    · obtain ⟨q,hq,h⟩ := mem_biUnion.mp e
      exact Or.inr (mem_biUnion.mpr ⟨q,mem_inter.mpr ⟨hq,Classical.byContradiction fun ne =>
        b q (mem_sdiff.mpr ⟨hq,ne⟩) h⟩,h⟩)
    exact Or.inl (mem_sdiff.mpr ⟨a,e⟩)
  have w : W.card * (Nat.primesLE X).card ≤ 4 * E.card * (Nat.primesLE X).powerset.card := by
    unfold W
    refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
    rw [sum_mul,card_powerset]
    refine (sum_le_sum (g := fun _ => 4 * 2^(Nat.primesLE X).card) fun q h => ?_).trans ?_
    · obtain ⟨hx,hq⟩ := mem_filter.mp (mem_inter.mp h).1
      exact fac_toggle_loss hq (mem_Ioc.mp hx).1
    · rw [sum_const,smul_eq_mul]
      exact (Nat.mul_le_mul_right _ (card_le_card inter_subset_right)).trans_eq (by ring)
  have b : (W.card:ℝ) ≤ c * (Nat.primesLE X).powerset.card := by
    apply le_of_mul_le_mul_right _ (show 0 < ((Nat.primesLE X).card:ℝ) by exact_mod_cast hp)
    have w' : (W.card:ℝ) * (Nat.primesLE X).card ≤
        4 * (E.card:ℝ) * (Nat.primesLE X).powerset.card := by exact_mod_cast w
    exact w'.trans ((mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring))
  refine le_trans ?_ (add_le_add le_rfl b)
  exact_mod_cast (card_le_card cover).trans (card_union_le _ _)

private lemma fac_accuracy {A K X : ℕ} (hx : 2 ≤ X) {E Q : Finset ℕ}
    (he : ∀ p ∈ E, Nat.Prime p)
    (h : ∀ m : ℕ, 1 < m → m ≤ X^(A*K) → (∀ q ∈ E, ¬q ∣ m) →
      facGood X (A*K + ((A+1)*(K+1)+1)) m)
    (hq : ∀ q ∈ Q, q.Prime ∧ X < q ∧ q ≤ X^A ∧ q ∉ E)
    (T : Finset ℕ) (sub : T ⊆ Q) (tk : T.card ≤ K) :
    |((((Nat.primesLE X).powerset.filter fun s => ∀ q ∈ T, s ∈ facBad X q).card):ℝ) -
      ((Nat.primesLE X).powerset.card:ℝ) * ∏ q ∈ T, facProb X q| ≤
      ((Nat.primesLE X).powerset.card:ℝ) * (1 / (X:ℝ)^((A+1)*(K+1)+1)) := by
  have ht q (a : q ∈ T) := hq q (sub a)
  rcases T.eq_empty_or_nonempty with e|⟨q,hq⟩
  · subst T; simp
  let m := ∏ q ∈ T, q
  have g : 1 < m := lt_of_lt_of_le (ht q hq).1.one_lt
    (Nat.le_of_dvd (prod_pos (fun q hq => (ht q hq).1.pos)) (dvd_prod_of_mem (fun i => i) hq))
  have u : m ≤ X^(A*K) := by
    calc
      m ≤ ∏ _ ∈ T, X^A := prod_le_prod' fun p a => (ht p a).2.2.1
      _ ≤ _ := by rw [prod_const,pow_mul]; exact Nat.pow_le_pow_right (pow_pos (by omega : 0 < X) _) tk
  have dis (p) (a : p ∈ E) : ¬p ∣ m := by
    apply (he p a).coprime_iff_not_dvd.mp
    exact Nat.coprime_prod_right_iff.mpr fun q b => (Nat.coprime_primes (he p a) (ht q b).1).mpr
      (fun ep => (ht q b).2.2.2 (ep ▸ a))
  refine (fac_joint hx T (fun q b => ⟨(ht q b).1,(ht q b).2.1⟩) (h m g u dis)).trans ?_
  have b : (m:ℝ) ≤ (X:ℝ)^(A*K) := by exact_mod_cast u
  refine (mul_le_mul_of_nonneg_right b (by positivity)).trans_eq ?_
  have xp : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat,pow_add (X:ℝ) (A*K)]
  field_simp

private lemma fac_tolerance {X A K : ℕ} {Q : Finset ℕ} (hx : 2 ≤ X) (hA : 0 < A)
    (hq : ∀ q ∈ Q, q ≤ X^A) :
    1 / (X:ℝ)^((A+1)*(K+1)+1) * ((Q.card:ℝ)+1)^(K+1) ≤ 1 / (X:ℝ) := by
  have xp : 0 < X := by omega
  have b : Q.card ≤ X^A+1 := by
    rw [← card_range (X^A+1)]
    exact card_le_card (fun q a => mem_range.mpr (Nat.lt_succ_of_le (hq q a)))
  have u : Q.card+1 ≤ X^(A+1) := by
    rw [pow_succ]
    have l : X ≤ X^A := by simpa using Nat.pow_le_pow_right xp (show 1 ≤ A from hA)
    nlinarith
  have w : (Q.card:ℝ)+1 ≤ (X:ℝ)^(A+1) := by exact_mod_cast u
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) w (K+1))
    (by positivity : 0 ≤ 1/(X:ℝ)^((A+1)*(K+1)+1))).trans_eq ?_
  rw [pow_succ (X:ℝ) ((A+1)*(K+1)),pow_mul]
  field_simp

/-- At every fixed power cutoff a positive proportion of all partitions survive. -/
theorem fac_power_sieve (A : ℕ) (hA : 0 < A) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      c * (Nat.primesLE X).powerset.card ≤ (facLive X (X^A)).card := by
  classical
  have an : 0 ≤ Real.log A := Real.log_nonneg (by exact_mod_cast hA)
  obtain ⟨K,c,hc,bf⟩ := fac_bonferroni (4 * (Real.log A + 1)) (by positivity)
  refine ⟨c/2,by positivity,?_⟩
  have inv := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1
  filter_upwards [fac_screen (A*K) (A*K+((A+1)*(K+1)+1)) (by omega),
    fac_tiny (A*K) (c/4) (by positivity), fac_mass A hA, eventually_ge_atTop 2,
    inv.eventually_le_const (show 0 < c/4 by positivity)] with X screen tiny mass hx small
  obtain ⟨E,size,he,h⟩ := screen
  let Q := ((Ioc X (X^A)).filter Nat.Prime) \ E
  let Ω := (Nat.primesLE X).powerset
  have spec (q) (a : q ∈ Q) : q.Prime ∧ X < q ∧ q ≤ X^A ∧ q ∉ E := by
    obtain ⟨l,r⟩ := mem_sdiff.mp a
    obtain ⟨i,p⟩ := mem_filter.mp l
    exact ⟨p,(mem_Ioc.mp i).1,(mem_Ioc.mp i).2,r⟩
  obtain ⟨bound,w⟩ := mass Q fun q a => ⟨(spec q a).1,(spec q a).2.1,(spec q a).2.2.1⟩
  have b := bf Q (facProb X) bound w Ω (facBad X) _ (by positivity)
    (fac_accuracy hx he h spec)
  have p : 0 < (Nat.primesLE X).card := card_pos.mpr ⟨2,Nat.mem_primesLE.mpr ⟨hx,Nat.prime_two⟩⟩
  have d := fac_restore (Y := X^A) E (c/4) p (tiny E size)
  have u := (fac_tolerance (K := K) hx hA (fun q a => (spec q a).2.2.1)).trans small
  have v := mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α := ℝ) Ω.card)
  dsimp only [Ω,Q] at b v
  dsimp only at d
  linarith only [b,d,v]

private theorem fac_prime_image {n X : ℕ} (hn : 1 ≤ n) (he : Nat.nth Nat.Prime (n-1) = X) :
    (range n).image (Nat.nth Nat.Prime) = Nat.primesLE X := by
  subst X
  have hm := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  ext p
  rw [mem_image, Nat.mem_primesLE]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [mem_range] at hi
    exact ⟨hm.monotone (by omega), Nat.prime_nth_prime i⟩
  · rintro ⟨hle, hp⟩
    refine ⟨Nat.count Nat.Prime p, mem_range.mpr ?_, Nat.nth_count hp⟩
    have h := hm.le_iff_le.mp ((Nat.nth_count hp).trans_le hle)
    omega

private theorem fac_mask (t : Finset ℕ) : ∃ k : ℕ, ∀ i : ℕ, k.testBit i = true ↔ i ∈ t := by
  induction t using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert j t _ ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨2 ^ j ||| k, fun i => ?_⟩
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, hk, mem_insert]
    rw [eq_comm (a := j)]

private theorem fac_bits {n X : ℕ} (hn : 1 ≤ n) (he : Nat.nth Nat.Prime (n-1) = X)
    {s : Finset ℕ} (hs : s ⊆ Nat.primesLE X) :
    ∃ k : ℕ, k < 2^n ∧ A019565 k = ∏ p ∈ s, p := by
  rw [← fac_prime_image hn he] at hs
  obtain ⟨t, ht, rfl⟩ := Finset.subset_image_iff.mp hs
  obtain ⟨k, hk⟩ := fac_mask t
  refine ⟨k, ?_, ?_⟩
  · by_contra! h
    obtain ⟨i, hi, hb⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow h
    exact hi.not_gt (mem_range.mp (ht ((hk i).mp hb)))
  · have heq : (range (k + 1)).filter (fun i => k.testBit i) = t := by
      ext i
      rw [mem_filter, mem_range, ← hk i]
      refine and_iff_right_of_imp fun hb => ?_
      by_contra! h
      have hlt : k < 2 ^ i := lt_trans (by omega : k < i) Nat.lt_two_pow_self
      rw [Nat.testBit_lt_two_pow hlt] at hb
      contradiction
    rw [A019565, heq, prod_image (Nat.nth_injective Nat.infinite_setOfPred_prime).injOn]

private theorem fac_product {n X : ℕ} (hn : 1 ≤ n) (he : Nat.nth Nat.Prime (n-1) = X) :
    primorial' n = primorial X := by
  rw [primorial', primorial_eq_prod_primesLE, ← fac_prime_image hn he,
    prod_image (Nat.nth_injective Nat.infinite_setOfPred_prime).injOn]

private lemma fac_decompose {X : ℕ} {s : Finset ℕ} (sub : s ⊆ Nat.primesLE X) :
    facD (Nat.primesLE X \ s) * facD s = primorial X := by
  rw [primorial_eq_prod_primesLE]
  exact prod_sdiff sub

private lemma fac_output {n : ℕ} (hn : 1 ≤ n) {X d e : ℕ}
    (he : Nat.nth Nat.Prime (n-1) = X) (de : d * e = primorial X) (pr : (d+e).Prime) :
    ∃ k : ℕ, k < 2^n ∧ (primorial' n / A019565 k + A019565 k).Prime := by
  have h : d ∣ primorial X := ⟨e,de.symm⟩
  have sub : d.primeFactors ⊆ Nat.primesLE X := by
    intro p a
    obtain ⟨hp,dv,_⟩ := Nat.mem_primeFactors.mp a
    exact Nat.mem_primesLE.mpr ⟨hp.dvd_primorial_iff.mp (dv.trans h),hp⟩
  obtain ⟨k,b,w⟩ := fac_bits hn he sub
  have dp : 0 < d := Nat.pos_of_dvd_of_pos h (primorial_pos X)
  refine ⟨k,b,?_⟩
  rw [w,Nat.prod_primeFactors_of_squarefree
    (Squarefree.squarefree_of_dvd h (squarefree_primorial X)), fac_product hn he,
    ← de, Nat.mul_div_cancel_left e dp,add_comm]
  exact pr

private lemma fac_product_inj {X : ℕ} {s t : Finset ℕ}
    (hs : s ⊆ Nat.primesLE X) (ht : t ⊆ Nat.primesLE X) (h : facD s = facD t) : s = t := by
  have eq (u : Finset ℕ) (hu : u ⊆ Nat.primesLE X) : (facD u).primeFactors = u :=
    Nat.primeFactors_prod fun _ a => (Nat.mem_primesLE.mp (hu a)).2
  exact (eq s hs).symm.trans ((congrArg Nat.primeFactors h).trans (eq t ht))

private lemma fac_ordered_sum {a b c d : ℕ} (sum : a+b = c+d) (prod : b*a = d*c)
    (orient : (a ≤ b) ↔ (c ≤ d)) : a = c := by
  have eq : (a-c:ℤ) * (a-d:ℤ) = 0 := by
    have f : (a:ℤ)+b = c+d := by exact_mod_cast sum
    have g : (b:ℤ)*a = d*c := by exact_mod_cast prod
    linear_combination (a:ℤ)*f - g
  rcases mul_eq_zero.mp eq with ha|ha <;> omega

private lemma fac_two_factors {z : ℕ} (hz : 1 < z) (np : ¬z.Prime)
    (big : z < z.minFac ^ 3) :
    (z/z.minFac).Prime ∧ z.minFac ≤ z/z.minFac ∧ z/z.minFac < z.minFac^2 := by
  let q := z.minFac
  let r := z/q
  have pq : q.Prime := Nat.minFac_prime (by omega)
  have eq : q*r = z := Nat.mul_div_cancel' (Nat.minFac_dvd z)
  have le : q ≤ r := Nat.minFac_le_div (by omega) np
  have lt : r < q^2 := by
    apply lt_of_mul_lt_mul_left' (a := q)
    rw [eq,← pow_succ']
    exact big
  refine ⟨?_,le,lt⟩
  change r.Prime
  by_contra nr
  have rp : 1 < r := lt_of_lt_of_le pq.one_lt le
  have l : q ≤ r.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime rp.ne').two_le
    ((Nat.minFac_dvd r).trans ⟨q,by rw [mul_comm,eq]⟩)
  exact lt.not_ge ((Nat.pow_le_pow_left l 2).trans (Nat.minFac_sq_le_self (by omega) nr))

private noncomputable def facPairs (X : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((range (primorial X+2)) ×ˢ (range (primorial X+2))).filter fun qr =>
    qr.1.Prime ∧ qr.2.Prime ∧ X^2 < qr.1 ∧ qr.1 ≤ qr.2 ∧ qr.2 < qr.1^2 ∧
      ∃ b : ℕ, (qr.1*qr.2)^2 = b^2 + 4*primorial X

private noncomputable def facDeep (X : ℕ) :=
  (facLive X (X^2)).filter fun s => facPair X s < (facPair X s).minFac^3

private noncomputable def facCode (X : ℕ) (s : Finset ℕ) : (ℕ × ℕ) × Bool :=
  let z := facPair X s
  ((z.minFac, z/z.minFac),decide (facD s ≤ facD (Nat.primesLE X \ s)))

private lemma fac_bounds {X : ℕ} {s : Finset ℕ} (hs : s ⊆ Nat.primesLE X) :
    1 < facPair X s ∧ facPair X s < primorial X+2 ∧
      ∃ b : ℕ, (facPair X s)^2 = b^2 + 4*primorial X := by
  have h := fac_decompose hs
  have pos := fac_pos hs
  have cp := fac_pos (sdiff_subset (s := Nat.primesLE X) (t := s))
  unfold facPair
  rw [← h]
  generalize facD s = a at *
  generalize facD (Nat.primesLE X \ s) = b at *
  refine ⟨by omega,by nlinarith,?_⟩
  rcases le_total a b with l|l
  · exact ⟨b-a,by nlinarith [Nat.sub_add_cancel l]⟩
  · exact ⟨a-b,by nlinarith [Nat.sub_add_cancel l]⟩

private lemma fac_deep_sub {X : ℕ} {s : Finset ℕ} (hs : s ∈ facDeep X) : s ⊆ Nat.primesLE X :=
  mem_powerset.mp (mem_sdiff.mp (mem_filter.mp hs).1).1

private lemma fac_code_mem {X : ℕ} {s : Finset ℕ} (hs : s ∈ facDeep X)
    (np : ¬(facPair X s).Prime) : facCode X s ∈ facPairs X ×ˢ (univ : Finset Bool) := by
  classical
  let z := facPair X s
  let q := z.minFac
  let r := z/q
  have sub := fac_deep_sub hs
  obtain ⟨pos,ub,disc⟩ := fac_bounds sub
  obtain ⟨pr,le,lt⟩ := fac_two_factors pos np (mem_filter.mp hs).2
  have pq : q.Prime := Nat.minFac_prime pos.ne'
  have eq : q*r = z := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have gt : X^2 < q := by
    by_contra! small
    have d : q ∣ facPair X s := Nat.minFac_dvd _
    exact (mem_sdiff.mp (mem_filter.mp hs).1).2 (mem_biUnion.mpr
      ⟨q,mem_filter.mpr ⟨mem_Ioc.mpr ⟨fac_rough sub pq d,small⟩,pq⟩,
        mem_filter.mpr ⟨mem_powerset.mpr sub,d⟩⟩)
  have rb : r < primorial X + 2 := lt_trans (Nat.div_lt_self (by exact lt_trans zero_lt_one pos) pq.one_lt) ub
  apply mem_product.mpr
  refine ⟨?_,mem_univ _⟩
  change (q,r) ∈ facPairs X
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (le.trans_lt rb),mem_range.mpr rb⟩,
    pq,pr,gt,le,lt, by change ∃ b : ℕ, (q*r)^2 = _; rw [eq]; exact disc⟩

private lemma fac_code_inj {X : ℕ} : Set.InjOn (facCode X) (↑(facDeep X)) := by
  intro s hs t ht e
  have hsum := congrArg (fun y : (ℕ × ℕ) × Bool => y.1.1*y.1.2) e
  simp only [facCode,Nat.mul_div_cancel' (Nat.minFac_dvd _)] at hsum
  have hflag := congrArg Prod.snd e
  simp only [facCode,decide_eq_decide] at hflag
  have a := fac_deep_sub hs
  have b := fac_deep_sub ht
  exact fac_product_inj a b (fac_ordered_sum hsum ((fac_decompose a).trans (fac_decompose b).symm) hflag)

private lemma fac_pair_bound (X : ℕ) :
    ((facDeep X).filter (fun s => ¬(facPair X s).Prime)).card ≤ 2 * (facPairs X).card := by
  have h := card_le_card_of_injOn (facCode X)
    (s := (facDeep X).filter (fun s => ¬(facPair X s).Prime))
    (t := facPairs X ×ˢ (univ : Finset Bool))
    (fun _ a => fac_code_mem (mem_filter.mp a).1 (mem_filter.mp a).2)
    (fac_code_inj.mono (filter_subset _ _))
  rwa [card_product,card_univ,Fintype.card_bool,mul_comm] at h

private lemma fac_quantitative {n X : ℕ}
    (loss : 9 * (facLive X (X^2)).card < n * (facDeep X).card)
    (pairs : n * (facPairs X).card ≤ 4 * (facLive X (X^2)).card) :
    (facLive X (X^2)).card < n * ((facDeep X).filter fun s => (facPair X s).Prime).card := by
  have bound := Nat.mul_le_mul_left n (fac_pair_bound X)
  rw [show n * (2 * (facPairs X).card) = 2 * (n * (facPairs X).card) by ring] at bound
  rw [← card_filter_add_card_filter_not (s := facDeep X) (fun s => (facPair X s).Prime),
    Nat.mul_add] at loss
  omega

/-- Whenever the two bounds hold, the prime count is at least a constant
    times the number of partitions divided by the number of primes. -/
theorem fac_rate : ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, ∀ n : ℕ,
    9 * (facLive X (X^2)).card < n * (facDeep X).card →
    n * (facPairs X).card ≤ 4 * (facLive X (X^2)).card →
    c * (Nat.primesLE X).powerset.card <
      n * (((Nat.primesLE X).powerset.filter fun s => (facPair X s).Prime).card : ℝ) := by
  obtain ⟨c,p,h⟩ := fac_power_sieve 2 (by decide)
  refine ⟨c,p,?_⟩
  filter_upwards [h] with X hx n loss pairs
  apply hx.trans_lt
  have sub : (facDeep X).filter (fun s => (facPair X s).Prime) ⊆
      (Nat.primesLE X).powerset.filter (fun s => (facPair X s).Prime) := by
    intro s hs
    obtain ⟨hs,pr⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨mem_powerset.mpr (fac_deep_sub hs),pr⟩
  exact_mod_cast (fac_quantitative loss pairs).trans_le (Nat.mul_le_mul_left n (card_le_card sub))

private lemma fac_tail {n X : ℕ} (hn : 1 ≤ n) (he : Nat.nth Nat.Prime (n-1) = X)
    (loss : 9 * (facLive X (X^2)).card < n * (facDeep X).card)
    (pairs : n * (facPairs X).card ≤ 4 * (facLive X (X^2)).card) :
    ∃ k : ℕ, k < 2^n ∧ (primorial' n / A019565 k + A019565 k).Prime := by
  have h := fac_quantitative loss pairs
  have pos := (Nat.mul_pos_iff_of_pos_left hn).mp (lt_of_le_of_lt (Nat.zero_le _) h)
  obtain ⟨s,a⟩ := card_pos.mp pos
  obtain ⟨b,p⟩ := mem_filter.mp a
  exact fac_output hn he (fac_decompose (fac_deep_sub b)) (by rw [add_comm]; exact p)

-- Reusing the prime enumeration and Lucas checker of @para1lel for A365021
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a365021.R1.lean
-- The balanced partitions follow the idea of @sdphadke for A103785.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a103785.R1.H1.lean
-- All partitions and recursive primality certificates were generated independently.

-- One gcd tests divisibility by all possible small factors at once.
private def pmTrial (p r : ℕ) : Bool :=
  Nat.beq (Nat.gcd r (if Nat.ble r p.sqrt then (r - 1).factorial else p.sqrt.factorial)) 1

private theorem pmTrial_iff {p r : ℕ} (hr2 : 2 ≤ r) (hr : r ≤ p) :
    pmTrial p r = true ↔ r.Prime := by
  have he : (if Nat.ble r p.sqrt then (r - 1).factorial else p.sqrt.factorial) =
      (min (r - 1) p.sqrt).factorial := by
    split <;> rename_i h <;> rw [Nat.ble_eq] at h
    · rw [min_eq_left (by omega)]
    · rw [min_eq_right (by omega)]
  rw [pmTrial, he, Nat.beq_eq, ← Nat.coprime_iff_gcd_eq_one]
  constructor
  · intro hc
    refine Nat.prime_def_le_sqrt.mpr ⟨hr2, fun m hm hmr hd => ?_⟩
    have hm' : m ≤ min (r - 1) p.sqrt :=
      le_min (Nat.le_sub_one_of_lt (hmr.trans_lt (Nat.sqrt_lt_self hr2)))
        (hmr.trans (Nat.sqrt_le_sqrt hr))
    have hone := Nat.eq_one_of_dvd_coprimes hc hd (Nat.dvd_factorial (by omega) hm')
    omega
  · intro hp
    exact hp.coprime_factorial_of_lt
      ((min_le_left _ _).trans_lt (Nat.sub_lt hp.pos Nat.one_pos))

-- Traverse odd candidates in reverse order, keeping the largest prime at the head.
private def pmOdds (p : ℕ) : ℕ → List ℕ :=
  Nat.rec (motive := fun _ => List ℕ) [2] fun i tail =>
    let r := 2 * i + 3
    if pmTrial p r then r :: tail else tail

private theorem pmOdds_spec {p k : ℕ} (hk : 2 * k + 1 ≤ p) :
    (pmOdds p k).Nodup ∧ (∀ r, r ∈ pmOdds p k ↔ r.Prime ∧ (r = 2 ∨ r ≤ 2 * k + 1)) := by
  induction k with
  | zero =>
    change [2].Nodup ∧ (∀ r : ℕ, r ∈ [2] ↔ _)
    refine ⟨by simp, fun r => ?_⟩
    rw [List.mem_singleton]
    exact ⟨fun h => ⟨h.symm ▸ Nat.prime_two, .inl h⟩, fun ⟨hr, h⟩ => by have := hr.two_le; omega⟩
  | succ k ih =>
    obtain ⟨hn, hm⟩ := ih (by omega)
    let q := 2 * k + 3
    have hq : pmTrial p q = true ↔ q.Prime := pmTrial_iff (by omega) (by omega)
    change (if pmTrial p q then q :: pmOdds p k else pmOdds p k).Nodup ∧
      (∀ r, r ∈ (if pmTrial p q then q :: pmOdds p k else pmOdds p k) ↔ _)
    split
    · rename_i ht
      refine ⟨List.nodup_cons.mpr ⟨?_, hn⟩, fun r => ?_⟩
      · rw [hm]; omega
      · rw [List.mem_cons, hm]
        constructor
        · rintro (rfl | ⟨hr, hr'⟩)
          · exact ⟨hq.mp ht, by omega⟩
          · exact ⟨hr, by omega⟩
        · rintro ⟨hr, hr'⟩
          have := hr.eq_two_or_odd
          by_cases h : r = q
          · exact .inl h
          · exact .inr ⟨hr, by omega⟩
    · rename_i ht
      refine ⟨hn, fun r => ?_⟩
      rw [hm]
      refine and_congr_right fun hr => ?_
      have := hr.eq_two_or_odd
      have h : r ≠ q := fun he => ht (hq.mpr (he ▸ hr))
      omega

private def pmPrimes (p : ℕ) : List ℕ :=
  if p < 2 then [] else pmOdds p ((p - 1) / 2)

private theorem pmPrimes_spec (p : ℕ) :
    (pmPrimes p).Nodup ∧ (∀ r, r ∈ pmPrimes p ↔ r ≤ p ∧ r.Prime) := by
  unfold pmPrimes
  split
  · refine ⟨by simp, fun r => ?_⟩
    simp only [List.not_mem_nil, false_iff]
    exact fun ⟨h, hr⟩ => by have := hr.two_le; omega
  · obtain ⟨hn, hm⟩ := pmOdds_spec (p := p) (k := (p - 1) / 2) (by omega)
    refine ⟨hn, fun r => ?_⟩
    rw [hm, and_comm (a := r ≤ p)]
    refine and_congr_right fun hr => ?_
    have := hr.eq_two_or_odd
    omega

private theorem pmPrimes_finset (p : ℕ) : (pmPrimes p).toFinset = Nat.primesLE p := by
  ext r
  rw [List.mem_toFinset, (pmPrimes_spec p).2, Nat.mem_primesLE]

private theorem pmPrimes_ok (p : ℕ) : (pmPrimes p).prod = primorial p ∧
    (∀ r ∈ pmPrimes p, r.Prime) ∧ (pmPrimes p).Nodup := by
  obtain ⟨h, hm⟩ := pmPrimes_spec p
  refine ⟨?_, fun _ hr => ((hm _).mp hr).2, h⟩
  rw [primorial_eq_prod_primesLE, ← pmPrimes_finset, List.prod_toFinset _ h]
  simp

private theorem pmPrimes_nth {p n : ℕ} (h : p ∈ pmPrimes p) (hs : (pmPrimes p).length = n) :
    Nat.nth Nat.Prime (n - 1) = p := by
  have hp := ((pmPrimes_spec p).2 p |>.mp h).2
  rw [← List.toFinset_card_of_nodup (pmPrimes_ok p).2.2, pmPrimes_finset,
    Nat.primesLE_eq_filter_range, ← Nat.count_eq_card_filter_range, Nat.count_succ, if_pos hp] at hs
  rw [← hs, Nat.add_sub_cancel]
  exact Nat.nth_count hp

-- Modular powering credit to @NickPlaysCrypto for A233549.

-- Modular powering adapted from A175257 and
-- https://github.com/lefttosolve2/open-math-agents/blob/efd9f219734fd1719e0741ccba32058836d4cb1f/proofs/OeisA233549.conjecture_1.R1.H1.R1.H1.lean#L240-L261 (via LTS Wiki).
private def pmLadder (a m : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
    (fun _ prev e => Nat.mod (Nat.mul (Nat.pow (prev (Nat.div e 4)) 4)
      (Nat.pow a (Nat.mod e 4))) m)

private def pmPow (a e m : ℕ) : ℕ := pmLadder a m (e.log2/2+1) e

private theorem pmPow_cast (a e m : ℕ) : (pmPow a e m : ZMod m) = (a : ZMod m)^e := by
  have step (d n : ℕ) (hn : n < 4^d) : (pmLadder a m d n : ZMod m) = (a : ZMod m)^n := by
    induction d generalizing n with
    | zero => rw [show n = 0 by simpa using hn, pow_zero]; exact Nat.cast_one
    | succ d ih =>
      rw [pow_succ] at hn
      change (↑((pmLadder a m d (n/4)^4 * a^(n%4)) % m) : ZMod m) = _
      rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, ih _ (by omega), Nat.cast_pow,
        ← pow_mul, ← pow_add]
      congr 1; omega
  apply step
  rw [show (4 : ℕ) = 2^2 from rfl, ← pow_mul]
  exact Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

private def pmProd : List ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ) 1 (fun x _ p => Nat.mul x p)

private theorem pmProd_eq (f : List ℕ) : pmProd f = f.prod := by
  induction f with
  | nil => rfl
  | cons p f ih =>
    change p * pmProd f = _
    rw [ih, List.prod_cons]

-- Only the leftmost leaf needs to verify the full power as well.
private def pmLeaf (N a : ℕ) (full : Bool) : List ℕ → Bool
  | [] => !full || a % N == 1 % N
  | [p] => (a % N != 1 % N) && (!full || pmPow a p N % N == 1 % N)
  | _ => false

-- Each child receives the parent base raised to the product of its sibling's factors.
private def pmTree (N : ℕ) : ℕ → ℕ → ℕ → Bool → List ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool → List ℕ → Bool) (fun a _ => pmLeaf N a)
    (fun _ go a n full f =>
      let cut := Nat.div n 2
      if cut == 0 then pmLeaf N a full f else
        let l := f.take cut
        let r := f.drop cut
        go (pmPow a (pmProd r) N) cut full l && go (pmPow a (pmProd l) N) (Nat.sub n cut) false r)

private def pmLucas (M g : ℕ) (f : List ℕ) : Bool :=
  pmTree (M+1) (f.length.log2 + 1) g f.length true f

private def pmCert (N a : ℕ) (full : Bool) (f : List ℕ) : Prop :=
  (full = true → (a : ZMod N) ^ f.prod = 1) ∧
  ∀ q : ℕ, q.Prime → q ∣ f.prod → (a : ZMod N) ^ (f.prod / q) ≠ 1

private theorem pmOne (a N : ℕ) : a % N = 1 % N ↔ (a : ZMod N) = 1 := by
  change a ≡ 1 [MOD N] ↔ _
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_one]

private theorem pmLeaf_ok {N a : ℕ} {full : Bool} {f : List ℕ}
    (hf : ∀ p ∈ f, p.Prime) (hc : pmLeaf N a full f = true) : pmCert N a full f := by
  match f with
  | [] =>
    refine ⟨fun ht => ?_, fun q hq hd => (hq.not_dvd_one (by simpa using hd)).elim⟩
    simpa [pmLeaf, ht, pmOne] using hc
  | [p] =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp hc
    simp only [pmCert, List.prod_cons, List.prod_nil, mul_one]
    constructor
    · intro ht
      simpa [ht, pmOne, pmPow_cast] using hr
    · intro q hq hd
      have he := ((Nat.dvd_prime (hf p (by simp))).mp hd).resolve_left hq.ne_one
      rw [← he, Nat.div_self hq.pos, pow_one]
      simpa [bne_iff_ne, ne_eq, pmOne] using hl
  | _ :: _ :: _ => simp [pmLeaf] at hc

private theorem pmMerge_ok {N a : ℕ} {full : Bool} {l r : List ℕ}
    (hl : pmCert N (pmPow a (pmProd r) N) full l)
    (hr : pmCert N (pmPow a (pmProd l) N) false r) : pmCert N a full (l ++ r) := by
  unfold pmCert at *
  rw [pmProd_eq, pmPow_cast] at hl hr
  rw [List.prod_append]
  constructor
  · intro ht
    rw [mul_comm, pow_mul]
    exact hl.1 ht
  · intro q hq hd
    rcases hq.dvd_mul.mp hd with h | h
    · rw [mul_comm, Nat.mul_div_assoc _ h, pow_mul]
      exact hl.2 q hq h
    · rw [Nat.mul_div_assoc _ h, pow_mul]
      exact hr.2 q hq h

private theorem pmTree_ok {N d a n : ℕ} {full : Bool} {f : List ℕ}
    (hf : ∀ p ∈ f, p.Prime) (hc : pmTree N d a n full f = true) : pmCert N a full f := by
  induction d generalizing f a n full with
  | zero => exact pmLeaf_ok hf hc
  | succ d ih =>
    let cut := Nat.div n 2
    let l := f.take cut
    let r := f.drop cut
    change (if cut == 0 then pmLeaf N a full f else
        pmTree N d (pmPow a (pmProd r) N) cut full l &&
        pmTree N d (pmPow a (pmProd l) N) (Nat.sub n cut) false r) = true at hc
    split at hc
    · exact pmLeaf_ok hf hc
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp hc
    have he : l ++ r = f := List.take_append_drop cut f
    rw [← he] at hf ⊢
    exact pmMerge_ok (ih (fun p h => hf p (List.mem_append_left r h)) hl)
      (ih (fun p h => hf p (List.mem_append_right l h)) hr)

private theorem pmLucas_ok {M g : ℕ} {f : List ℕ} (hp : f.prod = M)
    (hf : ∀ q ∈ f, q.Prime) (hc : pmLucas M g f = true) : (M+1).Prime := by
  subst M
  have ht := pmTree_ok hf hc
  apply lucas_primality (f.prod+1) (g : ZMod (f.prod+1))
  · rw [Nat.add_sub_cancel]; exact ht.1 rfl
  · rw [Nat.add_sub_cancel]; exact ht.2


-- A node (g, f) certifies 1 + ∏ f with Lucas witness g. Each factor must be
-- a prime proved earlier, or a small prime verified by exact trial division.
private def facKnown (seen : List ℕ) (q : ℕ) : Bool :=
  seen.contains q || (Nat.ble 2 q && Nat.ble q 65536 && pmTrial 65536 q)

private theorem facKnown_ok {seen : List ℕ} (hs : ∀ q ∈ seen, q.Prime)
    (q : ℕ) (hq : facKnown seen q = true) : q.Prime := by
  rcases Bool.or_eq_true_iff.mp hq with h | h
  · exact hs q (List.contains_iff_mem.mp h)
  rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff, Nat.ble_eq, Nat.ble_eq] at h
  exact (pmTrial_iff h.1.1 h.1.2).mp h.2

private def facRun (s : ℕ) : List (ℕ × List ℕ) → List ℕ → Bool
  | [], seen => seen.contains s
  | (g, f) :: rows, seen =>
    f.all (facKnown seen) && pmLucas (pmProd f) g f && facRun s rows ((pmProd f + 1) :: seen)

private theorem facRun_ok {s : ℕ} {rows : List (ℕ × List ℕ)} {seen : List ℕ}
    (hs : ∀ q ∈ seen, q.Prime) (h : facRun s rows seen = true) : s.Prime := by
  induction rows generalizing seen with
  | nil => exact hs s (List.contains_iff_mem.mp h)
  | cons row rows ih =>
    obtain ⟨g, f⟩ := row
    rw [facRun, Bool.and_eq_true_iff, Bool.and_eq_true_iff, List.all_eq_true] at h
    have hf : ∀ q ∈ f, q.Prime := fun q hq => facKnown_ok hs q (h.1.1 q hq)
    refine ih ?_ h.2
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hm
    · exact pmLucas_ok (pmProd_eq f).symm hf h.1.2
    exact hs _ hm

-- Check the stronger balance d ≤ e ≤ 2d as well. The factor 2 is attained
-- at n = 1, where the only possible unordered pair is {1, 2}.
private def facRow (n p d : ℕ) (rows : List (ℕ × List ℕ)) : Bool :=
  let ps := pmPrimes p
  let P := pmProd ps
  let e := P / d
  decide (p ∈ ps ∧ ps.length = n ∧ d ≤ e ∧ e ≤ 2 * d ∧ d * e = P) && facRun (d + e) rows []

private theorem facRow_ok {n p d : ℕ} {rows : List (ℕ × List ℕ)} (h : facRow n p d rows) :
    ∃ d e : ℕ, d ≤ e ∧ e ≤ 2 * d ∧ d * e = primorial (Nat.nth Nat.Prime (n - 1)) ∧
      (d + e).Prime := by
  obtain ⟨hc, hprime⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨member, len, hde, hed, he⟩ := of_decide_eq_true hc
  let e := pmProd (pmPrimes p) / d
  have prod : d * e = pmProd (pmPrimes p) := he
  rw [pmProd_eq, (pmPrimes_ok p).1] at prod
  rw [pmPrimes_nth member len]
  exact ⟨d, e, hde, hed, prod, facRun_ok (by simp) hprime⟩

private def facThrough (m : ℕ) : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ m →
  ∃ d e : ℕ, d ≤ e ∧ e ≤ 2 * d ∧ d * e = primorial (Nat.nth Nat.Prime (n - 1)) ∧
    (d + e).Prime

private theorem facNext {n : ℕ} (h : facThrough n) (p d : ℕ) (rows : List (ℕ × List ℕ))
    (hc : facRow (n + 1) p d rows) : facThrough (n + 1) := by
  intro m hm up
  rcases up.eq_or_lt with rfl | lt
  · exact facRow_ok hc
  exact h m hm (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem fac_balanced_rows : facThrough 144 := by
  have h0 : facThrough 0 := by intro n hn h; omega
  have h1 : facThrough 1 := facNext h0 2 1
      [(2,[2])] (by decide +kernel)
  have h2 : facThrough 2 := facNext h1 3 2
      [(2,[2,2])] (by decide +kernel)
  have h3 : facThrough 3 := facNext h2 5 5
      [(2,[2,5])] (by decide +kernel)
  have h4 : facThrough 4 := facNext h3 7 14
      [(2,[2,2,7])] (by decide +kernel)
  have h5 : facThrough 5 := facNext h4 11 42
      [(5,[2,2,2,2,2,3])] (by decide +kernel)
  have h6 : facThrough 6 := facNext h5 13 165
      [(2,[2,173])] (by decide +kernel)
  have h7 : facThrough 7 := facNext h6 17 714
      [(6,[2,2,3,7,17])] (by decide +kernel)
  have h8 : facThrough 8 := facNext h7 19 3094
      [(2,[2,2,3,3,173])] (by decide +kernel)
  have h9 : facThrough 9 := facNext h8 23 14858
      [(3,[2,2,2,2,1867])] (by decide +kernel)
  have h10 : facThrough 10 := facNext h9 29 79534
      [(3,[2,3,26813])] (by decide +kernel)
  have h11 : facThrough 11 := facNext h10 31 447051
      [(11,[2,2,2,2,2,2,3,3,5,311])] (by decide +kernel)
  have h12 : facThrough 12 := facNext h11 37 2698410
      [(2,[2,3,5,5,7,5189])] (by decide +kernel)
  have h13 : facThrough 13 := facNext h12 41 17395070
      [(3,[2,2,2,19,37,6203])] (by decide +kernel)
  have h14 : facThrough 14 := facNext h13 43 87940490
      [(3,[2,2,7,13,13,50023])] (by decide +kernel)
  have h15 : facThrough 15 := facNext h14 47 621762726
      [(17,[2,2,2,3,3,3,5,1091,1367])] (by decide +kernel)
  have h16 : facThrough 16 := facNext h15 53 5337799635
      [(5,[2,3,7,19,223,4019]),
       (3,[2,2,2,2,715197127])] (by decide +kernel)
  have h17 : facThrough 17 := facNext h16 59 38429994130
      [(6,[2,2,2,2,7,13,269,3137]),
       (7,[2,2,2,3,3,1228649969])] (by decide +kernel)
  have h18 : facThrough 18 := facNext h17 61 276073297665
      [(3,[2,2,2,13,6067,12917]),
       (5,[2,43,8150213657])] (by decide +kernel)
  have h19 : facThrough 19 := facNext h18 67 2380301543994
      [(2,[2,2,3,11,179,179,359]),
       (11,[2,1871,1518358909])] (by decide +kernel)
  have h20 : facThrough 20 := facNext h19 71 19361272670454
      [(3,[2,3,3,5,5,13,653]),
       (2,[2,5,31,3820051]),
       (5,[2,1453,1184215811]),
       (2,[2,7,3441331146767])] (by decide +kernel)
  have h21 : facThrough 21 := facNext h20 73 155079660553070
      [(3,[2,3,17,263,431]),
       (6,[2,3,23,11562007]),
       (2,[2,2,5,11,1595556967]),
       (7,[2,5,7,17,351022532741])] (by decide +kernel)
  have h22 : facThrough 22 := facNext h21 79 1700551196276570
      [(3,[2,2,2,12041]),
       (2,[2,7,7,96329]),
       (2,[2,3,3,3,9440243]),
       (7,[2,7,13,38723,509773123])] (by decide +kernel)
  have h23 : facThrough 23 := facNext h22 83 13380349103853485
      [(2,[2,2,5,61,2939]),
       (10,[2,2,2,3,23,3585581]),
       (2,[2,163,163,317,1979240713])] (by decide +kernel)
  have h24 : facThrough 24 := facNext h23 89 134106485765769066
      [(6,[2,3,5,7,7,149]),
       (2,[2,2,3,1063,219031]),
       (3,[2,2,2,2,5,5,61,4567,2793959437])] (by decide +kernel)
  have h25 : facThrough 25 := facNext h24 97 1479659755882377370
      [(2,[2,2,13,8263,14887]),
       (2,[2,2,11,6396586613]),
       (3,[2,3,281449810973]),
       (17,[2,2,2,3,3,5,19,263,1688698865839])] (by decide +kernel)
  have h26 : facThrough 26 := facNext h25 101 15039275624785510527
      [(21,[2,2,2,2,2,3,5,31,419]),
       (3,[2,2,2,2,5,7,929]),
       (2,[2,520241]),
       (5,[2,2,2,2,2,2,2,3,12253,1040483,6234721])] (by decide +kernel)
  have h27 : facThrough 27 := facNext h26 103 133946432190323826073
      [(2,[2,2,7,3181]),
       (2,[2,2,53,89069]),
       (22,[2,3,3,18882629]),
       (5,[2,2,2,2,2,2,2,3,179]),
       (2,[2,3,3,167,4457,68737,339887323])] (by decide +kernel)
  have h28 : facThrough 28 := facNext h27 107 1292723778179427770715
      [(3,[2,2,2,73,89,457]),
       (3,[2,3,277,23753033]),
       (2,[2,2,3,13,19,39477540847]),
       (2,[2,2,11,17,3121]),
       (2,[2,2,3,2334509,117011431070509])] (by decide +kernel)
  have h29 : facThrough 29 := facNext h28 109 15801492833262551938622
      [(2,[2,2,3,3,19,1609]),
       (11,[2,2,3,17,1100557]),
       (7,[2,2,2,3,13,224513629]),
       (3,[2,2,2,5,11833]),
       (5,[2,7,19,29,131,473321,70048252249])] (by decide +kernel)
  have h30 : facThrough 30 := facNext h29 113 145207387117894420980255
      [(7,[2,5,43,12601]),
       (5,[2,5418431]),
       (3,[2,3,3,3,5,19,79,131,10836863]),
       (5,[2,2,2,2,3,11,37,83,389,575333066309311])] (by decide +kernel)
  have h31 : facThrough 31 := facNext h30 127 1594912083857593484436726
      [(5,[2,23,61,61]),
       (7,[2,2,2,2,3,171167]),
       (23,[2,2,2,3,311,8216017]),
       (2,[2,2,3,151,10733]),
       (3,[2,2,2,2,5,71,607,19448197,61324350889])] (by decide +kernel)
  have h32 : facThrough 32 := facNext h31 131 19098900757833267662939890
      [(5,[2,2,3,11,2371,8663]),
       (3,[2,3,241,2711276437]),
       (3,[2,3,55201]),
       (2,[2,2,3,7,41,331207]),
       (2,[2,2,3,11,79,1140676909,3920505727903])] (by decide +kernel)
  have h33 : facThrough 33 := facNext h32 137 201995396443768847042414830
      [(2,[2,2,5,7,7,7,29,1021]),
       (2,[2,61,203117741]),
       (2,[2,2,13,149,151,8069]),
       (2,[2,2,3,41,809]),
       (2,[2,3,398029,9440310413,24780364403])] (by decide +kernel)
  have h34 : facThrough 34 := facNext h33 139 2905713591922412213064455333
      [(5,[2,3,43,47459]),
       (3,[2,2,2,13,61,1549,10091,12244423]),
       (5,[2,307,1697,5021,1214191316768672009])] (by decide +kernel)
  have h35 : facThrough 35 := facNext h34 149 27948251037767352260508000582
      [(13,[2,2,2,2,2,3,3,5,11,59,149]),
       (3,[2,2,2,487,9533]),
       (2,[2,5,5,37140569,139249441]),
       (3,[2,2,2,2,2,2,2,41,6121]),
       (2,[2,32123009]),
       (3,[2,2,2,64246019]),
       (2,[2,2,3,3,17,513968153,258590173583596451])] (by decide +kernel)
  have h36 : facThrough 36 := facNext h35 151 356298871445807456712476080605
      [(3,[2,2,2,5,29,383]),
       (6,[2,3,5,5,444281]),
       (3,[2,2,2,47,66642151]),
       (7,[2,2,2,2,2,3,3,25057448777]),
       (2,[2,2,3,107,2521,7216545247777]),
       (7,[2,5,7039,23359697171425229029]),
       (5,[2,7,29,1481,1644289083896621871351311])] (by decide +kernel)
  have h37 : facThrough 37 := facNext h36 157 5758784374683657238575396758470
      [(3,[2,3,547,3323]),
       (3,[2,3,3,10906087]),
       (5,[2,2,7,11497,12853,196309567]),
       (3,[2,2,2,7,17,139]),
       (2,[2,3,5,23,383,419,132329,812247784400991317])] (by decide +kernel)
  have h38 : facThrough 38 := facNext h37 163 58811277910061396811453735603398
      [(3,[2,3,31,3167]),
       (2,[2,3,589063]),
       (17,[2,2,2,2,2,3,5,3534379]),
       (2,[2,3,5,563,5861]),
       (2,[2,3,98992291]),
       (6,[2,3,3,227,4733]),
       (3,[2,3,349,19339039,593953747,1696501921]),
       (2,[2,2,31,31,40805485438496190102460248343])] (by decide +kernel)
  have h39 : facThrough 39 := facNext h38 167 711316218090593449587816159371203
      [(7,[2,5,5,43,47,79]),
       (2,[2,2,1289,5563,7982951]),
       (2,[2,3,3,3,3,3,5783]),
       (2,[2,2,3,5,24943]),
       (7,[2,2,2,3,5,1489]),
       (2,[2,2,3,178681,1496581,2810539,228973610465429])] (by decide +kernel)
  have h40 : facThrough 40 := facNext h39 173 12178591768527036819061715297106330
      [(2,[2,2,7,61,79,239,44519]),
       (2,[2,3,29,137,211]),
       (2,[2,227,5029819]),
       (3,[2,3,3,2283537827]),
       (3,[2,2,2,2,2,5,5,797]),
       (2,[2,637601]),
       (3,[2,3,103,139]),
       (2,[2,2,85903,1275203,41103680887,1435682012213])] (by decide +kernel)
  have h41 : facThrough 41 := facNext h40 179 123041141161778566360120228164706305
      [(6,[2,5,5,5,5,13,17]),
       (7,[2,3,5,5,8377,276251]),
       (3,[2,2,2,17,347123194051]),
       (11,[2,3,5,7,11,113]),
       (2,[2,2,71,261031,47208754390937]),
       (2,[2,3,2383,17209]),
       (2,[2,3,7,10103,246054283,3499717336347471997349])] (by decide +kernel)
  have h42 : facThrough 42 := facNext h41 181 1844364246620763446634772672370097202
      [(2,[2,7,59,55381]),
       (22,[2,2,2,3,5,59,61]),
       (7,[2,2,2,2,2,2,2,2,2,2,2,2,3,13,23,26627,431881,45744707]),
       (7,[2,3,5,7,11,11,11,50753]),
       (2,[2,3,29,14185971031,1932767337974199288926209])] (by decide +kernel)
  have h43 : facThrough 43 := facNext h42 191 27896518505076403803485174901070420486
      [(7,[2,2,2,3,5,5,43,641,5077]),
       (2,[2,2,5,1741,5651]),
       (3,[2,2,2,7,196767821,83962410601]),
       (10,[2,2,3,5,5,5,3533]),
       (2,[2,2,3,5,13,53,79]),
       (3,[2,3,3,3,3,5,5,3265861,5299501,925181632472499943577])] (by decide +kernel)
  have h44 : facThrough 44 := facNext h43 193 404516160271752970204342738648883450914
      [(7,[2,73,3863]),
       (3,[2,2,2,5,31,7481,563999]),
       (2,[2,2,3,73,4423,5231902883561]),
       (3,[2,2,2,683,1087]),
       (2,[2,3,3,5939369]),
       (2,[2,2,106908643]),
       (5,[2,2,2,3,89,4211,427634573,20271258853695505429]),
       (13,[2,2,2,3,479,77972241378930841636397033891482633])] (by decide +kernel)
  have h45 : facThrough 45 := facNext h44 197 5001257513913017262767458321000993254318
      [(2,[2,3,7,29209]),
       (6,[2,2,3,17,1049,3391,4937,1226779]),
       (2,[2,2,14723,32693]),
       (6,[2,3,10501,1925356157]),
       (2,[2,3,13,73,4229,121308990027943,4395040746085234429])] (by decide +kernel)
  have h46 : facThrough 46 := facNext h45 199 74032298745691333910586199443837755844010
      [(6,[2,2,2,5,7,137,641]),
       (11,[2,3,7,373,757,24588761]),
       (2,[2,2,3,7,291602100078283]),
       (2,[2,3,7,47,1997,15887]),
       (2,[2,43,2423]),
       (2,[2,2,5,31,113]),
       (2,[2,3,3,5,89,70061,208379,62627793187,24494576406575773])] (by decide +kernel)
  have h47 : facThrough 47 := facNext h46 211 1187293881596932977169216268968034901185922
      [(3,[2,2,2,2,2,2,2,2,5,257]),
       (2,[2,2,139,193]),
       (10,[2,2,2,2,2,2,3,17,2857,107309,328961]),
       (10,[2,2,2,3,5443]),
       (2,[2,2,7,11,677,130633]),
       (2,[2,3,5,3511]),
       (2,[2,2,17,1367]),
       (2,[2,2,92957,105331,27239070629,329185692742460353]),
       (3,[2,2,2,2,2,229,351181423697700347114690006174936053517])] (by decide +kernel)
  have h48 : facThrough 48 := facNext h47 223 18432853181732499422273274060428900492939065
      [(3,[2,2,2,2,5,31,4229]),
       (3,[2,2,11,103,10487921]),
       (5,[2,2,2,2,2,3,67,181,2141,47531257973]),
       (2,[2,2,3,8599,118473327513982129057]),
       (2,[2,2,151,1747]),
       (2,[2,13,13,197]),
       (2,[2,2,66587,1055189]),
       (12,[2,3,3,7,7,12653,281047479773,12225025719512787933133717])] (by decide +kernel)
  have h49 : facThrough 49 := facNext h48 227 257029868599989511385320123294637155470266715
      [(2,[2,3,269,1427]),
       (19,[2,31,1409]),
       (2,[2,2,373,2939,14401,87359,2303179]),
       (10,[2,2,2,2,2,2,2,3,13,43]),
       (7,[2,2,2,3,61,214657]),
       (2,[2,3,3,11,53,1231,314257849]),
       (2,[2,2,101,167,167,4059618718776787,12705635896703693213069])] (by decide +kernel)
  have h50 : facThrough 50 := facNext h49 229 3599021094677479576914612649466621406803089539
      [(6,[2,3,13,14029]),
       (2,[2,2,1094263]),
       (2,[2,4377053]),
       (5,[2,31,60161]),
       (3,[2,3,3,3,3,3,3,3,3,11,43,3729983,8754107]),
       (3,[2,2,7,7,211,202665524606088153787]),
       (5,[2,67,3733,8381435435609381688015173]),
       (2,[2,3,3,3,3,5,701]),
       (2,[2,2,3,11,19,23,64811,567811,4192578396471396126742325868407])] (by decide +kernel)
  have h51 : facThrough 51 := facNext h50 233 49173975986406524125567777447326596385028513930
      [(3,[2,2,2,2,2,7,593]),
       (3,[2,2,2,2,11,16699,132833]),
       (6,[2,3,3,3,349,390399374993]),
       (2,[2,5,5,19,37,41,1471]),
       (2,[2,2,3,7,13,13,67,2119931651]),
       (2,[2,2,5,61,61,79,887]),
       (3,[2,2,2,5214832661]),
       (6,[2,2,3,18793,41718661289,2016334831078933,7357466621118079])] (by decide +kernel)
  have h52 : facThrough 52 := facNext h51 239 896234765907337211033014727153679564465470479970
      [(2,[2,2,431,20393,29473]),
       (3,[2,2,2,5,19,167,1036197940637]),
       (2,[2,3,3,3,7,547,25183]),
       (3,[2,3,7,5206988179]),
       (3,[2,2,2,19,29,218693503519]),
       (3,[2,3,5,211,467]),
       (2,[2,2,5,31,43,1427,2956111]),
       (2,[2,73,112461754784021,964000963511753,131514242625648041])] (by decide +kernel)
  have h53 : facThrough 53 := facNext h52 241 14622459164965593715689894967306579966094700549085
      [(2,[2,149,409]),
       (2,[2,3,121883]),
       (2,[2,2,5,29,731299]),
       (2,[2,2,3,3,3,3,5,101]),
       (12,[2,3,5,5,163621]),
       (6,[2,3,3,24543151,424153421]),
       (2,[2,7,67,32411,187381106257852279]),
       (3,[2,2,2,2,2,2,2,2,11,21821]),
       (3,[2,3,17,223,61447937]),
       (3,[2,3,3,17,443]),
       (2,[2,2,135559]),
       (6,[2,3,103,12043,542237,1397694775003,5696670074758008701359523])] (by decide +kernel)
  have h54 : facThrough 54 := facNext h53 251 221816252405676544912883369466399037894794912026755
      [(2,[2,2,307,811]),
       (3,[2,3,3,3,5,1129]),
       (13,[2,2,2,3,5,304831,995909]),
       (3,[2,3,83,739,36430072365481]),
       (11,[2,2,2,3,3,139,467]),
       (3,[2,2,2,5,4673737]),
       (2,[2,2,11,13,73,186949481]),
       (3,[2,3,7806262528637]),
       (7,[2,3,7,191,193]),
       (3,[2,3,3,1548247]),
       (2,[2,2,5,5,13,241,27868447]),
       (2,[2,2,3,5,5,311,8731184445101,46837575171823,13407068092089048583])] (by decide +kernel)
  have h55 : facThrough 55 := facNext h54 257 3122571552202669965996179667281389191330575867296530
      [(2,[2,2,3,3,29,379]),
       (17,[2,2,2,2,3,3,3,3,5,395677]),
       (2,[2,2,3,7,23,2563986961]),
       (7,[2,2,3,23,347]),
       (5,[2,1931,95773]),
       (2,[2,7,83,1031,369875327,4953622808653]),
       (2,[2,7,29,163]),
       (7,[2,6781,66179]),
       (3,[2,2,2,897519599]),
       (13,[2,2,2,2,3,31,31,31]),
       (13,[2,2,3,43,269,2689,1429969,7180156793,2195043290612689865937837683])] (by decide +kernel)
  have h56 : facThrough 56 := facNext h55 263 48235306442403320008120672224302878914325201593493485
      [(6,[2,3,5,28669]),
       (6,[2,3,3,5,860071]),
       (2,[2,3,1193,77406391]),
       (2,[2,2,29,1559,554074946779]),
       (6,[2,5,41,100201129675301477]),
       (13,[2,2,2,3,17,79,149]),
       (2,[2,2,7,4802569]),
       (10,[2,109,163,134471933]),
       (5,[2,2,2,2,2,3,19,4778325667223]),
       (15,[2,3,8715666017014753]),
       (2,[2,257,317,1409]),
       (3,[2,2,2,2,2,151,509]),
       (6,[2,3,19,2459489,229579643,52293996102088519,41082463166873605571])] (by decide +kernel)
  have h57 : facThrough 57 := facNext h56 269 903958133182108598666360944941695960453742700027917534
      [(3,[2,3,23,37,53]),
       (10,[2,3,5,5,401,270619]),
       (3,[2,3,3,29837]),
       (2,[2,17,537067,16277732851]),
       (3,[2,2,2,31,31,811,297235927068992579]),
       (2,[2,5,101,1069,2539,24917,32771,1853256493725502522302473]),
       (11,[2,5,40939]),
       (2,[2,2,79,4093,409391,4148420355494619947474660070414328313655011])] (by decide +kernel)
  have h58 : facThrough 58 := facNext h57 271 14187944573126071149219514947175510202113522595182480581
      [(10,[2,2,2,3,7,13,13799]),
       (2,[2,3,3,5,5,30137017]),
       (12,[2,2,2,2,2,2,2,2,5,7,29,3307]),
       (13,[2,2,2,2,3,7,157,12553]),
       (2,[2,23,2647]),
       (5,[2,11,121763,662195857,859290881,13561657651]),
       (3,[2,2,2,11,4591]),
       (3,[2,3,5,17,404009]),
       (2,[2,2,223,1009,206044591]),
       (2,[2,5,5,7,7,13,13,23,185445901148549,20671760263184082327586906639838663])] (by decide +kernel)
  have h59 : facThrough 59 := facNext h58 277 257246437618627742587208184322841291388760595067974304395
      [(10,[2,2,2,2,3,3,41,67,131,53549]),
       (2,[2,17,2774877478993]),
       (2,[2,2,3,5,7,17,29]),
       (2,[2,1913,207061]),
       (2,[2,3,23,1489]),
       (6,[2,3,5,43,205483]),
       (7,[2,3,127,179]),
       (5,[2,29,136399]),
       (2,[2,2,29,7911143,265073071,792215387,94345834285763]),
       (3,[2,3,3,3,1993,59221]),
       (2,[2,2,977,1321,6373482463,18181463407692495577858073604915476447189])] (by decide +kernel)
  have h60 : facThrough 60 := facNext h59 281 3653912742489041351859803181904868581776613076901487761062
      [(3,[2,2,2,127,191]),
       (2,[2,3,3,194057]),
       (5,[2,1109,3493027]),
       (11,[2,157,7747533887]),
       (13,[2,2432725640519]),
       (19,[2,4865451281039]),
       (5,[2,2,2,3,67,251,947]),
       (2,[2,7,7,61,18119,49193,382216777,9730902562079]),
       (2,[2,5,19993]),
       (2,[2,2,3,3,12527,199931,19817839831983432016371458834790059]),
       (3,[2,3,3,5,14087]),
       (5,[2,2381,1267831]),
       (5,[2,6037411223]),
       (5,[2,241,12074822447,1786841499872181523628487098930767134437972989])] (by decide +kernel)
  have h61 : facThrough 61 := facNext h60 283 83454982640175971992763720035217740894243726545346720399514
      [(3,[2,2,2,61,389,8971]),
       (3,[2,2,2,12377]),
       (5,[2,3,99017]),
       (2,[2,2,3,7,2333]),
       (2,[2,2,3,19,195973,594103,1702982873]),
       (5,[2,467,673]),
       (7,[2,2,2,2,3,5,541]),
       (7,[2,5,41,129841,628583]),
       (5,[2,13,19,2213]),
       (5,[2,2,2,3,3,1063]),
       (5,[2,73,76537,1093223]),
       (2,[2,3,13,449,7591]),
       (11,[2,17,265852003,12216113277647,33462496574231,45206732067990144282637])] (by decide +kernel)
  have h62 : facThrough 62 := facNext h61 293 1226789611710101636045547860591956376654288639338392413256051
      [(6,[2,5,7,83,1439,27067]),
       (10,[2,2,2,2,3,3,3,7,23,23,10987]),
       (5,[2,2,2,2,2,2,3,19,31,83,353]),
       (5,[2,7,4987,3313365313,17575859953,226296089531]),
       (2,[2,2,3,101,443]),
       (2,[2,5,11,151,1949,536917]),
       (3,[2,2,2,2,2,2,5,7,47,241,7129,17381554980131,920090100339103520593440719176558463])] (by decide +kernel)
  have h63 : facThrough 63 := facNext h62 307 24678579792642116076833532828089158117883652761121894745769145
      [(13,[2,2,2,2,2,2,3,43,83]),
       (2,[2,2,13,61,61,12451,21839,32411,685249]),
       (2,[2,59,7219]),
       (3,[2,2,2,7,167,239,1511,851843,1168532609162853254319533]),
       (3,[2,3,5,109,787]),
       (5,[2,2,3,71,733]),
       (2,[2,2,624517,2573491]),
       (2,[2,7,19,6917]),
       (2,[2,3,3,7,1839923]),
       (17,[2,5,231830299,6428755515389,3361764283161960149927496301608265004153])] (by decide +kernel)
  have h64 : facThrough 64 := facNext h63 311 336687300933291350712880860545022664297832887235551948857940614
      [(2,[2,3,7,67,367]),
       (7,[2,7,83,229,4273,1032739]),
       (5,[2,139,313,1019,13267]),
       (3,[2,3,31,3307]),
       (3,[2,2,2,2,11071,615103,1176348618023,1174262200289207]),
       (2,[2,2,5,89,3541]),
       (11,[2,3,3,31,6302981]),
       (19,[2,2,2,3,7,7,7,13,73]),
       (5,[2,3,3,7812169]),
       (6,[2,2,2,7,19,23,503,140619043,3517063399,150506690562190832146167984341815107089])] (by decide +kernel)
  have h65 : facThrough 65 := facNext h64 313 6151753356532091412523545717708847004780697817555733842322977330
      [(2,[2,3,7,2671,4363]),
       (17,[2,2,2,3,3,5,489450067]),
       (7,[2,5,11,11,67]),
       (6,[2,2,3,5,5,61,81071]),
       (5,[2,827,2053]),
       (5,[2,109,839,3037,31751,3395663,1483599301,176202024121]),
       (2,[2,3,3,5,67,15655709346998678155408998314319264132503]),
       (3,[2,2,2,79,1499]),
       (5,[2,7,947369]),
       (7,[2,3,3,17,107,15767,24877,13263167,94403927362402029277116259835345162718993091])] (by decide +kernel)
  have h66 : facThrough 66 := facNext h65 317 103116736930745542884912704619723802678050603714220380649376258355
      [(2,[2,97,97,107,727]),
       (2,[2,2,79,10867]),
       (7,[2,3,3433973]),
       (2,[2,7,11,2833]),
       (7,[2,7,8627,436283,20603839,1463833403]),
       (2,[2,3,7,7,13,3011]),
       (5,[2,19,11508043,1589263558300622791851132359]),
       (13,[2,2,2,3,5,53,269,11083,46573,694993907955749812585309469870410607]),
       (6,[2,3,3,5,9743]),
       (2,[2,3,58043]),
       (3,[2,2,2,2,97,348259,876871,613736483374785578594503934283879962736687029692921])] (by decide +kernel)
  have h67 : facThrough 67 := facNext h66 331 2327897056839149225784996686819649124524276459203233411291093569705
      [(11,[2,2,3,3,3,7,293]),
       (6,[2,3,3617,221509]),
       (3,[2,3,3,103,457]),
       (2,[2,2,847279]),
       (3,[2,2,2,5,5,13,3389117,4807188319]),
       (5,[2,3,191,42359521500723239801]),
       (2,[2,5,5,7,7,101]),
       (3,[2,2,2,247451]),
       (5,[2,2,2,3,1979609,48544011639828832811947]),
       (38,[2,2,2,3,3,3,643]),
       (2,[2,2,3,3,5,11,138889]),
       (2,[2,2,3,3,47,275000221]),
       (2,[2,3,61,17443]),
       (3,[2,2,7,523,25339,6384139,465300373933,2306355896119437981456614129353]),
       (3,[2,3,5,5573]),
       (7,[2,43,139,167191,2542209000882933067587541073590049852124199205041615109477])] (by decide +kernel)
  have h68 : facThrough 68 := facNext h67 337 35892638628056119760632645242650846917645399349217906889315698565389
      [(3,[2,3,3,13,19,43,9467]),
       (2,[2,13,6143,1809882127]),
       (7,[2,2,2,3,5,37,73,1129]),
       (3,[2,3,3,3,5,29,61,97]),
       (6,[2,2,3,13,971]),
       (6,[2,2,3,11,63211,151477,46330111,365931481,289070753560187]),
       (10,[2,2,3,7,7,11,11,31]),
       (2,[2,2,3,29,199,3769,2205589]),
       (6,[2,2,3,3,7,29,83,419,575682522894133,6194133425899144353826882588753931737604269]),
       (2,[2,53,906263011835824383382994022472774772588414314523782430569954343533])] (by decide +kernel)
  have h69 : facThrough 69 := facNext h68 347 846831977377003746672695356237671356828132597901202347067229451304395
      [(13,[2,2,2,2,2,3,3,3,5,7,11,197]),
       (7,[2,2,2,2,2,2,3,3,3,5,5,151]),
       (3,[2,3,3,3,7,907]),
       (6,[2,2,3,3,3,7,179,42131,342847,6523201,65530081]),
       (3,[2,3,37,39293]),
       (19,[2,5,10399]),
       (22,[2,2,2,2,3,3,3,3,103991,8723047,835561484885915658266919120109]),
       (10,[2,7,7,29,11689]),
       (2,[2,23,23,691,33220139]),
       (11,[2,2,2,3,13,101,101]),
       (3,[2,2,2,2851,3182713,24286512779843,982307322630723954485671420579030731096869329])] (by decide +kernel)
  have h70 : facThrough 70 := facNext h69 349 13578219662855797837678921529844167073739794870051629782894661778182913
      [(5,[2,3,7,317,1783]),
       (3,[2,2,2,2,2,2,23738863]),
       (2,[2,3,3,5,7,107]),
       (7,[2,5,41,67411,1519287233]),
       (3,[2,2,2,13,241,1303,41990835382142831]),
       (2,[2,3,20743,42157]),
       (5,[2,59,5246775907]),
       (5,[2,3,37,9743]),
       (3,[2,2,2,2,5,2162947,619119557027]),
       (11,[2,5,11,107129823081030285521]),
       (17,[2,43,67,4919]),
       (3,[2,2,2,73,28343279]),
       (3,[2,2,2,16552474937,11784280538913331407311,1371353162317490374787753]),
       (14,[2,3,17,37,73,1181]),
       (3,[2,3,7,1123,325367863,2139958302646934126184420295464229956320786781450022459769])] (by decide +kernel)
  have h71 : facThrough 71 := facNext h70 353 227892745500384227641917308769955513087215829137639629456571954889411314
      [(3,[2,3,3,5,5,11,29]),
       (3,[2,2,2,2,143551]),
       (6,[2,2,3,3,7,43,43,103,2296817]),
       (2,[2,101,3541,110230320614149]),
       (2,[2,2,3,7,27733,62723]),
       (3,[2,3,53,41507]),
       (5,[2,2,3,3,13,13199227]),
       (2,[2,11,421,883]),
       (3,[2,3,5,7,83,701,2137,8178347,6177238237,146117744557,78845764189529725019]),
       (19,[2,3,3,5,4139]),
       (2,[2,3,1787,10429,372511,15197114596394484547853513428982746759627163411353376414671])] (by decide +kernel)
  have h72 : facThrough 72 := facNext h71 359 5434635361110663727500995284529047159071569485338496535844535445447331222
      [(11,[2,3,5,7057]),
       (5,[2,2,3,211711]),
       (2,[2,5,5,5,11,107]),
       (5,[2,294251]),
       (5,[2,2,2,2,3,588503,2540533]),
       (2,[2,2,13,71765342020753]),
       (3,[2,3,3,3,3,3,7,71]),
       (19,[2,2,2,3,7,661]),
       (7,[2,5,7,111049,241543]),
       (13,[2,5,17,1877617602491]),
       (21,[2,5,7,83,131,1723,319194992423471,3731797785079157]),
       (3,[2,2,2,2,2,2,2,41,139]),
       (2,[2,2,3,37,43,557,729473]),
       (5,[2,2,2,3,7,7,191]),
       (14,[2,2,2,2,3,3,224617]),
       (7,[2,2,2,3,3,11,32344849]),
       (2,[2,3,3,271,353,21577,25617120409,7757393873413,1562092968695310204305015030954382015911])] (by decide +kernel)
  have h73 : facThrough 73 := facNext h72 367 101015096195744418386408993923231247890529119496453165280369847870779980158
      [(3,[2,2,5,7,1493]),
       (2,[2,7,43,109,209021]),
       (2,[2,2,79,547]),
       (3,[2,2,2,2,5,5,199]),
       (6,[2,2,2,7,619,79601,172853,13715539979]),
       (2,[2,3,7,19,4759]),
       (5,[2,179,997]),
       (2,[2,7,19,356927,3797683]),
       (2,[2,2,5,49823]),
       (2,[2,2,3,19,79,1579,12433,996461,360561829637507,6541645892965118015508569]),
       (3,[2,3,47,149,3881]),
       (7,[2,2,2,3,3037]),
       (2,[2,2,72889,163071859,831088146327902353707569581558391704066882022429271386893]),
       (2,[2,2,3,467,39513735964727615186941154300848842152659209271107864358637914787029373])] (by decide +kernel)
  have h74 : facThrough 74 := facNext h73 373 1696795704643186398702097540684510231939995676174972109415646501687613148585
      [(3,[2,3,36677]),
       (5,[2,2,2,3,43,701,220063]),
       (2,[2,2,159200616217]),
       (2,[2,13,151,823,14549]),
       (11,[2,3,13,1657,3251,47009244803,636802464869]),
       (14,[2,2,2,3,6857]),
       (2,[2,2,5,7,6869,164569]),
       (3,[2,3,3,3,59,158259424541]),
       (7,[2,3,3,504214526587627]),
       (6,[2,2,3,7,11,67,9075861478577287,12578304113402941835429664698023]),
       (11,[2,23,79,163,277,457]),
       (6,[2,2,3,3,43,1039,14011]),
       (2,[2,3,61,22534900093,74983981439,7067352014646450586535080359343271696492507435730709])] (by decide +kernel)
  have h75 : facThrough 75 := facNext h74 379 29793637742227515095294379462191777655129881492618147218747958249998666762635
      [(2,[2,2,5,1129,25037]),
       (3,[2,2,2,2,31,113,569]),
       (3,[2,2,2,149,31891313,565335461]),
       (5,[2,2,2,2,3,37,3191]),
       (2,[2,7,59,397]),
       (11,[2,2,2,3,3,5,7,71,327923,5667217]),
       (6,[2,2,3,3,3,3,5,43]),
       (29,[2,2,2,3,5,7,23,1283,69661,332506860388065721,21490913843006349257]),
       (5,[2,13,41,151]),
       (3,[2,3,463,160967]),
       (2,[2,1033,5261]),
       (2,[2,2,7,7,16843]),
       (6,[2,2,3,5,53,139,3301229,10869227,447166327,12338971932467573725528134129041959076978592536521])] (by decide +kernel)
  have h76 : facThrough 76 := facNext h75 383 783648064891724349641343641394480951383422521589992557826530296047897049600405
      [(2,[2,3,211,457]),
       (2,[2,2,13,227,419,578563]),
       (6,[2,3,5,5,101,1451,52783]),
       (3,[2,2,2,7,1637]),
       (2,[2,2,91673,1160310214951,2861500856189]),
       (2,[2,43,2087]),
       (5,[2,2,3,3,3,3,29,179483,1217501292753010034454564237389]),
       (7,[2,5,11,31,127,3221]),
       (5,[2,1394918471]),
       (2,[2,2,3,23,631]),
       (5,[2,2,2,3,3,3,174157]),
       (3,[2,2,2,13,37617913,2789836943,2053221291417463146131624364169247778253]),
       (7,[2,53,283,467,7703]),
       (3,[2,2,5,11,47,107911835399]),
       (3,[2,3,5,5,433,1115808378025661,22410039243224131304027888826515084781141329761540613049209])] (by decide +kernel)
  have h77 : facThrough 77 := facNext h76 389 14087654443517480534047915890776129040471781647005337559903068471055763816740113
      [(6,[2,3,29,12613]),
       (3,[2,2,2,2,7,17,23,37,2194663]),
       (3,[2,3,15511,3556021237553]),
       (7,[2,2,2,3,59,83]),
       (7,[2,2,2,2,2,3,137,61559,117529,330944672494107499]),
       (7,[2,2,2,2,3,2707]),
       (6,[2,3,907,8329,11987,129937,31490807106072984023503792904929]),
       (13,[2,2,2,3,3,5,11,11,15451]),
       (2,[2,7,19,941]),
       (6,[2,2,3,73,19069,250307,673045561,2223199991267147220588740739800828741834256017719]),
       (6,[2,2,3,3,53,331]),
       (2,[2,2,631549]),
       (2,[2,1021,2526197,6256450550342063394700628882842346778039529134311838229593187346746573])] (by decide +kernel)
  have h78 : facThrough 78 := facNext h77 397 231942351404903127570938715495576038611209568263302776745360264954600839525272482
      [(2,[2,23,41,83]),
       (6,[2,2,3,7,156539]),
       (14,[2,7,37,773,13149277]),
       (3,[2,2,2,41,1181,5265154600679]),
       (3,[2,3,3,3,3,3,5,2039552407355822873]),
       (10,[2,2,3,5,5,5,5,17,47]),
       (2,[2,3,23071]),
       (3,[2,3,13,907,138427,5992501]),
       (7,[2,2,2,2,2,2,2,2,2,3,13,31]),
       (7,[2,2,2,2,3,3,43,241,619009]),
       (2,[2,5,923729798449,58685500371091543,4956112349874649581391]),
       (3,[2,2,2,19,2686685975850640098429607118199104739241396088385371]),
       (2,[2,2,5,5,1327]),
       (2,[2,132701]),
       (5,[2,2,2,3,3,547,265403,408376268329297294961300281966263920364692205434576393]),
       (3,[2,3,5,2389,4268606749102084897160196938487123246815981166232360164141430537]),
       (5,[2,2,2,2,2,3,12347]),
       (3,[2,3,3,7,1185313]),
       (2,[2,11,23,29,149349439,305931045708146424579471314581372123099301370183873252964016326586791])] (by decide +kernel)
  have h79 : facThrough 79 := facNext h78 401 4788968962954989677465935618474279155889070757161687116039662116131218916255846410
      [(5,[2,7,31,179]),
       (2,[2,47,89,77687]),
       (2,[2,2,3,11,37,83,12697,649929443]),
       (7,[2,3,5,5,13,23,1021,3345192227136505813]),
       (6,[2,3,3,3,3,153182540686200803713024051]),
       (37,[2,2,2,2,2,3,3,3,5,11,23]),
       (3,[2,3,3,1092961]),
       (5,[2,2,2,3,3,11,149,19673299]),
       (6,[2,2,3,5,29,263]),
       (2,[2,2,3,3,457621]),
       (2,[2,2,3,3,5,17,16474357]),
       (2,[2,2,3,50411532421]),
       (7,[2,3,43,604938389053,2321606668393,24815571591164530201509896263]),
       (2,[2,3,3,3,433,773,8991740752851838245868905924978826470393360661992576967]),
       (2,[2,23,2011]),
       (3,[2,3,92507]),
       (2,[2,3,7,67,555043]),
       (5,[2,2,2,2,2,2,2,2,3,227]),
       (2,[2,29,174337]),
       (5,[2,2,2,2,2,3,10111547]),
       (13,[2,3,3,3,970708513,1561891003,162519294004899440081572924195161853570260133106003165978570563])] (by decide +kernel)
  have h80 : facThrough 80 := facNext h79 409 93488145056684965657437367304912526454564164861703083239978385235545942107319400263
      [(2,[2,2,71,359]),
       (2,[2,2,3,73,101957]),
       (3,[2,2,2,41,127,6661,89314333]),
       (3,[2,3,1693,37483,24782102995139129]),
       (7,[2,5,5,5,7,11,239]),
       (3,[2,2,2,4600751,9435843061185554118694507]),
       (7,[2,2,2,3,109,2801]),
       (3,[2,2,2,2,2,2,53,383,7327417]),
       (2,[2,9519311211713]),
       (6,[2,7,19038622423427]),
       (11,[2,7,7,79,5309]),
       (10,[2,2,3,7,223,41102279]),
       (2,[2,2,7,769927890229]),
       (3,[2,2,7,19,131,1201,1289]),
       (2,[2,29,59,83,193]),
       (2,[2,2,3,54817019]),
       (3,[2,2,2,2,2,5,657804229]),
       (5,[2,2,3,105248676641,107889418589,21557980926413,266540713927979,347295715196739994377102974198057])] (by decide +kernel)
  have h81 : facThrough 81 := facNext h80 419 2201745351235758268052873495672960009572846805593034113320978387181649389263382895218
      [(5,[2,2,2,3,3,199,13367]),
       (3,[2,2,5,29669]),
       (2,[2,2,3,5,7,23,139,167,1063,593381,191522377]),
       (5,[2,3,157,983]),
       (5,[2,457,617,925987,27089115296417395135222981]),
       (2,[2,3943,5147]),
       (2,[2,2,3,3,5,11,11,383,40589243]),
       (2,[2,2,31,1567]),
       (3,[2,2,2,47,2741,12959,194309,338584911902821,14145915875321210133983880551291858687]),
       (2,[2,2,3,71,83]),
       (2,[2,2,3,157,70717]),
       (2,[2,149,133230829]),
       (2,[2,2,3,3,37,8179,39702787043,12429680320712698537165225120781704261208114160453982080791721991193])] (by decide +kernel)
  have h82 : facThrough 82 := facNext h81 421 43715784017614202926825931906753623545931185972068954546965208760870094248702892892034
      [(14,[2,2,2,2,2,3,5,211]),
       (2,[2,2,3,11,101281]),
       (2,[2,3,367,13369093]),
       (2,[2,2,13,11777,17117]),
       (3,[2,2,2,2,2,10482519269,29438742787]),
       (2,[2,3,3,13,13,53,9874950032635592406497]),
       (3,[2,3,3,5,7,1999]),
       (2,[2,3,13,1259371]),
       (3,[2,3,7,13,67,101,98230939]),
       (11,[2,3,5,37,613]),
       (2,[2,2,223,680431]),
       (2,[2,3,71,606944453]),
       (2,[2,3,258558336979,362941905260299,1592098693961706021329885323]),
       (5,[2,11,15313]),
       (3,[2,2,2,2,17,73,336887,896431062430466267774550997201165551960436117193555299]),
       (2,[2,2,3,5,29,479]),
       (2,[2,2,11,59,833461]),
       (11,[2,4987,2163664757]),
       (3,[2,2,2,2,11617]),
       (3,[2,2,2,577,185873,21580392286319,5996432006708871992539849052583829481526234300581035402266213329])] (by decide +kernel)
  have h83 : facThrough 83 := facNext h82 431 1075334780305920917356908444479742355236383731880324274572346617265940363179958129875130
      [(2,[2,2,3,3,21871]),
       (2,[2,2,3,3,5,5,787357]),
       (2,[2,2,3,708621301]),
       (2,[2,3,67,773]),
       (10,[2,3,3,3,3,3,3,3,37,310747,8503455613]),
       (3,[2,3,3,5,11,5867,427644505484349170419]),
       (5,[2,2,2,2,2,2,3,433]),
       (2,[2,3,5,5,5,1907,83137]),
       (3,[2,3,5,7,118906694251]),
       (2,[2,2,3,24970405792711]),
       (2,[2,2,53281,299644869512533]),
       (3,[2,3,883,2879,42223,52453]),
       (2,[2,23,127,1621]),
       (2,[2,7,13,9469883]),
       (3,[2,3,109,5209,1723518707]),
       (5,[2,3,3,3,7,23,8243,5871487049875003,33781041754871899,63861513169989083093,2483900410539909817019790271])] (by decide +kernel)
  have h84 : facThrough 84 := facNext h83 433 20932735324077376643937731084580049671938641050899127091469617150809207724525371770203495
      [(3,[2,3,199,283]),
       (5,[2,2,3,337903]),
       (2,[2,2,4054837]),
       (6,[2,3,17,16219349]),
       (2,[2,2,211,1654373599]),
       (2,[2,2,67,137,12113]),
       (3,[2,2,2,151,317,487]),
       (2,[2,186489833]),
       (13,[2,5,29,372979667,444740909,1396291317557]),
       (3,[2,2,2,5,19,547]),
       (2,[2,3,3,11,31,2477,415721]),
       (5,[2,2,2,3,13,521,8363]),
       (2,[2,2,3,7,7,1359422377,6320549748547,67168596177726073653175152143591]),
       (5,[2,3,41,83,89,5743,16547,339353916774322167259174506726483857095469072421988788253]),
       (2,[2,2,5,4787,58602231729547803691254760348311151607321934758560444316556173165806627]),
       (3,[2,2,2,2,7333]),
       (3,[2,2,5,7,117329]),
       (2,[2,16426061]),
       (10,[2,2,3,5,5,853,32852123,5610577665786906725400730755747309654885002033784576938867088018894326468981])] (by decide +kernel)
  have h85 : facThrough 85 := facNext h84 439 490816088739603201558985180800761337788071501984722365026860563280581579579073077005382315
      [(5,[2,41,20323]),
       (3,[2,3,11,17,23,1666487]),
       (2,[2,3,3,3,7,661]),
       (2,[2,3,5,23,249859,43005363523]),
       (2,[2,2,3,7,19,47]),
       (5,[2,3697,4721,75013,7414241215900347331]),
       (5,[2,19414074531364359752380778003423]),
       (3,[2,2,2,13,37,257]),
       (2,[2,2,5,988937]),
       (2,[2,58193]),
       (3,[2,2,2,116387]),
       (3,[2,3,3,47,101]),
       (3,[2,3,85447]),
       (5,[2,2,3,13,512683,931097,19778741,38828149062728719504761556006847]),
       (7,[2,2,2,3,3,127,1013,1259]),
       (5,[2,2,2,2,3,11661955849]),
       (23,[2,2,2,3,1093,559773880753]),
       (5,[2,2,2,3,3,3,37,17891]),
       (3,[2,2,2,5,19,142984873]),
       (37,[2,5,5,181,563]),
       (17,[2,2,2,2,3,11,5095151,108668503481,14683988439912697,57189167470055359456295897652158101372548568744270813]),
       (2,[2,2,245500553929852175421096247149472389594656556895669053187300601140611434899633257849600049])] (by decide +kernel)
  have h86 : facThrough 86 := facNext h85 443 9773375059815726378221596765619116565657775967735606109105165015965940307155252868103080054
      [(2,[2,43,26951]),
       (3,[2,2,2,2317787]),
       (2,[2,3,3,18542297]),
       (3,[2,2,2,2,2,2,2,2,7,1459,333761347]),
       (2,[2,2,3,7,1579,12911,872628387049217]),
       (2,[2,2,227,2897]),
       (6,[2,3,5,2467,5779,2630477]),
       (5,[2,2,2,2,3,11,11,17]),
       (2,[2,3,5,2161,98737,1125064982407831,1494344171132304562960933]),
       (2,[2,2,11,8243]),
       (3,[2,3,13,823,362693]),
       (5,[2,3,3,3,3,3,19,23282714443]),
       (3,[2,2,2,2,383,29669]),
       (2,[2,2,3,181811633]),
       (2,[2,2,3,3,5,2617]),
       (2,[2,2,13,471061]),
       (2,[2,2,43,29131,33413,24495173,2181739597,214992585166663,10761782005936242955133453457400453221998864526331])] (by decide +kernel)
  have h87 : facThrough 87 := facNext h86 449 216627782220854745768954047051572826562715517231211657549973091391349560136272200405049954390
      [(2,[2,3,3,17,461]),
       (3,[2,2,2,5,11,2027,141067]),
       (3,[2,3,44773,125814835961]),
       (3,[2,2,2,2,13,33798645902891119]),
       (7,[2,3,5,7,7030118347801352753]),
       (2,[2,2,5,5,17,43,107]),
       (6,[2,3,7,7821701,1476324853038284078131]),
       (3,[2,2,2,101,601,17497]),
       (2,[2,71,811]),
       (5,[2,115163]),
       (13,[2,2,2,3,3,101,230327,8496683177]),
       (2,[2,2,11,61,32633]),
       (2,[2,1103,44741,87586973,14231417051303768089,484989606332044783712455474903]),
       (2,[2,3,3,17,1151,6353,59666599796936187927123498299060205490706368831687007963445910787]),
       (2,[2,3,11,17,53,79,79]),
       (2,[2,5,107,32783]),
       (2,[2,2,3,3,7,35077811,371127307,133507878548650378603149095022710128363834447795677729437991603678366813067])] (by decide +kernel)
  have h88 : facThrough 88 := facNext h87 457 3635817629885668761356632171603343884153118042272461731245193010383332459524170643487397421299
      [(2,[2,2,5,5,59,1103]),
       (5,[2,7,19,787,6507701]),
       (2,[2,2,11,1362335142743]),
       (2,[2,13,59942746280693]),
       (5,[2,13,8171]),
       (5,[2,2,2,3,19,212447]),
       (10,[2,2,2,3,3,19,96875833,1558511403298019]),
       (3,[2,3,3,3,206543499714388527812763337]),
       (14,[2,2,2,3,11,19,71,773]),
       (2,[2,2,3,19037,275293129]),
       (2,[2,3,3,3,3,3,5,577,62889063561277,11153348984576980501889220199]),
       (7,[2,2,2,2,2,2,2,3,523,18089]),
       (15,[2,3,53,89,3632850049]),
       (37,[2,2,2,3,7,1201]),
       (3,[2,2,2,2,2,7,31,15473,201769]),
       (7,[2,5,10939]),
       (5,[2,109391]),
       (17,[2,13,218783]),
       (3,[2,3,5,54401]),
       (3,[2,2,2,2,59,503,1632031,5688359,21678971741729,102816922086799,983473146447510088697040780565132666985130199531])] (by decide +kernel)
  have h89 : facThrough 89 := facNext h88 461 96447220875827606076129727355205618201020301247869124723080053438234407812032428705373414115490
      [(2,[2,31,821,13903]),
       (2,[2,19,1811]),
       (5,[2,2,2,3,3,67,68819]),
       (7,[2,331982857,707690507]),
       (19,[2,5,29,313,469882232771276999]),
       (3,[2,2,2,2,2,2,2,5,7,7,1039]),
       (2,[2,2,5,11701,32583041]),
       (2,[2,2,3,3,7625083254821,42651210268648813199231]),
       (7,[2,3,5,5,617]),
       (13,[2,3,3,3,19,197,92551]),
       (2,[2,3,18706593223]),
       (10,[2,3,3,3,7,112239559339]),
       (10,[2,2,2,3,23909]),
       (2,[2,2,573817]),
       (5,[2,7,2295269]),
       (2,[2,19,97,32133767]),
       (2,[2,2,7,7,257,967,118445065163,42426553430143,11707885051823647813067681018912735437]),
       (3,[2,3,3,29,14303]),
       (3,[2,2,2,2,2,37,607,7466167,2865819560704942041070179695721948531280006998908377369459484012724893]),
       (2,[2,2,149,283,1181]),
       (2,[2,3,3,41,89,199196909,15377542497193707470519407160083173115628181402921804843132849676367448421326308129])] (by decide +kernel)
  have h90 : facThrough 90 := facNext h89 463 1615953380861925654936236215013981725528375523097678117028647007199398098416671387457845795546963
      [(7,[2,5,39163]),
       (3,[2,2,2,2,2,391631]),
       (11,[2,3,1319,12532193]),
       (5,[2,2,2,2,2,2,3,281,641]),
       (2,[2,2,3,37,283,577,34583233,99179775403]),
       (17,[2,2,2,3,7,7,733]),
       (3,[2,2,2,71,862009]),
       (6,[2,2,2,7,103,489621113,248676032588164403817450397]),
       (5,[2,139,1109]),
       (2,[2,2,11,308303]),
       (3,[2,3,421,13565333]),
       (17,[2,3,5,29,31,31687]),
       (10,[2,2,3,3,7,854598391,34266031159]),
       (7,[2,2,2,2,3,3,3,419,14821]),
       (5,[2,3,761,27197]),
       (5,[2,2,2,3,3,3,11,277]),
       (2,[2,2,7,41,59]),
       (14,[2,2,3,3,3,17,59,541,67733,658153,124181503,2682719569,7379491163798190822589,702294582795727968506902162377858974249])] (by decide +kernel)
  have h91 : facThrough 91 := facNext h90 467 34383968378930887353699857254923768938654951865411740080035928764679615296235036351969221455289530
      [(6,[2,3,3,7,41,257,1753]),
       (2,[2,11,73,2327391487]),
       (3,[2,3,101,3737790728123]),
       (11,[2,5,43,4177]),
       (5,[2,1796111]),
       (5,[2,3592223]),
       (3,[2,3,3,5,373,631,56713,7184447,2265101181242539]),
       (3,[2,2,2,2,5,5,19549887992946032522320653707441431]),
       (2,[2,2,23,101,769,1879]),
       (5,[2,7,71,431,13426484693]),
       (2,[2,3,23,43,27449,5752094013266903,7819955197178413008928261482976572401]),
       (3,[2,2,2,2,2,73,101,131,197]),
       (6,[2,3,3,13,47,401]),
       (2,[2,2,73,4410199]),
       (3,[2,2,5,1063,4733]),
       (7,[2,2,2,2,2,3,37,3821]),
       (6,[2,3,13572193]),
       (3,[2,2,2,13,81433159,100623581,1287778109,6088800353,7326630839441070758999558585696818653726911510616798439987699]),
       (2,[2,48956625255397338961581400469006726780937975469152002740768037135467362816459662160503634041456969])] (by decide +kernel)
  have h92 : facThrough 92 := facNext h91 479 916605380730271003466648938171785758151953621484039694723176226892156144145278252767498057042782411
      [(2,[2,3,3,5081]),
       (2,[2,2,91459]),
       (2,[2,2,5,365837]),
       (2,[2,3,16871,7316741]),
       (7,[2,2,2,3,3,3,17,83,269,3793,7481,15287,740644424467]),
       (2,[2,3,3,79,1499,2137]),
       (3,[2,3,23,4555182187]),
       (2,[2,3,5,4139]),
       (2,[2,3,3,3,53,124171]),
       (5,[2,7,19,23,37]),
       (2,[2,2,11,229,226367,355377403,628615141807,26339502379386975950685697134409]),
       (3,[2,2,2,2,71,307,13420957067452395368627008714276703152229922291339651079347989]),
       (2,[2,2,5,31,7919]),
       (2,[2,2,3,373,6653,4909781]),
       (2,[2,2,3,13,31,6703]),
       (2,[2,2,5,1123,1933,2137,32415709,146207523916669,4680585619188157789599406543121428777746489858949285993224769859729])] (by decide +kernel)
  have h93 : facThrough 93 := facNext h92 487 18211829458664154659623360784413065722502597158537424256924879393043756365065081760626603977803500885
      [(3,[2,2,2,2,5,5,12511]),
       (2,[2,2,3,3,7,151,7451,5004401]),
       (13,[2,3,31,577]),
       (2,[2,2,5,5,107323]),
       (2,[2,10732301]),
       (5,[2,2,3,21464603]),
       (5,[2,7,389,257575237,1418875055514253]),
       (2,[2,101,239,41351]),
       (2,[2,2,3,3,7,2039,1996343579]),
       (3,[2,3,7,61,1025777228510413,1990333710586431822280225607]),
       (3,[2,2,2,5,13,4159]),
       (11,[2,2,2,3,3,3,3,5,50647,2162681]),
       (2,[2,19,59,354887906926681]),
       (2,[2,2,3,31,5113]),
       (2,[2,2,3,3,5,887,2207,1902037]),
       (3,[2,3,31,1213]),
       (2,[2,2,225619]),
       (19,[2,5,5,163,902477]),
       (2,[2,23,6967]),
       (2,[2,31,320483]),
       (3,[2,3,3,5,1259,19869947,7355187551,670220054915941,795658687329618803,5230679111482775405563928575231738311566460343])] (by decide +kernel)
  have h94 : facThrough 94 := facNext h93 491 366874863748415652117755221383473421503261208736451697464868717204788535566805542415034019320376543865
      [(7,[2,31,1721]),
       (5,[2,106703]),
       (3,[2,2,2,2,53,61,1297,213407]),
       (2,[2,373,14317735132913]),
       (7,[2,2,2,3,3,5,131,601,10681030409153099]),
       (3,[2,2,2,2,37,67,5683]),
       (2,[2,225410513]),
       (11,[2,5,11,1091]),
       (6,[2,2,3,7,16127,64693,120011,450821027,302734153851491749452841]),
       (3,[2,3,3,5,19,53]),
       (2,[2,2,90631,1435412756926234377049070966023726873593439485949]),
       (5,[2,2,2,2,3,13,101,3769]),
       (5,[2,23,237537457]),
       (5,[2,10926723023]),
       (5,[2,29,21853446047,520371574291926191305337402886785561122588056204175277]),
       (17,[2,2,2,3,3,3,3,5,7,263,8923]),
       (2,[2,7,89,823]),
       (2,[2,2,37,37,13219,1025459,53224267321,659570903144501552465048703352813277936563732677343785858945241103]),
       (3,[2,3,3,3,101,2281,32353,2605862663288261631993845313677959884474030962161804638437583455463585853660418698302654749])] (by decide +kernel)
  have h95 : facThrough 95 := facNext h94 499 8817708865182514566618758915385278589908473541199905855760479319934244062944896949127635135671496126638
      [(3,[2,3,3,5,61,83,397]),
       (2,[2,3,180900991]),
       (7,[2,5,7,173,6089]),
       (2,[2,13,73737791,1085405947]),
       (2,[2,2,31,10391,2080921358621120003]),
       (3,[2,3,2681233875841575185945453]),
       (2,[2,2,25423]),
       (7,[2,2,3,3,101693]),
       (12,[2,3,5,7,17,43,3187,3660949]),
       (2,[2,5,7,1423]),
       (3,[2,3,13697,99611]),
       (19,[2,5,19,19,223]),
       (6,[2,2,3,7,13,13,103,805031,8186231203,1791069399515131,16087403255049451115672719]),
       (3,[2,2,2,5,11,2819]),
       (2,[2,3,3,17,1240361]),
       (3,[2,2,2,587,379550467]),
       (2,[2,1801,1782368993033,277650326329792935943126340582930232628148045444661347436732877]),
       (2,[2,2,3,3,5,12791]),
       (3,[2,2,2,2,2,2,5,19,149,193,2302381]),
       (3,[2,3,3,19841]),
       (5,[2,2,2,7,1601,357139,402554188135361,1782540947865692208619457057697349410570444671752835103140536534221329955479483])] (by decide +kernel)
  have h96 : facThrough 96 := facNext h95 503 226657900688783576743631703071293107788864054299950653084060328053057372275033703297707381060423269134874
      [(2,[2,61,30593]),
       (10,[2,3,5,61,3732347]),
       (2,[2,1259,6830195011]),
       (13,[2,17198431037699]),
       (2,[2,13,53,181]),
       (2,[2,7,249419]),
       (7,[2,2,2,3,5,3491867,34396862075399]),
       (2,[2,2,5,7,2657]),
       (2,[2,5,7,11,197,389,371981]),
       (5,[2,7,7,127,137]),
       (5,[2,1705103]),
       (2,[2,3,7,43,809,3410207]),
       (3,[2,2,2,5,167,4982496578179,21949635379211,14413112110156473591961]),
       (23,[2,2,2,3,3677,10529519339542283539967433264218250796103980941580121]),
       (2,[2,2,3,3,5,17,19,439]),
       (7,[2,2,3,13,19,43,25523461,929209022675927437835046050700732196254584110132562518009]),
       (2,[2,2,3,5,23,2693]),
       (2,[2,2,11,113,859,3716341]),
       (11,[2,19,31,1031]),
       (3,[2,2,2,1214519]),
       (7,[2,2,2,2,2,3,11,3541,6427,44963,9716153,15872299161269,3022731958765382950616898283632883832802536195055893911069818620058349])] (by decide +kernel)
  have h97 : facThrough 97 := facNext h96 509 5248132663443636158190759984971125954674198093179669086872298155682727284688256997426651398383324551106330
      [(3,[2,2,2,7,151,1091]),
       (5,[2,139,1709]),
       (5,[2,475103]),
       (2,[2,5,5,46499,950207,9225497]),
       (3,[2,2,2,2,2,2,839,2683,6551]),
       (7,[2,3,3,3,5,7,101]),
       (7,[2,2,2,3,23,829,190891]),
       (5,[2,2,3,7,83,181]),
       (2,[2,2,1261933]),
       (2,[2,2,59,5047733]),
       (2,[2,1191264989]),
       (3,[2,2,5,2382529979,87353248729,943778776769,20380818193227281051]),
       (2,[2,3,11,23,307]),
       (2,[2,2,5,5,1123,466027]),
       (2,[2,2,67,52334832101,80064363018179769203196694732376988155242555371786581]),
       (2,[2,2,6961,31729]),
       (3,[2,2,11,883462277]),
       (7,[2,2,2,3,3,3,353]),
       (2,[2,3,41,47,76249]),
       (2,[2,2,103,181]),
       (3,[2,3,7,18743,74573,881590939,38872340189,1122961538882427090944973525107623015402503542027789221542676230509]),
       (2,[2,2,5,47,1667,3203,2259137668284409772462962994117422227127237765309800158287540718445925709082231857873320727831083])] (by decide +kernel)
  have h98 : facThrough 98 := facNext h97 521 94582075764220225892510085162724897355863724133592989979902145565076037851900841210003565135066122336490985
      [(5,[2,2,2,2,3,7607]),
       (3,[2,2,2,2,2,2,2,2,365137]),
       (3,[2,3,31,179,93475073]),
       (2,[2,17,6529]),
       (2,[2,3,221987]),
       (2,[2,2,1331923,3112159080463]),
       (6,[2,3,3,19,5297,16580625035710081397]),
       (2,[2,7,23,421,431,23531]),
       (11,[2,3,3,13,467]),
       (5,[2,2,2,2,3,3,19,449,109279]),
       (2,[2,2,5,134245317457,1374850960883,30037029218441454996688879]),
       (3,[2,3,3,4157]),
       (2,[2,3,11,173,227,74827]),
       (2,[2,2,11,39569]),
       (2,[2,3,3,13,1741037]),
       (19,[2,2,2,3,41,407402659,193943053723,110877069879996899474402734881042739788959193614981]),
       (3,[2,3,3517,34301]),
       (3,[2,3,3,97,723819703]),
       (3,[2,2,2,7,14723]),
       (3,[2,2,2,5,13,347,824489]),
       (3,[2,3,3,19,41,1289,9239,148770795161,1263789201439,8620549055156700244037034480452869480286080257093588089853136252577471929])] (by decide +kernel)
  have h99 : facThrough 99 := facNext h98 523 2746513124063667734413533987411600307521946965858566955334818169687559052217684947555119472708139251393278595
      [(17,[2,2,2,2,2,2,2,3,3,11,19,491]),
       (7,[2,2,2,2,2,3,19,181,118217089]),
       (13,[2,5,233,383]),
       (2,[2,3,5197,892391]),
       (2,[2,3,3,14561,56921]),
       (3,[2,3,7,347,409]),
       (5,[2,2,2,3,3,3,7,18583,30029,5960767,14918880259,27826536163,39028662630817]),
       (3,[2,3,5,7013]),
       (2,[2,2,3,53,71,28661,210391]),
       (6,[2,2,3,5,13,17,272291422861357]),
       (6,[2,2,2,5,11,3371]),
       (3,[2,2,2,2,2,349,1483241]),
       (2,[2,16564835489]),
       (2,[2,2,3,5,17,23,33129670979]),
       (2,[2,7,173,9319]),
       (13,[2,39419]),
       (3,[2,2,2,2,2,59,487,15817,78839,22570619,777222081167341,3610584267141593821,81487253639704707935828116323362587849272830431211593])] (by decide +kernel)
  have h100 : facThrough 100 := facNext h99 541 59877728437090620367427542287101348705758129098330848084288879660455149185089408525067631731574300203952705866
      [(3,[2,2,2,53,89,17483]),
       (3,[2,2,5,659738489]),
       (11,[2,5,23,193,13194769781]),
       (3,[2,3,5,585715830578591]),
       (3,[2,2,2,11,29,89,17571474917357731]),
       (3,[2,2,2,2,2,11,13,157]),
       (2,[2,2,718433,3990973955029626726569]),
       (2,[2,2,5,37,257]),
       (21,[2,2,3,5,5,647,190181,11468989565735199272196585509]),
       (2,[2,3,3,5,17,17,541,423367795883070779553688614648171738901]),
       (3,[2,3,3,43,149]),
       (2,[2,2,5,5,115327]),
       (23,[2,2,2,2,3,3,5,11,11532701]),
       (3,[2,3,79,1063,91338991921,5957381836667000998119569509046430288488920411]),
       (3,[2,3,13,631,12491,29429]),
       (17,[2,3,3,71,997,3347]),
       (2,[2,2,5,23,31,1051]),
       (2,[2,14987261]),
       (3,[2,2,2,2,2,5,17,59]),
       (2,[2,3,11,160481]),
       (2,[2,2,7,48767,10591747,29974523,4264633603,18092420596303,274172099237918180020497950134920202600336600432344732705688723]),
       (11,[2,5,1511,9170765901739652543487635028954000674895784641378595895306118529917421419670205811559124663041457339765693])] (by decide +kernel)
  have h101 : facThrough 101 := facNext h100 547 1601830322621490976968087934182210492184160810590126173849305307605272053552622911009371219946521769120055462130
      [(3,[2,2,2,2,2,257,379,21577]),
       (6,[2,2,3,7,11,3517]),
       (6,[2,2,3,5,5,7,3249709,67253264993]),
       (3,[2,3,3,5,2089]),
       (5,[2,2,2,2,3,239,751,188011,458962435106987777701]),
       (5,[2,2,3,743428961596717074959770073024593]),
       (2,[2,3,5981,11047]),
       (5,[2,2,2,3,1423,396432643]),
       (3,[2,3,11,13538967623737]),
       (2,[2,2,3,131,773]),
       (2,[2,587,1215157,893571863166643,8921147539160604899517240876295117]),
       (2,[2,2,7,7,1297]),
       (6,[2,2,2,5,5,13,19,3637,254213]),
       (3,[2,3,5,13417]),
       (2,[2,59,402511]),
       (2,[2,2,3,17,107,641]),
       (3,[2,2,7,17,101,103]),
       (6,[2,2,3,5,11,11,13,17]),
       (2,[2,2,3,10369]),
       (2,[2,2,5,5,23,4091,124429,1604461,4951829,13991749,47496299,45673890441401,11372362563279720746270553687382180894737240705832633163459])] (by decide +kernel)
  have h102 : facThrough 102 := facNext h101 557 33392577529631497907868453581623357858528894930131726278994784516346195943551993456271677878727176417480829040098
      [(7,[2,2,2,2,3,3,3,3,5,71,677,1289]),
       (3,[2,3,97,2273]),
       (3,[2,3,3,1322887]),
       (2,[2,2,3,3,23811967]),
       (5,[2,11,857230813,401490192241]),
       (19,[2,2,2,2,3,17,17,17,23,127,7571734805938131882527]),
       (2,[2,7,107,6841]),
       (3,[2,2,2,5,11,2357]),
       (2,[2,11,97,1037081,10247819]),
       (2,[2,2,23,359,389,2609]),
       (5,[2,11,17,113,733]),
       (6,[2,2,3,3,11,3217]),
       (2,[2,2,3,137,389]),
       (2,[2,2,43,53,83,179,639517,1273933,30978047,33520150229,22679764415107427,5215728220305493272163003011409]),
       (10,[2,2,3,5,5,5,5,17,19,53,6379]),
       (3,[2,2,2,5,7,11,37,353,821,819015757501,13553379664518692659069861420983756962343154708159282223369877380402550911463555917789]),
       (3,[2,2,2,2,2,17,383,366614944834388948623623468568108413825301171939323782912028055904238103562868186860892311316794147114659721])] (by decide +kernel)
  have h103 : facThrough 103 := facNext h102 563 838522989806080307281148263088533155156900836975172369811007055250014390830197543176234695504717818987763854811247
      [(2,[2,42821]),
       (7,[2,5,17,17,211,18911,85643]),
       (3,[2,3,13,2389,987612696627671]),
       (10,[2,3,3,5,1213,4817]),
       (7,[2,5,7,41,977]),
       (10,[2,3,3,5,7,13,23,2579,2803991,525871891,184033725114993469483]),
       (3,[2,3,3,3,3109]),
       (5,[2,2,2,2,3,167887,131830855282847137860395730576551272730227291]),
       (2,[2,2,3,1669,2909]),
       (3,[2,3,58261453]),
       (3,[2,2,2,5,151,349568719]),
       (15,[2,3,3,3,5,5,17,197]),
       (2,[2,3,3,1907,4521151]),
       (3,[2,2,2,7,43,47,61]),
       (3,[2,3,41,6903737]),
       (3,[2,3,7,7,337]),
       (3,[2,3,3,99079]),
       (2,[2,2,3,3,1783423]),
       (2,[2,2,3,7,73,83]),
       (5,[2,7,5189]),
       (15,[2,3,5,223,3301,72647,508957,64203229,1698319303,155193029227,2111395062761,1062368966441825156830476384926662249193264121797617]),
       (2,[2,2,7,31,67,30993007600104823632789917284781904137568964696897937637053879990236079496631608389180588565063340945815795631])] (by decide +kernel)
  have h104 : facThrough 104 := facNext h103 569 16618463166252250555679702861086735135648359758660339893353858861137042056558809677844204375454603413352418520922930
      [(3,[2,3,7,19,29,101,3463]),
       (14,[2,2,3,7,11,269,2551,29101,8094215347]),
       (7,[2,47,149354178495400308546733]),
       (3,[2,2,2,11,197,11171]),
       (5,[2,2,2,3,3,3,193660457,14039292778567629003392903]),
       (2,[2,17,587272864778108677051961215435920937]),
       (11,[2,5,193,1567]),
       (2,[2,2,5,61,3257,3024311,19967277402455695019766681324821311859]),
       (3,[2,3,389,1039,10009,17099]),
       (7,[2,2,2,2,3,5,1877]),
       (2,[2,2,3,450481]),
       (2,[2,7,383,5405773]),
       (15,[2,3,3,3,13,23,23]),
       (6,[2,3,5,11,371359,28985754827,415028385416167,239951179941220371856406275898527212863101670217461]),
       (2,[2,3,7,13,373]),
       (2,[2,2,1453,203659]),
       (2,[2,2,17,1183666109]),
       (3,[2,2,2,43,379,80489295413]),
       (2,[2,2,7,13309]),
       (6,[2,3,3,11,13,229,54319,372653,10493872378765289,353747352876497390955540620279002621209436564322562481203112465319618233082529939031])] (by decide +kernel)
  have h105 : facThrough 105 := facNext h104 571 380715905389750275957183741224901925696478924385373268158040119357270240753115101898761196358837832941226537284163030
      [(3,[2,2,2,11,13,4621,11257]),
       (2,[2,2,31,2659]),
       (2,[2,2,3,17,329717]),
       (5,[2,2,2,2,2,3,67262269,59509274969]),
       (2,[2,2,3,5,727,31721]),
       (3,[2,2,2,2,2,2,2,5,37,1383670021,384261970652145087457]),
       (19,[2,2,2,3,3,5,5,43,449,2803,5087]),
       (7,[2,7,139,263,495532492788601]),
       (2,[2,5,5,2909]),
       (3,[2,2,2,145451]),
       (2,[2,23,59,1163609]),
       (5,[2,2,2,3,3,3,3158034827]),
       (2,[2,5,7477]),
       (6,[2,3,3,3,131,197,883,8641,74771,682135522633,253612538744220414599,12590461089961557851966040949816961]),
       (19,[2,3,7,17,853]),
       (11,[2,2,2,3,5,609043]),
       (3,[2,2,2,2,2,103,317]),
       (10,[2,2,2,3,7,1307]),
       (7,[2,3,7,7,421,14639,20347,219577,1044833,73085161,1731698187327907165635329357476987306117295911178128553039887307181197410425112106119])] (by decide +kernel)
  have h106 : facThrough 106 := facNext h105 577 9694540708997242022849429420268753426145383104548511403019623310650499920617657480554625914626297671067278157362916295
      [(2,[2,11,48871]),
       (2,[2,2,619,15551,1075163]),
       (3,[2,2,2,23321]),
       (2,[2,2,11,2333]),
       (2,[2,3,3,13,102653,186569,41398372896989]),
       (2,[2,3,3,3,7,401]),
       (6,[2,3,5,283,409,151579]),
       (3,[2,2,2,2,526344435391]),
       (6,[2,2,2,5,65203]),
       (2,[2,2,3,3,31,2608121]),
       (2,[2,2,2910663037]),
       (7,[2,2,2,2,2,3,3911]),
       (2,[2,2,3,375457,11642652149,8421510966257,185528340222833025308094283]),
       (2,[2,2,107,191]),
       (5,[2,499,81749]),
       (5,[2,81585503]),
       (5,[2,2,2,3,11,19,163171007]),
       (2,[2,3,3,3,11,349,818465771113]),
       (7,[2,2,2,2,2,3,3,3,31,21247]),
       (2,[2,2,3,3,7,7,7,17]),
       (2,[2,2,209917]),
       (19,[2,2,2,2,2,3,5,5107,839669,569079649,169672865146351579,81958434006048296307856522052760638096373194247883547797]),
       (5,[2,53,1993,2539,16288995939105427126549815509519236029716412404951227947584073154919548700723246868844619962081]),
       (3,[2,3,3,5,8737157807718873648383778088346527488756041993834928558413068245340902815300757493339658502107292753023]),
       (7,[2,2,2,2,3,197,233]),
       (10,[2,2,2,3,227,2683,2203249,786344202694698628354540027951187473988043779445143570257176142080681253377068174400569265189656347772071])] (by decide +kernel)
  have h107 : facThrough 107 := facNext h106 587 227723052573501378639752976330244920356946133080630854763277128499299731086141903343299808333489680213765337822243139430
      [(3,[2,3,79,653]),
       (2,[2,499,503,1471,309523]),
       (2,[2,5,47,109,228562051316003]),
       (2,[2,3,5,5,7,2621]),
       (2,[2,71,2752051]),
       (6,[2,2,3,390791243]),
       (2,[2,2,5,7,7,7,7,431,647,4689494917,11709233888918833691]),
       (13,[2,5,5,5,3187]),
       (2,[2,2,53,796751]),
       (2,[2,3,271,168911213]),
       (2,[2,2,53,54361,274649632339,735289318443740566522564406776214121581]),
       (15,[2,3,5,5,61,73,349]),
       (7,[2,139,263,3019,14207,233114551,2327343983549681884978983118297184057448809715796876550189]),
       (3,[2,3,7,11,19,37,37,109,1701359138090691271263423677271652027669409582672062714077346068887046494275319]),
       (3,[2,3,3,3,13,229,557]),
       (3,[2,3,29,2399,89542207]),
       (5,[2,3,3,3,7,1187]),
       (5,[2,7,7,7,11,448687]),
       (6,[2,2,3,3,3,5,19,107,1997,3385792103,37377245299183,2228545577853482488336791846426132677424682459274599285118892403689068224087575250908223])] (by decide +kernel)
  have h108 : facThrough 108 := facNext h107 593 6794703356203096402937830981294834046902811770420985574650695588031483942722157957194736719562647096567630994281845295430
      [(3,[2,3,41,5801]),
       (2,[2,5,37,41,26459,1427047]),
       (11,[2,2,2,2,2,3,17,29,572792448812411]),
       (21,[2,3,3,3,1429]),
       (5,[2,11,73,163,77167]),
       (2,[2,3,20200622927,27109121017393787809]),
       (5,[2,11,11,13,41]),
       (5,[2,2,2,3,8537,128987]),
       (7,[2,3,3,3,3,7,7,26183,26427888457]),
       (3,[2,3,3,43,47,293,2087,5492789620741930879,3285726789328695094811150981659]),
       (3,[2,2,2,419,41443]),
       (2,[2,3,5,53,59]),
       (3,[2,3,67,93811,138916937,401470188721334619885025788849561666232158816665213409219079]),
       (5,[2,2,2,2,2,3,19,3169,2103237515126200512960463385800398183655178627753930950390732252490625478507]),
       (2,[2,23,73,199]),
       (2,[2,2,3,11,811,6827,668243]),
       (2,[2,3,19,3697]),
       (2,[2,2,6217,421459]),
       (11,[2,3,163,229]),
       (2,[2,2,293,409,2179,223963,10480842413,488381389764973,12157251266233311272242796248553066403461948194146425899581732446852452865892957793])] (by decide +kernel)
  have h109 : facThrough 109 := facNext h108 599 131184859973788895143575448371474958109284057994927941039496155920095969378159152907925252690403841837896319597705724347135
      [(3,[2,2,2,2,17257]),
       (7,[2,3,11,276113]),
       (2,[2,2,9103,18223459]),
       (2,[2,663552589109]),
       (3,[2,3,3,5,7,193]),
       (2,[2,2,457,121591]),
       (5,[2,2,2,2,3,19,2503]),
       (7,[2,2,2,3,17,29,7237,2282737,222268349,1327105178219]),
       (5,[2,3,13577]),
       (2,[2,3,81463]),
       (5,[2,2,2,2,3,3,3,3,7,23]),
       (19,[2,2,2,2,3,3,79,208657,488779]),
       (2,[2,2,41,4547]),
       (2,[2,2,3,745709]),
       (3,[2,2,2,5,1051,8948509]),
       (2,[2,43,1847]),
       (2,[2,2,3,5,158843]),
       (3,[2,2,2,2,9530581]),
       (14,[2,5,7,17,317]),
       (6,[2,3,59,2141,377231,152489297,376195318361,1160205929918929,57657469660135848363187631830611049]),
       (5,[2,3,13,37,67,20011]),
       (2,[2,2,3,7,3869366983]),
       (3,[2,2,2,557,325026826573]),
       (6,[2,2,3,1448319539209289,1097161887722925562388333687032464282771331914734968468695993517515117071435677639]),
       (5,[2,3,47,3163]),
       (2,[2,5,197,311,891967]),
       (2,[2,19,5939]),
       (3,[2,2,2,5,79,113,443,225683,546481421891,19068491995978334694830766631292651004992141981302393498371408939352782836639664516393479500664053])] (by decide +kernel)
  have h110 : facThrough 110 := facNext h109 601 3083102814286459083770265358610513382122581946255692714878138534644449167688899222816052293904845620902796423306261183581830
      [(3,[2,2,2,2,2,2,2,2,2,5,37,229]),
       (3,[2,2,2,21690881]),
       (2,[2,3,3,3,3,173527049]),
       (2,[2,2,3,109,1103,28111381939]),
       (2,[2,3,1427,2053]),
       (2,[2,2,19,17577787]),
       (6,[2,3,149,1335911813]),
       (3,[2,3,5,54269]),
       (3,[2,3,23741,1628071,1194305160823,40556965396561837]),
       (11,[2,2,2,3,3793,18869]),
       (2,[2,2,3,5,1717682809]),
       (5,[2,2,3,61,103060968541]),
       (7,[2,5,18583]),
       (6,[2,2,3,11,185831,75440628972013,11233222472244837123841570681960635743767]),
       (2,[2,2,7,19,433]),
       (2,[2,230357,20787475761992288174414633527846668582051494734557153863194933]),
       (5,[2,3,3,7,677]),
       (2,[2,2,3,3,3,5,15289,85303]),
       (3,[2,3,3,14831,704266686181]),
       (6,[2,3,3,5,5,269,1783]),
       (2,[2,3,641,215832151]),
       (7,[2,2,11,13,19,67,127,149]),
       (5,[2,2,2,3,587,1319]),
       (5,[2,3,59,3671,18583,18582073,13778895989,830090452747,188009626009507399,9577081108210515053987263471148350069111272345136764584927990362163])] (by decide +kernel)
  have h111 : facThrough 111 := facNext h110 607 93780513702687055886971856947159694997578610751598593341208195507872557435832824690541298818721774802544304283705364456475330
      [(3,[2,2,2,11177]),
       (3,[2,3,3,89417]),
       (7,[2,2,2,3,359,41149,1609507]),
       (2,[2,2,5,7,7,33721,60413]),
       (11,[2,5,8599]),
       (3,[2,3,3,85991]),
       (2,[2,3,5,1547839]),
       (3,[2,2,2,107,46435171]),
       (3,[2,3,39748506377]),
       (2,[2,7,7,41,12107,238491038263,1996443037541,570634264126489]),
       (3,[2,3,2591,4751]),
       (3,[2,2,83,881]),
       (3,[2,2,2,13,2029,292493,73859047]),
       (3,[2,2,2,2,11,83,4057]),
       (17,[2,2,2,2,3,47381]),
       (29,[2,2,2,3,3,3,3,3,3,3,5]),
       (2,[2,2,3,87481]),
       (2,[2,5,59,251]),
       (7,[2,2,2,2,3,3,5,131,148091,1049773,2274289,59264657,4558632295477827737,13217012725440339513088628175696459488642903363]),
       (2,[2,2,7,59,277,557]),
       (14,[2,5,131,254885429]),
       (2,[2,2,641,1523]),
       (2,[2,2,3,13,13,37]),
       (3,[2,3,59,107,491,75037,3904973,333899911991,119079541431796919046205143827169439046258475393871098265514974309536328825956370888345851800881])] (by decide +kernel)
  have h112 : facThrough 112 := facNext h111 613 2555086987167216829641792990556299771550823718791923184593148692192204011418375838900704466205175249608100318891066957246523205
      [(13,[2,5,5,5,5,59]),
       (5,[2,73751]),
       (3,[2,2,2,2,7,41,101,44777,147503]),
       (2,[2,3,3,5,5,14323,28627]),
       (5,[2,2,3,3,54059,184511034451,3063226423283153]),
       (5,[2,227,433]),
       (6,[2,7,13,9661,196583]),
       (3,[2,2,2,2,2,345652282067,1099947486810310274237031341934373]),
       (2,[2,2,3,3,11,14143]),
       (5,[2,7,461,5600629]),
       (2,[2,3,5,5,19,23,9479]),
       (3,[2,3,13,43,61,73]),
       (2,[2,2,3,7,191,14935363,621348451,36146459567,12166379487035044129099727379808621491161247713]),
       (2,[2,3,19,67,131]),
       (13,[2,2,2,2,2,3,3,7,11,11,109,1000579]),
       (2,[2,5,7,29,179]),
       (22,[2,2,2,2,2,3,3,5,5,23]),
       (2,[2,2,5,13,165601,363371]),
       (5,[2,3,97,821]),
       (2,[2,2,3,11,2593,477823]),
       (5,[2,3,11,563,607,52919,163547345149,15645396252461,26604419044897,65477302658185361116104841879573529430256305897373663713726048843860410837813])] (by decide +kernel)
  have h113 : facThrough 113 := facNext h112 617 53411484221663990029638698804269671687533958537741598241818806268987967354536564588583751319997403484043908232377863660874526430
      [(10,[2,5,7,7,7,11,5381]),
       (19,[2,2,3,37,1553,203025131]),
       (3,[2,2,2,2,2,2,2,2,2221]),
       (11,[2,5,7,137,12781,568577,139992324628693]),
       (11,[2,2,2,2,3,3,457]),
       (2,[2,11,29,65809,9756115989019903433802999191]),
       (3,[2,3,3,2213,409621671283460106397940324059211123]),
       (3,[2,3,5,11,11,1619]),
       (2,[2,2,3,7,2677,5876971]),
       (2,[2,11,15439]),
       (3,[2,2,2,5,29,339659]),
       (2,[2,7,394004441,1321542714829,16316869653905349878255554868574615873583]),
       (3,[2,3,6299,118945276938482671603717258582100496143327603296670119397475419]),
       (5,[2,2,2,2,3,2239]),
       (10,[2,2,2,2,2,3,7,8737,107473]),
       (19,[2,23,631002355873]),
       (7,[2,29026108370159]),
       (5,[2,5449,24659]),
       (3,[2,3,268733783]),
       (5,[2,2,2,2,2,3,7,7,1612402699]),
       (3,[2,3,3,29,12323]),
       (2,[2,467,6432607]),
       (3,[2,3,641,2341]),
       (10,[2,2,3,31,269]),
       (2,[2,2,7,13,29,349,1223,2797,100069,9003487,6008054939,7584742296097,58052216740319,4495417796613014090590890070851906151240923438994350492508185985687])] (by decide +kernel)
  have h114 : facThrough 114 := facNext h113 619 1241009854815388994435743689911464023704901551943855786070592619575108447967634882519916005119083615803019253381654813417781567930
      [(3,[2,3,23,41,61,349]),
       (5,[2,7,11,120453163]),
       (3,[2,2,5,7,157,5273]),
       (2,[2,2,5,17,115900541,18549787103]),
       (6,[2,3,3,3,3877]),
       (2,[2,47,209359]),
       (2,[2,7,19679747]),
       (3,[2,2,2,275516459]),
       (2,[2,5,97,131,251,2204131673,730976322628657725821]),
       (2,[2,2,47,71,751]),
       (6,[2,2,3,3,3,5,4339,10024349]),
       (2,[2,2,23,3253,5507]),
       (2,[2,3,3,3,211,1648112933]),
       (3,[2,2,2,2,2,2,2,2,13,127]),
       (2,[2,2,17,541,422657]),
       (7,[2,2,2,2,3,15548705717,18778598758603,23487651167941,51387512628320116860834588197167765811]),
       (2,[2,2,3,307,1303]),
       (12,[2,3,5,11,4800253]),
       (11,[2,5,13,13,13,1584083491,16915928803346459790948094727122742656120032966526695747890925261238120848049]),
       (3,[2,2,2,2,17,2531,9349]),
       (3,[2,2,2,29,67,193,6436150769,588713470844305899803752052450210125991261118376215754759955663667676462932003769885526231]),
       (5,[2,3,3,17,1171,28657]),
       (2,[2,2,643,40531]),
       (7,[2,2,2,3,5,2339,104245733,10268548183,11367115661896450726971496819142473007844833521013568648876121699729422717059229430650420003831415954426889])] (by decide +kernel)
  have h115 : facThrough 115 := facNext h114 631 30220686766188862756623312322567220415396276793974420690463766441305647500307682025137699656740596543262744028837844803474139501545
      [(2,[2,3,7,523,4931]),
       (6,[2,3,3,5,5,108314347]),
       (5,[2,2,3,13,17,103]),
       (2,[2,2,7,7,13,273157]),
       (3,[2,3,107,211]),
       (2,[2,5,23,31,1153,135463,696004037,48741456151]),
       (5,[2,7,71,199]),
       (3,[2,3,419,197807]),
       (2,[2,2,31,53,71,497286799]),
       (5,[2,3,11,19,23,41,73]),
       (5,[2,3,11,67,86324107,232039987854989,37778941427709563078920505425091]),
       (5,[2,19,19,41,41,43331]),
       (3,[2,2,2,193,37379]),
       (3,[2,2,7,11,57713177]),
       (2,[2,2,71,389]),
       (3,[2,3,7,2957,110477]),
       (3,[2,3,64627]),
       (7,[2,5,387763]),
       (5,[2,3877631]),
       (2,[2,7,7,43,5227,7755263,13720580539,17775658517,52590054743,3346289043498925173392168029651990367233783666392563664847]),
       (3,[2,2,2,2,2,13,17,17,1979]),
       (2,[2,5,7,237923297,7331769823564395870038185490132966489120931855795219807305279350625668291573330306087305139227953677523]),
       (2,[2,3,3,33623,45827]),
       (2,[2,3,1181,3607,27735141979,122107919448728455004886802539699744883751671719018907737564372402481460893163884458601756599911114146368286733171])] (by decide +kernel)
  have h116 : facThrough 116 := facNext h115 641 1006585351277155430492441445062677757201483018875965369564292911490268687831695651833980318998082188444958079077591004892444125475290
      [(2,[2,2,3,3,3,5,7,757]),
       (2,[2,41,2861461]),
       (2,[2,2,3,3,3,5,107,181,234639803]),
       (3,[2,3,571,1297,26459]),
       (3,[2,3,3,313,117571148599]),
       (3,[2,3,29,1213]),
       (2,[2,2,5,47,211063]),
       (11,[2,3,5,28703,198399221]),
       (29,[2,2,2,3,170839585210891,662395851206767,2453905294938541]),
       (2,[2,5,23,3359]),
       (11,[2,2,2,2,3,5,51481,772571]),
       (2,[2,3,11443]),
       (3,[2,2,2,7,7,419,68659,9545454636241,6664616306896911899847082858209537297488634649]),
       (3,[2,2,13,1423,4057,15271]),
       (2,[2,2,3,5,13,67,271]),
       (2,[2,2,3,5,5,4447]),
       (13,[2,5,12379]),
       (3,[2,2,2,2,2,5,33479,123791,1334101,14162461,4584381260213,717413150449142233353384246328173509754718436866255960800375761751689]),
       (11,[2,2,2,3,7,13,6997]),
       (2,[2,2,17,101,1259,15281449,41205864460600726546929073187762463201336301793125301728249814308098175714617642004008909311269107230536481]),
       (11,[2,2,2,2,2,2,3,24659]),
       (3,[2,3,4734529,5444770548822565932528597269686461765092802145007678737506785162532629188753470653140196458978155211822237535771575240829]),
       (3,[2,3,3,751,154670544370478125571812122615908244805338356680806361232455572292682678042398683947647207204376317301241158747994362120321307247])] (by decide +kernel)
  have h117 : facThrough 117 := facNext h116 643 18965122504740330766975849664323453717802424706432312051195369181782642696192045795182331113052419029950086718049941220908751177410946
      [(6,[2,2,3,3,409,2069]),
       (3,[2,3,3,31,30463957]),
       (6,[2,3,7,337,367,3943,16998888007]),
       (3,[2,3,3,13,59,349,7393]),
       (5,[2,3,35621647543,348170960234638803319]),
       (7,[2,5,7,11,19,1553]),
       (7,[2,3,7,43,7741,22720391]),
       (3,[2,2,2,2,317636655396187]),
       (2,[2,2,3,3,3,3,21149]),
       (13,[2,2,2,2,3,19,167,6852277]),
       (2,[2,2,3,1043629196209]),
       (2,[2,2,3,3,59,1913,12523550354509,5082186486338993,74414539381117032190444299571303]),
       (5,[2,11,433,1033,8719]),
       (6,[2,3,3,7,17,71,22291]),
       (11,[2,5,29,9803]),
       (3,[2,2,2,2,79,109]),
       (2,[2,2,3,5,53,137777,2842871,3390059863,85798081403,19244442912585665110556246791240667501862991138916172497021031972133]),
       (2,[2,2,13,3169]),
       (5,[2,7,164789]),
       (7,[2,5,103,491,2307047]),
       (2,[2,51521]),
       (3,[2,2,2,2,5,103043]),
       (2,[2,5,12841]),
       (3,[2,2,2,2,2,128411]),
       (6,[2,2,2,2,5,2539,4109153,8243441,1166742879311,6971902172335326381173023470778282361893866415809836489790989254526454497242379659277982405560357999221])] (by decide +kernel)
  have h118 : facThrough 118 := facNext h117 647 601363563449463429936471781947415023580555400289906806562470411418876367564588495180231647128813282434187705788103135624575607462589614
      [(5,[2,7,883,2239,2417]),
       (7,[2,7,5477]),
       (2,[2,19,76679]),
       (2,[2,3,11,19,43,7541,2913803,66898978007]),
       (6,[2,3,3,7,19,14821,79263747643348350376083043]),
       (2,[2,2,3,97,97]),
       (2,[2,5,7,112909,2812394601150025766811880712045383]),
       (19,[2,2,2,2,2,2,2,3,5,5,17,109]),
       (6,[2,3,3,5,7,17788801]),
       (2,[2,2,5,13,307,3323]),
       (3,[2,3,7,239,739,265241861,11206944631]),
       (2,[2,2,24247]),
       (5,[2,2,2,2,3,96989]),
       (7,[2,2,3,5,4655473]),
       (3,[2,3,3,5,7,139,1223]),
       (11,[2,11,14929]),
       (10,[2,2,2,2,3,328439]),
       (2,[2,2,3,79,113,15765073,107098111,279328381,22050625954843558655297863,22228126341487378151347384752143250440291]),
       (3,[2,2,2,5,683,2677,22859]),
       (2,[2,3,5,151,11257]),
       (2,[2,3,50994211]),
       (2,[2,2,5,23,305965267]),
       (2,[2,2,541,1087]),
       (10,[2,2,2,3,3,7,2352269,140744022821,1671807594761,24763009305050906938042373471877571045906491177717180759313255737268828528203781084507631396557]),
       (2,[2,2,11,107,179,233,6907759302492257768921940784080726194014244040973691375531995539508348590490981606212459154312161192050264963536746362398056793])] (by decide +kernel)
  have h119 : facThrough 119 := facNext h118 653 16643353492259687895696951143022373972027784126639129239525602611974173514950882433001226380953644446743914283969243005344582384908730073
      [(2,[2,3,3,5,7,23,29,853]),
       (3,[2,2,2,2,251,5101,8329,60527,358439131]),
       (5,[2,11,22621]),
       (5,[2,497663]),
       (2,[2,2,727,7433,995327]),
       (6,[2,2,3,3,9011]),
       (2,[2,2,29,8681,324397,21514156338629,3701744623603394970987569]),
       (7,[2,2,3,3,5,17,811,26015690015242927609608651327126297899266124576213]),
       (6,[2,3,67,263]),
       (19,[2,109,593,105727]),
       (3,[2,3,11,7349,20029]),
       (3,[2,2,2,677,2707]),
       (5,[2,227,14661113,9714745987,13667752199,64562097283227763731661405652476248444692770715804753581]),
       (6,[2,3,7,149,4787]),
       (2,[2,521,2503,29957047]),
       (13,[2,3,37,2591]),
       (2,[2,2,575203]),
       (5,[2,97,823,2300813]),
       (2,[2,59,6247]),
       (2,[2,5,13,431,737147]),
       (2,[2,13,43,59]),
       (3,[2,2,2,13,61,65963]),
       (10,[2,2,2,3,418469273]),
       (2,[2,7,3623,10043262553,41302346411,367352405207,78131753163923,57059632424388637075386242725884314183629459106308198143121121288861507479634713178807])] (by decide +kernel)
  have h120 : facThrough 120 := facNext h119 659 422931941792442712590478399009204884203499656581069253236522045086833423656298170023025632368076464255500924827368790430741335776580301270
      [(5,[2,3,71,151,197]),
       (7,[2,11,5869]),
       (3,[2,3,3,3,5,23,129119,12672223]),
       (3,[2,3,7,11,6781]),
       (2,[2,2,11,1361,3132823,10160955769144771]),
       (6,[2,3,3,131,241]),
       (3,[2,2,2,2,2017,568279]),
       (2,[2,18339499889]),
       (5,[2,1051,4733]),
       (2,[2,11,11,9769,9948767,36678999779,1906255988925040841357430173]),
       (2,[2,2,3,3,3,11,1087]),
       (3,[2,3,11,1291357]),
       (5,[2,2,2,3,3,85229563]),
       (5,[2,2,3,7,19,6136528537,1644498344627010625493486719329489492166035063762323]),
       (2,[2,2,41,7187]),
       (11,[2,2,2,2,2,3,19,23,1178669]),
       (6,[2,2,2,2,2,5,5,5,49447521889]),
       (5,[2,43,2237]),
       (5,[2,2,2,2,2,2,3,3,13,677,192383,197790087556001,16106051589281246473651429533430291151812345329028495041158675797]),
       (2,[2,2,49549]),
       (7,[2,37,37,71,18353,198197]),
       (5,[2,3,3,707124579751319]),
       (2,[2,2,691,1033]),
       (5,[2,2,3,11,2855213]),
       (2,[2,397,2957]),
       (10,[2,2,3,29269]),
       (5,[2,3,3,3,101,521,25339,351229,2347859,376888117,12728242435523743,3106810796955698318645978240589250636657204319502760923390491848100452053845925160292573377])] (by decide +kernel)
  have h121 : facThrough 121 := facNext h120 661 8306731590768111780289517446242963374405448136945404686679576826730952645809717500555501255380673532993082901689860816627488302374678721445
      [(3,[2,3,223,2069]),
       (2,[2,2,3,3,3,13,19,281,3067,2768323]),
       (2,[2,2,3,5,42379,63644014441283797]),
       (7,[2,2,2,2,2,3,23,31]),
       (13,[2,191,68449]),
       (3,[2,2,2,2,2,2,5351,26147519]),
       (5,[2,3,241,241,2437]),
       (2,[2,3,849260383]),
       (2,[2,2,127,5095562299]),
       (2,[2,2,2689,2588545647893,8954583946817,161830181280429961983781]),
       (2,[2,2,5,40347028433350607630856875429916713339820995329857317]),
       (3,[2,2,2,2,2,2,5,7001]),
       (2,[2,3,7,179,12451,2240321]),
       (6,[2,3,251,359,617]),
       (5,[2,2,2,2,2,2,7,7,101,333583519,209708872044379,806940568667012152617137508598334266796419906597146341]),
       (10,[2,2,2,2,2,3,7,139,2459]),
       (2,[2,2,127,673,229690273]),
       (2,[2,3,13,61,22739]),
       (6,[2,3,131,2203]),
       (13,[2,5,1731559]),
       (3,[2,3,5,5,7,7,619]),
       (2,[2,2,3,6793]),
       (2,[2,3,3,81517]),
       (11,[2,13,43,1467307,4549651,17315591,108192163,78527429294333,17879705777935459111536173792520542910343940978335024790027445095509918036970810177]),
       (5,[2,61,911]),
       (2,[2,3,3,3,61,3319,111143,19631602295036884248760059220924539528901926919214358804020499874031535622836463191071897418400207262887639772732907136902108479])] (by decide +kernel)
  have h122 : facThrough 122 := facNext h121 673 242299134055599388229255425248677954694849894209749104240178657944436111062053868320571583518385279996868558424022169051058147566382918533634
      [(7,[2,3,3,3,7,19,293,1021]),
       (11,[2,2,2,3,3,3,3,5,67]),
       (2,[2,3,5,37,217081,2148516847]),
       (19,[2,5,103,317,797]),
       (5,[2,260228471]),
       (3,[2,2,2,2609,4967,520456943]),
       (6,[2,3,3,5,13,29,9791]),
       (2,[2,5,5,443,332208631]),
       (2,[2,11,44179]),
       (3,[2,2,2,5443,971939]),
       (3,[2,3,42322111817]),
       (2,[2,3,149,181,253932670903,7358421176651,53956408320108233,517706426086603771]),
       (5,[2,2,3,1523,8445899410445612428180993766028527729331445570440031730272482907]),
       (3,[2,3,3,3,11,29,101]),
       (2,[2,3,3,31,1739827]),
       (17,[2,79,983,970823467]),
       (3,[2,3,3,5,509,150782475953639]),
       (2,[2,2,3,5,5,52237]),
       (2,[2,2,7,15671101]),
       (2,[2,2,3,438790829]),
       (2,[2,2,3,5,4159]),
       (11,[2,11,249541,5265489949]),
       (7,[2,2,2,3,17,251]),
       (5,[2,3407,102409]),
       (3,[2,2,2,697814927]),
       (2,[2,2,17,5582519417]),
       (2,[2,3,23,6197,13933]),
       (3,[2,2,2,2,2,2,2,2,2,2,5,47]),
       (6,[2,2,3,3,3,3617,45863,240641,11915306539,379611320357,28907023801994999,6907345223436202591,154357257625304012737435842067937372781261499245362019902459897608333])] (by decide +kernel)
  have h123 : facThrough 123 := facNext h122 677 5772450029518116118725615977243288951686802064999715047190430465751492995670904705733000720214180231811829793127297897235910765992783913864105
      [(15,[2,2,2,3,97,149]),
       (11,[2,2,2,2,3,13,409]),
       (2,[2,5,255217,346873]),
       (3,[2,2,2,885278864411]),
       (2,[2,7082230915289]),
       (5,[2,3,3,7,19,6947,14164461830579]),
       (13,[2,2,2,3,5,7,557]),
       (3,[2,3,3,7,467881]),
       (2,[2,3,541,58953007]),
       (2,[2,2,3,3,3,5,4057,191361460723]),
       (3,[2,3,3,317,787]),
       (2,[2,5,293,2879,4490623]),
       (2,[2,2,3,3,31,48271]),
       (7,[2,2,2,2,3,181,53870437,37880515597811,419230860922733941,235570836110855357323]),
       (13,[2,31,2621,1750898460200619793195524736352664331642653036882710635923839089]),
       (2,[2,3,3,1571,21799]),
       (3,[2,3,5,5,11,616432123]),
       (2,[2,3,3,19,14051]),
       (5,[2,2,2,2,3,31,4805443,1017113002951,284524501579521117633859160706780659220594403799514243758895699640679]),
       (2,[2,2,5,11,17,2609,2069308487674939403221618541561995223522968037363650651140092126175724777343168101033217137]),
       (6,[2,2,2,2,2,5,11,47]),
       (2,[2,82721]),
       (7,[2,2,2,3,31,151,165443]),
       (7,[2,2,2,3,18586528393]),
       (13,[2,2,2,2,3,7,709,36637]),
       (2,[2,2,3,167,263]),
       (17,[2,2,2,2,2,3,527053]),
       (2,[2,5,50597089]),
       (13,[2,7,5297]),
       (5,[2,3,13,43,163,9901,74159,505970891,8727812689,446076681433,20191608657846249217239458378257818312761124299461799412603631335899822630890337652727781529019421])] (by decide +kernel)
  have h124 : facThrough 124 := facNext h123 683 150582539659707258387964258299693417418831642258844260078331422680557673271506514061055342039374441600082208313863335892506773787543453663914790
      [(5,[2,19531,20323,20507]),
       (17,[2,2,2,2,3,5,5,47,787]),
       (3,[2,2,2,2,61,1063]),
       (2,[2,2,3,17,1037489,44386801,16279626032183]),
       (6,[2,3,3,7,7,11,89]),
       (5,[2,2,2,2,3,7,863479,152936778763589451254913137749]),
       (2,[2,5,13,101,38921,44371386121441833142127423466843907057]),
       (2,[2,7,227,1559,22675230583524531526825855222127306307204975611]),
       (2,[2,5,157,1597]),
       (10,[2,2,5,7,12347]),
       (17,[2,5,1728581,2507291]),
       (3,[2,3,23,43340555840711]),
       (5,[2,2,2,3,223,487,1409]),
       (7,[2,5,11,19,251]),
       (3,[2,2,7,179,599,524591,3672451417,5980996706018119,112344475276533458498721753349740183353659666074650723]),
       (11,[2,5,17713,44683]),
       (2,[2,2,3,3,61,167,7914699791,3886333469033134308559684291449285440276715309381798763043543138391569767755760461591407333]),
       (7,[2,761,787,1559,2063]),
       (14,[2,2,2,3,3,3,2333]),
       (13,[2,5,31,503929]),
       (5,[2,156217991]),
       (10,[2,3,5,113,312435983]),
       (2,[2,2,47,109,281]),
       (17,[2,2,2,2,2,2,3,7,293,5758253,1059157982371,3852429749639,11280369253504126837213319791106342835775071422648462037360348346727541862672805021424451920402886257636997]),
       (2,[2,2,104370176845931537610188179450914041948897941997379828510813147573410923354469375857623018036415512535091401046835974646311950043887039413903169])] (by decide +kernel)
  have h125 : facThrough 125 := facNext h124 691 5101282217678956372308812062911773827814825769410349786681358165102933112518002014892971174048929295894306806419217896291192143563548480515541270
      [(2,[2,2,13,461,2153]),
       (2,[2,563,17881,32423,51611717]),
       (5,[2,3,7,51973]),
       (6,[2,2,3,3,7,17,6247,2182867]),
       (2,[2,5,58418209718317]),
       (2,[2,2,5,431,3823]),
       (3,[2,3,7,17,113]),
       (5,[2,2,3,11,80683,32954261]),
       (2,[2,2,5,5,839,15149]),
       (7,[2,383,16273]),
       (2,[2,3,5,7,2113]),
       (3,[2,3,3,4139,443731,12465119,1271001101,350968020514717,584182097183171,33692380544099195747]),
       (13,[2,3,7,11903,3618074828860967073762044838152828465478501351537929438013919256903122181263]),
       (5,[2,29,1808769676893147825317564027758390923432805266668950912228546598426550259590086539]),
       (5,[2,89,547]),
       (2,[2,3,97367]),
       (2,[2,2,3,5,3121,584203]),
       (19,[2,1993,109397853781,104908641259802573868418713609986673559102705466799152909255702708739915056225019263]),
       (3,[2,2,5,5,5,67,71]),
       (3,[2,2,2,2,2,1301,3413,2378501]),
       (2,[2,167,499]),
       (5,[2,17,59,571,1889,37223,166667,337961245146017,45746445864856416717413101753245094986653904383994554677124804680113943544303950493953983380244359]),
       (6,[2,7,20147]),
       (7,[2,3,13,282059]),
       (2,[2,2,22000603]),
       (3,[2,3,88002413]),
       (15,[2,3,43,373,528014479,207531605260663354842498837678267155721198075061495039625035021081486644899720931249925872967937494913909846394754346458186376523623])] (by decide +kernel)
  have h126 : facThrough 126 := facNext h125 701 112040121413265466664981836267934627690333588273456298357929085288034231480897584334418615959244042521219219265723963363716764335059730121346091571
      [(2,[2,6421,11969]),
       (2,[2,2,3,727,153705899]),
       (2,[2,449,1340930262877]),
       (2,[2,2,2957,1204155376063547]),
       (5,[2,2,2,2,2,2,2,2,3,37,113,8719]),
       (7,[2,2,2,2,3,27996778753,14242749788079633917]),
       (5,[2,11,41,1553]),
       (2,[2,3,7,7,1400807]),
       (5,[2,2,2,3,411837259]),
       (5,[2,2,2,7,29,43]),
       (7,[2,5,7,17,69833,9884094217]),
       (3,[2,3,3,3,7,41641]),
       (2,[2,2,3,3,3,13,43,149,15740299]),
       (3,[2,2,2,19,107,367]),
       (2,[2,3,3,3,107,5968889]),
       (7,[2,11,11,239,57241]),
       (10,[2,2,2,2,2,3,5717]),
       (14,[2,2,2,2,2,3,11,13,307,548833,3310704959,34488240643,141590726352973,821380782232355591,19140053503257751080935220744049]),
       (6,[2,2,3,83,587895149020676417770173547262241147611775306966740082121446021145053149188168586703004044647713]),
       (3,[2,2,2,2,19,1933]),
       (2,[2,3,5,5,59,83,463,587633,585543568424593712099092853073192183021328205738873121792960237060472936591415912356192028469122149]),
       (7,[2,2,2,2,3,5,13,13,59,179,7297]),
       (14,[2,2,2,2,2,3,3,3,11,1237]),
       (3,[2,2,2,19,2621]),
       (2,[2,2,5,5,11,11,17,811,398393,11756449,3125700305521,117022061861526616482059757550366828860109084776828011157011393090327801094050748792640799528523673456459237588051])] (by decide +kernel)
  have h127 : facThrough 127 := facNext h126 709 3192620014484092284946718613739524090056954472075312734439619174827037790673645969777255520157784257538559596159211293119494764874881926646941919802
      [(3,[2,2,2,311,15139]),
       (13,[2,2,2,3,5,5,7,37665833]),
       (23,[2,2,2,3,5,29,31]),
       (3,[2,2,11,17,107881,158196498601]),
       (2,[2,2,1303,14083]),
       (2,[2,3,3,73400597]),
       (3,[2,2,2,7,7,7,31,1601,1321210747]),
       (2,[2,3,7,35593]),
       (2,[2,7,17,1494907,179932341043475609,12765664556249711789]),
       (5,[2,2,2,2,2,3,3,3,3,103]),
       (6,[2,2,2,23,266977]),
       (11,[2,2,3,5,7,47,49123769]),
       (5,[2,2,2,3,3,7,31,16349,969703200061]),
       (2,[2,2,25633]),
       (2,[2,2,3,3,3,727]),
       (6,[2,3,7,11,78517,102533]),
       (2,[2,3,53,5519]),
       (2,[2,2,1755043]),
       (2,[2,23,719,7020173]),
       (2,[2,2,5,11,787]),
       (3,[2,3,13,13,17,173141]),
       (5,[2,3,103,563,2984604559,232185201803,3719369605183,247697859100464843337,817229041010385466349653104135695772833684867]),
       (3,[2,3,13,67,463]),
       (15,[2,2,2,3,3,349,421,2419639]),
       (2,[2,2,3,3,3,7297]),
       (6,[2,13,13499,788077,25597089981433,181532164767264076243095339717083974998175333100158797026707287383260930199725545686318838380785342777327]),
       (11,[2,3,3,5,1019]),
       (2,[2,2,5,41,109]),
       (5,[2,2,3,3,3,7,227,4157,89381,91711,1285250495264578631602895969172004456385585408483280514877144729825454735735913560500632114516351185762821530034698580984357627819])] (by decide +kernel)
  have h128 : facThrough 128 := facNext h127 719 79034489349486502354744051295413402765803425621066553985269090048781105582434882654630907398122641843796156844038546926089597449047771775447674339310
      [(17,[2,5,5,487,27077]),
       (3,[2,3,3,3,503,3191,4363,659324951]),
       (3,[2,2,2,2,31,79,5407,249329274448559411647]),
       (2,[2,2,7,3041,58537,52824866793988647188172491537]),
       (3,[2,3,71,523]),
       (2,[2,2,3,11779,222799]),
       (5,[2,2,2,3,3,23,127,31492193053]),
       (7,[2,5,5,7,13,41]),
       (3,[2,3,7,186551]),
       (11,[2,2,2,2,2,2,3,3,3,5,7835143]),
       (2,[2,3,3,3,3,8849]),
       (6,[2,2,3,9551]),
       (11,[2,13,349,114613,1433539,67695635521,6623186105362537,263295431304848560027781716517907367613]),
       (3,[2,2,2,2,2,2,13,571]),
       (3,[2,2,2,2,31,449,475073]),
       (5,[2,2,2,2,3,11,191,2389]),
       (2,[2,2,5,257,240925873,105800657393,176000183004254719676312588210722161401435571587699491348105279784035323293312519]),
       (2,[2,2,3,97,313]),
       (3,[2,2,2,2,2,17,499,364333]),
       (46,[2,2,2,3,3,5,5,5,7,17,3511]),
       (3,[2,3,3,3,251,1453]),
       (2,[2,2,3,11,26801]),
       (7,[2,2,3,5,13,137]),
       (2,[2,2,31,43,601,106861,3537733,19693963,3760281001,98900378849,23059402285877523959983969589784834426042920819661813705371857828193878886696038879207369664628011081741])] (by decide +kernel)
  have h129 : facThrough 129 := facNext h128 727 2199346766527553554489885561620785233759536739389658412043911070576319514965398116386237697955978235587858032023193062866516560245481791541591868988542
      [(5,[2,3,7,37,883]),
       (5,[2,3,3,13,10391,1372183]),
       (10,[2,3,89,127]),
       (2,[2,2,67819]),
       (3,[2,2,2,271277,3336454731403]),
       (2,[2,2,7,929,7240827441366493049]),
       (2,[2,2,7,7,19,373,11491]),
       (7,[2,5,5,15961596533]),
       (3,[2,3,3,239,7793,8419,798079826651,188348403404825217190589]),
       (2,[2,347,1783]),
       (3,[2,3,3,13,113,181,1237403]),
       (2,[2,41,2113]),
       (13,[2,2,2,3,3,7,23,173267,5922213232807,42427150839859998913058549161090432468964410327]),
       (2,[2,2,23,97,1697]),
       (5,[2,2,2,3,3,3,3,3,31,97,15144029]),
       (5,[2,2,3,347,88526057074633]),
       (2,[2,2,37,571]),
       (2,[2,2,587,84509,368622501658771813,504663780628159077341703647343234273714965244842447092966978097143897]),
       (17,[2,5,5,19,71,11887]),
       (2,[2,2,3,3,37,4933,9769,801778151,36913483759345921508568838295404269579271401649043869508918010716698744638209366064066926381453]),
       (6,[2,3,197,1899786080849957017020540107161066055664786776187711764550865944230882936706118986004170901302304819611954610303693]),
       (5,[2,2,2,11,31,607,719,1433]),
       (5,[2,577,1019]),
       (3,[2,3,31,5867]),
       (5,[2,11,11,557,8269,1091263,1175927,1706114357993,2245547147564649194118278406664380077795777969453875305699123546080903631186632641456930005339324296781330349378965127])] (by decide +kernel)
  have h130 : facThrough 130 := facNext h129 733 57926112171606628451866661540824389301397480408980058589753253580026374439623059700751509956407292593129231707267149519501178581658447323327673215688994
      [(2,[2,2,3,131,773]),
       (2,[2,2,5,28109]),
       (11,[2,2887,562181,1215157]),
       (3,[2,2,2,13,107,7883,3944439836405759]),
       (43,[2,2,2,2,2,3,3,7,17,53,61,1831,18313]),
       (3,[2,3,3,31,97,257]),
       (5,[2,2,3,7,13,13910383]),
       (19,[2,127,617]),
       (2,[2,7,73,156719]),
       (5,[2,2,2,3,617,3109]),
       (6,[2,2,3,3,3,3,7,17,46038073,160166819,15190138237,3715292351197729,346014245995742064736217]),
       (3,[2,3,5,17,67,15187]),
       (11,[2,3,3,3,3,5,5,518939791]),
       (2,[2,43,89,907]),
       (2,[2,2,3,6942179]),
       (2,[2,2,3,11,17,37,137]),
       (2,[2,5,5,7,1487]),
       (3,[2,3,7,199,1409,520451,11374837,83306149,2101706153551,5551755846469282174642826319377622500598328075351833851275205327142853]),
       (2,[2,3,3,5,5,31,89,683,7589]),
       (3,[2,2,2,23,21529]),
       (2,[2,3,19,19,1231,3961337,6435309974851,67766928573254847881952348372167684609434707168141550485944285947043836740237316580877553804589206905692380759]),
       (7,[2,3,29,41,43]),
       (2,[2,2,3,29,137,306763]),
       (6,[2,2,3,197,937,14625232789,4606229461723112512873211551335742628855647908047578939117091123752507916859574813437680939455339022076521828636790314935593222824905219])] (by decide +kernel)
  have h131 : facThrough 131 := facNext h130 739 1829616333489298602222757157024944128865433019722010212553564320363506917487774542542362378488643076427077269462997072261014158012727949891557883211420466
      [(5,[2,2,2,2,3,17,8971]),
       (5,[2,2,3,3,2579,4027,7320337]),
       (3,[2,3,3,3,3,3,3,3,47,227,5521]),
       (2,[2,3,257644123327]),
       (13,[2,19,19,29,1545864739963,2736948006659557]),
       (2,[2,3,5,5,491]),
       (7,[2,29,73651]),
       (2,[2,3,3,4271759,88587660802793937064556730074759]),
       (5,[2,3,827,4583]),
       (5,[2,2,2,3,3,1171,6581,22740847,6811652471819080064417168268733603759459]),
       (2,[2,2,31,10903,53401]),
       (11,[2,2,2,2,2,2,2,3,3,7,397]),
       (3,[2,2,2,17,593,53299,3201409,72196656773,85948915447511305717295075375143563545476145544284183257]),
       (3,[2,3,1627,47681]),
       (5,[2,1301,465461923]),
       (7,[2,2,2,2,3,3,3,3,11,457,9539]),
       (3,[2,3,11,62146508689,1211131923647,85390845161546192274447726970149219836081940698277237397006447990853601127944699449]),
       (3,[2,2,2,2,2,2,2,5,113,719]),
       (3,[2,2,2,2,2,2,4139,51998081]),
       (2,[2,347,593,839]),
       (3,[2,2,2,103,345283739]),
       (3,[2,2,2,284513800937]),
       (3,[2,2,2,2,2,19,809]),
       (2,[2,2,3,3,5,5,113,2647,491873,2276110407497,13774083664577,424192938690680858396668256463493511861541863208920602398936568716406469664476461402281450043569210685237423]),
       (12,[2,3,5,271,277,1760951334508390304429446326149084361095629757731374877913112122820765322694020718990648148775833154773622704146171058178060047598870906286242344901])] (by decide +kernel)
  have h132 : facThrough 132 := facNext h131 743 45929088941275255767154550922928489546915662757895465193256143214916271071892820833548085132626973631546750937973201517308303615147956194057487505732588858
      [(3,[2,2,2,5,173,3623]),
       (2,[2,2,3,3,3,11,25071161]),
       (19,[2,2,2,2,2,3,3,5,3547,29784539269]),
       (6,[2,3,3,3,5,152129895533485921]),
       (2,[2,2,103,419,971]),
       (5,[2,7,167621789]),
       (3,[2,2,2,2346705047]),
       (2,[2,2,3,71,149]),
       (2,[2,2,5,126949,18773640377,41075071794041198671]),
       (3,[2,3,61,613]),
       (2,[2,179,224359]),
       (2,[2,3,80320523]),
       (2,[2,2,3,29,43,97]),
       (2,[2,17,1993]),
       (5,[2,2,3,67763]),
       (3,[2,2,2,813157,1451509,481923139,1957880159655948414054386629350433661]),
       (5,[2,7,13,491]),
       (11,[2,2,2,3,89363]),
       (2,[2,3,5,17,29,79,193,2144713]),
       (3,[2,2,2,2,5,13217]),
       (3,[2,3,947,3931,1057361]),
       (19,[2,2,2,2,3,7,7,7,7,7,13,23617153969063,483639494451691,8909390803506808998319967847150934613949508527519884740217]),
       (5,[2,2,2,2,3,1949]),
       (3,[2,3,3,17,93553]),
       (2,[2,29,97,463,28627219]),
       (3,[2,2,2,2,5563]),
       (3,[2,2,2,13,89009]),
       (19,[2,2,2,3,643,9256937,74569267885523,1067264634320276785625643987747679674347117911197617906807891333348777369966560905489420122449]),
       (7,[2,7,13,47,137,2591]),
       (2,[2,17,103,211]),
       (11,[2,2,2,2,2,3,738923]),
       (11,[2,11,70936609]),
       (3,[2,2,2,7,11,25357]),
       (2,[2,2,7,401,1151,10037,15619913,1560605399,3036387719,11368980471557478589540774776293983902871202355578709946386158387428900623388716021667529698955359618730725079062345369])] (by decide +kernel)
  have h133 : facThrough 133 := facNext h132 751 1397708325274983995512152048121846984368908643553813285213493571973237370777791671796233971860321404903091961028235445846580285627394844831412926814703130430
      [(3,[2,2,2,2,7,13,41,311]),
       (2,[2,2,3,3,13,13,61,71,101,18565457]),
       (2,[2,17,49408811465163229]),
       (5,[2,2,3,3,3,3,7,13,13,13,3557]),
       (2,[2,2,11,1607]),
       (3,[2,3,27749,70709,17723805373,1679899589815549787]),
       (6,[2,3,5,331,503]),
       (2,[2,11,4994791]),
       (2,[2,487,109885403]),
       (5,[2,2,2,3,4111,107028382523]),
       (2,[2,5,5,23,313,1657,36241,10559848333249273,350520626296738488076148233890018789547]),
       (5,[2,46703]),
       (5,[2,2,2,2,3,93407]),
       (2,[2,2,4483537]),
       (2,[2,3,7,17934149]),
       (7,[2,2,2,2,2,3,5,753234259]),
       (2,[2,3,15803]),
       (5,[2,2,2,3,7,94819,361552444321,80008498217629602827252310535530756072793028416323429163022126642651]),
       (2,[2,5,460799578460405539805923204012059223095827242943250461062810690576884691718238823361833]),
       (6,[2,2,3,43,71,16661]),
       (3,[2,3,3,19,761]),
       (7,[2,2,2,2,2,3,127,15187,34273,260263,610392397,4607995784604055398059232040120592230958272429432504610628106905768846917182388233618331]),
       (2,[2,2,7,107,863]),
       (3,[2,2,2,197,317,2585549]),
       (2,[2,2,3,3,1637,57593]),
       (3,[2,2,2,2,3394070677]),
       (2,[2,2,3,5,41,3557,4789]),
       (2,[2,2,3,151,173,691,41904803581,54305130833,1291719596009,4645502391322334917454837660226122799580526075527454670899493085663525405156419724796036813514163786539283012949473])] (by decide +kernel)
  have h134 : facThrough 134 := facNext h133 757 37461741331663766902516470875617181723302733888598727532962276203932081153529347728459420386949945643572887036229417938965300769639255055113248240982542654499
      [(2,[2,2,5,5,23599]),
       (2,[2,2,3,3,2359901]),
       (2,[2,2,84956437]),
       (3,[2,2,2,339825749]),
       (2,[2,29,71,41771]),
       (7,[2,172012979]),
       (3,[2,3,109,17737]),
       (2,[2,3,31,5309,11599999,344025959,2718605993]),
       (2,[2,7,41,10713246691852708925414116666963]),
       (17,[2,67,22817]),
       (3,[2,2,2,11,53,53]),
       (5,[2,2,2,2,11,3001,247193,3057479,6149403601123454923187702966836763]),
       (5,[2,11,953,1297,1301]),
       (3,[2,3,7,35377965503]),
       (7,[2,7,53,53,653]),
       (3,[2,2,2,2,2,2,2,25679879]),
       (2,[2,2,3,7,3287024513,1485874551127,2454772854769963765604212629074777319481375614954737]),
       (2,[2,269,19429]),
       (2,[2,3,3,7,7,101]),
       (2,[2,2,89083]),
       (6,[2,3,356333]),
       (2,[2,2,2137999]),
       (19,[2,5,5,13,3821,8551997,10452803,1007107164614879629446357505658139692317344693277161921537306945516222492109]),
       (2,[2,2,41,127,911,4639]),
       (2,[2,2,13,88021814813,223597212592729895605422299177587465911447499765823601670726795212642855005118982734620833499351]),
       (6,[2,2,3,11,13,48857]),
       (7,[2,3,5,5,7,17,23]),
       (5,[2,2,2,3,3,13,67,410551,83838613]),
       (2,[2,3,17,643]),
       (2,[2,2,3,3,3,13,67,7873,49393,65587,2158548695958209257,1023434486856093647977683815117254878477503868220277668499640351308859665657546049795482445162682184839690877]),
       (5,[2,2,2,2,2,3,7,1871]),
       (13,[2,2,2,2,3,11,17,29,47,1257313,5300138655062746771318097044864939672488123836318654870679938734945357284707296730480313072793201855444118071848135496760655488847017997647845837])] (by decide +kernel)
  have h135 : facThrough 135 := facNext h134 761 966241654810390808174168737338071243128396729165003034360821648942372907556801348370864235944681011928689105733566504480880125556112871698743954802451022781835
      [(2,[2,2,3,3,3,5,11,1231]),
       (3,[2,2,2,2,5,11,601]),
       (5,[2,2,2,2,3,3,7,11,37,29221,528881,7312141]),
       (2,[2,29,47,61,3407]),
       (7,[2,2,2,2,5,5,23,743]),
       (11,[2,65099]),
       (3,[2,2,2,2,2,2,13,79]),
       (2,[2,19,97,21347,65729,130199,6835601,566536403,46360972581578735761297]),
       (5,[2,2,3,17,23,113]),
       (6,[2,5,5,5,530197]),
       (2,[2,2,23,61,132549251]),
       (5,[2,2,2,3,743866396613,120896552953316768719557977558960046557533532875858060763]),
       (6,[2,3,3,7,11,523]),
       (2,[2,2,3,17,97,373,724879]),
       (5,[2,2,2,3,7,5350276808197]),
       (3,[2,2,2,7,4703]),
       (3,[2,2,2,263369]),
       (2,[2,2106953]),
       (3,[2,2,2,5,19,293,463,4213907]),
       (7,[2,2,2,2,3,3659,434457351381881,898846503777097,2158341196999595710899991360918116662025292422942722561285347473497257]),
       (3,[2,3,3,7,17,5153,58967]),
       (7,[2,2,2,2,2,2,2,3,35999]),
       (2,[2,2,13823617]),
       (3,[2,2,2,31,55294469]),
       (2,[2,107,4099]),
       (3,[2,3,5,7,2417]),
       (10,[2,2,5,5,11,173]),
       (3,[2,2,2,2,2,2,2,929]),
       (3,[2,2,2,23,239,439,8819,118913,190301,507571,877187,13713028313,650861589043,148032280930618432361425133918760608363527093599694918222782782370445057122488245368909090820320236826769])] (by decide +kernel)
  have h136 : facThrough 136 := facNext h135 769 23287724859228936032122178738834356066522754452764017958958341627531182923456546779346735704033208718480941910165613988664287779360021554122380512311081322869945
      [(7,[2,2,2,3,3,5,1733]),
       (3,[2,2,2,2,623881]),
       (7,[2,2,2,2,3,3,5,5479]),
       (2,[2,2,5,61,3944881,9982097]),
       (2,[2,2,3,12899]),
       (7,[2,2,2,2,3,3,3,11,59,3929,154789]),
       (11,[2,3,3,71,9241]),
       (3,[2,3,5,5,47,11809999]),
       (6,[2,3,23473]),
       (2,[2,3,3,43,293,140839]),
       (6,[2,2,3,3,8093]),
       (2,[2,3,3,61,291349]),
       (3,[2,2,2,2,319901203]),
       (2,[2,23,83,45389,5118419249,31939750099,83260492951,170510279761009,48041385450457541]),
       (3,[2,3,31,151,433,6569]),
       (5,[2,3,79887172423,19322306937812349855473565648325732659495014193117348843830990339228339]),
       (7,[2,5,23,557]),
       (3,[2,2,2,2,23,269]),
       (5,[2,2,3,98993,128111]),
       (5,[2,7,17,349]),
       (2,[2,2,5,331,83063]),
       (2,[2,2,3,3,3,3,139,549877061,152185106677,9261626795706865987938095215598445517421283281726387201758596150604689470765372383]),
       (2,[2,45569]),
       (11,[2,91139]),
       (2,[2,2,3,67,10343,182279]),
       (5,[2,59,47317]),
       (6,[2,2,3,29,31,409]),
       (2,[2,3,7,7,7,45823,4412293,5583407,1515790604389,34904775019048165484247331390869741561267203953842834049552562259302241182448113715518980561850502246282037]),
       (7,[2,7,61,23039,122918308137192073471413882081424167890246165216711067380862548356335618716306079403319007048065250335794740301485878859658666667546608636963]),
       (7,[2,5,47,701]),
       (5,[2,329471]),
       (22,[2,5,19,658943,2418455325601544026324550382599937419035967715965346564305089182850700336942649301920598879286840508323364268622266921242715322235979794194489935679]),
       (2,[2,3,101,353,302788599447393062814291858524694606915245358185657138613348792468885916103940030201538385589642623564463298039164862058043326890227214369920958520364186431])] (by decide +kernel)
  have h137 : facThrough 137 := facNext h136 773 614473638168413465876929406442713466910636381224516841039624836272578795219365701587095022620391239018835819642827143816653677160632405883471444571730077798866365
      [(3,[2,2,2,71,691]),
       (2,[2,2,131,49597,392489]),
       (3,[2,2,2,2,2,2,5,5,2143]),
       (7,[2,2,2,2,2,2,2,3,3,3,43]),
       (2,[2,3,62603,148609,3428801,10200329112893]),
       (5,[2,2,2,2,3,3,743]),
       (6,[2,3,5,7,347]),
       (6,[2,3,7,53,72871,106993]),
       (2,[2,2,17355425046079,1952306375611386137218208523067]),
       (11,[2,5,14083]),
       (3,[2,3,211,22651,140831]),
       (13,[2,5,6841,14341,4038493133947]),
       (7,[2,19,37,14153]),
       (3,[2,2,2,19899119]),
       (5,[2,2,3,159192953]),
       (3,[2,2,2,47,1910315437]),
       (6,[2,3,718278604313]),
       (2,[2,2,41737]),
       (3,[2,2,2,2,17,166949]),
       (5,[2,2,2,3,3,619,45410129]),
       (5,[2,3,11,2621]),
       (22,[2,2,3,3,5,172987]),
       (3,[2,3,31137661]),
       (2,[2,2,11,211,4019]),
       (3,[2,2,2,2,2,2,2,241,37363,37312397,186825967,2023838629273,4309671625879,3962035614621419946071,135532427875622266929309553893311676037617173]),
       (3,[2,3,3,13,13,73]),
       (6,[2,3,43,222067]),
       (7,[2,5,97,57293287]),
       (2,[2,2,12491,26153]),
       (2,[2,2,3,3,42157]),
       (2,[2,2,1517653]),
       (3,[2,2,2,2,2,2,2,5,13,6070613,1306708493,55574488391,37630569883845540742456218093218935449105259524884143845733729617153183555112172163697250995217374127284236374839937]),
       (5,[2,2,3,23,61,151]),
       (5,[2,3,18301]),
       (3,[2,3,5,1583,109807,2542237,138022807304319359773234131362011077063038997698672411233940095226571829613025944096674845344735770995762865175755817794003288379027792475033688961])] (by decide +kernel)
  have h138 : facThrough 138 := facNext h137 787 17878954735250021257889412615175862401645452431274228906612286722655090337054529512985554455114291046863417815493740155589145881433847144969679269658814053262370610
      [(5,[2,1091,3613]),
       (2,[2,2,3,7,7,17,17]),
       (6,[2,2,2,5,169933]),
       (5,[2,7,7,6131,6797321,7883567]),
       (7,[2,5,5,41,727]),
       (11,[2,2,2,3,5,1490351]),
       (23,[2,2,2,2,2,2,3,5,19,178842121]),
       (3,[2,2,2,29,3262080287041]),
       (2,[2,5,7,1237,756802626593513,32197187333973317867]),
       (3,[2,2,2,2,2,23,40483]),
       (10,[2,2,2,3,67,29795489]),
       (5,[2,47911146313,2109931251528129882257984737714948400891]),
       (7,[2,5,5,5,7,11,202178449804670871248259539162363644244668161129767]),
       (2,[2,2,5,47,151]),
       (3,[2,3,141941]),
       (3,[2,2,2,59,619,761,851647,3891935158739914271528996128875500151709862101748014751]),
       (13,[2,5,5,43,11813]),
       (2,[2,2,3,109,25397951]),
       (3,[2,2,2,2,2,2,2,2,2,953,28151,33220519909,736957633128433434677434473239934552894712556061708566411995564955657]),
       (14,[2,2,2,2,2,3,5,733,1759]),
       (3,[2,3,23,618886561]),
       (5,[2,13,59,85406345419]),
       (5,[2,2,3,3,3,7,131013333872747]),
       (2,[2,2,3,99046080407796733]),
       (3,[2,2,2,2,2,23,107,113]),
       (3,[2,3,8898977]),
       (2,[2,2,3,53393863]),
       (6,[2,3,5,11,9343]),
       (2,[2,2,3083191,640726357]),
       (2,[2,2,3,7901926949460749]),
       (2,[2,5,13,11173,16381]),
       (5,[2,7,33827,23793238691,94823123393528989,1188552964893560797,336283558841869166752009253241460192699825080816480169988804520555736443310482308540589569]),
       (3,[2,3,3,7,7,2011]),
       (3,[2,2,2,7,11,19,1773703]),
       (2,[2,2,5,11,17,20759419913]),
       (2,[2,2,3,47,521,5209,77640230474621,427054705605339889062363855815734319049781677241201880749445236850959785570427915897570385891834755585440864383638728803854542167430115281647])] (by decide +kernel)
  have h139 : facThrough 139 := facNext h138 797 516817389294271531738640780777114799122903350359276974737874251631279086420339437030970304937791926306924696178884129059438584212606391046869599509265942650657307207
      [(6,[2,3,3,139,14321]),
       (2,[2,3,35831143]),
       (2,[2,7,7,13829]),
       (2,[2,13,1355243,214986859]),
       (5,[2,3,13,71,887]),
       (3,[2,3,3,7,9257]),
       (2,[2,2,73,83,1166383,4912207,7575345329545163]),
       (10,[2,2,2,3,17,347,1607]),
       (2,[2,2,3,23,3049,227512633]),
       (5,[2,2,2,2,2,2,3,41,53]),
       (2,[2,23,1039,417217]),
       (19,[2,2,2,3,3,19940469299]),
       (2,[2,7,17,331]),
       (17,[2,78779]),
       (3,[2,2,2,157559]),
       (3,[2,3,1260473]),
       (14,[2,3,5,7562839,1435713789529,191457340972693,1051916385373450064845011683217509]),
       (2,[2,5,6949]),
       (5,[2,2,3,11,13,69491]),
       (3,[2,2,2,10957,11399,119246557]),
       (2,[2,2,3,5,11,13,17]),
       (6,[2,2,3,5,41,3931,145861]),
       (3,[2,2,2,2,83,14639]),
       (2,[2,11,37,1559,4079,19440593,1410513793861,119150056008268409,65603532406467552468150808329949766921767347838850839039941122023411]),
       (5,[2,2,2,3,163,691]),
       (3,[2,2,2,1667,2703193]),
       (2,[2,36049781849]),
       (17,[2,3,109,467]),
       (17,[2,2,2,2,2,3,5,305419]),
       (2,[2,5,241,443,14159,146601121,72099563699,1109513386589947391157333976164936341188900612646380042937300839033946315522879063786082837150974606233439397922259]),
       (11,[2,3,3,3,3,3,3,7,7]),
       (7,[2,5,5,521,71443]),
       (5,[2,2,2,3,7,593,613]),
       (5,[2,2,2,3,3,3,3,109,61069513,1861090151,177278400603520956908384231568538897929525000394964252123061651003238011056572388499198625961956290003187426518233926480374626176834559040786371])] (by decide +kernel)
  have h140 : facThrough 140 := facNext h139 809 16579144148863927450985503926935518834769236688445414399772866513888509290190389141147297924157672103056278513608675870952475623413511003261158894017561469659788878426
      [(2,[2,2,3,7019]),
       (2,[2,509,84229]),
       (7,[2,2,2,2,2,3,1021]),
       (5,[2,3467,5749,8597,27751,98017,85745123]),
       (3,[2,3,3,19,53,6101]),
       (3,[2,2,2,181,110586727,79930502591876308774285615583]),
       (5,[2,2,3,661,1753]),
       (3,[2,2,2,2,13904797]),
       (2,[2,2,1327,2293,222476753,12799237864857694539922581330250033585769]),
       (7,[2,39659]),
       (2,[2,3,5,79319]),
       (7,[2,5,2379571]),
       (2,[2,2,3,5,5,7,11,13]),
       (3,[2,3,29,29,300301,23795711]),
       (2,[2,2,13,2593]),
       (2,[2,5,673,853,941,134837]),
       (2,[2,3,239,709,728388029895731,36058089332269507,34658017493260528968410238908092465154684468064108992909]),
       (5,[2,3,3,3,59,107]),
       (5,[2,2,2,2,2,3,11,347,340903]),
       (2,[2,17,19963,124917768097,925474833742083076232544799176570533660173891167592585186898750535408101734850622439801390219]),
       (2,[2,2,3,3,3,2521]),
       (3,[2,2,2,5,5,7,71]),
       (17,[2,2,2,3,7,83,99401,272269,78468175270150609829188705536223577184781849004760972191869902755674113946932526867848841808435474329882840307]),
       (2,[2,2,13,31,40123,29612145686590760849078975483554809565185888642962153504757309202914358686783417665428187729530051418820513662480648592742153]),
       (5,[2,2,2,2,3,3,11,5639,16691]),
       (3,[2,2,2,2,2,2,5,29,2053]),
       (6,[2,2,3,223,19051841]),
       (7,[2,2,5,13,43,109,691,3217,50982726517,149086949617,1915262531669526729246724322122591434184532896954771621935060557643434895506775439987839984150358015960664777123694234340388568568229])] (by decide +kernel)
  have h141 : facThrough 141 := facNext h140 811 500963456079836276348947413758993220666675626297227271731949786746906835959056860465502024064408716831136326567564982001150100233823009475519502960187758741716741310667
      [(7,[2,2,2,2,3,3,43,109]),
       (2,[2,5,7,839,12653,674929]),
       (6,[2,2,2,5,46643,501546954891011]),
       (3,[2,3,5,5,5,43,157]),
       (5,[2,5063251,935746184679257042921]),
       (3,[2,2,2,7,42101]),
       (11,[2,11,257,2357657]),
       (3,[2,2,2,491,13330192679,9475835610646865803653592343]),
       (3,[2,3,3,3,3,4813]),
       (7,[2,2,2,3,5,779707]),
       (19,[2,2,2,2,2,3,3,5,89,93564841]),
       (2,[2,3,3,3,5,7,2089,11991270022561,496164198494928811121342855507441175491417]),
       (2,[2,7,311,617,2837]),
       (10,[2,5,5,17,157]),
       (2,[2,3,133451]),
       (14,[2,3,79,800707,7621367867]),
       (2,[2,2,7,3391]),
       (3,[2,3,5,94949]),
       (19,[2,2,2,3,2848471,2892576752723253307,23490423721142342034935449096351156613525966308636007973652771]),
       (11,[2,47,3217]),
       (3,[2,2,2,601,302399]),
       (2,[2,2,3,3,5,5,1453934393]),
       (2,[2,3,3,1308540953701,4645139769575322278593011583067562894481291153364223283635836930120268112740743338974889]),
       (5,[2,2,2,3,1453,2053]),
       (2,[2,2,3,3,11,37,269,40429,71592217,109410401234781640767321572280137433595122277599451349823275061899776051119760650199353558763511055403]),
       (19,[2,2,2,3,5,5,311]),
       (2,[2,2,3,186601]),
       (3,[2,2,2,2,2,2,2239213]),
       (2,[2,13,143309633]),
       (2,[2,2,5,7,3726050459]),
       (7,[2,2,2,3,89,941,521647064261,1248149512547173408889002869861341770002673364089283542115976617115088258374679842210782272316179953381767629707855624853]),
       (3,[2,3,257,61153]),
       (2,[2,2,3,2689,94297927]),
       (3,[2,3,349,6337]),
       (2,[2,11,13269679]),
       (5,[2,2,2,3,1663,24019,291932939,3042805508437,1308682367003157201222838043257645170070607798909911865674602079207742480481525428484219292728408294207864792535814666144369370477260042809])] (by decide +kernel)
  have h142 : facThrough 142 := facNext h141 821 12687740599242033410033294727553849007786780169771479637199190504579110817131849405858855520468990279494056981479462309227984077504964117822299514198661720024304515626741
      [(2,[2,2,5,19,23,997]),
       (2,[2,2,3,5,41,389,8713781]),
       (11,[2,2,2,2,2,2,2,2,3,3,191,1109,12433,8338565590141]),
       (3,[2,3,3,5,13,53,619]),
       (2,[2,2,31,643,38384191]),
       (2,[2,11,56359]),
       (3,[2,3,59,1123]),
       (2,[2,2,3,67,1283,27697,397543,1239899,3060448316813,50595823746129035205289729]),
       (5,[2,31,5381]),
       (2,[2,2,383,333623]),
       (2,[2,3,13,29,137,199]),
       (3,[2,3,3,3,3,29,1471]),
       (2,[2,2,29,103,6910759,61668907,511110437,2180648049847765178758760386472009500890757075784260434913357]),
       (5,[2,41,10861,25183]),
       (5,[2,7,337,22428030167]),
       (5,[2,2,2,3,23,41,9461]),
       (2,[2,3,9871,214121353]),
       (12,[2,3,3,3,3,7,41,467,12681551252779,105815446327907,5675283226366190883882337793765916920470063473734353693085636526809078066587421342918717]),
       (3,[2,2,2,2,5,1789,6263,165357074902082727831044382043124697846145193022411085387697254362947078144574708718101466978031660932238536570440164359699]),
       (21,[2,2,2,2,2,2,2,2,5,7,79,10223]),
       (2,[2,19,5387]),
       (2,[2,89,191,204707]),
       (2,[2,2,3,17,2333]),
       (2,[2,3,5,83,475933]),
       (3,[2,3,5,37,523,6343,1185073171,6959628587,7236248321,148219560259192819084962527673029198311201499058876493048324128031233686216034746868394313077249967290951456693860225171951837071441])] (by decide +kernel)
  have h143 : facThrough 143 := facNext h142 823 423738541721195485764708906364280147394706965144485520284837860560713578173180476338354536893466229345516738422927751555090832826963944497037790065384819650583823511396897
      [(14,[2,2,3,7,49807]),
       (3,[2,3,3,3,3,5,5,617]),
       (17,[2,2,2,2,3,5,7,2693,2498851,4183789]),
       (6,[2,2,3,5,263,47299415056488381361]),
       (6,[2,3,746384769591386657876581]),
       (5,[2,2,3,3,3,7,13,19]),
       (3,[2,3,3,5,5,2239,2459,186733]),
       (11,[2,2,2,3,3,13,17203,462643229174851]),
       (7,[2,823,12011,7449484977319284200809,4478308617548319947259487]),
       (5,[2,79,347,547]),
       (2,[2,2,3,29989823]),
       (2,[2,2,359877877]),
       (11,[2,5,19,41,1439511509]),
       (2,[2,1051,11213794655111]),
       (14,[2,2,2,2,3,3,5,5,167]),
       (5,[2,3,13577]),
       (2,[2,3,81463]),
       (2,[2,2,488779,601201]),
       (29,[2,3,5,17,1175417694317]),
       (10,[2,2,2,2,3,7,19,61,3527,54629]),
       (2,[2,3,3,13,67,131]),
       (7,[2,2,3,13,307,2053819]),
       (3,[2,2,2,5,7,98361499549,75032846715793,599463024101671,23571396365043323,659552340343195756779382317209913685930160357976358199]),
       (15,[2,2,2,3,3,7,283,33863]),
       (6,[2,5,11,13,29,43]),
       (3,[2,2,2,1783211]),
       (2,[2,14265689]),
       (7,[2,2,2,3,59,491]),
       (2,[2,2,695257]),
       (2,[2,2781029]),
       (3,[2,3,5,1571,28163,5562059,28531379,4829947417,19258904201817114200630799257406098449889782563966561993164573615143280309459701135635282204647375237664724505321]),
       (2,[2,2,191,3089]),
       (6,[2,3,5,7,10711]),
       (2,[2,163,863]),
       (3,[2,3,3,13,113,1181,281339,2249311,2359997,19593349469055988329348646841719252121831030217031281317329791118417623772492314365674292935313212938053384157365266401462275048522443277976795631])] (by decide +kernel)
  have h144 : facThrough 144 := facNext h143 827 9653388840777864492279045221614193193498535326512962326780294994229855960838750860176800769910269967773226629457210130770514770514141887399194192387902680224244885486255515
      [(10,[2,5,103,44203]),
       (11,[2,2,2,3,5,349,45529091]),
       (3,[2,2,2,2,5,2657]),
       (2,[2,212561]),
       (5,[2,2,2,2,2,2,2,3,911,425123]),
       (5,[2,2,2,2,2,2,2,2,3,3,461,55849]),
       (2,[2,5,181,59319680257,148718228353,1906758331081]),
       (13,[2,2,2,3,79,433]),
       (3,[2,2,2,5,820969]),
       (3,[2,3,5,32838761]),
       (2,[2,3,3,11,61,14479]),
       (5,[2,2,2,3,13,401]),
       (5,[2,23,269,3631,125113,174877363,985162831,30446489965119231669728608163252875811]),
       (3,[2,3,13,37,113]),
       (2,[2,2,326119]),
       (47,[2,5,41,2591]),
       (2,[2,2,13,35879,1062311,1304477,29486121073020328586036170530479637573976414095604252105977803860727]),
       (10,[2,3,3,3,5,431]),
       (3,[2,2,2,449,116371]),
       (10,[2,3,5,83,2213]),
       (2,[2,2,7,13,151,2377,5510371,418004633,76234125531553242543653014752020283797504826014618476238904888943020765660414654107453]),
       (3,[2,2,2,16217]),
       (3,[2,3,5,129737]),
       (3,[2,3,3,1949,3892111]),
       (2,[2,3,3,3,5,5,17,9283]),
       (2,[2,3,83,389]),
       (2,[2,2,26959]),
       (2,[2,71,571]),
       (7,[2,2,2,2,3,3,5,48049,51487,81083,107837,193723,213044851,136543038103,22941344723987992299635178041653449331367826405755660924766006263280368296395703909698804538272475252544375213]),
       (2,[2,2,113,1193]),
       (7,[2,2,2,3,539237]),
       (13,[2,2,2,3,3,3,5,5,5,5,29,269,12941689,2013504963292076217208369471005330996264091497186984828420749217751429018267853031573222442809493537031645556236773991015065679836343174433592231652071534321])] (by decide +kernel)
  exact h144

private theorem fac_rows : ∀ n : ℕ, 1 ≤ n → n ≤ 144 →
    ∃ d e : ℕ, d * e = primorial (Nat.nth Nat.Prime (n - 1)) ∧ (d + e).Prime := by
  intro n hn hB
  obtain ⟨d, e, _, _, he, hp⟩ := fac_balanced_rows n hn hB
  exact ⟨d, e, he, hp⟩

/-- Of the ordered partitions surviving to X², more than 9/n of them
    survive through the cube root of their respective sums. -/
def H1 : Prop := ∀ n : ℕ, 144 < n →
  let X := Nat.nth Nat.Prime (n-1)
  9 * (facLive X (X^2)).card < n * (facDeep X).card

/-- The number of prime pairs q ≤ r < q² with q > X² and (qr)²−4X#
    a square is at most 4/n times the number of X²-sifted partitions. -/
def H2 : Prop := ∀ n : ℕ, 144 < n →
  let X := Nat.nth Nat.Prime (n-1)
  n * (facPairs X).card ≤ 4 * (facLive X (X^2)).card

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a103786.main := by
  intro loss pairs n hn
  rcases le_or_gt n 144 with h|h
  · obtain ⟨d,e,de,pr⟩ := fac_rows n hn h
    exact fac_output hn rfl de pr
  exact fac_tail hn rfl (loss n h) (pairs n h)

end OMA.R_oeis_a103786_R1
