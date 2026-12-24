import FormalConjectures.OEIS.«113213»

-- Reduction OeisA113213.conjecture.R2
-- Credit: @Zihanbubu
/-!
On the offset class 6j+3, the two arguments avoid 2 and 3 for n large.
We separate a first moment on the two sides from a lower bound on the
centered cross moment. The centering 3 is the reciprocal density of units
modulo 6. Neither hypothesis asks for a prime pair.

Proper prime powers must be removed: a positive von Mangoldt product
alone would not suffice. A short interval around 2^n contains at most
one k-th power for each k >= 2, across BOTH sides together. This gives
an unconditional cardinality bound on the contaminated offsets.
-/
namespace OMA.R_OeisA113213_conjecture_R2
open OeisA113213 ArithmeticFunction Filter Finset

def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, 5 * (n : ℝ)^3 ≤
    ∑ j ∈ range (n^3), (Λ (2^n - (6*j+3)) + Λ (2^n + (6*j+3)))

def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, -(4 : ℝ) * n^3 ≤
    ∑ j ∈ range (n^3), (Λ (2^n - (6*j+3)) - 3) * (Λ (2^n + (6*j+3)) - 3)

lemma spacing {p q k : ℕ} (hk : 2 ≤ k) (hlt : p < q) :
    p^k ≤ (q^k - p^k)^2 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm 2 r]
  have h : p^(r+1) * (p+1) ≤ q^(r+1) * q :=
    Nat.mul_le_mul (Nat.pow_le_pow_left hlt.le _) hlt
  have gap : p^(r+1) ≤ q^(r+2) - p^(r+2) := by
    rw [pow_succ q (r+1), pow_succ p (r+1)]
    rw [Nat.mul_add, Nat.mul_one] at h
    omega
  calc
    p^(r+2) = p^(r+1) * p := pow_succ _ _
    _ ≤ (p^(r+1))^2 := by
      rw [sq]
      exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _)
    _ ≤ _ := Nat.pow_le_pow_left gap _

lemma unique_power {l u k p q : ℕ} (hwidth : (u-l)^2 < l) (hk : 2 ≤ k)
    (hp : l ≤ p^k ∧ p^k ≤ u) (hq : l ≤ q^k ∧ q^k ≤ u) : p^k = q^k := by
  have rule (x y : ℕ) (h : x < y) (hx : l ≤ x^k) (hy : y^k ≤ u) : False := by
    have hle := Nat.pow_le_pow_left (show y^k - x^k ≤ u-l by omega) 2
    have := spacing hk h
    omega
  rcases lt_trichotomy p q with h|h|h
  · exact (rule p q h hp.1 hq.2).elim
  · rw [h]
  · exact (rule q p h hq.1 hp.2).elim

lemma proper {n x : ℕ} (hx : x < 2^(n+1)) (hn : ¬ x.Prime) (hv : Λ x ≠ 0) :
    ∃ k ∈ range (n+1), 2 ≤ k ∧ ∃ p : ℕ, x = p^k := by
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp (vonMangoldt_ne_zero_iff.mp hv)
  have h2 : k ≠ 1 := by rintro rfl; simp [hp] at hn
  have hlt : k < n+1 := by
    by_contra! he
    exact (not_le.mpr hx) ((Nat.pow_le_pow_right (by decide : 0 < 2) he).trans
      (Nat.pow_le_pow_left hp.two_le _))
  exact ⟨k, mem_range.mpr hlt, by omega, p, rfl⟩

lemma narrow : ∀ᶠ n : ℕ in atTop, 150*n^6 < 2^n := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 6 (by norm_num : (1:ℝ) < 2)).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/150))
  filter_upwards [h] with n hn
  have t := (div_lt_iff₀ (by positivity : (0:ℝ) < 2^n)).mp hn
  have h' : 150 * (n:ℝ)^6 < 2^n := by linarith
  exact_mod_cast h'

lemma weight_le {n x : ℕ} (hx : x < 2^(n+1)) : Λ x ≤ (n:ℝ)+1 := by
  by_cases h : x = 0
  · subst x
    simp
    positivity
  calc
    _ ≤ Real.log x := vonMangoldt_le_log
    _ ≤ Real.log ((2:ℝ)^(n+1)) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hx.le)
    _ = ((n:ℝ)+1)*Real.log 2 := by rw [Real.log_pow]; push_cast; rfl
    _ ≤ _ := by
      have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
      exact mul_le_of_le_one_right (by positivity) hlog

lemma moment (n : ℕ) (L R : ℕ → ℝ)
    (hL : 5 * (n:ℝ)^3 ≤ ∑ j ∈ range (n^3), (L j + R j))
    (hR : -(4:ℝ) * n^3 ≤ ∑ j ∈ range (n^3), (L j-3)*(R j-3)) :
    2 * (n:ℝ)^3 ≤ ∑ j ∈ range (n^3), L j * R j := by
  have e : (∑ j ∈ range (n^3), (L j-3)*(R j-3)) =
      (∑ j ∈ range (n^3), L j * R j) - 3*(∑ j ∈ range (n^3), (L j+R j)) + 9*n^3 := by
    simp_rw [show ∀ j, (L j-3)*(R j-3) = L j*R j - 3*(L j+R j) + 9 from fun j => by ring]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    push_cast
    ring
  linarith

lemma support_bound (n : ℕ) (hn : 5 ≤ n) (hsize : 150*n^6 < 2^n)
    (T : Finset ℕ) (ht : ∀ j ∈ T, j < n^3 ∧
      Λ (2^n - (6*j+3)) * Λ (2^n + (6*j+3)) ≠ 0 ∧
      ¬ ((2^n - (6*j+3) : ℕ).Prime ∧ (2^n + (6*j+3) : ℕ).Prime)) :
    T.card ≤ n+1 := by
  let l := 2^n - 6*n^3
  let u := 2^n + 6*n^3
  have hc : n^3 ≤ n^6 := Nat.pow_le_pow_right (by omega) (by decide)
  have hw : (u-l)^2 < l := by
    have e : u-l = 12*n^3 := by unfold u l; omega
    rw [e, show (12*n^3)^2 = 144*n^6 by ring]
    unfold l
    omega
  have witness (j : ℕ) (hj : j ∈ T) :
      ∃ k ∈ range (n+1), 2 ≤ k ∧ ∃ p : ℕ, (l ≤ p^k ∧ p^k ≤ u) ∧
        (p^k + (6*j+3) = 2^n ∨ p^k = 2^n + (6*j+3)) := by
    obtain ⟨hj',hne,hbad⟩ := ht j hj
    have upper : u < 2^(n+1) := by unfold u; rw [pow_succ 2 n]; omega
    unfold l u at *
    by_cases h : (2^n - (6*j+3) : ℕ).Prime
    · obtain ⟨k,hk,h2,p,he⟩ := proper (n:=n) (x:=2^n+(6*j+3)) (by omega)
        (fun h' => hbad ⟨h,h'⟩) (right_ne_zero_of_mul hne)
      exact ⟨k,hk,h2,p,by omega,Or.inr he.symm⟩
    · obtain ⟨k,hk,h2,p,he⟩ := proper (n:=n) (by omega) h (left_ne_zero_of_mul hne)
      exact ⟨k,hk,h2,p,by omega,Or.inl (by omega)⟩
  choose! k hmem hprop using witness
  rw [← card_range (n+1)]
  apply card_le_card_of_injOn k
  · exact fun j hj => hmem j hj
  · intro i hi j hj e
    obtain ⟨hki,x,hx,hxi⟩ := hprop i hi
    obtain ⟨_,y,hy,hyj⟩ := hprop j hj
    change k i = k j at e
    rw [← e] at hy hyj
    have := unique_power hw hki hx hy
    omega

lemma many_pairs (n : ℕ) (hn : 10 ≤ n) (hsize : 150*n^6 < 2^n)
    (hm : 2 * (n:ℝ)^3 ≤ ∑ j ∈ range (n^3),
      Λ (2^n - (6*j+3)) * Λ (2^n + (6*j+3))) :
    n < 2 * ((range (n^3)).filter fun j =>
      (2^n - (6*j+3) : ℕ).Prime ∧ (2^n + (6*j+3) : ℕ).Prime).card := by
  let w := fun j : ℕ => Λ (2^n - (6*j+3)) * Λ (2^n + (6*j+3))
  let good := fun j : ℕ => (2^n - (6*j+3) : ℕ).Prime ∧ (2^n + (6*j+3) : ℕ).Prime
  let S := (range (n^3)).filter fun j => w j ≠ 0
  let T := S.filter fun j => ¬ good j
  let G := (range (n^3)).filter good
  have hb : T.card ≤ n+1 := by
    apply support_bound n (by omega) hsize
    intro j hj
    obtain ⟨hs,hg⟩ := mem_filter.mp hj
    obtain ⟨hr,hw⟩ := mem_filter.mp hs
    exact ⟨mem_range.mp hr, hw, hg⟩
  have size : S.card ≤ T.card + G.card := by
    apply le_trans _ (card_union_le T G)
    apply card_le_card
    intro j hj
    by_cases h : good j
    · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hj).1,h⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hj,h⟩)
  have bound : 2 * (n:ℝ)^3 ≤ (S.card:ℝ) * ((n:ℝ)+1)^2 := by
    calc
      _ ≤ ∑ j ∈ range (n^3), w j := hm
      _ = ∑ j ∈ S, w j := by
        unfold S
        rw [sum_filter]
        apply sum_congr rfl
        intro i _
        by_cases hi : w i = 0 <;> simp [hi]
      _ ≤ ∑ _j ∈ S, ((n:ℝ)+1)^2 := by
        apply sum_le_sum
        intro j hj
        have ht := mem_range.mp (mem_filter.mp hj).1
        have hc : n^3 ≤ n^6 := Nat.pow_le_pow_right (by omega) (by decide)
        rw [sq]
        unfold w
        apply mul_le_mul (weight_le _) (weight_le _) vonMangoldt_nonneg (by positivity)
        all_goals rw [pow_succ]; omega
      _ = _ := by simp
  change n < 2*G.card
  by_contra! few
  have hs : 2 * S.card ≤ 3*n+2 := by omega
  have hs' : 2 * (S.card:ℝ) ≤ 3*(n:ℝ)+2 := by exact_mod_cast hs
  have hn' : (10:ℝ) ≤ n := by exact_mod_cast hn
  have hneg := mul_le_mul_of_nonneg_right hs' (sq_nonneg ((n:ℝ)+1))
  have aux : 10*(n:ℝ)^2 ≤ (n:ℝ)^3 := by nlinarith [mul_le_mul_of_nonneg_right hn' (sq_nonneg (n:ℝ))]
  nlinarith [mul_le_mul_of_nonneg_right (show (0:ℝ) ≤ n-8 by linarith) (sq_nonneg (n:ℝ))]

lemma head_le (xs : List ℕ) (P : ℕ → Bool) (m : ℕ)
    (hm : m ∈ xs) (hp : P m) (ho : xs.Pairwise (· < ·)) :
    (xs.filter P).headD 0 ≤ m := by
  induction xs with
  | nil => simp at hm
  | cons x xs ih =>
    rw [List.pairwise_cons] at ho
    rw [List.filter_cons]
    split
    · simp only [List.headD_cons]
      rcases List.mem_cons.mp hm with rfl|ht
      · exact le_rfl
      · exact (ho.1 m ht).le
    · rcases List.mem_cons.mp hm with e|ht
      · subst x; simp_all
      · exact ih ht ho.2

theorem main : H1 → H2 → type_of% @OeisA113213.conjecture := by
  intro h1 h2
  have ev : ∀ᶠ n : ℕ in atTop, (∃ m : ℕ, (2^n-m : ℕ).Prime ∧ (2^n+m : ℕ).Prime) ∧
      a n ≤ 6*n^3 := by
    unfold H1 at h1
    unfold H2 at h2
    filter_upwards [h1,h2,narrow,eventually_ge_atTop 10] with n hl hr hs hn
    have many := many_pairs n hn hs (moment n (fun j => Λ (2^n-(6*j+3)))
      (fun j => Λ (2^n+(6*j+3))) hl hr)
    have pos : 0 < ((range (n^3)).filter fun j =>
        (2^n - (6*j+3) : ℕ).Prime ∧ (2^n + (6*j+3) : ℕ).Prime).card := by omega
    obtain ⟨j,hj⟩ := card_pos.mp pos
    obtain ⟨hj,hp⟩ := mem_filter.mp hj
    have hlt := mem_range.mp hj
    have hc : n^3 ≤ n^6 := Nat.pow_le_pow_right (by omega) (by decide)
    refine ⟨⟨6*j+3,hp⟩, le_trans ?_ (show 6*j+3 ≤ 6*n^3 by omega)⟩
    unfold a
    apply head_le _ _ _ (List.mem_range.mpr (by omega)) _ List.pairwise_lt_range
    simpa using hp
  refine ⟨ev.mono (fun _ h => h.1), Asymptotics.IsBigO.of_bound 6 ?_⟩
  filter_upwards [ev] with n h
  simp only [Real.norm_eq_abs, Nat.abs_cast, abs_pow]
  exact_mod_cast h.2

end OMA.R_OeisA113213_conjecture_R2
