import OMAReductions.R_oeis_a006370_R1_H4_R1

-- Reduction oeis-a006370.R1.H4.R1.H2.R2 of step oeis-a006370.R1.H4.R1.H2
-- Credit: @kumagi

/-!
# Inverse branching for the high Collatz classes

Separate cycles above 30 (H1) from a sparsity question (H2). H2 only tests
nonrepeating orbits starting in one class modulo 18. The estimate it asks
for is at most C * 4^k such starts through 8^k.

Use predecessors m = (2^j n - 1)/3 of odd n. Their odd successor is unique.
A finite certificate modulo 81 shows that the mass w(n mod 27) / n^(2/3)
expands by a factor of at least 201/200 under the first twelve branches.
Any odd argument coprime to three also has an odd predecessor equal to
one modulo 18 with j at most 18. This transfers the expansion to H2.
One layer raises the size cutoff by at most 8^4. The counting bound limits
mass growth on this scale to (1001/1000)^4, strictly less than 201/200.
The argument works for every odd starting value at least 31.
-/

namespace OMA.R_oeis_a006370_R1_H4_R1_H2_R2

open Finset OMA.S_oeis_a006370

def H1 : Prop :=
  ∀ n k : ℕ, 0 < k → collatzStep^[k] n = n →
    ∃ i : ℕ, collatzStep^[i] n < 31

def H2 : Prop :=
  ∃ C : ℕ, ∀ k : ℕ, ∀ s : Finset ℕ,
    (∀ n ∈ s, n % 18 = 1 ∧ Function.Injective (fun i : ℕ => collatzStep^[i] n)) →
    (∀ n ∈ s, n ≤ 8^k) → s.card ≤ C * 4^k

lemma halve (k n : ℕ) : collatzStep^[k] (2^k*n) = n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, pow_succ', mul_assoc, collatzStep,
      if_pos (even_two_mul _), Nat.mul_div_cancel_left _ (by decide : 0 < 2), ih]

lemma branch {n j : ℕ} (hj : 1 ≤ j) (he : 2^j*n % 3 = 1) :
    Odd (2^j*n/3) ∧ 3*(2^j*n/3)+1 = 2^j*n ∧
    collatzStep^[j+1] (2^j*n/3) = n := by
  have hd : 2 ∣ 2^j*n := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : j ≠ 0)) _
  have ho : Odd (2^j*n/3) := Nat.odd_iff.mpr (by omega)
  have eq : 3*(2^j*n/3)+1 = 2^j*n := by omega
  refine ⟨ho, eq, ?_⟩
  rw [Function.iterate_succ_apply, collatzStep, if_neg (Nat.not_even_iff_odd.mpr ho),
    eq, halve]

lemma unique_odd {i j m n : ℕ} (hm : Odd m) (hn : Odd n)
    (h : 2^i*m = 2^j*n) : m = n ∧ i = j := by
  have aux {a b x y : ℕ} (ho : Odd x) (he : 2^a*x = 2^b*y) : b ≤ a := by
    by_contra! hlt
    have hv : 2^a * 2 ∣ 2^a * x := by
      rw [he, ← pow_succ]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ hlt) _
    have hv' := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2^a) hv
    rw [Nat.odd_iff] at ho
    omega
  have hij := le_antisymm (aux hn h.symm) (aux hm h)
  subst j
  exact ⟨Nat.eq_of_mul_eq_mul_left (by positivity) h, rfl⟩

lemma move {m n k : ℕ} (he : collatzStep^[k] m = n) :
    Function.Injective (fun i : ℕ => collatzStep^[i] m) ↔
      Function.Injective (fun i : ℕ => collatzStep^[i] n) := by
  subst n
  constructor
  · intro h i j e
    dsimp only at e
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at e
    exact Nat.add_right_cancel (h e)
  · intro h i j e
    apply h
    dsimp only at e ⊢
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm i k,
      add_comm j k, Function.iterate_add_apply, Function.iterate_add_apply, e]

set_option maxHeartbeats 2000000 in
lemma certificate :
    ∃ w c : ℕ → ℕ, (∀ n, w (n%27) ≤ 116) ∧
      (∀ n, 0 < w (n%27) ↔ n%3 ≠ 0) ∧
      (∀ j ∈ Icc 1 12, (c j)^3 * (2^j)^2 ≤ 10000^3 * 3^2) ∧
      ∀ n : ℕ, 10050 * w (n%27) ≤
        ∑ j ∈ (Icc 1 12).filter (fun j => 2^j*n % 3 = 1), c j * w (2^j*n/3%27) := by
  let w := fun i : ℕ => ([0,56,88,0,38,45,0,22,60,0,71,80,0,57,35,0,28,116,0,50,112,0,73,32,0,20,91] : List ℕ)[i]?.getD 0
  let c := fun i : ℕ =>
    ([0,13103,8254,5200,3275,2063,1300,818,515,325,204,128,81] : List ℕ)[i]?.getD 0
  refine ⟨w,c,?_,?_,?_,?_⟩
  · intro n
    have := Nat.mod_lt n (by decide : 0 < 27)
    interval_cases h : n%27 <;> decide +kernel
  · intro n
    rw [← Nat.mod_mod_of_dvd n (by decide : 3 ∣ 27)]
    have := Nat.mod_lt n (by decide : 0 < 27)
    interval_cases h : n%27 <;> decide +kernel
  · intro j hj
    obtain ⟨hl,hu⟩ := mem_Icc.mp hj
    interval_cases j <;> decide +kernel
  · have tab : ∀ i : Fin 81, 10050 * w (i.val%27) ≤
        ∑ j ∈ (Icc 1 12).filter (fun j => 2^j*i.val % 3 = 1),
          c j * w (2^j*i.val/3%27) := by
      unfold w c
      decide +kernel
    intro n
    have h := tab ⟨n%81, Nat.mod_lt _ (by decide)⟩
    dsimp only at h
    have h3 (j : ℕ) : 2^j*(n%81)%3 = 2^j*n%3 := by
      rw [Nat.mul_mod, Nat.mod_mod_of_dvd n (by decide : 3 ∣ 81), ← Nat.mul_mod]
    have h27 (j : ℕ) : 2^j*(n%81)/3%27 = 2^j*n/3%27 := by
      rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (2^j*n),
        show 3*27 = 81 by decide, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    simpa only [Nat.mod_mod_of_dvd n (by decide : 27 ∣ 81), h3, h27] using h

lemma cube_mass (n : ℕ) : ((n : ℝ) ^ (2/3 : ℝ))^3 = (n : ℝ)^2 := by
  rw [← Real.rpow_mul_natCast (by positivity), show (2/3 : ℝ) * (↑(3 : ℕ)) = ↑(2 : ℕ) by
    norm_num, Real.rpow_natCast]

lemma ratio {c j m n : ℕ} (hn : 0 < n) (hm : 0 < m) (he : 3*m+1 = 2^j*n)
    (hc : c^3 * (2^j)^2 ≤ 10000^3 * 3^2) :
    (c : ℝ) / (n : ℝ)^(2/3 : ℝ) ≤ 10000 / (m : ℝ)^(2/3 : ℝ) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
  rw [mul_pow, mul_pow, cube_mass, cube_mass]
  suffices h : c^3 * m^2 ≤ 10000^3 * n^2 by exact_mod_cast h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3^2 by decide)
  calc
    _ = c^3 * (3*m)^2 := by ring
    _ ≤ c^3 * (2^j*n)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
    _ = c^3 * (2^j)^2 * n^2 := by rw [mul_pow, mul_assoc]
    _ ≤ 10000^3 * 3^2 * n^2 := Nat.mul_le_mul_right _ hc
    _ = _ := by ring

lemma weights :
    ∃ V : ℕ → ℝ, (∀ n, 0 ≤ V n) ∧
      (∀ n : ℕ, n%3 ≠ 0 → 0 < V n) ∧ (∀ n : ℕ, n%3 = 0 → V n = 0) ∧
      (∀ n : ℕ, V n ≤ 116 / (n : ℝ)^(2/3 : ℝ)) ∧
      ∀ n : ℕ, Odd n → 201/200 * V n ≤
        ∑ j ∈ (Icc 1 12).filter (fun j => 2^j*n % 3 = 1), V (2^j*n/3) := by
  obtain ⟨w,c,hw,hw',hc,ht⟩ := certificate
  let V := fun n : ℕ => (w (n%27) : ℝ) / (n : ℝ)^(2/3 : ℝ)
  refine ⟨V, fun n => by unfold V; positivity, ?_, ?_, ?_, ?_⟩
  · intro n h
    have hn : 0 < n := by omega
    have hp := (hw' n).mpr h
    unfold V
    positivity
  · intro n h
    have hz : w (n%27) = 0 := Nat.eq_zero_of_not_pos (fun h' => (hw' n).mp h' h)
    simp [V, hz]
  · intro n
    exact div_le_div_of_nonneg_right (by exact_mod_cast hw n) (by positivity)
  intro n ho
  have hn := ho.pos
  let s := (Icc 1 12).filter (fun j => 2^j*n % 3 = 1)
  have hh : 10050 * (w (n%27) : ℝ) ≤ ∑ j ∈ s, (c j : ℝ) * w (2^j*n/3%27) := by
    exact_mod_cast ht n
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 10000 by norm_num)
  calc
    10000 * (201/200 * V n) = 10050 * (w (n%27) : ℝ) / (n : ℝ)^(2/3 : ℝ) := by
      unfold V
      ring
    _ ≤ (∑ j ∈ s, (c j : ℝ) * w (2^j*n/3%27)) / (n : ℝ)^(2/3 : ℝ) :=
      div_le_div_of_nonneg_right hh (by positivity)
    _ ≤ 10000 * ∑ j ∈ s, V (2^j*n/3) := by
      rw [Finset.sum_div, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨hi,he⟩ := mem_filter.mp hj
      obtain ⟨ho',he',_⟩ := branch (mem_Icc.mp hi).1 he
      have h := mul_le_mul_of_nonneg_right (ratio hn ho'.pos he' (hc j hi))
        (show (0 : ℝ) ≤ w (2^j*n/3%27) by positivity)
      unfold V
      convert h using 1 <;> ring

lemma to_one {n : ℕ} (hn : n % 3 ≠ 0) :
    ∃ j : ℕ, (1 ≤ j ∧ j ≤ 18) ∧ 2^j*n % 3 = 1 ∧ 2^j*n/3 % 18 = 1 := by
  have tab : ∀ i : Fin 27, i.val%3 ≠ 0 → ∃ j : Fin 18, 2^(j.val+1)*i.val%27 = 4 := by
    decide +kernel
  obtain ⟨j,h⟩ := tab ⟨n%27, Nat.mod_lt _ (by decide)⟩
    (by simpa only [Nat.mod_mod_of_dvd n (by decide : 3 ∣ 27)] using hn)
  change 2^(j.val+1)*(n%27)%27 = 4 at h
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod] at h
  have he : 2^(j.val+1)*n%3 = 1 := by omega
  have ho := (branch (by omega : 1 ≤ j.val+1) he).1
  rw [Nat.odd_iff] at ho
  exact ⟨j.val+1, ⟨by omega, by omega⟩, he, by omega⟩

lemma shells (h : H2) :
    ∃ C : ℝ, ∀ k : ℕ, ∀ s : Finset ℕ,
      (∀ n ∈ s, n % 18 = 1 ∧ Function.Injective (fun i : ℕ => collatzStep^[i] n)) →
      (∀ n ∈ s, n ≤ 8^k) →
      ∑ n ∈ s, 1 / (n : ℝ)^(2/3 : ℝ) ≤ C * (1001/1000)^k := by
  obtain ⟨C,hC⟩ := h
  refine ⟨4000*C, ?_⟩
  intro k
  induction k with
  | zero =>
    intro s hs hu
    have hcard : (s.card : ℝ) ≤ C := by
      exact_mod_cast (show s.card ≤ C by simpa using hC 0 s hs hu)
    have h1 (n : ℕ) (hn : n ∈ s) : n = 1 := by
      have := hu n hn
      have := (hs n hn).1
      omega
    calc
      _ = ∑ _n ∈ s, (1:ℝ) := by
        apply Finset.sum_congr rfl
        intro n hn
        simp [h1 n hn]
      _ ≤ _ := by simp; linarith
  | succ k ih =>
    intro s hs hu
    let t := s.filter fun n => ¬ n ≤ 8^k
    have ht := filter_subset (fun n => ¬ n ≤ 8^k) s
    have hcard : (t.card : ℝ) ≤ C * (4:ℝ)^(k+1) := by
      exact_mod_cast hC (k+1) t (fun n hn => hs n (ht hn)) (fun n hn => hu n (ht hn))
    have hb : ∑ n ∈ t, 1 / (n : ℝ)^(2/3 : ℝ) ≤ 4*C := by
      calc
        _ ≤ ∑ _n ∈ t, 1 / (4:ℝ)^k := by
          apply Finset.sum_le_sum
          intro n hn
          apply one_div_le_one_div_of_le (by positivity)
          apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
          rw [cube_mass, ← pow_mul, mul_comm k, pow_mul, show (4:ℝ)^3 = 8^2 by norm_num,
            ← pow_mul, mul_comm 2 k, pow_mul]
          have hle : 8^k ≤ n := le_of_not_ge (mem_filter.mp hn).2
          exact_mod_cast Nat.pow_le_pow_left hle 2
        _ ≤ 4*C := by
          rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
          rw [pow_succ] at hcard
          linarith
    have hl := ih (s.filter fun n => n ≤ 8^k)
      (fun n hn => hs n (mem_filter.mp hn).1) (fun _ hn => (mem_filter.mp hn).2)
    rw [← Finset.sum_filter_add_sum_filter_not s (fun n => n ≤ 8^k), pow_succ]
    have hc := mul_le_mul_of_nonneg_left
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 1001/1000) (n := k)) (Nat.cast_nonneg (α := ℝ) C)
    exact (add_le_add hl hb).trans (by linarith)

lemma transfer {V : ℕ → ℝ} (hz : ∀ n : ℕ, n%3 = 0 → V n = 0)
    (hV : ∀ n : ℕ, V n ≤ 116 / (n : ℝ)^(2/3 : ℝ)) (h : H2) :
    ∃ B : ℝ, ∀ k : ℕ, ∀ s : Finset ℕ,
      (∀ n ∈ s, Odd n ∧ Function.Injective (fun i : ℕ => collatzStep^[i] n)) →
      (∀ n ∈ s, n ≤ 8^k) → ∑ n ∈ s, V n ≤ B * (1001/1000)^(k+6) := by
  obtain ⟨C,hC⟩ := shells h
  let K := 116 * ((2:ℝ)^18)^(2/3 : ℝ)
  refine ⟨K*C, ?_⟩
  intro k s hs hsize
  let t := s.filter (fun n => n%3 ≠ 0)
  have ht (n : ℕ) (hn : n ∈ t) := to_one (mem_filter.mp hn).2
  choose! j hj using ht
  let z := fun n => 2^(j n)*n/3
  have eq (n : ℕ) (hn : n ∈ t) := branch (hj n hn).1.1 (hj n hn).2.1
  have hi : Set.InjOn z ↑t := by
    intro a ha b hb e
    have h : 2^(j a)*a = 2^(j b)*b := by
      rw [← (eq a ha).2.1, ← (eq b hb).2.1]
      exact congrArg (fun x => 3*x+1) e
    exact (unique_odd (hs a (mem_filter.mp ha).1).1 (hs b (mem_filter.mp hb).1).1 h).1
  have hb := hC (k+6) (t.image z) (by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    exact ⟨(hj n hn).2.2, (move (eq n hn).2.2).mpr (hs n (mem_filter.mp hn).1).2⟩) (by
    intro m hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    rw [add_comm k, pow_add, show (8:ℕ)^6 = 2^18 by decide]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) (hj n hn).1.2) (hsize n (mem_filter.mp hn).1)))
  rw [Finset.sum_image hi] at hb
  have hst : ∑ n ∈ s, V n = ∑ n ∈ t, V n := by
    symm
    apply Finset.sum_subset (filter_subset _ _)
    intro n hn hnt
    exact hz n (by_contra fun h' => hnt (mem_filter.mpr ⟨hn,h'⟩))
  rw [hst, mul_assoc K]
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (show 0 ≤ K by unfold K; positivity))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  have hn' := (hs n (mem_filter.mp hn).1).1.pos
  have hm : 0 < z n := (eq n hn).1.pos
  have hu : z n ≤ 2^18*n := (Nat.div_le_self _ _).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (hj n hn).1.2))
  have hv : (z n : ℝ)^(2/3 : ℝ) ≤ ((2:ℝ)^18 * n)^(2/3 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) (by norm_num)
  rw [Real.mul_rpow (by positivity) (by positivity)] at hv
  apply (hV n).trans
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
  unfold K
  rw [mul_assoc 116]
  exact mul_le_mul_of_nonneg_left hv (by norm_num)

lemma expand {V : ℕ → ℝ}
    (grow : ∀ n : ℕ, Odd n → 201/200 * V n ≤
        ∑ j ∈ (Icc 1 12).filter (fun j => 2^j*n % 3 = 1), V (2^j*n/3))
    (k : ℕ) (s : Finset ℕ) (hb : ∀ n ∈ s, n ≤ 8^k)
    (hs : ∀ n ∈ s, Odd n ∧ Function.Injective (fun i : ℕ => collatzStep^[i] n)) :
    ∃ t : Finset ℕ,
      (∀ n ∈ t, Odd n ∧ Function.Injective (fun i : ℕ => collatzStep^[i] n)) ∧
      (∀ n ∈ t, n ≤ 8^(k+4)) ∧
      201/200 * (∑ n ∈ s, V n) ≤ ∑ n ∈ t, V n := by
  let J := fun n : ℕ => (Icc 1 12).filter (fun j => 2^j*n % 3 = 1)
  let z := fun a : Σ _ : ℕ, ℕ => 2^a.2*a.1/3
  have eq (n j : ℕ) (h : j ∈ J n) := branch (mem_Icc.mp (mem_filter.mp h).1).1
    (mem_filter.mp h).2
  have hi : Set.InjOn z ↑(s.sigma J) := by
    rintro ⟨n,i⟩ h ⟨m,j⟩ h' e
    obtain ⟨hn,hi⟩ := mem_sigma.mp h
    obtain ⟨hm,hj⟩ := mem_sigma.mp h'
    have he : 2^i*n = 2^j*m := by
      rw [← (eq n i hi).2.1, ← (eq m j hj).2.1]
      exact congrArg (fun x => 3*x+1) e
    obtain ⟨rfl,rfl⟩ := unique_odd (hs n hn).1 (hs m hm).1 he
    rfl
  refine ⟨(s.sigma J).image z, ?_, ?_, ?_⟩
  · intro m hm
    obtain ⟨⟨n,j⟩, ha, rfl⟩ := mem_image.mp hm
    obtain ⟨hn,hj⟩ := mem_sigma.mp ha
    exact ⟨(eq n j hj).1, (move (eq n j hj).2.2).mpr (hs n hn).2⟩
  · intro m hm
    obtain ⟨⟨n,j⟩,ha,rfl⟩ := mem_image.mp hm
    obtain ⟨hn,hj⟩ := mem_sigma.mp ha
    have hj' : j ≤ 12 := (mem_Icc.mp (mem_filter.mp hj).1).2
    rw [add_comm k, pow_add, show (8:ℕ)^4 = 2^12 by decide]
    exact (Nat.div_le_self _ _).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hj') (hb n hn))
  · rw [Finset.sum_image hi, Finset.mul_sum]
    exact (Finset.sum_le_sum (s := s) (fun n hn => grow n (hs n hn).1)).trans_eq
      (Finset.sum_sigma' s J (fun n j => V (2^j*n/3)))

theorem no_escape (h : H2) (n : ℕ) (ho : Odd n) :
    ¬ Function.Injective (fun i : ℕ => collatzStep^[i] n) := by
  intro hinj
  obtain ⟨k,m,hm,he⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : 3*n+1 ≠ 0)
  have h3 : m % 3 ≠ 0 := by
    intro hd
    have : 3 ∣ 3*n+1 := he.symm ▸ dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hd) _
    omega
  have e : collatzStep^[k+1] n = m := by
    rw [Function.iterate_succ_apply, collatzStep, if_neg (Nat.not_even_iff_odd.mpr ho),
      he, halve]
  obtain ⟨V,_,hp,hz,hV,grow⟩ := weights
  obtain ⟨B,hB⟩ := transfer hz hV h
  have many (r : ℕ) : ∃ s : Finset ℕ,
      (∀ a ∈ s, Odd a ∧ Function.Injective (fun i : ℕ => collatzStep^[i] a)) ∧
      (∀ n ∈ s, n ≤ 8^(m + 4*r)) ∧
      (201/200 : ℝ)^r * V m ≤ ∑ a ∈ s, V a := by
    induction r with
    | zero =>
      exact ⟨{m}, by simpa only [mem_singleton, forall_eq] using
        (show Odd m ∧ Function.Injective (fun i : ℕ => collatzStep^[i] m) from
          ⟨hm,(move e).mp hinj⟩), by
        simp only [mem_singleton, forall_eq, mul_zero, add_zero]
        exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) m), by simp⟩
    | succ r ih =>
      obtain ⟨s,hs,hb,hs'⟩ := ih
      obtain ⟨t,ht,hb',ht'⟩ := expand grow _ s hb hs
      refine ⟨t,ht,by rw [Nat.mul_succ, ← add_assoc]; exact hb',?_⟩
      rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left hs' (by norm_num : (0:ℝ) ≤ 201/200)).trans ht'
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (B * (1001/1000)^(m+6) / V m)
    (by norm_num : (1:ℝ) < (201/200) / (1001/1000)^4)
  obtain ⟨s,hs,hb,hs'⟩ := many r
  rw [div_pow (201/200 : ℝ) _ r, div_lt_div_iff₀ (hp m h3) (by positivity)] at hr
  apply (not_lt_of_ge (hs'.trans (hB _ s hs hb)))
  rw [show m+4*r+6 = m+6+4*r by omega, pow_add, pow_mul, ← mul_assoc]
  exact hr

lemma high_injective (h : H1) {n : ℕ} (hn : ∀ i : ℕ, 31 ≤ collatzStep^[i] n) :
    Function.Injective (fun i : ℕ => collatzStep^[i] n) := by
  have aux {i j : ℕ} (hij : i < j) (e : collatzStep^[i] n = collatzStep^[j] n) : False := by
    have hp : collatzStep^[j-i] (collatzStep^[i] n) = collatzStep^[i] n := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le, e]
    obtain ⟨l,hl⟩ := h _ _ (by omega) hp
    rw [← Function.iterate_add_apply] at hl
    exact (hn _).not_gt hl
  intro i j he
  exact le_antisymm (le_of_not_gt (fun h' => aux h' he.symm)) (le_of_not_gt (fun h' => aux h' he))

theorem main : H1 → H2 → OMA.R_oeis_a006370_R1_H4_R1.H2 := by
  intro h1 h2 n h31 _
  by_contra! hn
  exact no_escape h2 n (Nat.odd_iff.mpr (by omega)) (high_injective h1 fun i =>
    le_trans (by omega : 31 ≤ n) (hn i))

end OMA.R_oeis_a006370_R1_H4_R1_H2_R2
