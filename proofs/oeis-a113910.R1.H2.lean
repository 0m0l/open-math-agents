import OMAReductions.R_oeis_a113910_R1

open Finset ArithmeticFunction OMA.S_oeis_a113910 OMA.R_oeis_a113910_R1

namespace LucasNecklace


private abbrev L (n : ℕ) : ℤ := lucas n

private theorem Lrec (n : ℕ) : L (n+2) = L n + L (n+1) := by
  exact_mod_cast lucas_add_two n

private theorem Ln (n : ℕ) : 0 ≤ L n := by exact Int.natCast_nonneg _

private theorem Lpos (n : ℕ) : 0 < L n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 2
    · interval_cases n <;> decide
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n-2, by omega⟩
      rw [Lrec]
      have := ih k (by omega)
      have := Ln (k+1)
      omega

private theorem Lmono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : L m ≤ L n := by
  induction hmn with
  | refl => exact le_rfl
  | @step n hn ih =>
    have he : 1 ≤ n := hm.trans hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
    have := Ln k
    rw [Lrec]
    omega

private theorem Lsucc_le {n : ℕ} (h : 2 ≤ n) : L (n+1) ≤ 2*L n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
  have := Lmono (m:=k+1) (n:=k+2) (by omega) (by omega)
  rw [show k+2+1 = (k+1)+2 by omega, Lrec, show k+1+1 = k+2 by omega]
  omega

private theorem Ltwo_ge {n : ℕ} (h : 3 ≤ n) : 5 * L n ≤ 2 * L (n+2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  have h1 := Lsucc_le (n:=k) (by omega)
  rw [Lrec, show k+1+1 = k+2 by omega, Lrec]
  omega

private theorem Lsum (m : ℕ) : ∑ d ∈ range m, L d = L (m+1)-1 := by
  induction m with
  | zero => decide
  | succ m ih => rw [sum_range_succ, ih, show m+1+1 = m+2 by omega, Lrec]; ring

private def C (n d : ℕ) : ℤ := if d ∈ n.properDivisors then moebius (n/d) else 0

private def S (n : ℕ) : ℤ := ∑ d ∈ n.properDivisors, moebius (n/d) * L d

private theorem absC (n d : ℕ) : |C n d| ≤ 1 := by
  unfold C
  split
  · exact abs_moebius_le_one
  · norm_num

private theorem absS {n m : ℕ} (h : ∀ d ∈ n.properDivisors, d ≤ m) : |S n| ≤ L (m+2) := by
  unfold S
  calc
    |∑ d ∈ n.properDivisors, moebius (n/d) * L d| ≤
        ∑ d ∈ n.properDivisors, |moebius (n/d) * L d| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ n.properDivisors, L d := by
      apply sum_le_sum
      intro d _
      rw [abs_mul, abs_of_nonneg (Ln d)]
      simpa using mul_le_mul_of_nonneg_right (abs_moebius_le_one (n:=n/d)) (Ln d)
    _ ≤ ∑ d ∈ range (m+1), L d :=
      sum_le_sum_of_subset_of_nonneg (fun d hd => mem_range.mpr (by have := h d hd; omega))
        (fun d _ _ => Ln d)
    _ ≤ L (m+2) := by rw [Lsum, show m+1+1 = m+2 by omega]; omega

private theorem cutS {n m : ℕ} (h : ∀ d ∈ n.properDivisors, d < m) :
    S n = ∑ d ∈ range m, C n d * L d := by
  unfold S
  have sub : n.properDivisors ⊆ range m := fun d hd => mem_range.mpr (h d hd)
  calc
    (∑ d ∈ n.properDivisors, moebius (n/d) * L d) = ∑ d ∈ n.properDivisors, C n d * L d := by
      apply sum_congr rfl
      intro d hd
      simp [C, hd]
    _ = ∑ d ∈ range m, C n d * L d := sum_subset sub (fun d _ hd => by simp [C, hd])

private theorem dvdprod {n d : ℕ} (h : d ∈ n.properDivisors) :
    ∃ k : ℕ, 1 < k ∧ 0 < d ∧ n = d*k := by
  have hn := Nat.one_lt_of_mem_properDivisors h
  obtain ⟨k, hk, eq⟩ := (Nat.mem_properDivisors_iff_exists (by omega)).mp h
  exact ⟨k, hk, Nat.pos_of_mem_properDivisors h, eq⟩

private theorem halfbound {n d : ℕ} (h : d ∈ n.properDivisors) : d ≤ n/2 := by
  obtain ⟨k,hk,hd,eq⟩ := dvdprod h
  have hg := Nat.mul_le_mul_left d (show 2 ≤ k by omega)
  omega

private theorem thirdbound {n d : ℕ} (h : d ∈ n.properDivisors) (hne : d ≠ n/2) : d ≤ n/3 := by
  obtain ⟨k,hk,hd,eq⟩ := dvdprod h
  have hk2 : k ≠ 2 := by intro e; subst k; omega
  have hg := Nat.mul_le_mul_left d (show 3 ≤ k by omega)
  omega

private theorem neckS {n : ℕ} (hn : 0 < n) : neck n = ((L n + S n : ℤ) : ℚ) / n := by
  rw [neck_eq, ← Nat.insert_self_properDivisors hn.ne', sum_insert Nat.self_notMem_properDivisors,
    Nat.div_self hn, moebius_apply_one, one_mul]
  simp [S]

private def E (i : ℕ) : ℤ := (i:ℤ)*(L (i+2)+S (i+2)) - ((i:ℤ)+2)*(L i+S i)
private def N (i : ℕ) : ℤ := (i:ℤ)*((i:ℤ)+2)*(S (i+2)-S i)

private theorem eqE (i : ℕ) : E i = (i:ℤ)*L (i+1)-2*L i+(i:ℤ)*S (i+2)-((i:ℤ)+2)*S i := by
  unfold E
  rw [Lrec]
  ring

private theorem good_dvd {i : ℕ} (hi : 0 < i) (hg : Good i) : E i ∣ N i := by
  obtain ⟨_, hden, z, hz⟩ := hg
  unfold ratio at hz
  have hiq : (0:ℚ) < i := by exact_mod_cast hi
  have hi2q : (0:ℚ) < (i+2:ℕ) := by positivity
  rw [div_eq_iff hden, neckS hi, neckS (by omega : 0 < i+2)] at hz
  push_cast at hz
  field_simp [hiq.ne'] at hz
  have hrec : (L (i+2) : ℚ) = (L i : ℚ) + (L (i+1) : ℚ) := by exact_mod_cast Lrec i
  have hq : (N i : ℚ) = ((i : ℚ)-z)*(E i : ℚ) := by
    unfold E N
    push_cast
    linear_combination -hz - (i:ℚ)*((i:ℚ)+2)*hrec
  refine ⟨(i:ℤ)-z, ?_⟩
  rw [mul_comm]
  exact_mod_cast hq

private theorem scale (i : ℕ) (hi : 60 ≤ i) :
    4*((i:ℤ)+4)*L ((i+2)/2+2) < L (i+1) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hs : 62 ≤ i
    · let j := i-2
      let m := (j+2)/2+2
      have he : i = j+2 := by dsimp [j]; omega
      have em : (i+2)/2+2 = m+1 := by dsimp [m]; omega
      have hj : 60 ≤ j := by dsimp [j]; omega
      have hs₀ := ih j (by omega) hj
      change 4*((j:ℤ)+4)*L m < L (j+1) at hs₀
      have ha := Lsucc_le (n:=m) (by dsimp [m]; omega)
      have hb := Ltwo_ge (n:=j+1) (by omega)
      have hc : 0 < L m := Lpos m
      rw [em, he]
      push_cast
      have hj' : (60:ℤ) ≤ j := by exact_mod_cast hj
      have hmul := mul_le_mul_of_nonneg_left ha (show 0 ≤ (4:ℤ)*((j:ℤ)+2+4) by positivity)
      have hgap := mul_pos (show 0 < (j:ℤ)+4-8 by omega) hc
      nlinarith only [hb, hs₀, hmul, hgap]
    · interval_cases i <;> decide +kernel

private theorem margin {i : ℕ} (hi : 60 ≤ i) : |N i| < E i := by
  let M := (i+2)/2+2
  let A := L M
  have ha : 0 < A := Lpos M
  have h0 : |S i| ≤ A := absS (fun d hd => by have := halfbound hd; omega)
  have h2 : |S (i+2)| ≤ A := absS (fun d hd => halfbound hd)
  have h1 : (60:ℤ) ≤ i := by exact_mod_cast hi
  have hl := Lmono (m:=i) (n:=i+1) (by omega) (by omega)
  have hs : 4*((i:ℤ)+4)*A < L (i+1) := scale i hi
  have hE : ((i:ℤ)-2)*L (i+1) - (2*(i:ℤ)+2)*A ≤ E i := by
    rw [eqE]
    have hd := (abs_le.mp h2).1
    have he := (abs_le.mp h0).2
    have hmul₁ := mul_le_mul_of_nonneg_left hd (Int.natCast_nonneg i)
    have hmul₂ := mul_le_mul_of_nonneg_left he (show 0 ≤ (i:ℤ)+2 by positivity)
    linarith
  have hN : |N i| ≤ (i:ℤ)*((i:ℤ)+2)*(2*A) := by
    rw [N, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (i:ℤ)*((i:ℤ)+2))]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have := abs_sub (S (i+2)) (S i)
    linarith
  have hmul := mul_lt_mul_of_pos_left hs (show 0 < (i:ℤ)-2 by omega)
  have hgap := mul_pos (show 0 < (2:ℤ)*(i:ℤ)*((i:ℤ)+1)-36 by nlinarith) ha
  nlinarith only [hE, hN, hmul, hgap, ha]

private theorem eq_of_good {i : ℕ} (hi : 60 ≤ i) (h : Good i) : S (i+2) = S i := by
  obtain ⟨z,hz⟩ := good_dvd (by omega) h
  have hm := margin hi
  by_cases hz0 : z = 0
  · have hn : N i = 0 := by simpa [hz0] using hz
    have hmul : (i:ℤ)*((i:ℤ)+2) ≠ 0 := by positivity
    have := (mul_eq_zero.mp hn).resolve_left hmul
    omega
  · have hpos : 0 ≤ E i := le_trans (abs_nonneg _) hm.le
    rw [hz, abs_mul, abs_of_nonneg hpos] at hm
    have hz' : 1 ≤ |z| := Int.one_le_abs hz0
    have := mul_le_mul_of_nonneg_left hz' hpos
    omega

set_option maxHeartbeats 1500000 in
private theorem small : ∀ t : Fin 51,
    let i := t.val+9
    i.Prime ∧ (i+2).Prime ∨ ¬ E i ∣ N i := by decide +kernel

private abbrev top (n : ℕ) := n / n.minFac

private theorem top_spec {n : ℕ} (hn : 2 ≤ n) :
    top n ∈ n.properDivisors ∧ C n (top n) = -1 ∧ ∀ d ∈ n.properDivisors, d ≤ top n := by
  have hp := Nat.minFac_prime (n:=n) (by omega)
  have he : top n * n.minFac = n := Nat.div_mul_cancel (Nat.minFac_dvd n)
  have hpos : 0 < top n := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_mul] at he
    omega
  have hmem : top n ∈ n.properDivisors :=
    (Nat.mem_properDivisors_iff_exists (by omega)).mpr ⟨_, hp.one_lt, he.symm⟩
  refine ⟨hmem, ?_, ?_⟩
  · have eq : n / top n = n.minFac := by
      conv_lhs => congr; rw [← he]
      rw [Nat.mul_div_cancel_left _ hpos]
    simp only [C, if_pos hmem, eq, moebius_apply_prime hp]
  · intro d hd
    obtain ⟨k, hk, _, eq⟩ := dvdprod hd
    have hle := Nat.minFac_le_of_dvd (show 2 ≤ k by omega) (show k ∣ n from ⟨d, by rw [eq, mul_comm]⟩)
    have hmul := Nat.mul_le_mul_left d hle
    exact (Nat.le_div_iff_mul_le hp.pos).mpr (by rwa [← eq] at hmul)

private theorem oddProper {n d : ℕ} (hn : n % 2 = 1) (hd : d ∈ n.properDivisors) : d % 2 = 1 := by
  have hh : ¬ 2 ∣ n := by omega
  have he : ¬ 2 ∣ d := fun h => hh (h.trans (Nat.mem_properDivisors.mp hd).1)
  omega

private theorem shared {u v d : ℕ} (hne : v = u+2 ∨ u = v+2)
    (hd : d ∈ u.properDivisors) (hd' : d ∈ v.properDivisors) : d ∣ 2 := by
  obtain ⟨h₁,_⟩ := Nat.mem_properDivisors.mp hd
  obtain ⟨h₂,_⟩ := Nat.mem_properDivisors.mp hd'
  rcases hne with e|e
  · have hh := Nat.dvd_sub h₂ h₁
    rwa [show v-u=2 by omega] at hh
  · have hh := Nat.dvd_sub h₁ h₂
    rwa [show u-v=2 by omega] at hh

private theorem odd_tail (f : ℕ → ℤ) (evenZero : ∀ d, d%2=0 → f d=0)
    (first : |f 1| ≤ 2) (later : ∀ d, 1 < d → |f d| ≤ 1) (k : ℕ) (hk : 1 ≤ k) :
    |∑ d ∈ range (2*k+1), f d * L d| ≤ L (2*k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k
      have h0 := evenZero 0 (by decide)
      have h2 := evenZero 2 (by decide)
      change |∑ d ∈ range (2+1), f d*L d| ≤ 3
      rw [sum_range_succ, show (2:ℕ)=1+1 by decide, sum_range_succ, sum_range_one]
      simp only [h0, h2, zero_mul, zero_add, add_zero, show L 1 = 1 by decide, mul_one]
      omega
    · have h0 := evenZero (2*k+2) (by omega)
      have hh := later (2*k+1) (by omega)
      have ht := mul_le_mul_of_nonneg_right hh (Ln (2*k+1))
      have hassoc : 2*(k+1)+1 = (2*k+1)+1+1 := by omega
      rw [hassoc, sum_range_succ, sum_range_succ,
        show 2*k+1+1=2*k+2 by omega, h0, zero_mul, add_zero,
        show 2*(k+1)=2*k+2 by omega, Lrec]
      have habs : |f (2*k+1)*L (2*k+1)| ≤ L (2*k+1) := by
        rw [abs_mul, abs_of_nonneg (Ln _)]
        simpa using ht
      exact (abs_add_le ..).trans (add_le_add (ih (by omega)) habs)

private theorem odd_top_separates {u v : ℕ} (hu : 2 ≤ u) (hv : 2 ≤ v)
    (ou : u % 2 = 1) (ov : v % 2 = 1) (hdist : v = u+2 ∨ u = v+2)
    (hlead : top v < top u) : S u ≠ S v := by
  obtain ⟨hu₀, heu, hbu⟩ := top_spec hu
  obtain ⟨_, _, hbv⟩ := top_spec hv
  let m := top u
  let f (d : ℕ) := C u d - C v d
  have hno : top u ∉ v.properDivisors := fun h => (not_le_of_gt hlead) (hbv _ h)
  have he : S u - S v = (∑ d ∈ range m, f d * L d) - L m := by
    rw [cutS (m:=m+1) (fun d hd => by have := hbu d hd; change d < top u + 1; omega),
      cutS (n:=v) (m:=m+1) (fun d hd => by have := hbv d hd; change d < top u + 1; omega),
      ← sum_sub_distrib, sum_range_succ]
    have heq : ∀ d, C u d * L d - C v d * L d = f d * L d := by intro d; dsimp [f]; ring
    simp only [heq]
    change (∑ d ∈ range m, f d * L d) + (C u (top u)-C v (top u))*L m = _
    rw [heu, show C v (top u)=0 by simp [C,hno]]
    ring
  have hodd : m % 2 = 1 := oddProper ou hu₀
  let k := m / 2
  have hm : m = 2*k+1 := by dsimp [k]; omega
  have hk : 1 ≤ k := by
    have hp := Nat.pos_of_mem_properDivisors (top_spec hv).1
    change top v < m at hlead
    omega
  have fzero (d : ℕ) (hd : d%2=0) : f d = 0 := by
    have hn1 : d ∉ u.properDivisors := fun h => by have := oddProper ou h; omega
    have hn2 : d ∉ v.properDivisors := fun h => by have := oddProper ov h; omega
    simp only [f,C,if_neg hn1,if_neg hn2,sub_self]
  have f1 : |f 1| ≤ 2 := by
    have hh := abs_sub (C u 1) (C v 1)
    dsimp [f]
    linarith only [hh, absC u 1, absC v 1]
  have flat (d : ℕ) (hd : 1 < d) : |f d| ≤ 1 := by
    by_cases hf : d ∈ u.properDivisors
    · have hg : d ∉ v.properDivisors := by
        intro hh
        have hs := Nat.le_of_dvd (by decide : 0 < 2) (shared hdist hf hh)
        have := oddProper ou hf
        omega
      simpa only [f, show C v d=0 by simp [C,hg], sub_zero] using absC u d
    · simpa only [f, show C u d=0 by simp [C,hf], zero_sub, abs_neg] using absC v d
  have ht := odd_tail f fzero f1 flat k hk
  rw [← hm] at ht
  have hlt : L (2*k) < L m := by
    rw [hm, show 2*k+1 = (2*k-1)+2 by omega, Lrec, show 2*k-1+1=2*k by omega]
    have := Lpos (2*k-1)
    omega
  intro h
  rw [h, sub_self] at he
  have := (abs_le.mp ht).2
  omega

private theorem even_reduce {n : ℕ} (hn : 2 ≤ n) (hev : n % 2 = 0) :
    S n = -L (n/2) + ∑ d ∈ range (n/3+1), C n d * L d := by
  have htop : top n = n/2 := by
    change n/n.minFac = n/2
    rw [show n.minFac = 2 from (Nat.minFac_eq_two_iff _).mpr (by omega)]
  obtain ⟨hmem, hc, _⟩ := top_spec hn
  rw [htop] at hmem hc
  have hs : n.properDivisors.erase (n/2) ⊆ range (n/3+1) := by
    intro d hd
    obtain ⟨hd0, hdd⟩ := mem_erase.mp hd
    have := thirdbound hdd hd0
    exact mem_range.mpr (by omega)
  have hlt : n/3 < n/2 := by omega
  have heq : S n = moebius (n/(n/2))*L (n/2) +
      ∑ d ∈ n.properDivisors.erase (n/2), moebius (n/d)*L d := by
    unfold S
    rw [← insert_erase hmem, sum_insert (notMem_erase _ _)]
    simp
  rw [heq]
  have htop' : moebius (n/(n/2)) = -1 := by simpa [C,hmem] using hc
  rw [htop', neg_one_mul]
  congr 1
  calc
    (∑ d ∈ n.properDivisors.erase (n/2), moebius (n/d)*L d) =
        ∑ d ∈ n.properDivisors.erase (n/2), C n d*L d := by
      apply sum_congr rfl
      intro d hd
      simp [C, (mem_erase.mp hd).2]
    _ = ∑ d ∈ range (n/3+1), C n d*L d := by
      apply sum_subset hs
      intro d hd hne
      have hd' : d ∉ n.properDivisors := by
        intro hm
        have hno : d ≠ n/2 := by have := mem_range.mp hd; omega
        exact hne (mem_erase.mpr ⟨hno,hm⟩)
      simp [C,hd']

private theorem abs_tail (n m : ℕ) : |∑ d ∈ range (m+1), C n d*L d| ≤ L (m+2) := by
  calc
    _ ≤ ∑ d ∈ range (m+1), |C n d * L d| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ range (m+1), L d := by
      apply sum_le_sum
      intro d _
      rw [abs_mul, abs_of_nonneg (Ln _)]
      simpa using mul_le_mul_of_nonneg_right (absC n d) (Ln d)
    _ ≤ _ := by rw [Lsum, show m+1+1=m+2 by omega]; omega

private theorem even_separates {i : ℕ} (hi : 60 ≤ i) (he : i%2=0) : S (i+2) ≠ S i := by
  let m := (i+2)/3+2
  let j := i/2-1
  have hj : 3 ≤ m := by dsimp [m]; omega
  have hlt : m+2 ≤ j := by dsimp [m,j]; omega
  have hG := Ltwo_ge hj
  have hpos := Lpos m
  have hL := Lmono (m:=m+2) (n:=j) (by omega) hlt
  have h0 := abs_tail i (i/3)
  have h1 := abs_tail (i+2) ((i+2)/3)
  have hn := Lmono (m:=i/3+2) (n:=m) (by omega) (by dsimp [m]; omega)
  have h0' := (abs_le.mp h0).1
  have h1' := (abs_le.mp h1).2
  have hrec : L ((i+2)/2) = L (i/2) + L j := by
    rw [show (i+2)/2=j+2 by dsimp [j]; omega, Lrec, show j+1=i/2 by dsimp [j]; omega, add_comm]
  intro hh
  rw [even_reduce (n:=i) (by omega) he, even_reduce (n:=i+2) (by omega) (by omega), hrec] at hh
  linarith

private theorem odd_composite_top {n : ℕ} (hn : 2 ≤ n) (ho : n%2=1) (hc : ¬ n.Prime) : 2 < top n := by
  have hm := Nat.minFac_le_div (show 0 < n by omega) hc
  have hp := Nat.minFac_prime (n:=n) (by omega)
  have he : n.minFac ≠ 2 := by
    intro h
    have hd := (Nat.minFac_eq_two_iff n).mp h
    omega
  have := hp.two_le
  change n.minFac ≤ top n at hm
  omega

private theorem prime_pair {i : ℕ} (hi : 60 ≤ i) (hs : S (i+2) = S i) : i.Prime ∧ (i+2).Prime := by
  have ho : i%2=1 := by
    by_contra! h
    exact even_separates hi (by omega) hs
  by_contra hbad
  push_neg at hbad
  have htop : top i ≠ top (i+2) := by
    intro eq
    have hd := (top_spec (n:=i) (by omega)).1
    have he := (top_spec (n:=i+2) (by omega)).1
    rw [← eq] at he
    have hl := Nat.le_of_dvd (by decide : 0 < 2) (shared (Or.inl rfl) hd he)
    by_cases h : i.Prime
    · have := odd_composite_top (n:=i+2) (by omega) (by omega) (hbad h)
      omega
    · have := odd_composite_top (n:=i) (by omega) ho h
      omega
  rcases lt_or_gt_of_ne htop with h|h
  · exact odd_top_separates (u:=i+2) (v:=i) (by omega) (by omega) (by omega) ho (Or.inr rfl) h hs
  · exact odd_top_separates (u:=i) (v:=i+2) (by omega) (by omega) ho (by omega) (Or.inl rfl) h hs.symm

end LucasNecklace

theorem OMA.solution : OMA.R_oeis_a113910_R1.H2 := by
  open LucasNecklace in
  intro i hi hg
  by_cases hh : 60 ≤ i
  · exact prime_pair hh (eq_of_good hh hg)
  · let t : Fin 51 := ⟨i-9, by omega⟩
    have he : t.val+9 = i := by dsimp [t]; omega
    have hs := small t
    dsimp only at hs
    rw [he] at hs
    exact hs.resolve_right (fun h => h (good_dvd (by omega) hg))
