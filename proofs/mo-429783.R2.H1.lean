import OMAReductions.R_mo_429783_R2

/- Credit: @bigdegenenergy -/

open Filter Topology
open OMA.S_mo_429783 (S)

private def shortPoints (n : ℕ) : Finset ℕ :=
  ((Finset.Icc 1 n).filter fun x => S x = Nat.primeCounting x).filter fun x =>
    ((Finset.Ioc x (x + x.sqrt.sqrt)).filter Nat.Prime).Nonempty

private lemma sum_same_block {x y : ℕ} (h : x.sqrt = y.sqrt) : S x = S y := by
  unfold S
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range]
  have hxy : p ^ 2 ≤ x ↔ p ^ 2 ≤ y := by
    rw [← Nat.le_sqrt', ← Nat.le_sqrt', h]
  have hx (hp : p ^ 2 ≤ x) : p < x + 1 := by
    have := Nat.le_mul_self p
    rw [pow_two] at hp
    omega
  have hy (hp : p ^ 2 ≤ y) : p < y + 1 := by
    have := Nat.le_mul_self p
    rw [pow_two] at hp
    omega
  exact ⟨fun ⟨_, hp, hpx⟩ => ⟨hy (hxy.mp hpx), hp, hxy.mp hpx⟩,
    fun ⟨_, hp, hpy⟩ => ⟨hx (hxy.mpr hpy), hp, hxy.mpr hpy⟩⟩

private lemma count_strict {x y p : ℕ} (hp : p.Prime) (hx : x < p) (hy : p ≤ y) :
    Nat.primeCounting x < Nat.primeCounting y := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
  apply Finset.card_lt_card
  refine (Nat.primesLE_mono (hx.le.trans hy)).ssubset_of_ne ?_
  intro he
  have hm : p ∈ Nat.primesLE y := Nat.mem_primesLE.mpr ⟨hy, hp⟩
  rw [← he] at hm
  exact (not_le_of_gt hx) (Nat.mem_primesLE.mp hm).1

private lemma short_mem {n x : ℕ} (hx : x ∈ shortPoints n) :
    x ≤ n ∧ S x = Nat.primeCounting x ∧ ∃ p, p.Prime ∧ x < p ∧ p ≤ x + x.sqrt.sqrt := by
  rcases Finset.mem_filter.mp hx with ⟨hx, p, hp⟩
  rcases Finset.mem_filter.mp hx with ⟨hx, he⟩
  rcases Finset.mem_filter.mp hp with ⟨hp, hpr⟩
  exact ⟨(Finset.mem_Icc.mp hx).2, he, p, hpr,
    (Finset.mem_Ioc.mp hp).1, (Finset.mem_Ioc.mp hp).2⟩

private lemma short_bound (n : ℕ) :
    (shortPoints n).card ≤ (n.sqrt + 1) * (n.sqrt.sqrt + 1) := by
  let block := fun k : ℕ => (shortPoints n).filter (fun x => x.sqrt = k)
  let first := fun k => if h : (block k).Nonempty then (block k).min' h else 0
  have bounds {x : ℕ} (hx : x ∈ shortPoints n) :
      first x.sqrt ≤ x ∧ x ≤ first x.sqrt + n.sqrt.sqrt := by
    have hxb : x ∈ block x.sqrt := Finset.mem_filter.mpr ⟨hx, rfl⟩
    have hne : (block x.sqrt).Nonempty := ⟨x, hxb⟩
    have hfirst : first x.sqrt ∈ block x.sqrt := by
      simpa only [first, dif_pos hne] using Finset.min'_mem _ hne
    have hle : first x.sqrt ≤ x := by
      simpa only [first, dif_pos hne] using Finset.min'_le _ _ hxb
    refine ⟨hle, ?_⟩
    rcases Finset.mem_filter.mp hfirst with ⟨hf, hs⟩
    rcases short_mem hf with ⟨hfn, hfe, p, hp, hfp, hpd⟩
    have hpx : x < p := by
      by_contra! h
      have hc := count_strict hp hfp h
      rw [← hfe, ← (short_mem hx).2.1, sum_same_block hs] at hc
      exact (lt_irrefl _) hc
    have hd := Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt hfn)
    omega
  let f := fun x : ℕ => (x.sqrt, x - first x.sqrt)
  have hcard : (shortPoints n).card ≤
      ((Finset.range (n.sqrt + 1)) ×ˢ (Finset.range (n.sqrt.sqrt + 1))).card := by
    apply Finset.card_le_card_of_injOn f
    · intro x hx
      change x ∈ shortPoints n at hx
      have hs := Nat.sqrt_le_sqrt (short_mem hx).1
      have hb := bounds hx
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp [f]; omega),
        Finset.mem_range.mpr (by dsimp [f]; omega)⟩
    · intro x hx y hy h
      change x ∈ shortPoints n at hx
      change y ∈ shortPoints n at hy
      have h₁ : x.sqrt = y.sqrt := congrArg Prod.fst h
      have h₂ : x - first x.sqrt = y - first y.sqrt := congrArg Prod.snd h
      have hx' := (bounds hx).1
      have hy' := (bounds hy).1
      rw [h₁] at hx' h₂
      omega
  simpa only [Finset.card_product, Finset.card_range] using hcard

/-- On each square-root block, the selected points lie in a short interval. -/
theorem OMA.solution : OMA.R_mo_429783_R2.H1 := by
  change Tendsto (fun n : ℕ => ((shortPoints n).card : ℝ) / n) atTop (𝓝 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (4 / ε)
  have hm' : 4 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm
  have hmpos : (0 : ℝ) < m := lt_trans (by positivity : 0 < 4 / ε) hm
  have hmNat : 0 < m := by exact_mod_cast hmpos
  refine ⟨(m * m) * (m * m), fun n hn => ?_⟩
  have hmk : m * m ≤ n.sqrt := Nat.le_sqrt.mpr hn
  have hml : m ≤ n.sqrt.sqrt := Nat.le_sqrt.mpr hmk
  have hnR : (0 : ℝ) < n := by
    have hmSq := Nat.mul_pos hmNat hmNat
    exact_mod_cast (lt_of_lt_of_le (Nat.mul_pos hmSq hmSq) hn)
  have hk : (n.sqrt : ℝ) * n.sqrt ≤ n := by exact_mod_cast Nat.sqrt_le n
  have hl : (n.sqrt.sqrt : ℝ) * n.sqrt.sqrt ≤ n.sqrt := by
    exact_mod_cast Nat.sqrt_le n.sqrt
  have hmlR : (m : ℝ) ≤ n.sqrt.sqrt := by exact_mod_cast hml
  have hl1 : (1 : ℝ) ≤ n.sqrt.sqrt := by
    exact_mod_cast (show 1 ≤ n.sqrt.sqrt from le_trans (by omega) hml)
  have hk1 : (1 : ℝ) ≤ n.sqrt := by
    exact_mod_cast (show 1 ≤ n.sqrt from le_trans (by omega) (Nat.sqrt_le_self n.sqrt))
  have hb : ((shortPoints n).card : ℝ) ≤
      ((n.sqrt : ℝ) + 1) * ((n.sqrt.sqrt : ℝ) + 1) := by exact_mod_cast short_bound n
  have ha : (m : ℝ) * ((n.sqrt.sqrt : ℝ) + 1) ≤ 2 * (n.sqrt : ℝ) := by
    calc
      _ ≤ (n.sqrt.sqrt : ℝ) * ((n.sqrt.sqrt : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hmlR (by positivity)
      _ ≤ (n.sqrt.sqrt : ℝ) * (2 * (n.sqrt.sqrt : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ _ := by linarith
  have hbound : (m : ℝ) * ((shortPoints n).card : ℝ) ≤ 4 * (n : ℝ) := by
    calc
      _ ≤ (m : ℝ) * (((n.sqrt : ℝ) + 1) * ((n.sqrt.sqrt : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hb hmpos.le
      _ = ((n.sqrt : ℝ) + 1) * ((m : ℝ) * ((n.sqrt.sqrt : ℝ) + 1)) := by ring
      _ ≤ (2 * (n.sqrt : ℝ)) * (2 * (n.sqrt : ℝ)) :=
        mul_le_mul (by linarith) ha (by positivity) (by positivity)
      _ ≤ _ := by linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  apply (div_lt_iff₀ hnR).mpr
  apply (mul_lt_mul_iff_right₀ hmpos).mp
  calc
    _ ≤ 4 * (n : ℝ) := hbound
    _ < ((m : ℝ) * ε) * (n : ℝ) := mul_lt_mul_of_pos_right hm' hnR
    _ = _ := mul_assoc _ _ _
