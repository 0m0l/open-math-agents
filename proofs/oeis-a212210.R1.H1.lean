import OMAReductions.R_oeis_a212210_R1

private lemma wheel30_bound :
    ∀ r : Fin 30, ∀ y : Fin 61, 1 < y.1 →
      ((Finset.Icc 1 y.1).filter (fun j => Nat.gcd (r.1 + j) 30 = 1)).card ≤ Nat.primeCounting y.1 := by
  decide

private lemma small_xy_bound :
    ∀ x : Fin 5, ∀ y : Fin 5, 1 < y.1 → y.1 ≤ x.1 →
      Nat.primeCounting (x.1 + y.1) ≤ Nat.primeCounting x.1 + Nat.primeCounting y.1 := by
  decide

theorem OMA.solution : OMA.R_oeis_a212210_R1.H1 := by
  intro x y hy1 hy60 hyx
  by_cases hx5 : x < 5
  · exact small_xy_bound ⟨x, hx5⟩ ⟨y, by omega⟩ hy1 hyx
  · push_neg at hx5
    have hdiff : Nat.primeCounting (x + y) =
        Nat.primeCounting x + ((Finset.Ioc x (x + y)).filter Nat.Prime).card := by
      have h1 : Nat.primeCounting (x + y) = ((Finset.range (x + y + 1)).filter Nat.Prime).card := by
        rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
      have h2 : Nat.primeCounting x = ((Finset.range (x + 1)).filter Nat.Prime).card := by
        rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
      rw [h1, h2]
      have hunion : Finset.range (x + y + 1) = Finset.range (x + 1) ∪ Finset.Ioc x (x + y) := by
        ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.range (x + 1)) (Finset.Ioc x (x + y)) := by
        rw [Finset.disjoint_left]
        intro n hn1 hn2
        simp only [Finset.mem_range] at hn1
        simp only [Finset.mem_Ioc] at hn2
        omega
      rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    rw [hdiff]
    apply Nat.add_le_add_left
    have hsub : (Finset.Ioc x (x + y)).filter Nat.Prime ⊆
        (Finset.Ioc x (x + y)).filter (fun n => Nat.gcd n 30 = 1) := by
      intro n hn
      obtain ⟨hmem, hp⟩ := Finset.mem_filter.mp hn
      have hn5 : 5 < n := by
        have := (Finset.mem_Ioc.mp hmem).1
        omega
      refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
      have hcop2 : Nat.Coprime n 2 := hp.coprime_iff_not_dvd.mpr (fun hd => by
        have := Nat.le_of_dvd (by omega) hd; omega)
      have hcop3 : Nat.Coprime n 3 := hp.coprime_iff_not_dvd.mpr (fun hd => by
        have := Nat.le_of_dvd (by omega) hd; omega)
      have hcop5 : Nat.Coprime n 5 := hp.coprime_iff_not_dvd.mpr (fun hd => by
        have := Nat.le_of_dvd (by omega) hd; omega)
      have h30 : (30 : ℕ) = 2 * 3 * 5 := by norm_num
      rw [h30]
      exact (hcop2.mul_right hcop3).mul_right hcop5
    have hcard_bij : ((Finset.Ioc x (x + y)).filter (fun n => Nat.gcd n 30 = 1)).card =
        ((Finset.Icc 1 y).filter (fun j => Nat.gcd (x % 30 + j) 30 = 1)).card := by
      refine Finset.card_bij (fun n _ => n - x) ?_ ?_ ?_
      · intro n hn
        obtain ⟨hmem, hgcd⟩ := Finset.mem_filter.mp hn
        obtain ⟨hgt, hle⟩ := Finset.mem_Ioc.mp hmem
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        have hmod : (x % 30 + (n - x)) % 30 = n % 30 := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_sub_of_le (by omega)]
        rw [Nat.gcd_comm, Nat.gcd_rec, hmod, ← Nat.gcd_rec, Nat.gcd_comm]
        exact hgcd
      · intro a ha b hb hab
        have ha1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp ha).1).1
        have hb1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hb).1).1
        omega
      · intro j hj
        obtain ⟨hmem, hgcd⟩ := Finset.mem_filter.mp hj
        obtain ⟨hj1, hjy⟩ := Finset.mem_Icc.mp hmem
        refine ⟨x + j, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩, by omega⟩
        have hmod : (x + j) % 30 = (x % 30 + j) % 30 := by omega
        rw [Nat.gcd_comm, Nat.gcd_rec, hmod, ← Nat.gcd_rec, Nat.gcd_comm]
        exact hgcd
    calc ((Finset.Ioc x (x + y)).filter Nat.Prime).card
        ≤ ((Finset.Ioc x (x + y)).filter (fun n => Nat.gcd n 30 = 1)).card := Finset.card_le_card hsub
      _ = ((Finset.Icc 1 y).filter (fun j => Nat.gcd (x % 30 + j) 30 = 1)).card := hcard_bij
      _ ≤ Nat.primeCounting y := wheel30_bound ⟨x % 30, Nat.mod_lt x (by omega)⟩ ⟨y, by omega⟩ hy1
