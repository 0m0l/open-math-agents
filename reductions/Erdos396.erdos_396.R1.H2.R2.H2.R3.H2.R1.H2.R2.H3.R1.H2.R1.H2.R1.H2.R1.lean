import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1
import Mathlib

/-! A reduction using smoothness, conditional binomial divisibility, and a square sieve. -/

open scoped BigOperators

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1

private theorem card_biUnion_bound (s : Finset ℕ) (f : ℕ → Finset ℕ) :
    (s.biUnion f).card ≤ ∑ x ∈ s, (f x).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hx]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left ih _)

private theorem progression_div_card (M i T q : ℕ)
    (hM : i + 1 ≤ M) (hq : 0 < q) (hc : q.Coprime M) :
    ((Finset.range T).filter fun u => q ∣ M * (u + 1) - 1 - i).card ≤
      T / q + 1 := by
  have separated {x y : ℕ}
      (hx : q ∣ M * (x + 1) - 1 - i)
      (hy : q ∣ M * (y + 1) - 1 - i)
      (hxy : x < y) (he : x / q = y / q) : False := by
    have hbase : i + 1 ≤ M * (x + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hmul : M * (y + 1) = M * (y - x) + M * (x + 1) := by
      rw [← Nat.mul_add]
      congr 1 <;> omega
    have hdiff : q ∣ M * (y - x) := by
      have h := Nat.dvd_sub hy hx
      rwa [show (M * (y + 1) - 1 - i) - (M * (x + 1) - 1 - i) =
        M * (y - x) by omega] at h
    have hd : q ∣ y - x := hc.dvd_of_dvd_mul_left hdiff
    have hxrem := Nat.div_add_mod x q
    have hyrem := Nat.div_add_mod y q
    rw [← he] at hyrem
    have hxlt := Nat.mod_lt x hq
    have hylt := Nat.mod_lt y hq
    have hdlt : y - x < q := by omega
    exact (not_lt_of_ge (Nat.le_of_dvd (by omega : 0 < y - x) hd)) hdlt
  rw [← Finset.card_range (T / q + 1)]
  refine Finset.card_le_card_of_injOn (fun u => u / q) ?_ ?_
  · intro u hu
    change u ∈ (Finset.range T).filter _ at hu
    have huT := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
    change u / q ∈ Finset.range (T / q + 1)
    exact Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt huT)))
  · intro x hx y hy he
    change x ∈ (Finset.range T).filter _ at hx
    change y ∈ (Finset.range T).filter _ at hy
    have hxd := (Finset.mem_filter.mp hx).2
    have hyd := (Finset.mem_filter.mp hy).2
    exact le_antisymm
      (le_of_not_gt fun h => separated hyd hxd h he.symm)
      (le_of_not_gt fun h => separated hxd hyd h he)

private theorem reciprocal_square_sum (x : ℚ) (hx : 0 < x) (N : ℕ) :
    (∑ r ∈ Finset.range N, 1 / (x + (r : ℚ) + 1) ^ 2) ≤ 1 / x := by
  have telescoping (m : ℕ) :
      (∑ r ∈ Finset.range m, 1 / (x + (r : ℚ) + 1) ^ 2) ≤
        1 / x - 1 / (x + (m : ℚ)) := by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, Nat.cast_succ, ← add_assoc x (m : ℚ) 1]
        let y : ℚ := x + (m : ℚ)
        have hy : 0 < y := by
          dsimp [y]
          positivity
        have hy₁ : 0 < y + 1 := by positivity
        have hstep : 1 / (y + 1) ^ 2 ≤ 1 / y - 1 / (y + 1) := by
          calc
            _ ≤ 1 / (y * (y + 1)) :=
              one_div_le_one_div_of_le (mul_pos hy hy₁) (by nlinarith)
            _ = _ := by
              field_simp [ne_of_gt hy, ne_of_gt hy₁] <;> ring
        change (∑ r ∈ Finset.range m, 1 / (x + (r : ℚ) + 1) ^ 2) ≤
          1 / x - 1 / y at ih
        change (∑ r ∈ Finset.range m, 1 / (x + (r : ℚ) + 1) ^ 2) +
          1 / (y + 1) ^ 2 ≤ 1 / x - 1 / (y + 1)
        linarith only [ih, hstep]
  exact (telescoping N).trans (sub_le_self _ (by positivity))

private theorem square_sieve (k P M L : ℕ)
    (hM : k + 2 ≤ M) (hP : 0 < P)
    (hcop : ∀ p : ℕ, p.Prime → P < p → (p ^ 2).Coprime M) :
    let T := M * L ^ 2
    let R := M * L
    ∃ bad : Finset ℕ,
      (bad.card : ℚ) ≤ ((k : ℚ) + 1) * ((T : ℚ) / (P : ℚ) + (R : ℚ)) ∧
      ∀ u < T, ∀ i ≤ k, ∀ p : ℕ, p.Prime → P < p →
        p ^ 2 ∣ M * (u + 1) - 1 - i → u ∈ bad := by
  classical
  let T := M * L ^ 2
  let R := M * L
  let a := fun u i : ℕ => M * (u + 1) - 1 - i
  let D := fun i r : ℕ => (Finset.range T).filter fun u =>
    (P + r + 1).Prime ∧ (P + r + 1) ^ 2 ∣ a u i
  let B := fun i => (Finset.range R).biUnion (D i)
  let bad := (Finset.range (k + 1)).biUnion B
  have hPq : (0 : ℚ) < (P : ℚ) := by exact_mod_cast hP
  have hterm (i r : ℕ) (hi : i ≤ k) :
      ((D i r).card : ℚ) ≤ (T : ℚ) / ((P : ℚ) + (r : ℚ) + 1) ^ 2 + 1 := by
    let p := P + r + 1
    have hcast : (p : ℚ) = (P : ℚ) + (r : ℚ) + 1 := by
      simp only [p, Nat.cast_add, Nat.cast_one]
    rw [← hcast]
    by_cases hp : p.Prime
    · have hfilter : D i r =
          (Finset.range T).filter (fun u => p ^ 2 ∣ M * (u + 1) - 1 - i) := by
        ext u
        change u ∈ (Finset.range T).filter (fun v => p.Prime ∧ p ^ 2 ∣ a v i) ↔
          u ∈ (Finset.range T).filter (fun v => p ^ 2 ∣ a v i)
        simp [hp]
      have hnat : (D i r).card ≤ T / p ^ 2 + 1 := by
        rw [hfilter]
        exact progression_div_card M i T (p ^ 2) (by omega) (pow_pos hp.pos _)
          (hcop p hp (by dsimp [p]; omega))
      have hcastNat : ((D i r).card : ℚ) ≤ ((T / p ^ 2 : ℕ) : ℚ) + 1 := by
        exact_mod_cast hnat
      have hpq : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.pos
      have hdiv : ((T / p ^ 2 : ℕ) : ℚ) ≤ (T : ℚ) / (p : ℚ) ^ 2 := by
        apply (le_div_iff₀ (pow_pos hpq _)).2
        exact_mod_cast (Nat.div_mul_le_self T (p ^ 2))
      exact hcastNat.trans (by linarith only [hdiv])
    · have hempty : D i r = ∅ := by
        ext u
        change u ∈ (Finset.range T).filter (fun v => p.Prime ∧ p ^ 2 ∣ a v i) ↔
          u ∈ (∅ : Finset ℕ)
        simp [hp]
      rw [hempty]
      simp only [Finset.card_empty, Nat.cast_zero]
      positivity
  have hrow (i : ℕ) (hi : i ≤ k) :
      ((B i).card : ℚ) ≤ (T : ℚ) / (P : ℚ) + (R : ℚ) := by
    calc
      _ ≤ ∑ r ∈ Finset.range R, ((D i r).card : ℚ) := by
        have h : ((B i).card : ℚ) ≤ ((∑ r ∈ Finset.range R, (D i r).card : ℕ) : ℚ) := by
          exact_mod_cast (card_biUnion_bound (Finset.range R) (D i))
        simpa only [Nat.cast_sum] using h
      _ ≤ ∑ r ∈ Finset.range R, ((T : ℚ) / ((P : ℚ) + (r : ℚ) + 1) ^ 2 + 1) :=
        Finset.sum_le_sum fun r _ => hterm i r hi
      _ = (T : ℚ) * (∑ r ∈ Finset.range R, 1 / ((P : ℚ) + (r : ℚ) + 1) ^ 2) +
          (R : ℚ) := by
        simp only [div_eq_mul_inv, one_mul, Finset.sum_add_distrib, Finset.mul_sum,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      _ ≤ _ := by
        rw [show (T : ℚ) / (P : ℚ) = (T : ℚ) * (1 / (P : ℚ)) by
          simp [div_eq_mul_inv]]
        have hscaled :=
          mul_le_mul_of_nonneg_left (reciprocal_square_sum (P : ℚ) hPq R)
            (show (0 : ℚ) ≤ (T : ℚ) by positivity)
        linarith only [hscaled]
  refine ⟨bad, ?_, ?_⟩
  · calc
      _ ≤ ∑ i ∈ Finset.range (k + 1), ((B i).card : ℚ) := by
        have h : (bad.card : ℚ) ≤ ((∑ i ∈ Finset.range (k + 1), (B i).card : ℕ) : ℚ) := by
          exact_mod_cast (card_biUnion_bound (Finset.range (k + 1)) B)
        simpa only [Nat.cast_sum] using h
      _ ≤ ∑ _i ∈ Finset.range (k + 1), ((T : ℚ) / (P : ℚ) + (R : ℚ)) :=
        Finset.sum_le_sum fun i hi =>
          hrow i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      _ = _ := by
        simp [nsmul_eq_mul, T, R] <;> ring
  · intro u hu i hi p hp hpp hd
    have hbase : M ≤ M * (u + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have ha : 0 < a u i := by
      dsimp [a]
      omega
    have hup : a u i ≤ M * T := by
      have h := Nat.mul_le_mul_left M (show u + 1 ≤ T by omega)
      dsimp [a]
      omega
    have hMT : M * T = R ^ 2 := by
      dsimp [T, R]
      ring
    have hsq : p ^ 2 ≤ R ^ 2 := by
      rw [← hMT]
      exact (Nat.le_of_dvd ha hd).trans hup
    have hpR : p ≤ R := by
      by_contra h
      have hlt : R < p := by omega
      have hmul : R * R < p * p := by
        calc
          R * R ≤ p * R := Nat.mul_le_mul_right R hlt.le
          _ < p * p := mul_lt_mul_of_pos_left hlt hp.pos
      simp only [pow_two] at hsq
      exact (not_lt_of_ge hsq) hmul
    let r := p - (P + 1)
    have hr : r < R := by dsimp [r]; omega
    have hre : P + r + 1 = p := by dsimp [r]; omega
    apply Finset.mem_biUnion.mpr
    refine ⟨i, Finset.mem_range.mpr (by omega), Finset.mem_biUnion.mpr ?_⟩
    refine ⟨r, Finset.mem_range.mpr hr, ?_⟩
    change u ∈ (Finset.range T).filter
      (fun v => (P + r + 1).Prime ∧ (P + r + 1) ^ 2 ∣ a v i)
    rw [hre]
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu, hp, hd⟩

private theorem dvd_centralBinom_of_large_factor {a p : ℕ}
    (hp : p.Prime) (hd : p ∣ a) (hlt : a < p ^ 2) (hle : p ^ 2 ≤ 2 * a) :
    p ∣ Nat.centralBinom (a / p) := by
  let q := a / p
  have hqp : q * p = a := Nat.div_mul_cancel hd
  have hq : q < p := by
    by_contra! h
    have hh := Nat.mul_le_mul_right p h
    rw [← pow_two, hqp] at hh
    exact (not_le_of_gt hlt) hh
  have hq₂ : p ≤ 2 * q := by
    by_contra! h
    have hh := mul_lt_mul_of_pos_right h hp.pos
    rw [← pow_two, Nat.mul_assoc, hqp] at hh
    exact (not_lt_of_ge hle) hh
  have hnd : ¬ p ∣ q.factorial := fun h =>
    (not_le_of_gt hq) ((Nat.Prime.dvd_factorial hp).mp h)
  have hfac : (2 * q).choose q * q.factorial * (2 * q - q).factorial =
      (2 * q).factorial :=
    Nat.choose_mul_factorial_mul_factorial (show q ≤ 2 * q by omega)
  rw [show 2 * q - q = q by omega] at hfac
  have hdiv := Nat.dvd_factorial hp.pos hq₂
  rw [← hfac] at hdiv
  have hc := (hp.dvd_mul.mp ((hp.dvd_mul.mp hdiv).resolve_right hnd)).resolve_right hnd
  simpa [q, Nat.centralBinom, two_mul] using hc

def H1 : Prop := by
  classical
  exact ∀ k : ℕ, 5 ≤ k → ∃ C : ℕ, 0 < C ∧
    ∀ P : ℕ, 2 * k ≤ P → 4 * (k + 1) * C ∣ P →
      ∀ L₀ : ℕ, ∃ L : ℕ, L₀ ≤ L ∧
        let M := P.factorial ^ (k + 1)
        let a := fun u i : ℕ => M * (u + 1) - 1 - i
        let S := (Finset.range (M * L ^ 2)).filter fun u =>
          ∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ a u i → p ^ 2 ≤ 2 * a u i
        M * L ^ 2 ≤ C * S.card

def H2 : Prop := by
  classical
  exact ∀ k : ℕ, 5 ≤ k → ∃ C : ℕ, 0 < C ∧
    ∀ P : ℕ, 2 * k ≤ P → 4 * (k + 1) * C ∣ P →
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
        let M := P.factorial ^ (k + 1)
        let a := fun u i : ℕ => M * (u + 1) - 1 - i
        let S := (Finset.range (M * L ^ 2)).filter fun u =>
          ∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ a u i → p ^ 2 ≤ 2 * a u i
        S.card ≤ C * (S.filter fun u =>
          ∀ i ≤ k, ∀ p : ℕ, p.Prime → P < p → p ^ 2 ≤ a u i →
            p ∣ a u i → ¬ p ^ 2 ∣ a u i →
            p ∣ Nat.centralBinom (a u i / p)).card

theorem main : H1 → H2 →
    OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1.H2 := by
  classical
  intro h1 h2 k hk
  obtain ⟨C₁, hC₁, hsmooth⟩ := h1 k hk
  obtain ⟨C₂, hC₂, hcarry⟩ := h2 k hk
  let C := C₁ * C₂
  let P := 4 * (k + 1) * C
  have hC : 0 < C := Nat.mul_pos hC₁ hC₂
  have hPk : 2 * k ≤ P := by
    calc
      2 * k ≤ 4 * (k + 1) := by omega
      _ = 4 * (k + 1) * 1 := by simp
      _ ≤ P := Nat.mul_le_mul_left _ (show 1 ≤ C by omega)
  have hP : 0 < P := by omega
  have hP₁ : 4 * (k + 1) * C₁ ∣ P := by
    refine ⟨C₂, ?_⟩
    dsimp [P, C]
    ac_rfl
  have hP₂ : 4 * (k + 1) * C₂ ∣ P := by
    refine ⟨C₁, ?_⟩
    dsimp [P, C]
    ac_rfl
  obtain ⟨L₀, hlarge⟩ := hcarry P hPk hP₂
  obtain ⟨L, hL, hsc⟩ := hsmooth P hPk hP₁ (max P L₀)
  have hLP : P ≤ L := (le_max_left _ _).trans hL
  have hLL₀ : L₀ ≤ L := (le_max_right _ _).trans hL
  let M := P.factorial ^ (k + 1)
  let T := M * L ^ 2
  let R := M * L
  let a := fun u i : ℕ => M * (u + 1) - 1 - i
  let S := (Finset.range T).filter fun u =>
    ∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ a u i → p ^ 2 ≤ 2 * a u i
  let G := S.filter fun u =>
    ∀ i ≤ k, ∀ p : ℕ, p.Prime → P < p → p ^ 2 ≤ a u i →
      p ∣ a u i → ¬ p ^ 2 ∣ a u i → p ∣ Nat.centralBinom (a u i / p)
  have hG : T ≤ C * G.card := by
    have hS : T ≤ C₁ * S.card := hsc
    have hSG : S.card ≤ C₂ * G.card := hlarge L hLL₀
    calc
      T ≤ C₁ * S.card := hS
      _ ≤ C₁ * (C₂ * G.card) := Nat.mul_le_mul_left _ hSG
      _ = C * G.card := by simp only [C, Nat.mul_assoc]
  have hMpos : 0 < M := pow_pos (Nat.factorial_pos _) _
  have hfac : P.factorial ∣ M := ⟨P.factorial ^ k, pow_succ' _ _⟩
  have hM : k + 2 ≤ M := by
    have hPf : P ≤ P.factorial :=
      Nat.le_of_dvd (Nat.factorial_pos _) (Nat.dvd_factorial hP le_rfl)
    exact (show k + 2 ≤ P by omega).trans (hPf.trans (Nat.le_of_dvd hMpos hfac))
  have hcop (p : ℕ) (hp : p.Prime) (hpp : P < p) : (p ^ 2).Coprime M := by
    have hnd : ¬ p ∣ P.factorial := fun h =>
      (not_le_of_gt hpp) ((Nat.Prime.dvd_factorial hp).mp h)
    have hc : p.Coprime P.factorial := (hp.coprime_iff_not_dvd).mpr hnd
    change (p ^ 2).Coprime (P.factorial ^ (k + 1))
    exact (hc.pow_right _).pow_left _
  obtain ⟨bad, hbad, hmem⟩ := square_sieve k P M L hM hP hcop
  have hPq : (0 : ℚ) < (P : ℚ) := by exact_mod_cast hP
  have hCq : (0 : ℚ) < (C : ℚ) := by exact_mod_cast hC
  have hR : (R : ℚ) ≤ (T : ℚ) / (P : ℚ) := by
    have hmul : R * P ≤ T := by
      dsimp [R, T]
      rw [pow_two, Nat.mul_assoc]
      exact Nat.mul_le_mul_left M (Nat.mul_le_mul_left L hLP)
    exact (le_div_iff₀ hPq).2 (by exact_mod_cast hmul)
  have hT : 0 < T := Nat.mul_pos hMpos (pow_pos (hP.trans_le hLP) _)
  have hTq : (0 : ℚ) < (T : ℚ) := by exact_mod_cast hT
  have hPformula : (P : ℚ) = 4 * ((k : ℚ) + 1) * (C : ℚ) := by
    simp only [P, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  have hmargin : ((k : ℚ) + 1) * (2 * ((T : ℚ) / (P : ℚ))) =
      (T : ℚ) / (2 * (C : ℚ)) := by
    have hkq : (0 : ℚ) < (k : ℚ) + 1 := by positivity
    rw [hPformula]
    field_simp [ne_of_gt hkq, ne_of_gt hCq] <;> ring
  have hstrict : bad.card * C < T := by
    have hq : (bad.card : ℚ) * (C : ℚ) < (T : ℚ) := by
      calc
        _ ≤ (((k : ℚ) + 1) * (2 * ((T : ℚ) / (P : ℚ)))) * (C : ℚ) := by
          apply mul_le_mul_of_nonneg_right _ hCq.le
          exact hbad.trans (mul_le_mul_of_nonneg_left (by linarith only [hR])
            (by positivity))
        _ = (T : ℚ) / 2 := by
          rw [hmargin]
          field_simp [ne_of_gt hCq]
        _ < _ := by linarith only [hTq]
    exact_mod_cast hq
  have hsub : ¬ G ⊆ bad := by
    intro h
    have hn := hG.trans (Nat.mul_le_mul_left C (Finset.card_le_card h))
    exact (not_le_of_gt hstrict) (by simpa only [Nat.mul_comm C bad.card] using hn)
  obtain ⟨u, hu, hub⟩ : ∃ u ∈ G, u ∉ bad := by
    by_contra! hall
    apply hsub
    intro v hv
    exact hall v hv
  obtain ⟨huS, huGood⟩ := Finset.mem_filter.mp hu
  obtain ⟨huT, huSmooth⟩ := Finset.mem_filter.mp huS
  have huT' := Finset.mem_range.mp huT
  let n := M * (u + 1) - 1
  have hmul : M ≤ M * (u + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hn : k + 1 ≤ n := by dsimp [n]; omega
  have hnadd : n + 1 = M * (u + 1) := by dsimp [n]; omega
  have hno_small (p : ℕ) (hp : p.Prime) (hpk : k + 1 < p) (hpp : p ≤ P)
      (i : ℕ) (hi : i ≤ k) : ¬ p ∣ n - i := by
    intro hd
    have hdM : p ∣ M := (Nat.dvd_factorial hp.pos hpp).trans hfac
    have hdall : p ∣ M * (u + 1) := hdM.trans ⟨u + 1, rfl⟩
    have hdnext : p ∣ i + 1 := by
      have h := Nat.dvd_sub hdall hd
      rwa [show M * (u + 1) - (n - i) = i + 1 by omega] at h
    have hle := Nat.le_of_dvd (Nat.succ_pos i) hdnext
    omega
  have hbase : (Nat.factorial (k + 1)) ^ (k + 1) ∣ M := by
    have hf : (k + 1).factorial ∣ P.factorial :=
      Nat.factorial_dvd_factorial (show k + 1 ≤ P by omega)
    obtain ⟨d, hd⟩ := hf
    refine ⟨d ^ (k + 1), ?_⟩
    change P.factorial ^ (k + 1) = (k + 1).factorial ^ (k + 1) * d ^ (k + 1)
    rw [hd, mul_pow]
  obtain ⟨d, hd⟩ := hbase
  refine ⟨d * (u + 1), n, ?_, hn, ?_, ?_⟩
  · rw [hnadd, hd]
    ac_rfl
  · intro p hp hpk hp₂k i hi
    have hnd := hno_small p hp hpk (hp₂k.trans hPk) i hi
    have hne : n - i ≠ 0 := by omega
    have hv : (n - i).factorization p = 0 := by
      by_contra hv
      have hd₁ := (hp.pow_dvd_iff_le_factorization hne).mpr
        (show 1 ≤ (n - i).factorization p by omega)
      exact hnd (by simpa using hd₁)
    rw [hv]
    exact Nat.zero_le _
  · intro p hp hp₂k i hi hdiv
    have hpP : P < p := by
      by_contra! hpp
      exact hno_small p hp (by omega) hpp i hi hdiv
    have hsq : ¬ p ^ 2 ∣ n - i := fun hs => hub (hmem u huT' i hi p hp hpP hs)
    have hne : n - i ≠ 0 := by omega
    have hval₁ : 1 ≤ (n - i).factorization p :=
      (hp.pow_dvd_iff_le_factorization hne).mp (by simpa using hdiv)
    have hval₂ : ¬ 2 ≤ (n - i).factorization p :=
      fun h => hsq ((hp.pow_dvd_iff_le_factorization hne).mpr h)
    have hval : (n - i).factorization p = 1 := by omega
    have hcb : p ∣ Nat.centralBinom ((n - i) / p) := by
      by_cases hsmall : p ^ 2 ≤ n - i
      · exact huGood i hi p hp hpP hsmall hdiv hsq
      · exact dvd_centralBinom_of_large_factor hp hdiv (lt_of_not_ge hsmall)
          (huSmooth i hi p hp hdiv)
    have hcbne : Nat.centralBinom ((n - i) / p) ≠ 0 :=
      ne_of_gt (Nat.centralBinom_pos _)
    rw [hval, pow_one]
    exact (hp.pow_dvd_iff_le_factorization hcbne).mp (by simpa using hcb)

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1
